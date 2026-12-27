import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s32696 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522871) (lf 936852087324147772) (lf 155653)) (node (lf 125905692565667) (lf 86869471903772) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 9298086850338686091310) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288199) (lf 140752723230734) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11476787339) (lf 3252619) (lf 999907981276201030) (lf 11476787339)) (node (lf 103915728511147) (lf 1035930175722176540) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232104501263) (lf 113255738097718) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927727) (lf 124806919225392) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 1134993976442454046) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 783713203023888414) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 1144016568389992506) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 140748226920460) (lf 7852564533) (lf 7852564533))) (node (node (lf 1946378253) (lf 1026932874152804428) (lf 1946378253) (lf 1946378253)) (node (lf 138551150198956) (lf 1135001672419295276) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510190621) (lf 117654187360342) (lf 6510190621) (lf 6510190621)) (node (lf 3162371) (lf 882806691967041556) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3342661) (lf 140752387833950) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1135001672419213340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 9371972905825460846638) (lf 7047028805) (lf 7047028805)) (node (lf 1049465172316979368) (lf 124806919012374) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918813498284261508) (lf 3359103) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709974640019669132) (lf 113255738097692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297862) (lf 125351037190198) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248936113) (lf 124809066774616) (lf 17248936113) (lf 17248936113))) (node (node (lf 116558434312324) (lf 95666437521454) (lf 116558434312324) (lf 116558434312324)) (node (lf 1515672) (lf 9371783745845017919518) (lf 1515672) (lf 1515672)) (node (lf 135804250415303) (lf 9371900864724097204300) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 8560136003903971360780) (lf 7986667575) (lf 7986667575))) (node (node (lf 52231030431759) (lf 1135023663256404052) (lf 52231030431759) (lf 52231030431759)) (node (lf 34638576082975) (lf 9298077842039919706156) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825498701855) (lf 125352379449434) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195149) (lf 972865490509299734) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3490135) (lf 855785095410728998) (lf 1237127)) (node (lf 12416524453) (lf 3624304668) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 113256140750900) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 1130517866014703642) (lf 1941707) (lf 1941707))) (node (node (lf 113811198828687) (lf 102263641554972) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524510351) (lf 117654187327516) (lf 97318524510351) (lf 97318524510351)) (node (lf 941365585509941392) (lf 139646433427510) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958515) (lf 1022431477776384068) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 102263507337268) (lf 5972893717) (lf 5972893717)) (node (lf 103916399583387) (lf 9371909846634584522782) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769431) (lf 963883576398102606) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089211) (lf 101165808336910) (lf 2089211) (lf 2089211))) (node (node (lf 122606218076303) (lf 9060679776) (lf 122606218076303) (lf 122606218076303)) (node (lf 175926021685296) (lf 1135001672419639340) (lf 175926021685296) (lf 175926021685296)) (node (lf 139652943757518) (lf 9298194966416557129828) (lf 139652943757518) (lf 139652943757518)) (node (lf 3162391) (lf 936836693758705690) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 3424613) (lf 1153040263674527792) (lf 1253521)) (node (lf 12550774955) (lf 116553870131228) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 138546787385396) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 17181728928) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940559) (lf 138547525812252) (lf 14026940559) (lf 14026940559)) (node (lf 1450033) (lf 139646433230876) (lf 1450033) (lf 1450033)) (node (lf 5973385237) (lf 963872580879171642) (lf 5973385237) (lf 5973385237)) (node (lf 2056419) (lf 720654015100207116) (lf 2056419) (lf 2056419))) (node (node (lf 50031738707987) (lf 125353251864630) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064438813) (lf 6862972516317008347180) (lf 33539064438813) (lf 33539064438813)) (node (lf 52232909840411) (lf 8412679184486756958292) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457101795695841518534718) (lf 828744804740546580) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805772432) (lf 138547391594616) (lf 10805772432) (lf 10805772432)) (node (lf 117111747289283) (lf 7527109347266800336942) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 1022435872064864268) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 972868789715271718) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 936853186835775550) (lf 1138821)) (node (lf 1026915284114751620) (lf 94561490010140) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7896134315035445444742) (lf 963865983809404974) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394310) (lf 1022413882368851988) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 1044953873154637912) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 927853678659469340) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945547) (lf 116554273030198) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958119) (lf 1022431476434206768) (lf 1958119) (lf 1958119))) (node (node (lf 12013756563) (lf 94566925910060) (lf 12013756563) (lf 12013756563)) (node (lf 11363716799950764785684) (lf 86867458818078) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 52232775720983) (lf 9372080998813587701818) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443547861) (lf 7010510422517748121612) (lf 16443547861) (lf 16443547861))) (node (node (lf 4093878293) (lf 113258623877198) (lf 4093878293) (lf 4093878293)) (node (lf 4228341807) (lf 7822257251347178405932) (lf 4228341807) (lf 4228341807)) (node (lf 8389304349) (lf 1026938369496318038) (lf 8389304349) (lf 8389304349)) (node (lf 3326211) (lf 1044936278552674324) (lf 3326211) (lf 3326211)))) (node (node (node (lf 172037) (lf 3342663) (lf 7010555471708161441828) (lf 172037)) (node (lf 1384489) (lf 837765192095219740) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 6040240180) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 1130517865746268182) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 34637904994343) (lf 113257751363612) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125265038) (lf 139646433181750) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248919729) (lf 122058139721822) (lf 17248919729) (lf 17248919729))) (node (node (lf 84023517438318590189256710) (lf 927837189676056622) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 9298077834343338311710) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 112156629221452) (lf 135804653068487) (lf 135804653068487)) (node (lf 139654554501334) (lf 6124985643284297842702) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 105014166282395) (lf 117656670437462) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216672799) (lf 963864884700430380) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364451407) (lf 139646433427546) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 1153018271696814102) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204817) (lf 3277145) (lf 140749837746214) (lf 204817)) (node (lf 15637881001) (lf 116553870114844) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 116556286296116) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 124806382223408) (lf 1958091) (lf 1958091))) (node (node (lf 7600842271574581174406) (lf 116557292929052) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131404458762415) (lf 1135024762163740700) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 918836585008037946) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 140752723673156) (lf 811091) (lf 811091))) (node (node (lf 14563877015) (lf 8926216244) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 86869472395294) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103972048106303450790821912) (lf 9298122896727891165262) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 141304224719037) (lf 972865489972428814) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122608365592719) (lf 139647037456480) (lf 122608365592719) (lf 122608365592719)) (node (lf 21475328048) (lf 9371981911925203976236) (lf 21475328048) (lf 21475328048)) (node (lf 6510338137) (lf 1022399588180606988) (lf 6510338137) (lf 6510338137)) (node (lf 3162395) (lf 6936714446720102334490) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1646745) (lf 3506535) (lf 882808893406216252) (lf 1646745)) (node (lf 11745452171) (lf 125351036895260) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 954865381221548086) (lf 130306155323533) (lf 130306155323533)) (node (lf 2072813) (lf 1022420480512458788) (lf 2072813) (lf 2072813))) (node (node (lf 11879587985) (lf 139647037456412) (lf 11879587985) (lf 11879587985)) (node (lf 97318524526761) (lf 126451891093532) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307530389) (lf 9298122885732774887482) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859763) (lf 720657313635139596) (lf 1859763) (lf 1859763))) (node (node (lf 102815008776339) (lf 139647037456438) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389107765) (lf 783720901215895596) (lf 8389107765) (lf 8389107765)) (node (lf 8389402715) (lf 1026937269984641108) (lf 8389402715) (lf 8389402715)) (node (lf 141304358887647) (lf 846764700808478740) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11208532131) (lf 783713199668314140) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 837765196256067630) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076771388835266596) (lf 1022399588314824718) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408175) (lf 972874287273410608) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 936857584882286662) (lf 1138823)) (node (lf 56628003266595) (lf 927836086473162780) (lf 56628003266595) (lf 56628003266595)) (node (lf 8486466157489704943750) (lf 1035923578652672046) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 1022425976996937748) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 1153025970828460092) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 112156629106716) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609573945487) (lf 1135023662652096566) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718439) (lf 124807187726396) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004465171) (lf 963864887183458348) (lf 29139004465171) (lf 29139004465171)) (node (lf 30239992635415) (lf 86867458834462) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 9298086866831360507980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 846777894411141132) (lf 8121147495) (lf 8121147495))) (node (node (lf 34636696870935) (lf 1026933973664432206) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309023) (lf 8486340038001930223660) (lf 4228309023) (lf 4228309023)) (node (lf 53332690034767) (lf 1144031961552781398) (lf 53332690034767) (lf 53332690034767)) (node (lf 3383707) (lf 720660612841160726) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1220741) (lf 3178833) (lf 891813892295540772) (lf 1220741)) (node (lf 3288670245) (lf 963865983540641820) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 963872580610506804) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 124805308432410) (lf 909387) (lf 909387))) (node (node (lf 81604190059559036492267526) (lf 94566925828124) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 116554273030172) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553310987325458780586000) (lf 138546787385398) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248690353) (lf 17181376635) (lf 17248690353) (lf 17248690353))) (node (node (lf 711652314142883974) (lf 95666437881902) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178124558541550600218) (lf 7896161313535881281566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191327264458147414166) (lf 1026932871938179148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988264583272) (lf 6124994650483552600078) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 122606352326807) (lf 9060483162) (lf 122606352326807) (lf 122606352326807)) (node (lf 140200551866527) (lf 94564443177004) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232641437727) (lf 1135032458745249888) (lf 52232641437727) (lf 52232641437727)) (node (lf 3293455) (lf 140749837615126) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1187975) (lf 3473755) (lf 999900284157935664) (lf 1187975)) (node (lf 3020251171) (lf 125351036878876) (lf 3020251171) (lf 3020251171)) (node (lf 927853687049044106) (lf 1144031961552699444) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056395) (lf 124807321747518) (lf 2056395) (lf 2056395))) (node (node (lf 3288473615) (lf 9060483100) (lf 3288473615) (lf 3288473615)) (node (lf 105015105872015) (lf 126450683035676) (lf 105015105872015) (lf 105015105872015)) (node (lf 14295916739) (lf 927843783860142138) (lf 14295916739) (lf 14295916739)) (node (lf 2023669) (lf 1044959921408114758) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 8926462004) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 1035914782559698974) (lf 1548349) (lf 1548349)) (node (lf 119311374647496) (lf 1135020364117262414) (lf 119311374647496) (lf 119311374647496)) (node (lf 1153060609606975676) (lf 7674638246268285353998) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8191210140627843104910) (lf 1135032459349426276) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13624729795) (lf 1144009971319865390) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 1022408384273760268) (lf 1859683) (lf 1859683)) (node (lf 3522847) (lf 1153018271965249562) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1812045835) (lf 3457387) (lf 1044938479991849020) (lf 1812045835)) (node (lf 1417261) (lf 139646432886812) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 102262634922038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 1044959919126413348) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 954849991347306526) (lf 1204243) (lf 1204243)) (node (lf 11879686313) (lf 139646433427484) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771093) (lf 1035930175722438714) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389599349) (lf 720660612170072076) (lf 8389599349) (lf 8389599349))) (node (node (lf 102265185853586) (lf 102263507845178) (lf 102265185853586) (lf 102265185853586)) (node (lf 33538661785629) (lf 954857684640104492) (lf 33538661785629) (lf 33538661785629)) (node (lf 6107602973) (lf 1144030862041104468) (lf 6107602973) (lf 6107602973)) (node (lf 140204310388927) (lf 828752501322055700) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013854883) (lf 918821190502694940) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 918829987535618094) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041039229092) (lf 124806918946830) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391797) (lf 107764488863812) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 999913477223727184) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 94564442800156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 1026916379263762478) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738633) (lf 1044959918052671508) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112709673787531) (lf 3416479) (lf 1153040265150922822) (lf 112709673787531)) (node (lf 6936768500368374268044) (lf 1135019264605519900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609439694991) (lf 1035945568885194806) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718383) (lf 124807858815046) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108257235091) (lf 94566926450732) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503480342) (lf 1144001175226859550) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441748119) (lf 8412670172889455689804) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 999900281742016524) (lf 8523800663) (lf 8523800663))) (node (node (lf 52231030431771) (lf 116557158809684) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341855) (lf 7822338316140471222316) (lf 8523341855) (lf 8523341855)) (node (lf 69825498701911) (lf 126450683084890) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260681) (lf 855771900197453846) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3342673) (lf 140749837729828) (lf 188423)) (node (lf 11879653543) (lf 1035923578652311580) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 1144016568389681204) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 124806919045146) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113810124972175) (lf 8925904924) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943850287122137102) (lf 116556286296092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448525) (lf 1144039658134208566) (lf 14027448525) (lf 14027448525)) (node (lf 1153052362329948336) (lf 1022431477373730878) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 963857191810515078) (lf 1135002772535476270) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105016045559979) (lf 954849990474891294) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076798001593970114710) (lf 1144026463994642508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 6125012664882062114830) (lf 1040507) (lf 1040507))) (node (node (lf 87421577519247) (lf 125353251864672) (lf 87421577519247) (lf 87421577519247)) (node (lf 139650796044446) (lf 1135001672419590188) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202699579599) (lf 1144040757645852768) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227925) (lf 101165808435226) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187973) (lf 3318163) (lf 1153025970023153712) (lf 1187973)) (node (lf 3959808043) (lf 139646432870428) (lf 3959808043) (lf 3959808043)) (node (lf 44535388872717) (lf 139646433181748) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 124809066578008) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 9060679708) (lf 5436219409) (lf 5436219409)) (node (lf 8781442908838841073806) (lf 125351037239324) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 954865381624414266) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 1044959922079203408) (lf 2056439) (lf 2056439))) (node (node (lf 32437673631771) (lf 112159112134710) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107771) (lf 9298185920734395400222) (lf 8389107771) (lf 8389107771)) (node (lf 119311374549144) (lf 1135020364117311566) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902529118) (lf 999900281876234254) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88521290481808) (lf 1135033558861054054) (lf 88521290481808) (lf 88521290481808)) (node (lf 1613893) (lf 95663954509870) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 1022421578413490188) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 140749837647898) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10403029131) (lf 3391859) (lf 140750240546878) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 963872580610506780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 112156226453558) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 1022425978204897318) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570224147) (lf 86870344859678) (lf 5570224147) (lf 5570224147)) (node (lf 3959857203) (lf 774706003769131038) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070630109332) (lf 1026922976333529146) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8389566565) (lf 855771899526365196) (lf 8389566565) (lf 8389566565))) (node (node (lf 15944730714125) (lf 112159112249420) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021037) (lf 1144008871808237612) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510256205) (lf 1135023662652194900) (lf 6510256205) (lf 6510256205)) (node (lf 9445881521099197104318) (lf 6936768486617095995412) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 55528894308389) (lf 86867458637852) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 9371864819434403758126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 1022431474152505358) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359031) (lf 122058140024926) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548875) (lf 3359035) (lf 972880884343177276) (lf 548875)) (node (lf 774711505958748292) (lf 1134993975837704220) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 118211393151171) (lf 9371873826633658515502) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805324288167) (lf 1022399588717477908) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624270987) (lf 3375481) (lf 140750777417798) (lf 13624270987)) (node (lf 97318390292621) (lf 102262634922012) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465414) (lf 113256140750902) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735119) (lf 1022421580829409328) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403111059) (lf 1144001175697211422) (lf 10403111059) (lf 10403111059)) (node (lf 102266595197074) (lf 9371729702649489375262) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232775721043) (lf 9371972912422530613306) (lf 52232775721043) (lf 52232775721043)) (node (lf 7852433461) (lf 828752500785184780) (lf 7852433461) (lf 7852433461))) (node (node (lf 4093878299) (lf 112159112495180) (lf 4093878299) (lf 4093878299)) (node (lf 16912982188) (lf 1144008871808253996) (lf 16912982188) (lf 16912982188)) (node (lf 8389402653) (lf 117655797973078) (lf 8389402653) (lf 8389402653)) (node (lf 3195139) (lf 936849887495585812) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 828753601907441700) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 1144008871808172060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973352521) (lf 9298194936729743179822) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 1022424877619511318) (lf 909421) (lf 909421))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 113256140750876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8191291231262545068174) (lf 126450683035702) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17248919785) (lf 118759604838488) (lf 17248919785) (lf 17248919785))) (node (node (lf 1237015) (lf 95666437537838) (lf 1237015) (lf 1237015)) (node (lf 12416516248) (lf 7822338308443889827870) (lf 12416516248) (lf 12416516248)) (node (lf 119311441649815) (lf 963882476483821644) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 8191237151226128269324) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777399822) (lf 1144030862511161428) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216705583) (lf 954857685043019820) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909938767) (lf 1135032458745249882) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 999887088273571862) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3539287) (lf 882806693175001126) (lf 1368199)) (node (lf 15637749925) (lf 102258474123292) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 963886874261880884) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 1130525562596212762) (lf 1941675) (lf 1941675))) (node (node (lf 6420178585566483398790) (lf 112159246352412) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 1026938369496236060) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 1144052852273938486) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 1022435875822960708) (lf 974947) (lf 974947))) (node (node (lf 10268893333) (lf 112159112134708) (lf 10268893333) (lf 10268893333)) (node (lf 105015911276699) (lf 86867861782558) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769429) (lf 8412679181188222074958) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056379) (lf 846764700405825550) (lf 2056379) (lf 2056379))) (node (node (lf 122608365592731) (lf 138547391594592) (lf 122608365592731) (lf 122608365592731)) (node (lf 21475344444) (lf 1144008871808598060) (lf 21475344444) (lf 21475344444)) (node (lf 122609909481630) (lf 9371981942711529554020) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211543) (lf 972865490777735194) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384593) (lf 3457381) (lf 1153043562209460272) (lf 1384593)) (node (lf 11611234443) (lf 117653515976732) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 139646433230900) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389500973) (lf 17181925536) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715085) (lf 139646432673797) (lf 10805715085) (lf 10805715085)) (node (lf 3288719405) (lf 125352379449372) (lf 3288719405) (lf 3288719405)) (node (lf 48933972254741) (lf 963872581281824826) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 6124958620587021942796) (lf 2056403) (lf 2056403))) (node (node (lf 50031738707979) (lf 8926462006) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570860077) (lf 7822203208151649861676) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825607806998102042) (lf 8486466160781729382484) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358953199) (lf 720660612706942996) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1335331) (lf 139646903238776) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 7896044228741662457902) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930162274341) (lf 1022439170599796748) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391789) (lf 101166882226224) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 972881983854805054) (lf 1204357)) (node (lf 1026915284316102788) (lf 94561624227868) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8486430125394151096454) (lf 963865984212058158) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 124806918995988) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1155085) (lf 3473785) (lf 140751985377368) (lf 1155085)) (node (lf 97318390243469) (lf 954875276826345500) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 116554675683382) (lf 114912858300559) (lf 114912858300559)) (node (lf 2089199) (lf 1022435874480783408) (lf 2089199) (lf 2089199))) (node (node (lf 14161240211) (lf 837764097616855084) (lf 14161240211) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 86867861471262) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48934106488855) (lf 7822347340931912024140) (lf 48934106488855) (lf 48934106488855)) (node (lf 138554908639444) (lf 828759097855049740) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 4093878285) (lf 113258758094926) (lf 4093878285) (lf 4093878285)) (node (lf 4228341791) (lf 7896044227642150830124) (lf 4228341791) (lf 4228341791)) (node (lf 8389238813) (lf 1035945568885276758) (lf 8389238813) (lf 8389238813)) (node (lf 3416479) (lf 140749837598740) (lf 3416479) (lf 3416479)))) (node (node (node (lf 303109) (lf 3440975) (lf 1153018272636338212) (lf 303109)) (node (lf 2751782949) (lf 918829986595848220) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 6442893364) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 1022435872735952918) (lf 892971) (lf 892971))) (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189316623) (lf 1135020364117164060) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092016033906830) (lf 125351037239350) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248886993) (lf 127558584041576) (lf 17248886993) (lf 17248886993))) (node (node (lf 118207768879251) (lf 954858787440328750) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638710399003) (lf 927828390697353246) (lf 34638710399003) (lf 34638710399003)) (node (lf 122609976533143) (lf 112158239834188) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440295513) (lf 828743704826249230) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 122606352326811) (lf 1026938371710943318) (lf 122606352326811) (lf 122606352326811)) (node (lf 69823216607263) (lf 963864886311043116) (lf 69823216607263) (lf 69823216607263)) (node (lf 52232909873183) (lf 1144052852273938522) (lf 52232909873183) (lf 52232909873183)) (node (lf 3211535) (lf 846777895082229782) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335889) (lf 3359067) (lf 8191210143922015158310) (lf 335889)) (node (lf 8560118009301034123428) (lf 117653515960348) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980235) (lf 117653784674356) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 12349341795) (lf 1958059) (lf 1958059))) (node (node (lf 7600842271574514024582) (lf 8926216220) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403519221903) (lf 1144031961552699420) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586627) (lf 918836586618650682) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 1022431477910601798) (lf 811059) (lf 811059))) (node (node (lf 10805780629) (lf 8926265396) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150619963546) (lf 1134993975838195742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103972048137830297584074776) (lf 9371909873022863589454) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304224653501) (lf 999887087736700942) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7010483411371519295630) (lf 1035953267547095140) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4765294659) (lf 1135001672419835948) (lf 4765294659) (lf 4765294659)) (node (lf 6510338129) (lf 1022401787203895308) (lf 6510338129) (lf 6510338129)) (node (lf 3244315) (lf 7010510430214329516058) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1646761) (lf 3539303) (lf 936852088934760508) (lf 1646761)) (node (lf 12550758563) (lf 126450682740764) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 963872580610506806) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941709) (lf 1022424878559035428) (lf 1941709) (lf 1941709))) (node (node (lf 14027071633) (lf 86870344515614) (lf 14027071633) (lf 14027071633)) (node (lf 97318524526737) (lf 1135033558256893980) (lf 97318524526737) (lf 97318524526737)) (node (lf 117112149942421) (lf 9371909862027747311674) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 828743704692031500) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776331) (lf 918836587491065914) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094009373) (lf 9297942734051098345516) (lf 4094009373) (lf 4094009373)) (node (lf 6510305309) (lf 1035944469373599828) (lf 6510305309) (lf 6510305309)) (node (lf 141304358887615) (lf 855771900063236116) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11476967587) (lf 86864908501020) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 9297996778346138517550) (lf 125908377247941) (lf 125908377247941)) (node (lf 134705812644005) (lf 124805308334094) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457327) (lf 140749300826160) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 972886381901316166) (lf 1204359)) (node (lf 56628540203047) (lf 954857684640038940) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 95665565417518) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 1022431474555158548) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 1153043563014766652) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 1026932871938015260) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 1144030862041055286) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 104465953480766) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801187861) (lf 94566926204972) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 86867861487646) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 7896161338824648720460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 855785093665898508) (lf 8121147479) (lf 8121147479))) (node (node (lf 52228882915351) (lf 1135020364721520718) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341879) (lf 837764096744439852) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701915) (lf 8486529212276024311894) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178761) (lf 828747003898052630) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3211601) (lf 936849888569327652) (lf 1351813)) (node (lf 7046766629) (lf 95663551791132) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 102260621656116) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 137999447965722) (lf 909355) (lf 909355))) (node (node (lf 81605370651179753903570950) (lf 94567060045852) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91276186993368266130636814) (lf 116554675683356) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12396576851988690042896) (lf 139646433230902) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153052362330144976) (lf 1022424880169648188) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7895918115861830975622) (lf 1026916381478387758) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178115550791936065562) (lf 954849988461625374) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798002144061571222) (lf 1035940071327137868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693419988264583256) (lf 828744804337893390) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 105014166282383) (lf 8926462042) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551768223) (lf 1026915279752085548) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825364418591) (lf 1144039658134208608) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326223) (lf 1153025968278323222) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1253511) (lf 3490139) (lf 1044936280431722544) (lf 1253511)) (node (lf 3959791659) (lf 126450682724380) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 6443188276) (lf 1679437) (lf 1679437)) (node (lf 2056363) (lf 124807724400708) (lf 2056363) (lf 2056363))) (node (node (lf 5435957263) (lf 125353251864604) (lf 5435957263) (lf 5435957263)) (node (lf 131404458745999) (lf 8053800988) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 927843784262795322) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 1022435876628267088) (lf 2007267) (lf 2007267))) (node (node (lf 14563942553) (lf 138547391594548) (lf 14563942553) (lf 14563942553)) (node (lf 4094124085) (lf 86869472444446) (lf 4094124085) (lf 4094124085)) (node (lf 977398781112287384) (lf 1144027563506221134) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1153060609606910140) (lf 1153018271159943182) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 8191210140627843072142) (lf 1144039658604183652) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14161600707) (lf 837765192095285294) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 1022413881831981068) (lf 827491) (lf 827491)) (node (lf 3178789) (lf 846777895350665242) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1812062219) (lf 3285391) (lf 140750106329148) (lf 1812062219)) (node (lf 26941055082509) (lf 918836583665713180) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697804) (lf 1135009369000722486) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676909) (lf 124806919143462) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 963857190602063902) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 1144052852273938460) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134704470204565) (lf 102262635184186) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131109) (lf 828747003226963980) (lf 8121131109) (lf 8121131109))) (node (node (lf 102265185853578) (lf 1135009369605242938) (lf 102265185853578) (lf 102265185853578)) (node (lf 68723570810925) (lf 94564040212524) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389353549) (lf 1026937269984690260) (lf 8389353549) (lf 8389353549)) (node (lf 140204310257855) (lf 6936714443421567451156) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013887651) (lf 927828389891653660) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 918829987938271278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8707908163813707907236) (lf 1022421578547707918) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424565) (lf 108864000491590) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 140751448309840) (lf 1597579)) (node (lf 96218610196643) (lf 1026915279751708700) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047028807) (lf 95665565466670) (lf 7047028807) (lf 7047028807)) (node (lf 15638257893) (lf 1022401787874983958) (lf 15638257893) (lf 15638257893))) (node (node (lf 112711552835723) (lf 3441021) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486564) (lf 1144026463994478620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609439662223) (lf 117655797940278) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040714415) (lf 124808529903696) (lf 16040714415) (lf 16040714415))) (node (node (lf 83572884127876) (lf 1135001673023848492) (lf 83572884127876) (lf 83572884127876)) (node (lf 93696104730988573316399126) (lf 837756398149779486) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881991) (lf 8486457149184428113996) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 140749837533196) (lf 8523800631) (lf 8523800631))) (node (node (lf 34636696838159) (lf 1026937272199315540) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576148527) (lf 918828888023990316) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690001951) (lf 8053850202) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293449) (lf 882793497961725974) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3359063) (lf 828759099599880230) (lf 319495)) (node (lf 12416524455) (lf 95665565057052) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 954875276826345524) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 1022424877887946778) (lf 1958125) (lf 1958125))) (node (node (lf 113811198713999) (lf 9060122652) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943849737030778894) (lf 1135023662652096540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027448465) (lf 1135033558256894006) (lf 14027448465) (lf 14027448465)) (node (lf 1153052362061512880) (lf 1130517868430622782) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1253401) (lf 1144009971790233646) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 963857187716382750) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777753) (lf 954876376740692046) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 828747003361181710) (lf 1007707) (lf 1007707))) (node (node (lf 105014032031895) (lf 125353386082400) (lf 105014032031895) (lf 105014032031895)) (node (lf 139650795946142) (lf 1144008871808548908) (lf 139650795946142) (lf 139650795946142)) (node (lf 122609976598687) (lf 138546787582048) (lf 122609976598687) (lf 122609976598687)) (node (lf 3277077) (lf 846764701211131930) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253509) (lf 3342687) (lf 1153029268558086192) (lf 1253509)) (node (lf 3959775267) (lf 102258474139676) (lf 3959775267) (lf 3959775267)) (node (lf 5436448781) (lf 125351037239348) (lf 5436448781) (lf 5436448781)) (node (lf 8389501029) (lf 124809469231198) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731956877) (lf 138546786828293) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651726) (lf 126450683084828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369429) (lf 954865382027067450) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023651) (lf 1022439175700070488) (lf 2023651) (lf 2023651))) (node (node (lf 50029859676187) (lf 113258623778870) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064504365) (lf 9371972897029367824414) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311240331416) (lf 1144027563506270286) (lf 119311240331416) (lf 119311240331416)) (node (lf 14093884496544902529086) (lf 140749837549582) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805821592) (lf 1135033558995271782) (lf 10805821592) (lf 10805821592)) (node (lf 55531042086981) (lf 95665565122606) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 1022424876948422668) (lf 1859779) (lf 1859779)) (node (lf 3211559) (lf 101166076919844) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11476770955) (lf 3424627) (lf 972885284000301124) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 102260621656092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784583) (lf 112156629106742) (lf 52232238784583) (lf 52232238784583)) (node (lf 1957999) (lf 1022431475763118118) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 1026907585385365534) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 9297933719155262193694) (lf 3557187603) (lf 3557187603)) (node (lf 9002984002601856041108) (lf 1035930175722487866) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566549) (lf 936836692819181580) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537051025429) (lf 112159246467148) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685099180) (lf 918828887084285996) (lf 12685099180) (lf 12685099180)) (node (lf 8389402709) (lf 1144030862041153620) (lf 8389402709) (lf 8389402709)) (node (lf 9408965512754617893054) (lf 1153018271562596372) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 55528894341157) (lf 86867861291036) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 7896134300734210031662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 1130517865209397262) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408183) (lf 127555698163816) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 548899) (lf 3391803) (lf 999902482107449404) (lf 548899)) (node (lf 8412490009117514285188) (lf 1144001175226662940) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044291) (lf 954858784554647598) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 124805308383252) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476885643) (lf 3408249) (lf 140751448506448) (lf 11476885643)) (node (lf 95119232770189) (lf 1135009369000722460) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 1135020364117164086) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735087) (lf 1022424879364341808) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 783720902088310828) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 837756396002246686) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587159) (lf 1135009369001230394) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549861) (lf 6936714439023520940044) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537050976269) (lf 954876379626373198) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 7527109346167288709164) (lf 1564735) (lf 1564735)) (node (lf 8389304397) (lf 1135024762163773526) (lf 8389304397) (lf 8389304397)) (node (lf 3227907) (lf 972878684514615316) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3227975) (lf 828759099465662500) (lf 1089541)) (node (lf 1035923583082487942) (lf 95661001654300) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047094345) (lf 1144009971320422446) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 1022425977131155478) (lf 893027) (lf 893027))) (node (node (lf 918828891447050372) (lf 3408255) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 1026933971449659420) (lf 1433647) (lf 1433647)) (node (lf 8781587041621250719886) (lf 8053801014) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906709713) (lf 122058139525214) (lf 15906709713) (lf 15906709713))) (node (node (lf 47832447049751) (lf 95666571755566) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416516248) (lf 918821191442595870) (lf 12416516248) (lf 12416516248)) (node (lf 135804250415255) (lf 963882476886474828) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 8191291194421656813580) (lf 17114783959) (lf 17114783959))) (node (node (lf 88521357615255) (lf 117656670388310) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705567) (lf 954857685445673004) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451415) (lf 1144039658134208602) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 140748227002390) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1630343) (lf 3178841) (lf 972878685722574886) (lf 1630343)) (node (lf 12416589993) (lf 112155286732828) (lf 12416589993) (lf 12416589993)) (node (lf 6107521091) (lf 116554273030196) (lf 6107521091) (lf 6107521091)) (node (lf 1958115) (lf 124805576917028) (lf 1958115) (lf 1958115))) (node (node (lf 7600770206283894702214) (lf 113258757996572) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524477583) (lf 1035945568885194780) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 7822338323837052616762) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 1022439174357893188) (lf 974931) (lf 974931))) (node (node (lf 10805780631) (lf 113258623778868) (lf 10805780631) (lf 10805780631)) (node (lf 105015911211163) (lf 1026907583170691102) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769369) (lf 8486466157483194499150) (lf 66526963769369) (lf 66526963769369)) (node (lf 2072701) (lf 855771899660582926) (lf 2072701) (lf 2072701))) (node (node (lf 105014031999119) (lf 138547525812320) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926021685296) (lf 9371972904725949218860) (lf 175926021685296) (lf 175926021685296)) (node (lf 139652943757470) (lf 9372081023002843512934) (lf 139652943757470) (lf 139652943757470)) (node (lf 3227927) (lf 999887088542007322) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646737) (lf 3359079) (lf 1153049059767681072) (lf 1646737)) (node (lf 11745452195) (lf 6040240156) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323589) (lf 1144040757645852724) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 1022408385884373028) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456909) (lf 139646903238684) (lf 11879456909) (lf 11879456909)) (node (lf 3288702993) (lf 1135032458745249820) (lf 3288702993) (lf 3288702993)) (node (lf 5704818709) (lf 8412679170193105797178) (lf 5704818709) (lf 5704818709)) (node (lf 2056371) (lf 6936615359831718608908) (lf 2056371) (lf 2056371))) (node (node (lf 85231410240267290920763402) (lf 138547391594550) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074925) (lf 7895990184446622285868) (lf 4094074925) (lf 4094074925)) (node (lf 6510305365) (lf 963886876543598676) (lf 6510305365) (lf 6510305365)) (node (lf 141304358953183) (lf 828747003763834900) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 2617548835) (lf 1144052852743716988) (lf 2617548835) (lf 2617548835)) (node (lf 117111747322053) (lf 837765194242801710) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280644) (lf 1044959917515800588) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440941) (lf 846773497706807344) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 999903581619077182) (lf 1335429)) (node (lf 1368103) (lf 837764092583575580) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 9298122879135705120814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8781695141208057757862) (lf 846758100450377748) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 42333143965709) (lf 3506553) (lf 140752388030558) (lf 42333143965709)) (node (lf 130304007577765) (lf 963882476215304220) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609573945543) (lf 1026937269984591926) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958095) (lf 1022439173015715888) (lf 1958095) (lf 1958095))) (node (node (lf 7748434236364146507923) (lf 918828890909671468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 1144001175226843166) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641470487) (lf 927853679464792140) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023543) (lf 6936768482219049484300) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 113258623926350) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 837764094731173932) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 117655798022230) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 8191201126827155750932) (lf 3514795) (lf 3514795)))) (node (node (node (lf 565253) (lf 3457359) (lf 855785095276511268) (lf 565253)) (node (lf 3288670247) (lf 927837185984806940) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 138546787041332) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 1022439171270885398) (lf 909411) (lf 909411))) (node (node (lf 43433863553039) (lf 3539327) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026184060967) (lf 1144027563506122780) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 126450683084854) (lf 1712209) (lf 1712209)) (node (lf 17248886961) (lf 17181376611) (lf 17248886961) (lf 17248886961))) (node (node (lf 118208171548823) (lf 963865986829303854) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558541550665770) (lf 927828391100006430) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804653068439) (lf 1135019264605634636) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528306077785) (lf 7010429358823966933006) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 88521357582479) (lf 1035945570965700694) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911243935) (lf 9298122878036193493036) (lf 105015911243935) (lf 105015911243935)) (node (lf 69825364451359) (lf 1035953265466703968) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244303) (lf 855785094336987158) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598033) (lf 3391835) (lf 1153025969352065062) (lf 598033)) (node (lf 1400875) (lf 6040223772) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 117654187327540) (lf 13893198019) (lf 13893198019)) (node (lf 1859787) (lf 15235219616) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 9060433948) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 6443188252) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107586579) (lf 9298077849736501100602) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 1022435875957178438) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 125353251864628) (lf 12416393365) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 1144001175227154462) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 119311441764553) (lf 113256140849230) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153060609606975724) (lf 140748226936846) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8191075032088930599054) (lf 1035953267681312868) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13356277955) (lf 1144008871808794668) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 124805308317708) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 828759098794573850) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379454317793767374980) (lf 3359083) (lf 972880885953790012) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 8053506076) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697860) (lf 102260621656118) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941677) (lf 1022425978070679588) (lf 1941677) (lf 1941677))) (node (node (lf 14027202705) (lf 837756401035460638) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 1144040757645852700) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771141) (lf 102261024571450) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056518695862450) (lf 6936642381429482881036) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 837756402512576650) (lf 954865384510095418) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8389107757) (lf 9371729710346070769708) (lf 8389107757) (lf 8389107757)) (node (lf 6107603021) (lf 116556286345300) (lf 6107603021) (lf 6107603021)) (node (lf 141304358756543) (lf 999887088139354132) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12013838499) (lf 86865042718748) (lf 12013838499) (lf 12013838499)) (node (lf 7822338331541218279556) (lf 9371783754641110941742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474179749) (lf 1022408384407977998) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309873) (lf 103366442352700) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 999907979665588294) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 963864884028997660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 1135002771931217966) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755017) (lf 1022435872601735188) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 1153043563148984382) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 1035940071326973980) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439695047) (lf 117653784674358) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040911023) (lf 124807321944126) (lf 16040911023) (lf 16040911023))) (node (node (lf 83417800140907063963435012) (lf 94566926254124) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512784544503578662) (lf 86869472100382) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038389123694614) (lf 954875277229064268) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147447) (lf 882806691430170636) (lf 8121147447) (lf 8121147447))) (node (node (lf 34636696870927) (lf 963886877416013908) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 9297996777246626889772) (lf 4228243487) (lf 4228243487)) (node (lf 53332690034719) (lf 1026938370838528086) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211529) (lf 101165808402454) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1613957) (lf 3244369) (lf 972878685588357156) (lf 1613957)) (node (lf 7046832169) (lf 95663954444316) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 102261024309300) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 1022413882771505178) (lf 811051) (lf 811051))) (node (node (lf 81605370723237347941498886) (lf 95666437472284) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 1026937269984591900) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644407632502259728) (lf 1035953265466703926) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153052362330144944) (lf 1022439173821022268) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 963853893275631750) (lf 1035923580733145134) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124557991190806554) (lf 954849988864278558) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076770979996205891734) (lf 112158239883340) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988130267224) (lf 6936651389728249266190) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 122606352326799) (lf 139646903238746) (lf 122606352326799) (lf 122606352326799)) (node (lf 105015844126878) (lf 1035922479141044268) (lf 105015844126878) (lf 105015844126878)) (node (lf 69825364353055) (lf 126451891093600) (lf 69825364353055) (lf 69825364353055)) (node (lf 3178773) (lf 8191327228716233981974) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384583) (lf 3539291) (lf 140749837828144) (lf 1384583)) (node (lf 3020251147) (lf 8053489692) (lf 3020251147) (lf 3020251147)) (node (lf 42336231399437) (lf 8053801012) (lf 42336231399437) (lf 42336231399437)) (node (lf 1663147) (lf 124807858618438) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 126452897726492) (lf 3288473613) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 138546787336220) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 9371873833230728282170) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 1022439175163199568) (lf 2007251) (lf 2007251))) (node (node (lf 14564139161) (lf 139646903238708) (lf 14564139161) (lf 14564139161)) (node (lf 4094124077) (lf 1134993975838244894) (lf 4094124077) (lf 4094124077)) (node (lf 119311374647448) (lf 1035941170838765646) (lf 119311374647448) (lf 119311374647448)) (node (lf 1139548161054703804) (lf 846777894545358862) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8191210140077751713934) (lf 1144039658738401380) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14161633475) (lf 954858784151748654) (lf 14161633475) (lf 14161633475)) (node (lf 843875) (lf 101164465807372) (lf 843875) (lf 843875)) (node (lf 3195173) (lf 855785094605422618) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2885902347) (lf 3482023) (lf 972881985465417790) (lf 2885902347)) (node (lf 90671650296583557193433100) (lf 927843783054671900) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062962225558880396) (lf 1144016568389681206) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980484301) (lf 1022421580158320678) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812111379) (lf 86870344810526) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 774706000816341022) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109380) (lf 1135009369000984634) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121131093) (lf 101165808320524) (lf 8121131093) (lf 8121131093))) (node (node (lf 102264984453258) (lf 1144016568860000314) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810909) (lf 94564442865708) (lf 68723570810909) (lf 68723570810909)) (node (lf 6107537437) (lf 1035944469373648980) (lf 6107537437) (lf 6107537437)) (node (lf 9445881521099734106334) (lf 7010510426915794632724) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8338730055520019054755) (lf 954849988058529820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 918829989548884014) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 1022424877082640398) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 114361558630480) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335443) (lf 3195205) (lf 999917875270238296) (lf 1335443)) (node (lf 127005338427555) (lf 1035922479140667420) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 1135002771931267118) (lf 5436416069) (lf 5436416069)) (node (lf 15638257865) (lf 124805308399638) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 954876376337989660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405532684431) (lf 1135024762163740726) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248936169) (lf 138002669437008) (lf 17248936169) (lf 17248936169))) (node (node (lf 954846693886673028) (lf 1144008872278605868) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416516248) (lf 837756398552432670) (lf 12416516248) (lf 12416516248)) (node (lf 135804653084887) (lf 954875279242330188) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 7305757406889440149516) (lf 7986798679) (lf 7986798679))) (node (node (lf 52228882882575) (lf 1035944471454072916) (lf 52228882882575) (lf 52228882882575)) (node (lf 34638576148511) (lf 918828888426643500) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825498701903) (lf 138546787385434) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326217) (lf 891800697216483350) (lf 3326217) (lf 3326217)))) (node (node (node (lf 581639) (lf 3424599) (lf 1153018272770555942) (lf 581639)) (node (lf 15637749927) (lf 1135002771930857500) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 112156226453556) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 1022425977399590938) (lf 1941731) (lf 1941731))) (node (node (lf 96217938911371) (lf 9060139036) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510375) (lf 1144030862041055260) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432137) (lf 1144040757645852726) (lf 14027432137) (lf 14027432137)) (node (lf 1153051262549885104) (lf 1022439173955239998) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1677910037) (lf 1144009971924451374) (lf 1677910037) (lf 1677910037)) (node (lf 103916399648939) (lf 963857188119035934) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332287348821) (lf 954876377143345230) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007675) (lf 7010456380421731205134) (lf 1007675) (lf 1007675))) (node (node (lf 122606218076311) (lf 126452763508832) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228358193) (lf 1026915279752134700) (lf 4228358193) (lf 4228358193)) (node (lf 140202699579551) (lf 139646433427552) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293461) (lf 855771900465889306) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384581) (lf 3514795) (lf 1153030368069730352) (lf 1384581)) (node (lf 11745468587) (lf 112155286749212) (lf 11745468587) (lf 11745468587)) (node (lf 5167947789) (lf 126450683084852) (lf 5167947789) (lf 5167947789)) (node (lf 7315693645) (lf 138003608764510) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715087) (lf 138547391594524) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715618958) (lf 8053850140) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734814781461) (lf 954865383637680186) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 1044959922616074328) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 116557158711350) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064504349) (lf 1134993975838441502) (lf 33539064504349) (lf 33539064504349)) (node (lf 6376087579) (lf 963886874530332756) (lf 6376087579) (lf 6376087579)) (node (lf 14093884496544902398014) (lf 1153025967741452302) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805821584) (lf 1144040758115811430) (lf 10805821584) (lf 10805821584)) (node (lf 97926090784102505085681668) (lf 1135002771930923054) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 1022425976460066828) (lf 1859747) (lf 1859747)) (node (lf 3227943) (lf 101166211137574) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13624254603) (lf 3506547) (lf 140750643200068) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 102261024309276) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523106831) (lf 1135019264605519926) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 1130517866820010022) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403094675) (lf 1035914784774340638) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 9371720695450234617886) (lf 3959873587) (lf 3959873587)) (node (lf 1098995421161226388) (lf 102262635233338) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389566517) (lf 972865489838211084) (lf 8389566517) (lf 8389566517))) (node (node (lf 1946378261) (lf 112159112298572) (lf 1946378261) (lf 1946378261)) (node (lf 138551150198956) (lf 94564040228908) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510256157) (lf 1026937271326900308) (lf 6510256157) (lf 6510256157)) (node (lf 17249067261) (lf 846777894948012052) (lf 17249067261) (lf 17249067261))) (node (node (lf 88253503491431971867082756) (lf 1026907583170199580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 927837186790375470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 1022439170734014478) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 17181376672) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 140750106132540) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 783720896249823260) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127008023109831) (lf 954858784957300782) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 1022407285298987028) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624369291) (lf 3424633) (lf 999917876880851032) (lf 13624369291)) (node (lf 103915460059277) (lf 1144016568389681180) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300615) (lf 1144027563506122806) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 1022425978875985968) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 94566925893676) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950764785700) (lf 963857187447668766) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 52232775721031) (lf 1144016568390189114) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549845) (lf 6936723446222775697420) (lf 16980549845) (lf 16980549845))) (node (node (lf 1946329101) (lf 963883579015348302) (lf 1946329101) (lf 1946329101)) (node (lf 4228341815) (lf 7600896322462261133356) (lf 4228341815) (lf 4228341815)) (node (lf 5704884253) (lf 1144031961552732246) (lf 5704884253) (lf 5704884253)) (node (lf 3260675) (lf 999900282278887444) (lf 3260675) (lf 3260675)))) (node (node (node (lf 106501) (lf 3260743) (lf 6936768495413189017636) (lf 106501)) (node (lf 1035923583015338118) (lf 95661135872028) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047159881) (lf 102258474139700) (lf 7047159881) (lf 7047159881)) (node (lf 1007725) (lf 1022431474689376278) (lf 1007725) (lf 1007725))) (node (node (lf 918828891648401540) (lf 3441023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189349415) (lf 1035941170838618140) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297806) (lf 138546787336246) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248919761) (lf 124809469427806) (lf 17248919761) (lf 17248919761))) (node (node (lf 84022336846697872777953286) (lf 918829990421299246) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416516248) (lf 918821191845249054) (lf 12416516248) (lf 12416516248)) (node (lf 122609976631495) (lf 963882478497087564) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781975) (lf 720657313769357326) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521357615247) (lf 117656804606038) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216672815) (lf 963864884297777196) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909938719) (lf 1144040757645852762) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326221) (lf 7305658333195195957270) (lf 3326221) (lf 3326221)))) (node (node (node (lf 139271) (lf 3227993) (lf 1044936279760633894) (lf 139271)) (node (lf 15637815465) (lf 113254932578332) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 116554675683380) (lf 13893214411) (lf 13893214411)) (node (lf 2056431) (lf 124805711134758) (lf 2056431) (lf 2056431))) (node (node (lf 7600842263877932630150) (lf 116557158711324) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155279) (lf 117655797940252) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107603027) (lf 918836584605384762) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 1044959921273897028) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 116557158711348) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 1035914782559649822) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103971162662587912732344344) (lf 963883578008715342) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020088513050675347516) (lf 936836692953399310) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 122606218043535) (lf 139646903238752) (lf 122606218043535) (lf 122606218043535)) (node (lf 21475344432) (lf 9298194935630231552044) (lf 21475344432) (lf 21475344432)) (node (lf 139652943691934) (lf 1022398488668962828) (lf 139652943691934) (lf 139652943691934)) (node (lf 3277079) (lf 140748227035162) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384601) (lf 3457383) (lf 855787295641944124) (lf 1384601)) (node (lf 12550791339) (lf 6442893340) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 1144052852273938484) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941733) (lf 124806919127076) (lf 1941733) (lf 1941733))) (node (node (lf 14026940557) (lf 139646432673799) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 1144039658134208540) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530437) (lf 963872582892437562) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 7010402336126691033100) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 139646903238710) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094074909) (lf 783720899605282860) (lf 4094074909) (lf 4094074909)) (node (lf 6510305357) (lf 116554675732564) (lf 6510305357) (lf 6510305357)) (node (lf 141304358953151) (lf 101165808386068) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 2886000675) (lf 774706000279355420) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 837765194645454894) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 140752723214348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457325) (lf 936845490254381104) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 140750240350270) (lf 1597573)) (node (lf 30239724199971) (lf 918828887084204060) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486466157489772093574) (lf 95663954804782) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870067985174806694) (lf 1022424877485293588) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42334217805837) (lf 3539321) (lf 140753059119208) (lf 42334217805837)) (node (lf 103915728511117) (lf 112156226453532) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858267791) (lf 1035944469373550646) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958063) (lf 103366441852988) (lf 1958063) (lf 1958063))) (node (node (lf 1220629) (lf 954857687928700972) (lf 1220629) (lf 1220629)) (node (lf 11363716799950764670996) (lf 837756396002263070) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 52232641372183) (lf 927853679867445324) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 1153018271025725452) (lf 8523817079) (lf 8523817079))) (node (node (lf 17044242358287) (lf 113258758144078) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309039) (lf 837764095133827116) (lf 4228309039) (lf 4228309039)) (node (lf 53332690034775) (lf 1135024762163822678) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 1153043560330412052) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 3490127) (lf 882806693040783396) (lf 1155205)) (node (lf 7046766631) (lf 954858784151683100) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 139646432886836) (lf 15638012103) (lf 15638012103)) (node (lf 1007727) (lf 1044959918186889238) (lf 1007727) (lf 1007727))) (node (node (lf 43433863667727) (lf 86870478536732) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994319) (lf 963886874261880860) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412365) (lf 8053850166) (lf 53331750412365) (lf 53331750412365)) (node (lf 15638077617) (lf 17181728952) (lf 15638077617) (lf 15638077617))) (node (node (lf 118208171532435) (lf 95666437832750) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558541550665754) (lf 9371873817837565493278) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061571270) (lf 1144026463994593356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164312) (lf 720658413281001486) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014166282391) (lf 8926265434) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866543) (lf 9371909854331165917228) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364418639) (lf 125352379449440) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260687) (lf 972878684648833046) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79791760605869320014184452) (lf 3440987) (lf 855785096081817648) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 6442876956) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 117655797940276) (lf 13893197963) (lf 13893197963)) (node (lf 1859755) (lf 124807187529788) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 8926265372) (lf 1140973581) (lf 1140973581)) (node (lf 105015105904783) (lf 125351037190172) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430150867) (lf 9371864826031473524794) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 1022439174492110918) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877013) (lf 126452763508788) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 1026907583170740254) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441764505) (lf 113257751461966) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445872513900345131196) (lf 1153012773601722382) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140627843104918) (lf 125353252028516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 95663954493486) (lf 13624713411) (lf 13624713411)) (node (lf 6510288977) (lf 1022407284762116108) (lf 6510288977) (lf 6510288977)) (node (lf 3490079) (lf 6936768489915630878746) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006739467) (lf 3391851) (lf 999902483718062140) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 138546787041308) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936861435992506508) (lf 102261024309302) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980484325) (lf 1022435873675477028) (lf 16980484325) (lf 16980484325))) (node (node (lf 7674638256168252850316) (lf 927828393717252126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879702673) (lf 138546787581980) (lf 11879702673) (lf 11879702673)) (node (lf 119311307415701) (lf 1026922976333479994) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 720658413146783756) (lf 2007157) (lf 2007157))) (node (node (lf 86871821664394) (lf 1026922978548154426) (lf 86871821664394) (lf 86871821664394)) (node (lf 8389107741) (lf 837764092583641132) (lf 8389107741) (lf 8389107741)) (node (lf 8389353557) (lf 1135023662652145748) (lf 8389353557) (lf 8389353557)) (node (lf 140204310388959) (lf 140748226986004) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11476983971) (lf 837756396002066460) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 7822338317239982850094) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229124) (lf 1022413881966198798) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375413) (lf 104465953980478) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 972891879459455056) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 94564040146972) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 1144009971320176686) (lf 5436416071) (lf 5436416071)) (node (lf 66527500754985) (lf 1022439171136667668) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81000834017453136398098436) (lf 3391869) (lf 8191291225207982391364) (lf 81000834017453136398098436)) (node (lf 130304812884109) (lf 112158239719452) (lf 130304812884109) (lf 130304812884109)) (node (lf 113813078204559) (lf 117654187327542) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718415) (lf 124807724597316) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980732527781374738436) (lf 1026915281966759980) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503578646) (lf 1134993975837900830) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110882003) (lf 954875277631717452) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800679) (lf 972878683977744396) (lf 8523800679) (lf 8523800679))) (node (node (lf 52228882915343) (lf 116557158760532) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 9371783753541599313964) (lf 8523341871) (lf 8523341871)) (node (lf 53332690001999) (lf 125351037239386) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227913) (lf 846764700942696470) (lf 3227913) (lf 3227913)))) (node (node (node (lf 122887) (lf 3260753) (lf 1044936279626416164) (lf 122887)) (node (lf 11342766245) (lf 1026916379263352860) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 1135009369000722484) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 101165405331482) (lf 614443) (lf 614443))) (node (node (lf 81605370723245044522893318) (lf 95666571690012) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 91277957943850287122169870) (lf 1035944469373550620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396644407632368042000) (lf 1135032458745249846) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1071986469257216176) (lf 1022424880303865918) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 963857191877664902) (lf 95666438078510) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105016045559987) (lf 8412670147600688250910) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076798002144061472918) (lf 1135019264605683788) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 720660612304289806) (lf 1024123) (lf 1024123))) (node (node (lf 122608365609119) (lf 139647037456474) (lf 122608365609119) (lf 122608365609119)) (node (lf 139650796044462) (lf 94566053789740) (lf 139650796044462) (lf 139650796044462)) (node (lf 105784551419033653416149022) (lf 1135033558256894048) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195157) (lf 1153043560464629782) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646727) (lf 3244383) (lf 1153024870511509552) (lf 1646727)) (node (lf 3154468899) (lf 138546787024924) (lf 3154468899) (lf 3154468899)) (node (lf 5436448837) (lf 138546787336244) (lf 5436448837) (lf 5436448837)) (node (lf 9224444023323630321834) (lf 124808529707088) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957261) (lf 8926461980) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 139646433181724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 7896161328929044070458) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 1130525566220091472) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 102263507337270) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 1144001175227203614) (lf 4094124061) (lf 4094124061)) (node (lf 977398781112287384) (lf 113257751511118) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2089087) (lf 855785093800116238) (lf 2089087) (lf 2089087))) (node (node (lf 88521290481808) (lf 126452763656294) (lf 88521290481808) (lf 88521290481808)) (node (lf 8338874188302428700867) (lf 95663551856686) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 124806918930444) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 999900282681540634) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597722763) (lf 3359091) (lf 999903583229689918) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 954865381221548060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062963875027648652) (lf 954875276826345526) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980484269) (lf 1022424878693253158) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812127763) (lf 86870479028254) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 774706003366477854) (lf 3691421747) (lf 3691421747)) (node (lf 972894631594852500) (lf 1144016568389943354) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121131061) (lf 846764700271607820) (lf 8121131061) (lf 8121131061))) (node (node (lf 837756402512576650) (lf 954875280114745420) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570745373) (lf 1135001672419278892) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389353501) (lf 116556286394452) (lf 8389353501) (lf 8389353501)) (node (lf 9445881521099734106302) (lf 828759098391920660) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351717) (lf 963857187447488540) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 9298077843139431333934) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1022425976594284558) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 118759605141592) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597587) (lf 3293509) (lf 140751985180760) (lf 1597587)) (node (lf 783718705347707014) (lf 94566053412892) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286981) (lf 1144009971320225838) (lf 5973286981) (lf 5973286981)) (node (lf 15638241481) (lf 1022413882503069718) (lf 15638241481) (lf 15638241481))) (node (node (lf 774698310208405636) (lf 3539325) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 963883575726948380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131406606491791) (lf 6443188278) (lf 131406606491791) (lf 131406606491791)) (node (lf 17248936145) (lf 118759604641880) (lf 17248936145) (lf 17248936145))) (node (node (lf 116558232961156) (lf 1144008872412823596) (lf 116558232961156) (lf 116558232961156)) (node (lf 1515688) (lf 837756400163045406) (lf 1515688) (lf 1515688)) (node (lf 122610110881943) (lf 9298113888429124780108) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 7674692288364302270476) (lf 7986798647) (lf 7986798647))) (node (node (lf 52231030431767) (lf 116557159006292) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823216705591) (lf 918828890037256236) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689936415) (lf 139646433230938) (lf 53332689936415) (lf 53332689936415)) (node (lf 3178765) (lf 936836693490270230) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1171591) (lf 3473751) (lf 846777896155971622) (lf 1171591)) (node (lf 11879653541) (lf 1144009971319816220) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 112156629106740) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 1022431474957811738) (lf 2056429) (lf 2056429))) (node (node (lf 113810124955787) (lf 102263507337244) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015240155307) (lf 117653784674332) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432081) (lf 138546787582006) (lf 14027432081) (lf 14027432081)) (node (lf 958547) (lf 1022425980218163268) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 8925921332) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648923) (lf 963857189729648670) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426882133) (lf 963883575995449422) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072827) (lf 792721504877281294) (lf 2072827) (lf 2072827))) (node (node (lf 105014032031887) (lf 8926462048) (lf 105014032031887) (lf 105014032031887)) (node (lf 175926021685296) (lf 94566053838892) (lf 175926021685296) (lf 175926021685296)) (node (lf 140202699514015) (lf 1144052852273938528) (lf 140202699514015) (lf 140202699514015)) (node (lf 3326229) (lf 882793498230161434) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646725) (lf 3391845) (lf 1153035865627951152) (lf 1646725)) (node (lf 11611234467) (lf 113254932594716) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 8053850164) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 127558583844968) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456911) (lf 138546786828295) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959233624260750) (lf 138546787385372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973385285) (lf 9371900854828492554298) (lf 5973385285) (lf 5973385285)) (node (lf 2023603) (lf 140754334498910) (lf 2023603) (lf 2023603))) (node (node (lf 50031738740763) (lf 8926216246) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570860085) (lf 1144001175227400222) (lf 68723570860085) (lf 68723570860085)) (node (lf 6107586587) (lf 963886874932985940) (lf 6107586587) (lf 6107586587)) (node (lf 14093884496544365527102) (lf 720658413683654676) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521290481808) (lf 1144040758250029158) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681115943860034904068) (lf 1144009971319881774) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876069) (lf 1022431474018287628) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 936839992696242214) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10403045515) (lf 3539315) (lf 972886383511928902) (lf 10403045515)) (node (lf 97318390292645) (lf 1026922976333217820) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784527) (lf 1144026463994478646) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927759) (lf 1022435873809694758) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 86870345056286) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 783713202621235230) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070629994644) (lf 1135009369001033786) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 7852564565) (lf 999887087602483212) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537051025421) (lf 112159246516300) (lf 33537051025421) (lf 33537051025421)) (node (lf 16912982202) (lf 94564442882092) (lf 16912982202) (lf 16912982202)) (node (lf 8389402701) (lf 9298185950421209350228) (lf 8389402701) (lf 8389402701)) (node (lf 17249059068) (lf 855785094202769428) (lf 17249059068) (lf 17249059068))) (node (node (lf 88255274378863047984037892) (lf 1035914782559158300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848774) (lf 927837187193028654) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563297027211302) (lf 1044959917650018318) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473719) (lf 855787294031331388) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p32696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c040bc8fc68eb71d1c889875a905b21d441651eb8b4a1d628f4cef702f23eea40cc819113d477e0fd91de8fcb07ec3f251e785f20c1a8f2c3030dd9478e4569142a3c3445c8ed51df8cbe174c380836505ee179c183886390c621d43fa51dd84a60d548c44861805e00cc176825d05391f9638085d30cbe0b8c12783650bce09dc43088890fc9471e17191c6a3b70bdc18a51d98fd62022866d0cd0d9d39a60fd8e68a383013c8e08096a3af044c46e51d58d161dda8e9c02f00661ad4325829ca08700cc01a9023208e178482151d18d12182a8e7d0390bc241f28e6c5bd22d9472e01980351fb63fee7fd85e11fe147268638810a38f093c15a51c590ea218a3d4c03711221ea4059479791021e5c02742c385860882422c8450f8322443e051a582a2469243cc89910f21b3a8e1c47d0a16261a3dbc8930f6d47063d08794a37b15a48de51bf8fda21643d851bd8ae615bc68b51bb81e604a26a5d1bb0b1e16442c98d4aa37746ec6ad85a31b2146ee2d285a91a8116be6a685af1b0146e66c385971aa546de2cc859d1a7d46d68da91b71a6e15b46bc51b78aca159c68f51b59b3a34b42bc8d6ea367052409851b19b7e36742d28d8ea35f0be417e8c2ca35b0c5c45387fd91121ff25bbc36706d62dda8d5c70110f7222443d86ce8fe322643f848479102211a8d4c8910f51469e38e8511223217ea419c8330f43224c3d051a581d201b28d1c0eb00d926ee4dc89bb00d9212640287fa8f33013c3cc8848a34312dc42388811069467e01f82de93ab274c4ea806ca33b0384036417382aa01b20b8c173002e05c21b1c25306c60cc28cdc2ed23331a3c16d44ff866246542b144f789ee1b5427f519786020bfc89a513b8e821a6489d5195901a206c42a51938e821c8c3488776a3231cf41cf9152a22b1cfc88a518f81d2077a438c8710eed20f6444883c905f2174417518d9036203288bc7ff10cf21d443348a18e7a0e7c88b42b785c60ada3adc8a110061ce43ad86c70659462e8638894a3131cf41c39116a30f06ac0ed51858e861d3c36b8346a237175488d51838e2e19f43ac518181be03128bfc3f70bf545f61228326a2f712e4252517986da0f1617183c4a2ef111c23647c991221f228bac799009d144e2648512a2e71d0c1d78778a2e3181431047918f221f828b7c66b0d6521c636f83468c7321c431c516d8d161dd28b5c68f05ad225e39287748f171e2c44b516984ce195a8b3c44722cb0304253516387d611b28b0c6d70dd613e28afc74304ce0ebc34c83470dbe1dea425c8a310951d7e39c875ea2bb019403481d8a2b71a0c3af50bf8e8642fa8acc1db2041455e3458778a2ab225c44c8812a2a71c6c3ae5151820605ba8a7c1030271155638384f88aa315440348554a29b13442698022a2971d0c1d8877a8a6f086c16f45318a6e1b7429851498d0a1ce438d83a70eb5451e3468656a28b113c2268022a2871ce438b867d0eb517fe2ea85fea283176434984070e4e183a89fc447225144f63be8776a2770ebc3bb5139847a08dc2f8486f8bb21774110486d8f2221b431c47e98c720ad443788990fd1214e31c8895114621b23c6c78d10a544de44c884c8eab19cc3a183790e0a1d5289ac44b0892008a899c01f02dd0f5604383d50216008a898c3790cee0a6a897c5db0bba008a896c7190b5e1d62895c16902d6008a894c67921dd449e39c875aa24b175c382866f0be1448e0608267075a0b6a890c26705b5447e2eb867321dd447688988a086430c8431c511b87ee17fa88cc86710ea20fa861d0c30ec1445e17e832c8eb31ce43ac51158e0e1d32889c8a311291fae43a87eaa2231fac43a88a8a21f087c34a8222a21b010c10f869521ad442e017810102351e664398798a2130f342055107806608dc0f48206a20b03a40f0409f805e0a3c04f4101820203fc37651038d1e029c04f866b00fa09a432b50138a2e14743765011a022404c20b9016a02310642119010a20300c40a6806c8c0f17643038656a1ff07a410250fd808a0f442238408a1f7175c2ed83eea1f308e411b829aa1ef395420b8e56a1eb12541e88408a1e707bc1374411882243c4207840d091a0f3423650f1885210ac2364411892a1042877c74304c2195a876c69321d7111c32b50e9808608ec03650e781fa046a872c0fd029a046a293c5290a4e1bb2871c045085e01b2870c29321b5437e19d816ca1bb038c0eb50db805e027a3eac8930fa9435602190d4a1af08dc86b50d982a2077a86bc04303d2088a86ac223001a01b2869c04304720892868c73f0cde1c143a750cf912a1e444018877065a18d436746258c4a18ac367832d219b21ec4448806a197131429e8510a1931a6c25550c79146200a862c4030045430e8598330a15b174c380865f215943060e782c7039917be2eb85eea17f0d241a586d70c861d5285ec7c511021eb285dc8ad10330f143c7c78f103142e60af8334a16f175c1f585f4a16b1bf433183730e8d42ce452880591322012858c2f9065942be39f8754a15b07ec2f450ab863e3ff2854c7a9112220c2190c89910dd0c7e1908067063d429e37886610e8d42962a0871321471bdc39950a185c61a141cb83c10eb6427e408909d914622820eec7070ea9076e0ed806103b910461e88410887f165c21f83f70905426e12c825316d1) (ReplayFast.packedGroup 6 0x32a939c26b24e309b48a6526f80f6436a932c70f24c949b620384a0a4d71c8c3488774a4d3198c1b68746a4cf093419a526587321d72931c1db201d49862a18732a4bf420c2858fb0a4bb14ec397525ba23a1d1a92cc6950c11495e1e68408a4ab1d1c8c5832ea4a702bc7ad479d90821e72928c6910e4610b421d8608a49f133c27a524d847a087a925c3dd1042013a924c8a3094920ee41d888287cf19c41f385eea48f099c16f522f8cde48ba922c07f0185490e3c58884a48305542ac523f86a20e641e1523d8de6184c398523b85b60b741328222a473053408d523784ce0d1a91ac15b1f8512be33884aea467040408d523187d613d2917c7050bdd458e3389162a45b01fc062522b8d32225a911c6710e1212be1f585ee887f12bc21f521781c20322907c697112d473633a874ca38303ac0ec51bb8a3615628d3c67508e54696382866f0e9945fe11f820aa2a70374036513d8d2e1dd2415c82b107a1442885c0df019141fe1278638894719242515045a08a17e483f5103879a103285cc6130e5d42561dd9094a163070c0b750a1804e470227fc73d09fd228e01f922291330bac90b48938bae483a448c5d5234d22260a5910a8c4f00bc88146258c4e1892443c7392141220638e917e90e31d044384411808a104243fc73d217110fe33f843e90fb1cf48584877807246ea43ac74123990b0e02182c290e709148d243638e7a0d8a432c147063914de132853690bf1d0489e485d8e72454a198c73d066117962e985e4822b00a408a45fb8baa17ea0ffc02b03fd07f601581fc87bb00b41ee4095804e0252048c0270121024e0138092812f009c04b4129807204a2093c039024d02c601b80b0816b00dc05a40b3806e02ca05bc037016d085e01d8216843300ec10c4215807608521efc02d07bd045e014811687f700f41fd43fd807a0ff21fcc03d07f10ffe01e83fe8ebb1ce43ae47e391321f8a42dc89910bd1e6e451879a9077228c4324837914620ea3fcc8a30ff11e1e43987868f4b21cc3d247af90e61eba413c873106d209643988268f0b22043c247dd91021f723e2c8810f891ee644087b8903722044124801903620023fbc81b0fed1f4640d87d09083217442047cf90ba1f3a31cc8750c71216644488868fe722243f9480f901e216a410c80f104120e640788389053203c41447ed90b21fb23efc8590fbd1f5e42c87d68f07224c3c1481d912620723c0c8910f011f6644887d88d9f21fc367479d90fa1b3a3cdc8770d9d013e3ce804e8f2b1e6c02747938f2a013a3c4c793009d001e3c480068f0f1e1c00347858f0a001a3c1c783000d430e1d186850e72057412c90c2a45316b41d2815f065e1b3439c83310c6e1b1c3198761244f2294426c899109a158a8adc73922b50cb639e832c866b1cf419a432f8e7a0cba199c73d0665429e39b90a68ec31ce43b045638e76158a2f3c5d30bcd17a62e985e8a42b011490a5213807e484a8d9c041236547563a091d4a30300fc8c051d18bb24742903c4b9240d478e33591e2a33709748cd51578e82455a8b6c74122d945ce34c9172912f1d0444b510d846e4432887c043221d027e072809e83bb1cfc0ee51398bae44e2884c045221144c61309130a2471a6c891514f8082453a896c683225943d602290f4a1ff08dc87f50e580624392873c03121cd438603c90e0843f010c10f422180860882111c0430445089e0218226881b0114206440b808a102a204c0450811103e022840e8eef1d043bb47798e821de23bac7410ee91dee3a0877a844b010c1124205806608121a7c743069d1d4639f8750814b00bc05240a1805e02820fac5dd03e90f5e2ed83d6823f00c408f411d8062047208dc0310235031e01f80c6819700fc065460f8bb2183a099c041026504d602081348273010409c4137808204da064c03f0191030e01f80c2818b00fc06240a3805e028a053c02f014d04c60208130824300c409045f18bae17c2306c5d90c19182e2ec860a8c13176430442038066080a105c0330415081e0198206841300cc10443ef806a0fba1f6c03507d90fce01a83f287e300d41f843478e860d1a1a4c74306910d2e3a1834a869b1d0c1a650b58e6e42d22f9c5d70be517d62eb85f48ea71cfc3a9474f8e7e1d3a3a6c73f0e99486601f921890c319b4430486f808621ba87dc03521f51e063c08006a44b03647fa522381864886040921f8106195a1e9c40d0bb60f4c376521d9dde3d7c0bc8f90a4371bb408691de89ab135426b8022a3bf193c3268089225d40c600f801708a1408e8ef81fb206217e4811521981c2122c909521784ba038407382d921ae0a7290ac3d10815484e04180c484ef197c0fd8276a4230114298520f8bba193c103829c9ebb3d74155904ca41b133c27d520b82a60782904c1550639481e3468447094d3be677c81871ed5481679b8ee102f23c9a901c011002605ba8f1c68d09721ae2406c68d09761ae2401c80d1036478a2fec5d50d021c7c10985fc8eb71cdc3ad47918f22200a900c6f90cb61d1e39b8746a3ff098414e51fd860e09dc8fdc7f50fcf21d43f351f98ffa226a8fbc05b00b2077a8fac393072e248a8f9d09f078547c63e48164a0870e3c17b85d30d021c7c1099043062a184440085fd103621aa8f7c213208147b612c9188a163096485851139ede)) (q (ReplayFast.packedGroup 6 0x28d49eb877d279d4f5e3178a310b7a4f260ed90aa8c5f4e6c9eb89e90c5e28fc1d885bf146a28cc5168569147a1df49e493df147620dc2a093e191061cca9efc4c9232628ec51c83f726514e5e2b1878d115644b235ed25b0eb118be38c862f0b1a1d644538859146a1c649cd9397147518be9cd862d0c5e1af49ee8a3f0e321a0c5168a33146a13242b48a3d0cd215942b38a2f1456077422384b906a20de42368a25140e0fac51b8a27253307ec94c53dd8efa4f6e51a93d9a79e28ca35eca33146a15a451e86690aca1d343838a2e8d771af431d86ba9103175444053d7831a140451985c5146a06340ed93cf031a14043be8a27024a3e9409b81471ff94f560ed8fa2a7a71a5c2df914aa7a3490c39753cf8ad228f29e6c407259a4f0c29c860f236608f49e5c01d043d4f263908a26a78f04947d153c5828e04da9e1c4070e4e14ba8f5c71923d54f063c58746a71b4e343ac483b944e28fc1c98743147628fc38d87270bb228d49cd883b114e1ff442c93a50e62150c3088a2f23a2133c383820d0dda0bd418a50ed8bb243b29dfc3d90bc94ef68c688ad224d42de38490b6a7771df43a753938cbe07ec9c953b98726449a9d2d39b0e65498651a939b0efa28fc38793991076229c42c81dd24c228ba41dd3950eb917ee397883b0bf51fd633487528bd328dc50381fb0cbe4e6c9d283070fea1fdc8e2888f0bd2137c39953b7a24e18cc19644db8fe6216443d830909b61cca9dad32f144d4ece3938608a76307dc0fd85f1146d4ebe3458896a75b21b43f053aba616449a94cd32f05ee4a629d4c24304154e9e17b879aa74b0bdc51353a387ee22429d0c77d0e994e7e1c391dd239347241e0425384a60cb29cdd39b14754e763089222a7371bdc51253998726289a9cbc5410e654e562c98a32a4e31bac9c1927106994e4e2f3885b0e614e46267855890b7216c442538f82a647029c6c71b144d4e2e84e8758a7131bf41af8746a70f0fac27e53118302063c99e412b803a005c0959310820f041c08286eca70b01dc06d90db01424cdc0619367888e1a6c9b3478990521eca23bc2150f1111be23b864108dd4e0e17f826b06991efe20a83cb022e1efc1ee53818296047240fc7d7103d43ae2fc82168fb30fc41f6867121d508563e087d9024e08540c682a501854dfe01380d70f114df6321865508e54dee00e801902e912a621786050cd643ac20544a3894612a29bcc6910ef51fb63ca87ed05cd4dde1cb8389071e31d29bac06b00ce15629b9c15103c14dc636886dd09f14dbe0a9936326db01940f0536b8d320ecc3bc53698c76192423953678cf24af29b2c14b09f11efe41087bea6c7054c2ac5361a18e4d7e40883c28f5301cc3d4535d820646ca9adc5cb20bd4d66071920aa6af190432a829a88d31184234865689db139c27686eca6ab042403c833f02e94d4e2ba8b26a6a30424376534f81e6045a9a6c5eb040d4d2e11b821ea69313bc08e534781fa04729a2c0f502f2045a9a1cc1f0b52303a9a0c07901414cfe042816ea67b01bc059809326771e843d5533980c215620b3c0f702ce04a43e287caa66f01dc06d80c48d871b0c3659335a24e42cc19650c589aa4c44297812f21894cce11f8206a5e34514978533184820812997c2f7060d4cb62b9857715214cae1db80c107712236420888ca6531c4c2a0858f0a214c9e3cd8882a64b15a45db52e9a5d20f02991c6c706594c860688fe6a63f0534193531d80e602ca79fc0d31e7d1d6e34282590eb539fe7668e7f0bf23b7298dc4e1022d4c66034806b06494c5e6de86131b654c3e031930ea62b1c44378873111162214433878b0bf6188c3a35313a6262f2c1ac8b92a6270db41aa8d04a6231354299530f80c20c92881c42922054c3638b9143247a4c2e42c88a683fb07940fe428b85160812506c35306ca0d9c50653098e0e1c141f8846ca60f0b1c06f82f2a60b00d40178470a60701a418e530186ce0f0a93bc34d24ee0d2297dc26125f64b5297fc14f02414bf6130834aa5f71b5c1a652f986020d328a9d15305b54bde07180a6a5eb051409b52f38f6e1f0a978c6930cad4bbe03c816ea5db01fc0b752eb831e3d12974c7e310254b9e17b92e582260c2296cc39125b14b8e1199174a5c30ebc133913b0dbe0d3a1edc65d07b54b7e17c8353065d4b76133834ea5b71c3c3ae52d9824a1c8496852d7863e3fba96ac67706f21d3a419c83301294b4e0818132a5a30bdc18b52cf83b605c47e352cd8d261c9c2038608a59707ec38085e6a5930ea442e52c785ee21ea962c35f10f94b0e342875e90ff0e8412c887ea583097414f52bf84ba0b6a95ec25d0cad4aee0fd8306a5731a641d7877a87b70f6c2f452b786d20f0a95ac33f0dd94ace807833b1f8d4ac68a28656a55f111c936c69324d94ab603b8022a557050c09852a984260ad288bd117062941fe343907ea54f09b41a552a590b21cca951c139229e04141a452a18caa0a7a289c1250e42144a94fc2fd065d4a760a48136a537038c23852998fee1b3a94bc4470b854a5611d8224a527018c03381d8a52301940ef528f899e13e2946c15106494a2e1f084f4a51305641975287a00a40347e29285867605c2941c14502614a0633985f4a4ff01842ad527d8d36195a93dc859100d49e61308346a4ef099c1dd52758102) (ReplayFast.packedGroup 6 0x50faa20d09d0eb950fe1509333053d50f609e80f3024d50a6a148ec7083a3b620fec30503f945d68ba943b8f76045aa1cc0db00ee030aa1bc033005e0a82a1ac07101214cce2eb85dd266550ce034936c823b050c07d811ca86303a4a17c14b03c150b60a5942b81c607822e8c6770ba21b4c8575429884a10847604d65a616450a549ca950c262a4a6b0cd611ac9509e0088051014150960a6917c9bdb00ec01b8deca83f01dc06351e1885a4782a01c7c70251380e708850b1c054fee0a293f3835e075a9ecc14b02414c0e68e8d1b0c26346287dc129108a151a6d6c0fd023d316e873805327e9224e0a193d88ba3224c33b85d11c9a175c2ec940b27e6078403480670c423aaa449c5d111261b9c2eb85dd0bb61b4c33b8e4d28164fcc90581e11d4201a4033814b040e13e470583f109c250246b945d1912617441bc86450bae176433b93fb284639149818e5f283e316c67d8dad18ba1bcc2f08e5328061acc21890faa8070be41a885d90efa36e41c683c3102a204c3f988052805316e33b93fb0ba24c0c72f889306f2175c3098e6118b633e2981c5d70bb209249818620a847175c2ee93fca84319dc3a6541f8bae176456d861315b1316e3be9317071a316aa0ed0c70fdd506e236801701415066247840aa82f17847295413802e046a70ac4e51c29224e44994069ac7184c55a4d618bae17646b186131ac1224e33b94131126174437385d70bb21b4c9fd920b03c201a403381450296188427c94151d4215042a18d631ac2184c75554158db61b9c2ec85db0a6a14cc246840aa827175c2ec85dd0cee501c9fd940b27e6482c0f0806900ce052c10386210c9a1b9c2eb85db0da613e41f8846d282650547618e6f1da6385422b85e109ca3462a0ac5cf1d35504e76c85cf1db9504605c84a6a81f17642ee8222a80f0c7c72653eb84860a7287dc5d70bb60fc49d890fa9127016403180e701da224a8f0c5d90bb6146c2064d7d8e3e0e3c2fe821323c122ee45c88bb00d922de45a88b700d917469f583790da619dc3a6877d280e17446be85d10b0215ac72682f10c8a193c2eb82490482397c35b829d1c8a368469585e108ce394a2e8c5d10bae17645788a5515062b8c5748739071a0be438087172286229c452887b100a4b7c2af8ad29afb175c2ee8207280e1b9c2ec85db0da6503c193931f00d2055431084f91cbe0fc42eb8e451afa394aa07d4071c9950362b58ca4a7eb00c49fa54078dce175c2ec85dd0bb61b4c9fd940b27e6501c0f0806900ce052c310820709f20fc4a08940d281e3122a06ceab281a399aa08c5d715c65024755540f8afa2952a06c5d7281a383c6bec57d0bc235f2a06c5d7022650246be540b80b2016c0f04821829a0482027c04f10420f7a197c8a5100a0cba9fcc38d27f1502673385e11d2d501e9f9920aa80b37340c081871c624a6c70253fba7f6054402c81e0a8074b7c0be830898b7175c2ec8cf918b62b646d69143114a201496f815d1b2d50060aa806d048a090414e53ff81ce13029fec241040d3b6e45391428b5f1d5c6a585ae9c5b3b3c76d850b1c594fee9f99372a7f30e4c63742fb85da1ad2088c11105f60c229fbc15b19d90c76124831ca7eb03f403c912ea6cb4d940f053f380c603a40718892a7e3018c0f053eb86f21b4c33b8c5f15ba33f49f5858d0e9a17646da877d1b7a1c5c1c6867d27e21d829f5c37919fa2b7462f85d91b6a1b6c9f593ed1b7a450c9f8c8a51b3620149f7c15d25bd4fb63be916ca7d70e1c65753e98e0a42ba9f3c5a50b26338a9f2cce10b3233b28b8c42f22e11e663cc8546a7c718ec32182daa7bf07c418153dba20e4ed433985eea7b303ec08d5171847a45c29ebc3cd07e14f5611d8222a79f03ec0a18134a76b07a410153b18e0e47329d2c0e521b54ca62649328a72b081c88382430c154e3617f826b068d4e2e0a5811aa54b183c92686089f9317d412185ee9ee73f2478281791ee54a6e0a790e6a4db03ac94d52618cd648fe25f8a3f81c611ca2f4c0dd248912be51d84af147e28d49ca85e914621c649cd8541146e289a51cc0e9241528de1c9885d144b4a9445344af8bd212bc51a8a250762455c3be93d8944b28ec0ed8a3513d228c42cd8541203a289c0928ff927aa055409b4a07888e12e4936483ba716220a2f4d3db095e17a451f862f8efa4eba2f4ca3b0e1e2894317835106f220ec38287070bd228ba41dca250c5e0de450383510e1e28d49ca8669273620ec51c9183114e1fcc42c87310c224ec49da483b8eae20ea317c70f146a4e5433484af146e460c3ac8a390d0628b4966861d0c5e101c39386d50e0e4f0c29c81490ab528de3878a35114e216451b8707145e150c9d24a378cd218be930874e895f289451d8a3527b228d433493cf147e1c3c51b862f14624e3445388ad10b21e3c9d28543145e12bc38389e9247e1d3a9c6c70f0b1a4e3251bd3cf147e18bc518858d146e28bc51d870f146a150c9d28883213a4e3696d875907321a0c4f485bb145928de51293cf14761dfc25783bb146d12be3178a310b7628cc2578a2c946f4f3c51f89e903b60e6496b44af946a19a49e78a3f0e1e18bc51884cf0b1a4e6c341938d114e1fcc42c8731274a184429d8567145607741a887070cd24e6c0ee84af06f213e451b8a07021e07ec18753cf9466))) (q (q (ReplayFast.packedGroup 6 0xf4e02283d291431c6c4504fbf86a63efaa56c0d329594f9e38794c6a623034c98853e5a7ce4f92095c05b02554aae07d92aa8d8718b4361550f8d22543a424c041109152c606994b0a8db034ca3654678842519aa2bc13f28ad07f611581fca67b033c99e50eb845e43aa964c5a125914cb62b4932ca47b1c4491e55118e46544209ac149026954262489508a69b090c9a64089889602229a4c14f2691528611e94a0a87f18f4a1f48818cfe220297dc37925f50a2e11f828aa643034c9904f3f81b23cfa43bc13d10ed21d63928874858708e4161485f8d16217a514c4af1451518e03b9462a68f052c9a3544d81be51329ebc42927ad507e06d941ea6f31c8c9bc53bd8cea077292bc42924ad44360f4910ca21310a488450ff806643fa450c39f277a2282a87c7232549479e3be90d09f7f0e248e4945c8cb30bb49604629a18e0cb21f3c61f07cd178ea8f950f19b62acc2f1815d1acd178ea9287051ae6311c377950f19b62acca8a8d7b2a2e18ac17c868b0da2217c1c2832d100e1fcc8f385e30612431c408865d1a2e4fb42c6877d0c5219646b384ff0992061c6af83bf10ea0b840ed81710d723efc2338ef0aa4b54546bd877d0cb21d32a87d51f2a1e098455995151af6545c32c83790efa46141d89523863e54660ed8fecaa2b2acca8a951786ce311aa8ad51919b654541c69516aa4352543045519aa32547ea5f8d66aa33543c31183791aee547c3879127114e22b43f9878f2a32311aa8fc3931915546613086590dee0f04170829b03ee4cbc645550f974a198c6bc95190efa35dc6bd870f15660daca878887180d543e6b38ba506d6198c6bc95190efa35ec6bb870f0cbe35cc2eb873f0cca345c311862b2a36336c13394e71a7a543c456878f191654761c983c2aa370e340ae93bd066154665d2865f1ae6198c8d28d78aa2f544c38d8c8aaa2b0bf4645550faa1e1d62a89c6230c564cd215dc0af0d0e0eac2da876111521fac41682bb0c6e1212a88c5bd26f1543e2d48d6682e709140b9550d847e080a09ac5250269541643c87fb0629207e07380a687bf10842f080a121b6114c13883df103e54128d1c3532345542e215848d081d13ae27584f30dd954260e39216aa0f00e409f8796aa0b08bc2f081e503fd487e06f80c7289a487aa81c5bb0a61180e11e86030c415406070849129ff070491654fd8c82129aa7dc69b09494c6e07a814102fa4c6aa7cc66d0d6d53de07294cca9eb037c92254f38c96195425554f181d6078200ac01507dd53bea5f8acd156215ec56a54ed81d6482aa75c0e1018d021604380850cad52ae07394aaa9d344e4111534b83d24d2aa73c68d088e50763358656a3470be4a2e941d061121260a291a286370bf418d88490659539639291d4a9c71a641d98776a9c30da4900924324794e7e1aa939ea9bf19ac223920729bb0b0406f88a2a9b7176c2ec86e70db614bca6cc42b08154ce60a581d6a22b19a488a42dd80ca4ce216ac2dd0c960b529f4c66f27d1535e32190aea9ab22b43af54c5a98a11b2a69c20103e953462ed85d707e11f3e0d187cf1155533e07194cd80f2436aa5fd4bf0aca15ac2b48abaa9972b346b394c98b123672a63c6f10d79022604d82630111531633c90db08dd530e84e912ca9830fdc3098890a97f52fc56f856f156552fe2bb85711af1520e20e83cb08f6520a9a7c13d269d52f633385f0a6a3157455f410b82164d42a5dc06f297542de33890b6a7e3019c9f854bb819e024aa5cc2850cad16de2e5855d0b6d52de23480a0a96b14042ac54b3885a01b2a58c07328d94c4622d9310a95f0374a3e54ad832a51b2a55c46701410c7621d855a8547055418e42998532190c15154a98292148c2ac54a782a620ca2fbc5f70445529633385eea947005c86d54a18c0a088aa49c1792925527e21a83f0a93b10bc206549b88761562a4cc0e30141525e07190daa92b0f3421483ec8aa710cc2a9549380e2024aa48c7250b72517aa47c153291b03740ef548b80de033c0595489885a1022a43c1030269521603b80db0141520e28783f8a9031a5c3bc547f886e1562a3ec00b002601b2a3dc009002201b2969c1bd25a551e603080650ab2133c2ad5477879e0fbaa3ac437091a146c204524b807a0f2c925547384921882a38c10b02e951be03d807d0cad4b4e28f92d2a76b0ac40584237846e4ed2a36c47d016551ae0c7931ca2eb00a48ba546994fe29441af8ae4a8cf0f2c2fc83faa8cb06fc922534981fa4d223a8c7070ea14b4e0a492d2a8c7036c86d5461899e14e2419c02f01c601b240ec41d01a6116403788330965122e24584930cad0f7620a83cb07f20f7440e8822a8bf1a5c3bd545d86a60e2443e545b8766087a907c6f10e8d46f62dc920ea36b1c6c1c990bb224d16168da849da37a12742c48585151d12768de8ab10b163452165c497093a195a160c2c10596195aa2cc0f502fa13943df54578a1604a213ec06100d219ac260427584ea18ac13e5455885e181490a45eb8bd6441a3cac1490a3e04ca10cc03b083617e43ca87df04314b8e015813f0072109c97154538932484aa28c15325224d8a2abc06100ca155aa27c4c10cd611d2a26c0810582031a24dc4290936495aa25c073016151263828206a88f0a6c15080e5014151161228864a88701fc897543f8c9e) (ReplayFast.packedGroup 6 0x6340ed84d90aa2338c53e81710a7e48d2725c18d03b613642a88d810a7e310618f8ff6866b068c0c6832902e20cd40af87d1831a076c18f8fb8866b0ca40c6817103b613642a88acd1b02056429f8fc283470634b1b84d9237a53943928385066a076cb218e372c8e591418f81a3154631040ad81131f7236b47b341a3863e131c39d818d03b61bd415b9585109e21543e881a31c962f3c9638bd8856f055c0ad92fb1452293c50c8365056d38de263873b031a44ec53e817125ca0c7c0ad8e36ac8f1364a5f56458ae229f2b21c18d03b613646a68acd19da0ebc60780af18a60c7c0898f411ece03240308120856f1a1c057824f05c60adc3f58817077d59061ab8a4e866b0ca4b1b94e5070a46f40c686f502e2076cb208acd14ce2a8c263815f0e2a0bf419a95c2ac8305647e351a38dea314c8d181131599468e60791a318a558fe1b78369149d58d626c87452c6958deb1b877d2c7b1364b1e55a387160d5c0ac95a3196158f6a5f8d9cabc357841a7563b8682195ab1ccb432c6233b2aa5c4b92a9558de3be84d92c6b52fc2c48accac67186c35b56318e4a16f48a5544faace338a198c38b06614c1602f8035005e0164a279304ab3719ac25c959aa2cf1a2c2df84b922cd58be1b695e8ac5b12e42238470ac570e1cb1395f4ac53072c3b681ccac4f223cb12c78f0785588e1d996218b7e517ab09d6132b7956ce04295b2ac3f0614778561da61e4dcab0dd20b02a601942ad5619952215c4694561786f249e2b0ac56d0b0e2b32972c6f5186a31bc53e93a705ee0d9c3f792e4ac2749ecafa5569aad20f22b07d60f2be958460a981deac1f4e9c441560d875e48da9d3c715274d582e39e82fd0e2a4c9cafa56098d22182295ec6770ba24af2afbc7250d3257dab03c7050cde17d2b02c5bf26f157de2de95f6ac0700d401985f4ac030e441e355ff8e4a14baafec391078557ee30892ccabf31a64afbc3b30ef557d638a8732abe71db47f755f180a2008a95fc25d257e460499b95ef83d20a72af6c10f061157ae3c387baabd30e3c1e255e78d1e0eeaaf2c36906de2962af1d463094909e612782e304f15256a3780a4a19f52542f7462586b21cdc1c382fd0e4218948678746abc309841c146cb8c6a1b2c19655df82be056456b55dda65e0f040fb82e10539576e1c78966abb30e0c1a555d799520e3c60b55d584ce0eb41a555d3a31649a2ae8c6870c71573e02180450c1d573632a829cab9707dc0fa55c987222e42ae3c71505ee136aae2d10309412e461b783c28633048c18c4b8797162e449668b86ab87057cac255af8baa56baae0c101023d479600f802123c956fe1c48259066156f61c3929eab771a24a7c55958dea5652adcc6370661559e37a9566ab571bd4ad555b780f205d21f8c3f108dd56d60d481d6ab67042c0ba555b82ba2d32aacc25d2ab65564886829aab631844a8a552f86a654baad7c71d10f556b626d8806ab5717543889550ab531a44391860a866b1cf4427885510f6463431a833489b71bd426d55a78ae2329a83dc35715a93e1683d8f84ab4b190432a82a089ff110c27f55a3a6c24a7aad0c033005e0a62acfc15902be2b52acec20d0c15566e2238472ab33042c0bb5597843a564aacac7f310b20c242708732a58f1c5496355938e4e4742ac8d30f21b13d6605785ab1eb109e6047866504f1563e033806105e5068e05785ab03450f3e1e78450a0f71384272907a9f0b3e0426f8f84ab1b3fe47ca819d1e81562e7dc8ff903263e52ac4c17b1f71561e17b8308ab0b131c2d595838886158a57dc36b15f52196031886488d7118c2358656a5bb0ebc96e558187a243baabfc5d50e3e084ca82557d83ee0c2aabdc37904c219dc1a695798dae42baabbd46f014155d63fc8882aae7511c03c82a0aae30394053556f8c76192423655698f1e223aa6bd4d706992de6ab4836b06ce2de2ab6cfd502fa3dfaab5c1131ed144ce00d913287db0f3c1f6556994b20d9451155678e2614fc39955658c2207dc2f855638fe2204aab0c045080a008aaafc0e729994926325864f0caa4922099c14902655576043807908e5556e14f948505a9556614f9485257d555e020803f03a5460616b918105bd555617f92c5069d554e2378473006a44d2aa8c73b098e21e27e4c5f51f92080aaa7c8670bfd459634d9164aa9b099c1d6834eaa97111c335920728c611caaa4c3990b5a1d7aaa3c07901495516043816e99bf19b435c4c93862a0ad43f587fe98d331a41c68387192531a666f839318d1550e05c84a2aa8303ec099553f8e36427486391270c664622a9ec65b0df2179aa9dc66d2a73098414d5537a58a4e0aa9ac66910be1b443a7553386ca0b8c1278276aa630d9c1b28a12aa5f0e1c833552d871e419aa95c35904b248048c59188aa53184c2fe552786b21d1c44a90c7071a1c6c8c4863324b55496347825d05da19b416b9107053518a644a86330c51546e12e866d0cad1b162d6815f0ebe1d7431986310d8a13faa8bc42f08111f3e34285b5015e1f3c3b052c5803200740b74371811e0dc478251858cee09848c2525ba4b6449a944d38923164b121adc2f906ba4a22129c2f906b6094aa8ac7150e61531e1ab951aa5e3176497850c58b764312925c415249508661178218946f1c3c51b53938e024e4a984c6752611)) (q (ReplayFast.packedGroup 6 0x554669d85931a792dc6a9f839f0e2a0bf445388a50ffa2164402929f2d8a477418a820d16e2559c9f49550aacf0e7cb6155518dea545430895670e2a286c50a85d30c26564caa88ad096e34a7ca9f928d073e229440291dd2d8a4a7c456878f0e0e5b1c5b856c5914e5b14b66c8592d72068ab65d23d2b262adab62c39f2d8a47cc1ab835314915b266b385411ab95b1e1a983c2ad8b4a7c33b953f03b95afe33b81dca53f5afc1ac929ead8722b43c796c28faf0d5c3eb56c386ae0f0ab60c25f043d5afea9f8757063e5af43bf9072ad7b0d5c1a98a56879b0f341f756bb8dbe14cab5cc6f50a8657d217dc66d0d1e0beab5bc68d094958ce3449632ad6b15a42bf8b9aa77f1adc2368611277d4976384922307d6184492e84f4a5631a3495850fb827e43eab59c66b097a0f9435b843b09ed5ac62dd93c2ad5f1bdca8a56ad90b25902b4ac73f2d295aae1db81d0a45310cc27e50cf8d12433a859c3d909f907fe0f281fe8d8b48a485986c4ad53097434782ed05ad5a9e8c688ad10161e3426485a50ec218c63188562abd71c9c8845527abd64d3a94fc7150de2549a3ebc15d253d07fe3ef87d7042e48f40ff55b18b32164c6ae8d6b1a7656c4966553f86a20e7ca9f56a58a86068ab51c4070a715a8634185a90ec1549e17e839f2a4d5a7e12e82d8ad3b190432486b48c3b521416c428d8e4e1a54305427f84fe0a3432b460d8d121832200c61d0e4e1a242008608ad37098417948998d72226435a5699aa26496ab39c4472ce55a5e4008316ad2b1a6c95e53b38d2a4ecab49c15d16855a4634487270c361822b47c743069a1ba4a73568d8cda1ad2b45c20d0629567634887232b395a263f98306a60b19ac01a802f2c5a4c12976c1c125d94a8e0de92a2ad0f010401f81caa19f199c30d90cead0b0e9cb2456838426201c3fe8314ad03131c2628d80a19f433c306567b82261e6cb3d567f8a72052418e45ef8cd21c142f74899913259fa9f0d3a727c159fe21c84c0acfb435c16b567b8fde0c22b3cc3510ea559de11e8224aceb02140ba549980f25262b39c68d0972578c9eb846ca66b0e8c3428259266959c6060869b22ca59be32a82daacdb02a416f55d188865742b35c0c103a559a6325829eaccf19b414e53b7a13a431c9db56658cda0a7ab31c5a5167955ae6d683672ad555661769558acc31c142f8565f8e4a1bb2b2ed0bd01654e8633493a0acb71a0ca8d56598e1e5912b2bc03500623e12b2ac68b0ef54aa612782e32551594e84e87e0aca31a14a8d5541a2aa58ba0a1c1432a81592e0918532ac8f0e4c533561987260e5c5ec5615872e5922acad6512b29068eb0a81a2ab8f0d3c36f877a8bdf1a242f755ab8cee44c435685f08fd3175434082130fd156565e0836f1431548630d92cca89f101c96686ab094517be30d95210bdd4b9e06082d48347068cb0c528d8cd242ba426c5b31b011b0e122928c8c5b0dbc1ab8cfe856f038c9b941a3856e1b0c1b2836703464b9ca27959505ee18b41c9870f06a21cfc56688cf11a2286426395ab04c2174456d94e70d122a8c89485a90886465c3ae834d114a055c426559598560d9c533544f83460adc316944f06ce591aa27c2b71c97392c61a462d98c60d9c57042b7ac964b9c316944f0e1e0e4cae386c305ee0de40d19595114e217489391430b1a1a0caa58d4d1a960adc6aa55c7a89e592c1c98739063e3a3c36195c7288320541e1462d8dea513c38796530726595426d82f719da5104ad58cfb056f1c9c17b83930e1e0adcaca862d114e449ab2acc3518a60bf42639642aca730ac26d8c6eac7f58fc630836715bd59461b6836b15bd593e34684b90d6d0ade263870f0e721bd4aa89505110a083415b9514ac871ce4b21564d86ae54fea9f935eac97327c2b88a66aa4f544ca93544f83462b842b88d9ea8831c3ca2793e52882220ab24c685224d4c5e98b8db8abc712e4af1959aac6b1a14b1a564794fa136c527564586ca221a974c3652a660b8c97446c398a615c452744db871a1c3c39c82f906a61b0c26d9641900e5902b21c6c30d9e21ec8c69641914e4edaad5d1432b562292361c6350d8546568ca8562ac7b0dac4435639872e2f9aaccd5992c7216d42d68d4cac73367c2d58d5aac6f074c0e7807f018d58d63418bfeab332d5c5a185a916595616347916899a716a4669551b8cc60db492d54df80de033c04a54c98d1e546a973c4d9297e5324a7752e58866156a91ac6d50a71468e1c48c1e9f5f537c8f14ea38e821a648b44e3786fe41ca3e8c0852b310cd626d889a834758dc34584d903460cd418f8ea30fa2154471b47d190ea1f42751c31f0dea1364b1c8acd18a6327c2a88d8106ce4b9c262853f0fde3a7c75193a6866b136419a87d110ea154418f8e379c6e14fc8454e4b86a6590271bc57115811f462b889fa866b13645a191a310ea0ecc2a88d81063e327c29f838720e90ade30891d0834758d4b1b866b0d161d040c681a3066a392cb1e9235063e38dc15b84b9088e478c3598faf0fa244cca7a84a525ca464ca4e52e58cd60d1419d94e70da61d3a7d7c4d90aa206340ab815b25f62b04533958f0a7e049409b8fae856f48d40c685c30eea1de436883850e9e0cec3e8815b056e2a8a71bd637031a068c19a8e4b246a1d0471b917304ce1b6ca7385c2a46b) (q (ReplayFast.packedGroup 6 0x1fcc997573f995e177c62f831f15ba0d9ca8c83b12a5a549460d573dae7e2b7462f973d277a36ec1ba877f2e830c7c839573f95ba317cb9e93bd1b760dd413089c1137e0c7c748973f232e0d1c1d89518ae7f1a2c894573d95ba317c3a18d7702265cf436b86df0dd25704b9d573d98be2b746bb811304c20d346d6973b95ba317c1b3831f1ef95ce603c8022ae6f36ecb9acd9b2e6715dc56e57318d0a0e5c3b056999a6a15d456e55138e3632ba314c38d2a265a643148746ae5f073c03f81d2a373352c8dc54c18cfe5302b96c58f0b2e3202b95c58f0b2e3542b01c4472c055ca61d89654a1f343e411257278e221c5465d572596363044588487f8e7a21fa8b7c68b22dd57461ac963290ff16ac0af84432ba22024428887f2e471b342b157218e260fdc33f85faa2f349a48aa9178a0ff174c83f46598cda1962b8fc1eb04dd03b635986b501da1302b8ec65508d95c6e0968532ae33167c6a94cd199022dc466845fb8c2617ea6b2c3931aca5452b2dc3932cb55c5e66d8b7119155c562c194eeae171c3c1ac970aa0ff197c83f571388964e92b88c75d07320e4c4f6570f87320e4c588570d87560e9c4f642bb8d12564c304820d05755c2e9008895213a0e343ae570996e229bab83c58315610aee1fa82baae0b0e4c42e57039572159456952c3872e4b0ab80d11d0ebd5bfe0b8934104c20a7a5edcbdb073e2fa2991c75f0eba18cc99155d184b25742b7ec2e304e95bee2d4915aa27b16fc89e5541aa8249a29e6c69327995be62d08b44a3e347c43da56f78cd65612b7ac6830b521d62b79c3a918e15bc653d8c1114c95bbe9d286b8addb1284b75c42d08195ba61cc91f325b55b9e3849564adcb056c7e256e38dee1cc2b70c54121455b7e387875899f72a0467d56dd82a601b4216843709454ee684e961499e31c6c9dc4a81950215ac67856db86a24ef2b6cc6b70d7619a43bf42bd847207bc15e821eadaf01bc05856d5851e53dab69c433006a00fc06f8172ada341847bd84e320b5559637b87f310b24cbcab296aead9f0de4b5f56c787222c32b44c14b21cd584e180834eaba719ac3bf86b4a8833bd40c38f66a8772964631927d8ad631628c8c36715e5238e47181a31c6f159456b48e7888e12e423648e38afa068a3ebc01700c2046a3ccc5cd20d51e1e13085d106f219a43a19131288e0a84367c6a128dd1b2e335954d0dd2465cac2455fad12226a2a2c4b90d1a45ba12dc26724f9058e08784fc80eb2dc4194807523221dfc18f8e3680eb01d40b18b712c260e1c3cc83c3102620148ee8bba82c72dc4b09838714464d848ee4075aba62dc403a86f702c629641c383c3102620143eb8c5882c70d44b5f4075870e5b1c9b096c700ea1e641c38b7105fa1c548f68c1702c6083418a87fd2881058e5b883872d8e01d43cc831f23120934194868f05da5aa40b182d9077206cc6cf96272bea17247fc4075ad8e2dc40b0807515ad058e176868f05b25aa40e483b882c30e1c9b0407596e2296457088e711c65b1c33b95d30e0e0e1c17e873d0e2a56f436580750d9e157c5734075a312096cade816302c20e1c36582fd18221cf438a83152a0a1fec26587f100ea1e1c184854528751b3e10686cf28815b1e33b95d306a20772367c5d30e2a216443d9515247a13243088aed2b262b2a30ec68f04ba0bb430e829e8abf157c367562d870e549c40983c28f330e1c9b087d6800343ec0008798ac270d5c1aa8a22aba70e1c5b88c11157a0d5c1e18813100a1f5c6b8517581e645d2a93c3592c59079eae991dc80eb0d4c1c382fd18221c54afa9613110a220c40287f10ff2462418491db062e01d40f39526ad0b13243124879a24a08dc30546cf8dee1b3c43c87f7110a0c1cab28730ac671bc4afa88852c5b20143c591890c561d1a921d24324011b161d286c4ab0b1d0cac2427986d609e2aaac26b2aa952b603994ac8257014c09546ff8cce58ca1edc6ff07b554d6335962ca57b1cfc95e52cb8cbe4b2a8c2c77d2a69308e1bc918488ef00ec23b4c0d8c36488a42dc65f0c264b2c42d923c9803303461183f718015a0e7b681871dfd59e617e968323d94afe17692beac9b1b449f6562b886e1302b04c7232c1118d6a3191032c590cce427885510f6463431a8332ac0712e425055b18cde580aab3c61b0be5554603084c0a4ff019493f553f8182432283dc1070261304683d953f1822068aa9fd53f0efa19a4b3c553f834630441ab856516e22b5a83dc1a30aca30441ac907aa53f0964196519186ae0d645794c118a861bd4b154b71aaa24a7c5b89191073e1c54893867b2d0a450ca9f82fd034615942d085992ace19a426d96b9110a220c40287f923ba0c541068c112b6259343a756a38e4e5a8aad8c6d10c1e101c6254c1198222d1c5da80c104ba55d617682d8aacf2dc48c8955103460e7c38a91270d06559aaa8d551073e1c545b891270d0619ec8a1919105fa5b1cad88d751ace16946af95210e4e101c9668d730c1e1844379820d2aea5452ad8c7150b2616646b58d5d2a421c9c2038d690c1e1bcc10695b12aeb55d418a56c7aa7e5b0c94f56c5884e43eab26c58d0b42164c2cc964d15a227e451996c5157d59361cf964cad8b0304a275551a53e2dc48c8839f0e2a449c341953f2aa25b0e383928caacf0e7c2c9964d1541) (ReplayFast.packedGroup 6 0xeec74086e90c9e0d341a8834f0bb2175c1098dc3063e0ab415582a705c62f242e88dc50e6e38e46f881c91d4e15846d357638bb2177415282272ec515862b08852aec70c7c739576194e201d4543575f9caa391c2fc8e5eaebb13e4a68575b8bb217749ea4e6f9d7e17847364e079cde138c70349dfaeae553249ec96913be084c49e5759a82e397ababc16902d644bab4cd6991d155d560d990d896072f7c1c88b02a257193c37485dd0bb624ec5ef893d070e2fb4895834eaea703ac9b955cb8492572aba8c24718355b7e2eb85d92dbe2f1298bc5d70bb24c5ab30c5d70bba5982ba7cddb08b63b02ba6c64d0bae18f42ed847307dd5d2e03284bd01415d262eb85d9049210d431057479b9a39241398e44abe317742ed80592be15d1638894e0ae871ab4757573f847221bab9ec05d00b20bcab9dc06500c6306ab9bce811cce09cc6eb573588ce0fbab99c5d90bb6148c2064e659cca178473b571589de59eab6fcbcd0c262f2240cc8192401505ea0b8e44ad4f288c0fd8ae6ad43518c16c56999c12138c742567f847a21bab3dc43329a159b62eb85dd0512598611f8204abff193437385d70c7a176c3698431086611cc27c83f2abc311e406454438206510a8a9c6450c9e454c43755b9ab720f6aae5c439183556e60d18d7aab073f1c0c08f00aa9355247b7519d886e4672a77d715297e53bc2be8d6eaad7068c1ed5549830e3c02a8bc663241d544eaf08348a9fb18eca7e54f5834626621bbc37306ee22ea467c8cf11ba15a446553b9a772220aa59d6a50e654f7e2678554a2f71a34022803f088e45ea85cc71121714be634196dea3df014c02b8558a3cf1a4439195cea3b31c6c1c991daa23701040228538a22f0834ae5504b8c264c527a1c2c11145111622285628f9f0eac3e74dbd8142029c336946e9b6b116c23f933c9b370114a594d8d85fa0e1c39082131aef445c56e4b5f96be2d242d08da896bf164c2ca8b5e9aaf19dc8574791841a59b2319d45d0f2254ca15cd29520950ace15c863305652226340888899fb1c64b534703863e41e2263c73b098e1c0cb3d4caf8992560a62fc61b2cc12efe215840c87b70f6c6cd431b824a0c6a56ec71d2235200e38f967887b70f6c67e8add02ba35dc6de838d177e36344018db50e4e317c96f8807231a1ff44568f432d42355c20386930c1e08348ed8cae9007317c6bb8dbd07b633f41c68add02ba200c96f511f8bb21c9c20386932d461bb4307810727bd3d0e6bb95131b7936ee22780bf09552efe6bb8dbd177e1e341ed8cfd15ba0e342d2871909920d5c0ae85632d4e56e26bbd6991b7635dc2b88adc9b775ccc6dd8daf8efa4ec2429c5d30cb6214c9004c1b8bb2175c310435b87160d6a5dfc80b15ba366c1ed8cfd06ae0574ade8cae96a71c94b3f95fe90ab1e344558855231a0e3499149c18c1e182c1e8951691130e6c8f6821323b20ad21f4c2ff04d60d3a1edc3e916a60f6c1d689c12a9a0c7c7ea86e90dbe1b5c3a18fef15ba06040be8f1311123dfa1edc3db177e306c1718daf1e8636f434291b5195d3f96a37809e9e87317c18f8caf16a60ec41ed8bbf18360b8c1f4904f1e861c8c6da90d323dd3d0e42f8dbb0dfa55026d7c3db177e0dac56e4b53863e076c5a989c115ba3ee40ad8d9a938327046cd4d3588925bda4e0c9c11b7a0f6c5df874315ba0dac6d7834506760ec41d78b5303b6306c72782e31fca53dca7a8ef71e86023c0578d3529ce355a6d7c9c11b7a36bc3689733274236ea867c1871efd36beb998dbb1382217c6de47e9849e0b8c3f449c193822b742d48d570b1a0f6c2ba954b1a69270656e83e9138222b43c785711aee15dc2ba8dbb1a6a4ef41a883c2938321746574631a13a212c26485a50c6247aa1f4ccaf07222d4c1c98dbd07d2306c6d783db063e0e0c4e090918efa4daa840c3f7210127064df89c107222d4c1c98dbd07d2306c56e8daf07b60e0c84892dd02d605a489781572bee36343908d9b09921a641338385177e16342df81c11aae0b6c16f8443274a08342b1885110ce433c0478d350cea3a8c89a821d1b6a446e33f911aa19f1df478d5091938226fc1c98dbd1b360fa460d8daf0dbe1ba489d874b1d46465c2ba8d349b5f0fa460d8267070a0f6c5df834b195e0c7c62f839306ca36f48af91871fd90fa61c78cae87b75cd46dd837907d232bc1ed8daf0726479c6de43e995ba5cd46dd837918be0fa418f836720cd0fa656e97351b760de462f826107d234d49de8d7702265cec306c11f1b5a4be21f4c453063e2b741ed8daf2e6a36ec1bc90d10e0a19cc62f826106ce54641d883ad195e36f460d90910f0e1a14344861b269646d488f922f219e564c30682e107d20f8c20484872db143e615280af01963d02848cc1b195e36d410990f9207d18761c892b687b70f6c1bc973687b7317cb9f8dbd2e862d4c1cc861d07b636ec3bf8369077642421edc67707b607746bb43dbae7e36f4ba18b530c3a306c342956b2a9222a48e2973d1a6a0f6c0fb8786aa9355246cd556b8cee5d0c62f874f25f61c1c6bb8add03b655aa30ed73f2e7a177c62f831f2e8a19dc176953b220e1872ba1d73f0bbe317c18f97452e86306c1d69524ae8b36ec3bf836920e55d0eb9f8c5f2e7a1c0433b8caf1b7a317c56e83670ea645243c388a703ee))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac9368ddb2e9e0604547411d8c9a18f476289a71c76157408e8ddb08ea06045668a8f0b925d3c76194ed1ca5047676289a71c76157432686e7000a383c01886db0c7a17642ee85db023a00fc03b9463290a008c2e8846d01f6388c61788650a7210aca0c48659b022afc2c18d84823b001470786db0c8a19343738bcd094e12ac073842b0a8e04745df8533029e219208ec6e70da60474b9984f4979b37d476280051c1e1b9c3698bcd023a13d45e8847f09023b0475f84372e652f4676289a71c7615746a685cb1ca653b47604bcd934e38ec7628df5032e157437386db0bb2176c7118c2f177e2d0c59d85cb0a6614e4760843708152efe4d380051c1e50b40e649a78c9a1b9c76280051c1e1b6c32280fd0faa2efc6ed93f500f201040229203223605d471184ab229630bc6a589a6977f001470787d501162efc326863d08ea37d476286451d82129cba785cb08fe343a5dfcbbf01d6394a5dfc0051c1e2efc0a781e11ca52efe0028e0f0dce1b4c27a93471ca52c0e0a594f08fab00fc5e645478bb2176c5df43fd835a52321e9c5472d4a152a002c0051d2d0b162ee85db005e5ce20a3c239058a21ba055c51f0ab100167299753000902561639464800b394c9b983fd1d0a5d6c73b80050faa02ac3d080e301ba376c6fa814700de5d3c04a41478bae17741388273266239aa055cec10bae177406c80d301ae3a146fa8ddb15fa0a2c5818eb31cd609c40fe4005aeb61f0c0148e770076051c711813d17a22fec3c9800517a63b02002c0051cee051c711813d17a200a401d87c317f61e4c06680f307a60a9406687c3104610dc21584391d863afc76394570a1617e40c680ab07fe57846fa40059cee051c711813d17a200a401d87c317f61e4c0668bd3000a3b025e9c0d91d0a0ff63618e52800b1f0c0a38bfb1c4639dc3ed882307a610dc21584391d863afc763850b21d617e400283fc87a7051c71187c301e61b6c37486e10bb21b4c65c8ec3282a0f4c75f9457031a2f4a65cc1471c461f0c0aa94b502aa21dc0c6886497f7388c2ec85db08262fecae58ec708363afc205840d091a123c2808ec51bea067443b4bfb8bae176465c486583be394a0a3c86517f63adc0a393f31ca532e6a39942897f70e14322863d288a32e465e8bfb0d6d32f672981b103b532e6ba98e5297f73b1475b86db0c8a3b2473b864d0dce193c2eb85d90d5651cc3568ec1085e10ec74282d71d7e12842978ec30552141c23d8bfa97a308b41178e8517a23b1a617c5010bb2176c284850f1d865bac75f4bd3a1b2394a5e8c6ad1d912d6e0d9918e960701dc9d24afd80ee027a4eec2df1b4e0b6a4b4c38d12070e4c5e942e7a176450a153c2e7054e27746d38bd0854f0a9c1c286450c9e2bf45ad8b0305be30bc4b4831f0dd20e4448f8903069e510c71083131ce530be322864f007e010c16f4b978c8a193c2ec90d726660b5a5adc2a712d22d6c173831f070e30e4684836906fe3a425adcafd054e0e1489582e70c9e1ba41a389df10c20e0a57ec969071e0a9a48fc391070e2c822f4c3131c410b9e2e885e912d20a9c1c782e68bd330bc4b482a70bd2255461c89df2d8d17a62ee85d10bae08246178b970c9e1ba41538385069e25a418f839116b617a448f8afd123a5d5a5adc5d713a6277c5ad4b97863e175c68185e9172d30be153838712d332f46618c2f12d22f7c1768b832cc20db41c185d71b8a32e265ecc2f197a1ab43698c2f0ba22e0c15383850c8a193c6d3896917be0b7c53894631bce023c8e68c7e997b32f461785d12cc22e0c2eb8e71197132f62ec8cbd0bae39a465c4c2f8bb232f42eb8cb9063e30bc7348eaa985f0a9c1c286450c9e277416b8bdf12d3259c4b482a7070a193c3749377072a0d3cbab8b18854f0a9c2eb8cb9185e330c6f983512402589444f4c2f9cce17441538b830c22176465e85d7197233043889393185d37ce1538a71054e18f436990af1be6330a733c5d9054e32f42eb8cb91cce39a63098cc09ccf0a9c2eb8cb91cce330c2e88b831cd239c673881fb185d39a62e885d70bba0822733c2a714e237ce2c18cb29b8b39a461742a7854e370e18f8eae9b4f17642ee82390445277e4ef80430c8a193c1d6919f13bd0a9e153877e98cf1dfc73049df8dd2277a632c0dd2671308670e818f1bd52f463bf86450c7a1ad25e6c0310bba176c03f80fd00452f1619d837e96f3577caad8a0485cf2db42eb8c21063e177410485e917a10ab68df82e6854f174415683510bae50ec1538bc50e022de43088bcd2c4e54525bcc5d1063e5b7c75542a78bae174418f85dd0412399c153943b16f217a4632831f1d56399c2e885d7262e5a9c2b58da498cb175c2ee85d104120c7c322864f13ba3194b50973698cb0c7cba14b79984207ec5b649dd8bb2177449ec23d04450ab6156831f1d210ab615685d116f10ab6af2919118cd0a9e15282a7076e0c7c74a42a7863e193c37485d9054e0ab41a6976304262bb449e828f1c7206046eb493d855a0a9c374864f069a59b4bb182130bb2175c6e1831f179231942f4c1fb1ccd1586ac79104855b17642ee82a5044e0ab473a83bb0352391a156c2a5063e176449e821313ba5d5c1dd8e94854f0a942ec9763127a084c4ee82a72eae0eec7288e830bd20aac6f942a7854a0c7c32786e9069e) (ReplayFast.packedGroup 6 0x209c72c97151c0a4d3c70e8e4d2eb6397c20d83f52ebe0ffc28093c4904f106c37386d30a7613e472694231c8a08cca8392ab1c3912d62de81d889670fd420b87a9000a12cc41384b490731b9c2eb85db0da60fcc418cd0307dd209e32683f50c8a02a425684a5000a175c31e85d90bb62a94553882708e60fbc544843508b61e9c6f24827800a0f94a1547a78c262aa225ac64d0c8a02a425684a501a6175c2ed8e31096a32e470e88c527ea38143d384332cf60fbc26c8453269e209c3dd47a79c0a1b9c36984f91cb2138454e44b581a612b432685d70c7a176c2398dcd07de01bc22d809308661e9c72c88390b9e12c2259c64d07ea191405484ad094a12d42598569154112ce32683f50c8a02a425684a5154212d42b380730c9a0fd432280a9095a129420b80d30c7a17643698aa7155617443a690af14220d4425988310efa46a415394ad016a0b8c1734987847a0b6225ac64d00e60fd432280a9095a129420b80d3130e116c688946d0f6620e425a4d1188a634440c685d70bb60fbc03480651556174405381d71b9934462b98aa0930f0fd420b80d3096220c48d494b101a612c40cb88350f72193432280a9095a12944c3864d0c7a34442398a889a23063468880e31a6f0f940eb4d118152308472c931b112638124c3c18d0c9a175c31e85db08660fbc23989871842396c28f93c51c99261e07196108f5302a400286450c9a261c69b8e311a8a2cb472b80d302fa3814b8a8e590b9e108c68884530a56129472a847d096220c48d494b102b63532295c0d30152191432685d92212440c23c84a7096214ac4188c210f5134465968e570152191432685d70bb60fbc0328429014e129472a85d11a21351671881811b9934de0028d371a89351e02981e09a8b0f949b68d449a2311f46884d458c7a19342eb85db07de11cca7883e58bae176c034806700c2054ca6883e507dd21962b588649a6f02a400286450c9a175c2ec85db01c62cb469b91090852440c25383ef0b7647846a381d89a6f261c00280e3241634da6a1cd451a9a15dc6ac4d378c9a2cb432280a9094a34dc0718d4303c2351e034806707ca53426a2c5830ad635421f2c6e70da60f9427c814b28fa046a6a1c0e3014e1744688cd431a2215dc6864d438aea162c6a84d379a6e2cb471f817d285a384a69bc5d908f24424071847d1c7a05f4a178e1097a71b9c36984f8965b175c2ed84312e69261e05480050c8a19342ec898717a62cb46a180792956129c8848bfb0db6350c65c86e70bb20014322864d015201e4a5584a7221214e407194cf0ba2351468481531a8e34dc15395b50ef5351e36d8cb90dce14e4a6785d101c6385c76781891d6a5b54ada8e8d0152191432785d91d7a0b6c1578c010aee2ff269bc7571a6e00126a2c6450c9a02a42538d3f0aee35226a1c0050c9a1b9c2eb863d0bb61b4caff94d107de13e4a7684729a6f0a9c36d86e70bb2442429c8d4b1a5b46dc2d74bfb97f63b5423e8ece9a1338b468485070a123892684cecd0a1e38aa596cbd3130e02a400286450c9a396c7028467094e395c23f85d9221238142338e571cb6061c2e58b2d1b9932e60208cb8965b1b6c3738b2d131e14e465cc1030589119e2eb85db08620fbc2338cb897a7261c00286e70bae176c3698bd3086253441f784f908ce330c0d5938e97a7261c0028bd3035634248ae94d09a1306ac37385d70bb61b4c68483ef09f2193431e81531a59342637386d31a0710cc27c4bd3930e00dc002864d0bae18f42ed8e051cae034c5e9843323c24b4c1f790f71caa387422984732aba062423e813d1c9e027c7248d03106a12ca681c0290bae17743cb82290462081c7224827904e12ca5e9c98701520014322864d0dce175c3698bd3094a13e49eb4bd39cae39644c38bd3000a1b6c37385d70bb2442472a847d1a060b1408185351c3a142c6a18d451a12397c3098d469a131b9c2eb85db0da613e4a4f4d03930e330e7028cb9830e37324c3c005130e330c6818d0919712f4e72b8e59015219143268041008a2f4c70e84a523863952684c64d0bae18f42ed814b035634241f78d2da1ba11ca684c14b03564a42681d6891cb5330e6618b031cb5330e6178cb9a1ca3932617c14b035647024c3c58d01fa001436d86450c9a1b9c61793f500f20114901911b295605d42508bfb2296261c4c585a5054d30be0028c2f2e2a17646619109197212045818e5499871634b8a80a90db6191432686e70bb212ac88188930a6532f60d281d899731634a6d8cb9165b163436d86450bb217746a085af1aaa35342d382a7165a1decafc81a917fe089c64182131c8d32e62e48b031cb130be2c6864d000a5c5405486450c7a1764253847322122fec61785c90b963b4a617cd0f0aea35325fdc47f09023b2a048d33b01212f4e36d86e70082011429a4bd197425ad45ce4925862624924d3c03f255904760a7947e800b3b2408e89a70c9a18f43be800508da25a2002c00517a6383a4b4d32d17a225a25e9cb031ca52a4e2eb85d915252f462b585751a6d25a69968adf0ace2a6208ec2a71ca604740028e0f0062193c374814b230e076c0f081b5036e0194031805101d237d475b9153069e0b5474282af12d12f3656a857f151d2efe2c085831a59269e729863d023a0014707864d0296461c0f08e3b01c6)) (q (ReplayFast.packedGroup 6 0x2aea1780978bae176c03284aa812703dc87d4071816a02ac0028deb00e25d247264071838e1ac421894d101c22cb42a486e70da65d1c0388e0509f2119c04b4071965a373472480d50c9e18f42a4829d2e8e397c2ec84b31caa106c01e85d70bb610c41f7845301c2391411980352e2a1f5472c8e311c9a0604038814d2142024c874813f0f46391cbaf8e1d0fba079410b8bb5054a1574a848e5a838f16bc0e394251c99071e72f8e57084a38140e38dcd01ae16bc0fe81411c9a5b4c72c41fd8a9239140a38e4703ca00ec72f8233005600d42eb85db0f261e843db82151c62524c0fe9344842b051c72380df007e17742ed807f2886008c70e80f108ee0c4c04a8e5083fb136422983f2838f3814322863d038e05047268e592da61ada0e3c03f0bb6177401a80770046395c72f85491c8a08cc25b80d91c92071c1638115288a393208ace511c8a051c72381e501e201dc06d8e050dce193c3748e1d021a0c4cb6a82151c9e0d1c3da87d3060a07f408a8361184d071e0a38e47007e176c2ee803500ee008c06d8e051c8a1b9c374941f0186071c70e810d2daa51947278e51060a06241898a40838f191432685d9038e04bcae244b7a90a397c2a48e45046600ac72b84250f4e1e5c41a8453096e3934b6985ae896f109472c85cf096d1e9e37385d70da600f401c8e551c3a10a49eb973309f116be322863d0d6d1526a118e4c816b02ac05a8e60812f5c542eb85db07de114ca6884d91b9a00d42a487bb0f4a025c06a8e492da639322a4ce05007e193c31e85d9269e3874726973302925004874975f1439092612491008a57572c72644ab87de193431e923e87ff17742ed803f00ee0ffa05ac005016a054ca7884aa8967123c88444abae2a20e401a864d0c7a12ac23943ff87fe008a255c0e302a617742ed8e01007e01dc01181d907ff1b9c37481ad034e043205ac005016a176c2eb949f0dce1b4c259843507fd02d605a84ab000912ce58184f8895710c407594d10dce1b4c9b243ff8c8a18f425940b58c8a18f435940ab800a1ea405a80ab000a0ffca1994d087ff001432685d70c7a176c1ff84ab029650cc1f7942b08e512ceba886b889571b9c36984f90c9a18f42eb85db08660fbc9ac84728833230446c8b7111790ffe58180eb0dce1b4c90584f882cf11e42ce9598816f11e42ce85ae8157176423c9109006a1b6c37385d70bb6395423e84811cae396c2188b2d29a20fbc6e684d908a6009c06794bb0f461ee442380ab2e2a396420c80b71c3a14d42859507027e2b1411485490c2e306c72f40b78152010407d91df037a4aaa055c4d90dce1b4c70284f9269e38740a480aa816b1ea400280b5016e39540b385d70bb610a41f7845327ae176488480450152191432686e70da6395c25391e11cb2108c12084f927ea173c2958e308483193431e847282cf175c2ed8e5508520fbc22993d70bb2442437386d3165a12346e68e5b267a06740c68e1d2e664aac27c40b7800a175c2ed80b7086203ac59683ef08a6059c6ee8cb92679059e2eb85db08620fbc2ec84b9221102de054800502ce193432280a9094a175c00280b7086a176431080a90c8a193c123823d1d0e39e416c82ab145902de05486450c9a175c2ec8167094a02dc76841678c8a19342ec9109094e440c2dd85d70bb610a41f7863d147e34da05ac7a901520014322864d0bae17641fa84b307fe1eac05a84a51db202de55387a7154902d637385d70bb61b4c21880eb29a20fbc22980b5267a063405b961109f102de0a580b50bae176c21883ef08a64cf40c691c0816b2cb407580370152379420d80b71ba6034411a80b502ce051465e41678862534426c8b2d1b92059c6e3813d22e9059e5968dc908620fd4322864d2e2a3784a0a850b153e30bc25540b581a210c4a6884d9165a00d46e580b51b92063ca3587ad0f721f1454440b59b9601cc06880eb109205146eb90e9048237446e782ab03ca02d487587df0f6102de5968de50862534426c80a9006a340c6e58073130e02dc02480b30f5a1ee43e28a891b9201044398dd6816f2cb40758035016e0a94b9f8dd10bf20ac46ec93fb1b96261c03980a90db61b9c37486e10bb21b4c6e481671bc606dc47e918f0296486a0b3c55d0a1e059a681cb2d07ea1b6c322864d0dce34440d281ab1b9214e42558de30a1e2a7a05bc43129a2136459680a9006a372c4c38073016e1eb43dc87c51512372402091df01e203ec08b8dc6930f03ac0ca818f1bb24fec6e447ab87ea1eac06780d1130e2cb43578dd29973063469b4987886a02a4322864d130d1eae2eb85db086a0fbc22983f50152191432687ab031a4cf465c8987894a377c1f288c51066091c11e89871d120aac73d4cb9965a1aac6f34a89a69e03dc6e394571a051eae1fa80a9151232e43d5806f130e34460758d368f5702a41fa8cb91512175c2ed843507de114c2ec80b50f561e84049898701d6077c03386209a075c546f04987886a1914326864f094a377c46283e5145a261c4194cb9886a5d42544c435054a59fc5448e7b05565d447444a8995120a94b3f8e7301d64362544c0eb05561abc86c8e8087ff175c2ed8e5708622cb4a6883ef1b9a114c013806f019e024c99e87a30f3e06348d480b5054a0ffcb3f8e470556209e3578e4887ff1ee440d84d91cbe) (q (ReplayFast.packedGroup 6 0x33eca90804914fd02de0268a8715061c3c37788a710b21cc205ac59314f5011e541804d150e290c37780b514fe174c05b8a850e0e011c53b40b7809a012454340b594fa1c143848a850af629da056ca83015a29f40268a870b3a1bbc3878a2525f102b65418a7d2d4a29dc3838a85012b15a453d404d809a29dc5418707150a1bbc52183690e1229fc32d87471136216404a951514b5025653e804d14ee2a0c04a854114f21c1c5428a430e1229fc37783690cb61d1c44d8859247a33ec3fe868b0da21844395860b041a02b44f7951114b60e148ed40ad809a29dc3838a8514861c2453f86ef06d2196c3a3889f0f1e57f452d4095809a29dc3838a851506290c3848a7f0dde0da432d874711362164afa8a5a809b29f4025c56514f5011e39c84c5008d012652183690e1e1bbc36894e1240233ec44d87fd10b21cc430891d1041a476452d40478a7e583c52d4007808e001c70e80cd03c201a40fe4047800e013400283d90c9a18f402380071c3a033490580071c5e38740268049019a00141ec86e70da638ac20d84f509be151c0558e250ba2207ca6684531c36358458194591c05011e71380d3008e37a2003c04d012a02b440f8453019a436c00b94cd0096001c024800507b21b9c369920b09ea106c9c085471c723a64a2c8e0a815b001c066920b000a0f6436986e709ea1744055d4ef297e532a04ac007009a025400283d90c9a1b9c31e86d308da13f497b85d10b090256003804d019a00141ec864d0c7a506c9c54077868e05d2025c007019a4dca003c04d000a0f64326863d000e395c0698deb008f11b4a424007812a38c407b80770e8a013406686e70dd2001c0098017021a436c0238e4901a237ac055804b08720924726404b800a0f64bac804a815712cc1498e4f030602ac2489337283e07245cb40ab9caa1b6c3738e5b0a72143c9a8404b8bae012c2c1808d8aee365a025c5d7159e15a456c4047802e38c400283d90c9e1ba42eb85dd05161abc04f97591c9e0d340c19468800f38c4026802f019a175c2ee808d1bd603440398e4905161abc7228da7000e01142a3842b083605cc7264007800a39541e58e5f008e012c0168e472ebe0794003878310521f6ca3380ad042d0256026800507b2175c2ec85dd012a395c05582c5011a010c0228deb01a2392414586af2eb25d7c4e640ab812a395c02685d70bba03f405a8deb01a2392414580aa816b001402680951cae03f470284e507b21b4c37384fd01e203349a0845300ee012436d84b32a02395472d85390f7e143c2bb8d5c8157001470284e507b21b4c37384fd0bae5b543578e4f2eb2062455a4095809a012402580cd0bae177404a4077809a012402580cd0bae177403b80ab1cae025606980d91bd6392404687d50516025408a40ab809a033403b94cd0ba200141ec86e70bae1b4c05580fd1c0a13f42728d7f157606247278293016d02ae2ec82c5011a010c02289db1bd65d7c068882680ef013400283d90bae18f42ee86d300ee02d40468deb01a2392414586af2eb202ac358874c81571abc7188c210bae2d6405581cd091a11da05ac04d00ee005c06690db0ba202d42a4800507b202de2959758816b175c5728da30ad636c203bce31009a033400286e70c9e1ba42eb85dd1cae034c06c8deb1c9201dc0a3808d28c60a2c57e8e47021a17447228e4f069a02dc26c83df1cbe02d47288313065631ca05bc8211c9902ae7188c210bae17642ee8b591b82072c161975e811b00bc2ee85db134d013616380d50bd21e9c20d854701563a1c70f80d51d16142c00283cb019e37bc72480cd0db6191404687d5029638d40ec80f7031a06d40d9804d016e3a32046c0d5019e37bc72480cd000a0f6437386d309f63824b4c8aaf02f2023471a83dd034e11e491640ab8f4e17a420d8547000a0f642eb85d90d5e02ac6d386c31c3a396472f975f1caa142c6c99423282d02ae3d385e9058e033c0558e4d1b4e1abc20d854726662c0c25540ab9c9a17e46d38df116b602aa20dc6db0dce106c29a45f99b4e1abc369800507b21b9c034814b282a13ec99985470956388475085f90f2e37fc6fb850b1ac117e6373800507b21b4c27d8ea10f2e3aac2eb8d610bf2342409281b5166d1e5e00285d71c0e138cb528e191c0617846ca44ab8dce00141ec86d309f6175c2ec84ab1c0e1ea473f87971db912ae2eb85d9191a323c2558eaa8f53001427196a51c06326a3d3c5e9058e035406780d7019a395c6fc8e891d36051c73d8ed31c4e1b6c32286e70c9e1ba40a8975503be3ae40da81a706263b54299877b069e1424635838d054d17a616385e901ae395c06a8a391d111e5e2f08cb48bd3033490585e88bf300141ec94088bd30b1c06a8e490d6239822d7c00507b212de326863d08e9106e2159414816f1dec05b82a6858f373406681e102a2375a05ac24700ee00bc36d86e70bb2176c16380c3016a0724a4e90e3029e14ca026c049009a106a259c48f08ed12ae00283d91cde17e473244778bb2176ca6c441b883604a2233c3cb07f1106e3e3882507f10fce06f809486c3037ca7f421595262a5a0fec0671835071e6ba86131ae505360d18c46816b1914326941f0186072425040ab9ce617a474a409781ba0782038ca6316e229e2002c00500e202ac04b81e10dce1b4c03481532eb9) (ReplayFast.packedGroup 6 0x49a444f878f113621641b6870f2a3a00cc01a89610cce17cc271c6110e611376430860886eb0dd4458417383fe197427185e702e61374304c1ff121e244c2b2956a8bcf07fc26e85e70c122184485460982ee2dc426d895c8bcf218448344e389ba218448d44dd8bce254c2f389e103fe2684138805b00ba0d9419383830dea05dc39c8031006a3a3c8348f7d12ca138c26e960e8bcf179c304805d00b618e419381fb03fe00c40178033006a40bc7b88f0309ca061c46346fb83fe19764cf89b30ae2235a31cc951128607fc4a381770e1e00bc01a893f072654d44a28683224e5b34453460983ca179c4c0894d03ca07fc4cd805b00ba0c9c0f28031005e00cc01a88d302263bac7b88f8b04e63ddc358846e8bcf179c30485792ad518260f281ff00b600bc019803500ba266c4a3832310c2243c0fd8f0308ba40ba2f3c1ff1342278437a81770e1e1ce402d8031005e00d402e896512a60c8c2f38f151dd6375426e84e327c1179e0ff89a100ba016c1918953006200d422e91d71f010f3622c908483ff07fc1e6894300ba016c191860900b601640198861121a07840fd8fda83ff016c02c802f00ba07fc43088cb12260c940f0808f1de907fe304865d03fe1bcc0bb870f0ba60f3439c8009001e11042b386fb0a76179c0fe8451131a1a0c97c85731152229c4e1868f0cd218e442c873f049a1cbc32b86130bb226f22f3c05b00be18240ff85670df6156429d865d0de605dc387872b0e5e222c8e285e710c224540fd894a8e57184430992cd13791bee018803509ed1bbe383920c83ff0f341ed898303fe15fc4f046098c1215244dc46098a920f344c0857f03fe27422fcc59d25f10f360bb875703fe1dfc0ff8033216e016c01a805d0bf20f344e88325239d0f360bb85b50e1e00cc85b802f006a1bc41e689b90cb62184a9a86fb122a26342d4868306da4f9a1e6c1770b6a1bc43878033216e18242b488610df60f3448b899106da167437746fb8cb605dc43081fd1312244c1b686ef8d061af2304c02f006a54d22dac1ff0b6917e60bb81ff10c216d401780352a6a07fc01990b70bf20f34304898d122a1a0c4a581fd06e64f9a304c033216e07fc01780352a6a17e4378870f00621824397853b09ed182601780352a6a220c84e856903fa4be44c445f99386274448d89930b3a4be445491c52596254a2dac3db13c215a44d941ff80b600c401a805f0e0e16d20bbc1ff02ee17e438389e5136a15a44e345f983fe17a602d8031006a017c2dac4f7272213f22a4c033006a1c2433385f48967174c8d54177896616d40bb805b006200d402f854911ea15a447c44b38e0e05dc02d8031006a017c25988f52bee0ecc2ac84fb0dba217a259c70703ca05dc01880350bd223fc47d84b30ba61bcc47685f90bf7133c27e45f991f223cc2a084c92c1623aa2f4c05b006200d402f85488b6b05dc02d8031006a017c4808549abee156427b4547832e063c7d1453f9e96064c797452b9fb60c147f64177831a12cc02d80590016002402e817702620c940ef816d2b15145e37584fc82ef00c401a84f700b6017c0bb84fd0a2e15620bbc00b031a00c401a84f70f2a47dc259805b00be1c1c0bb855889d30d64b5e4177831a0164018802f001600242dc8177018a0dfc467921d240a063c7dd81891ec512ce34c805b00b200c4004803500ba017c13383af09ee12cc89d92b90ab216e428d80c523020b6c356860921a912ce018803509571b4436e84fc88733ef43b68fc4858f3ef49758f98858b166c9e341ff858e07fc16243df9f16139483e41ff858e07fc005800902e907fe163805b001e017c0ff83df133e25b42ad8999095623c4afb83b326d626548c985bf0a8226742068439130912ae02d8059031a265c0af81df1f8d0f7e1ef83db03460f7e02d805f0ab60f7a21cc3f721310f7e1ef854300b60174192908a87bf15944d941ff858e07fc1ef897110c21df448c89e10df6079c4b143df858e07fc3be94f50af625946088972865725bc0f28972845725840f2896483ff016c005805d03fe0ecc3b68325026223c402d805903be562a0ffc96d054a25744cf805b006200bc019805d0e2a0bf41c383251e2640b47bf8fd50efa26841ac96330de2549c0a081e70ff622149a283150f7a08ac0ff42c7858e0cac970877d08710cae1d7826707be1df4195443988720cae430832b08ef0e0c8af432b84ce0ebc1ef869900160024006805d00be1d9419582df05b6088ca0786a90d5a3a8c30490f52c6205ba21cc3af04ce2184aec417386f205ca1efc69900b6016402e805f23261de486a832b05bd0f3632d8663122d0cae00592ec858f268c47189e2858b259c4d189e3182225d2048c06f019e0244b6b42c38de617ea145c5d310da1f8413b41fd83fa26bc2ce8988849325f42c98978842f25544a58593129107f62c985a91319079638295b083b3044c7b1417384ba19dca1b4147808600fc32a864905bd045608a85ad0b6a262a08ac8ef0b5223da06ac429079903360b483012a9902de0ca944a816b018c033941321b502b61cc838b17d9013639f874306fd012e27484f10dd90126ab58ab2808f29f40268a87016a29f40238a850e0e012c53b4047815a29d453e804d0e8a011c05b86110afe29cc3bf8544808f01345438a83008e29e40568a752306)))) (q (q (ReplayFast.packedGroup 6 0x12542ac85f3006200d427b899a892b1bf41b486110af61a2c24a9631096a17ce2a4879712ba35f44ce44b592de2584a2e927b2d5d12562bd817300b601640178009006a030c0ef84950f2e23ec1ca8ff11ffa3bd48bc8f410d5602bc40e8ff4892b1844019803500ba017c31085490bea1b544ce88f1262a0e541fa8ffd1fde1db45a9422b83ca05cc0198035127212544e886670f2e17cc4ec86111afa08aa24ac1e513c21bdc02e805b064e05cc49c860b092a25cca2e880710b2079491e89d90abe1844a8a8964892b07940b989390bfa246c336802f006600d4130829d092a1ab4a058ffa892b07940b989390bfa246c336868b00b60164004800d00ba017c10f8965208627642ec8723254a49ac8c990ef092a43d41d88993096a43e4480460b83ca00c401780331ee23c0c0c388dc8bfb05cc019827105c607ecb9e902486e3150484541e583ca1fd43be83708bd353d44df45b5870e200a2afc173001a017422ac21f2b510cae3a6867706f5079622a837102e60034007805f03ca1a4439192a50efa217c9f683b5227a16f420441e588aa017402d832706a20dc40f2874500be1884334877d0d161ad417085b50abe0cac4b8894112ae33ec3098d7c8abf157c7df893e8b6b017c0f2805d0c4205cc4998937126a184c847455f870e47248f6455b84b2222222ac3710efa016c02c81e102e60de4b9e805d064e07943a2802f006600d402f84550c42423c7f18fdb1dea3fc413985e10abd115602e8173001a087c1bc973d00b60c9c1b881e5001e1a44391926b254a182c30886690d7251d4018803509ee05ccb2b892b1336251c3f2890e86ef1c0495d4375a0e20c147c4437183fa239402d805903c200c4017805d064e510219ac21315b90a2e36893a084f7197c145424d82f23f42124c3051e2107fe17c933483fb07f4124805b00b2017402f81ff06d622ea0ffc1ff072e0924126870f2c2a0b8c85d424d92a207f6124827102e65cf40ff82e3072e093c34281fd0e7200cc1b29659049a1c5c4f0873f03ca19a44e789d70cbe18cc0fd85d90d120a2c4b89027205210f419c8656849b07fc124965903fa585445487e72a6627840f289ce849307fc0fe824904f619a412683712b4250dc170826112e2250438783972c2a22b43c7833507810dc612481fd03fe09ec0188035120e24643879615114e2164851853b122a5a942a0890f0dde2442126c1ff049a241c48c82f90e1e4cd41ae88b0849b0924ad0824d05c23efc0ff427b9236568433682e1286e09844a98fbf12e509260fe824912362784336835103fe07f401780330e1e09ec4b98261053a0e5cb0a82e1217509ee387835103fe07f499a82f912a509261a8805b00be09ec1bc82490e9217a42ad837106ea22e44a5857d128d0dd60ff82f9266a1c3c32e437180ba016c1938031006a3e144b6424986f20d440ff824905c20dc44b8870f072e42ecb24437183fe1a1412c88a1049a0be499a870f12c509360ff82590d0a0dd2124c66903fe1a140178033053a474c126861106e209241bac8b912a21c3ca638948849307fc01882f9266a1c3c46b824928163dba124c11304910dc60ff81fd12e20cac38786f327721cc213dc91903fe0e5c1a8870f042f47ccb0a41ff82e6016c02c805d00be22dc498856b125d07f60fe86610c7205cc0ff85b5042e177c2a487a7133e24ac48783730e1e1a1492d83a712b9085e0ff81fd02e6085c4908905126607ec0b9890512421d140178033116a0e0c1b8421783fe085c48b890706ea480444a909d2292242210bc639042e1e9c85a8895213a45244b0421780b6016402e805f06ee093c34281fd0e72016c02c805d00be4804429889d238a085c0478455215a22ea10bd201112a42748a4889d0fce07f4127866104f607ec49f41ff83fa198431c81ff042e16d42fe83590eb517f633685fd06a250dc1308369128117f631c85b5042e1a140ff81fd0cc2496c387871b12c516d637c86fd0f4d085e0fe81730ae624ba0ffc17323e907f631c817303fa1bec0ff8927128624341cb89770a92260432d8173124e1a140178033251225ac130829d06d20b848da895883ff16d40ff839702e6085a0ffc6fb02e600cc01a87950cb607fc495899b0be61e0c308899d228622a443385fd12b907fe02d805900ba017c2a481ff13751e563ca894b0ad225223cac02f00661bf43d48795114a1e2c3a383512b4a4c123d4c70f049116d648985691229085e45a8583126107f631c817303fa24ac4a3868506e60b8c8da895c83fb1d5c0b9854903fa24844a6868506da0e5c10b9701240107f62a481730dfa0dcc0fe893324d207ec44d87f3265e248a0fed0b5112a42748a481fc849316d44cf41fd86e6198c0b981fd1306249c342824927cd07f685a8895213a00bc01a95350b6a256c0fe92f88f4f251c2a4894c8f2f199c3c1479582e600bc01a9649224e249c341953512511e0e01980352acd1cae10991d88df719ac336890c8c7315bc2c488ca8bcf0bdc259455f9236079448b44dda1761d7a19ac367117d07fe2c188d282ef0b84891417383fe05cc37d86f109ba179c0bb895d128e42d41b981fb05ee157a0bbc17702e615bc4af41778df6179c0b981770e721c3c26e85d3066a15bc4a44335a16a0dcc17b83348c13199c2f945e782ee05cc37d84dd0de2) (ReplayFast.packedGroup 6 0x20bc1fb849490bb164c455885d25b615ac53648538e7e1a24334865690930574556482b8976504228ad0bd2915028ea3780a286230c4428a406b8eca5702010c225044e01ac010840a89071c741fb867f0b46110c264882b0905211e4b487831b390026004919c907300244ef483580125d5a1ffc00907fd20a60048d9a8d970024365482780125b72412c009256120860049560903b00244244819801249ca401c00924e11fb600492f08fcb002486244d5801213521eac00907a91f7e00491968fbb00248a247db801244d23ecc00922991f56004912e80470024011406d801201b23e9c29f04c609840b647bf8d16579a3decbdb074e0e8c63847bb8dce42cc00246098c12220a3dcc7412cbd1ec600486e506020bfc13092b08f5751243a747a99e9a066c7d244b188fe172c0ce84b12152522a377c66d0ddd009621180248f4f1bccb90479783465c5a3cac715062d198634686608c73194c31c41f98b7607e212dc74304b51e0e2b58bbe82cf1d5c0b3475b8726247a305c6491381144e2d3851288cf1c14305425381c2094a20ac41508cd132e1b69516888b132c22247358bb634d237dc0cf2dad1be633593be8ddf1a3c95f46c78dee583a357c0852161198622395e28cbb19acb3946398c864922319d4d10fb118a639393cc8c1f5a94b64460bab564b52304c6f7274d17f637b92c68be700b492545ed833a04f4079850f0006500a012c5cd00490f361b783cc861b1e2c40282f9271218ac19641638ce61c241f590b703ee08041868163013700241f584d3229a44d404d84748bbf1c6431441df8cea43b208ac1df022a177c4bd85811199177e0ef81150ace15ac46141df822a26c44bf857511a104568bd85c70bbe04542f9898f0bda014c02881de8be70454029805103be17cc2f6898a8be704542f6856b118917b6022803f20323d2c23e90148bd3173c80c45df939226dc2b588e8886b10d41f586208af70bb4a31455f8a8a478c12384b90d1a111c2508faf085e306a2a4c54523c6091c25c866b0d1a111cacd846d01ca0f64002913f2b0a0bca260c49f0932195a25ac4b52d4a0f6c29e8b3e896b2cd4598854116711256341859d0992110c28885cf0905031690c80c9018a1304040868f2839115623c81672b3216445a6441f8aba060422d8a8e881b25a456643df81be491406284470581012e02592fe879b0da41b68a0880071ebc41280b300060fe21b8d4ab09ed094e24780c4845713bc0a792e484430fdc99441fd81821a6c1d6924683f3002434d8727080e183ca9f8dbb043a451426a812f0a7107969be936908de0a742f694f882e7052428c8558825321643fe87152d5e0c54308959c80bf0024372919722d101761aa936104a5016e17b837680b3006c00f8174806b04fc09440338cee0a6414f81eb040d00c67a08fdd05563f8a017cff51e8211f47f94025828214240ce83d3108a21da007d1ed2316429a006c65508e1002e7ab82ab208100260048951001600240f28953005e00d401886af001a19842378942801b0024012894103ca254c1ac86f1001a003c9074031804a0794018837f2b4100c60048173124200944a0838903ca254c3789179120d00960f2800912a61bc40068025001f226c42c800e804b00240f2895324d2241c3368261286e0d4490088b90b121e9a005c1fd0012255434581e512a600bc019800b129a1be401288850f164804934835106b2241ca1f95a5128219b4877402583ca00244a989510016253437c800d001f545449f400d801225440048611001625340fe895502e6003402e861308aa253a004c1e503fa05cc02d805900ba017c1938009127627941b480250c22002c4ea85fd2402247444a866d218e51744ba800f05c2576c40c402583fa278c01889d30f2e0094005403183ca07f44f283690dfa480444d88592a2a259a012c1fd03ca00c401a805d00be18842a489a30efe0f7a007c02f006647fa005c033006a1822004c033006a002c304805d00b60c9c11580090016157c4eb800d02e6088449b89cf2086258a005c05d00b60c9c11580090c22003c00589ce801f05cc49b879713ae35f44b1400b82e6002449b836900ba017c2ef85fd0c422464900866d02e624dc0178033112a227c863878f28ba25c4130829d05c21ab41df8385232500261b486fd00ba017c00585df0cb6480444e889b113e47143f988590f1e003c30886210e624b2ca9e85e50e6a1b1c38981f9083e0c240a083710d560f0c1e4838526f200242de89a90ad22692004c17300b6016401280090186077c7a09225006e0abc3f64371a402227c3c79193070a0f0a007c00b06d2480444d8859247a2254863805b00b2003c0ef91ca801f1a2c0b9805b00be157c4de893528ba2a04b188559135a502c2a08ff6801700cc01a83cd0c120f341b4868b02e6016c006800f00ba017c4dc83710016157c11089cb0e2212542068559135615048229088892b05cc499963112de25841c49678801705cc499805b00b2002c00480c303be23ec1ca8fef0eda04c4ac6437182e624cc02c800906e246f443a849486e326e402d805f0ab20dc44d54495818e264492988fa879b016c02c805d00be0f342f4854913750f361e681730af61254499854912550f3601780350cd6199c35186a5130241f41e68f1a892b18442bd805b00be)) (q (ReplayFast.packedGroup 6 0xe024d4c845135126d68048f9f03223f024d9c447234d25661c0898c801b190c006441f92b207320bfc17f083e062e0c1818b1de126be5948577164905fe0bf818b1df526b61ab836f06d62e5220fcfbb200a107c77b49ab8c7a19342364939879a28841b28a5687af1f6c49c83d692974e34462894a935325a45e68acc934f193c4ee49958e82042c4ca95b28bc31ba437385e0934b4d5c14d84a704ba51924d1c7130e2a1c4464c49458d321dac34b9636845308a4812823320a505ee4a2817b2c3e3d8a422c783108926862b389f0933f393c0c18e3082ab055498c8558933b27c44fc856713f5246e8f0891a933727e44fd8569140526660858997867659d2148c2830522195a4cac3b102dd05fe77b817f2002107c7dd4993a98a02824c8c6412541263e31d9668931b26340c4818b1dd1263677b81871ed1262e216840e9313053c9194987a6f21a64b3e460788d612aa118c28708d608c201ec7412b52582401e8606930b19e423949838106032a4c0d48703a525f63ad8b0f071a2c62005c00b209d25ee7d59067062640fa14ac295297125e632095cc92ef1c1c27e43d780461f641eb49758ad215fc695452b8a563d9a4b9c149290d0c168198f83060a41aa4b8c66f1f9125be1a186ec92db04a4403496b885a46ea3ddc6d30f7525861898fdc92bb50e42df941e8a2f1b5c28b49438c865c722f0c10d0fa910862ed91e4881306447dd4037807200da01dc03900750b1e9bc8699247508d616389431e6e066c7c8422d845a2582118c3d9000a0a4c14b82870be251dc32b422d81b22572114c235046240dc027c22927b608b201ec3d1081100ae01585e10842013a01dc03d00763e9a01bc03b006e3cc23d4c7a9201d25364a6853484cb099412e820292cf010c036401589fa22dc00a806c92cb1f7486440cf819e035c0698ee0819f3bec0678f4692c73f1c7a6818f1f491bee1c786fa92c34c8479f8f5092bf06bc29c495d81a23d1a4adc72721ad2566afc80c692af0aa41578f28921306ec8a748e78cd6239a47ec5990b1e2b5a1d3c3a71212398a47dc8fd11f5255643b92f3269d254e21694a892a305242ac49098e7e1d043bf43a78e821cfc3bf83a6909328e435b43a790920e9a47bc6e30db205140a985329093172c76f47898b2a5c621d3ced710921e2447b81a71c8206b40d98ebb1dae1d043289165074e24241c38ca902ba29c2484ced7074e38a43a086e30e8631d448483132d4639f494a8e9c874f1d0c2c9895118da0e9c5f24951873e0e8c5eb48f79dae194432384a7109321242c8859d0e8232a43a18cf700ea36a2424ced70e8621242c98cd11a9d21263c487410e86354c66a88f71092390247bc741190e1d0c66a81a9070e3aea3c4ced70e821b8c36c86510c8e23dc4a885331c52054ca4684a71bf6059c0ce878892a3051409881031c82523476b87410ca2191c2538dfb02ce065c3c4c455165d11f63a085c4882b1db43bf422f88fa52c43c4841482ff3bfc7e2817f200908b61178235045a411a117d03b045e414a4a7d049045a41524a6c1bd0a5d08e611c821e92974a9c0114949aad6359c2d68b34928f28345218355141105ee0bd817f1dd125168f48f6892870b1c0ca81911e5d151e4a1853f8a8e14fa4a1cf371f2206747e245ed882e11ec2f644e589ca11740c38a8a8eeb1dd40db877692833d4c23e905c849b0934787493f8b262afa49dc0e71b7924e61f08022926f0a941da49358ad22992499c67f27450e862b38a2a873b24cc1d0839d144d24ce4f4839b13d924c60c58f00925f05f47b7492b8e46217a494c5410d8d249e41c825a92471f6c8944921a7a61a5c36d913e80bf1ba402f491f8ad6159ca5d491d81fa4bba004c03f0011152e0f58202812703dc21180932d4a152a48dc64d0c8a12921fdc47d295a1e241fd45df85f20d4c37e85de83e307c411149199e8e3f7c1558fe6922f18f43a6490f96f22c8247fc757121e23fa48ac069023622da47fc8ff1761244e56085a51599244660585a5181d243e48785930b322e9a487cbbb0b1e2eba486c01d0235240617c890092170e6c1d18c7e921333ac2c78cf6920f24144fd96931639241648293f714f924160ac815f1599213647b884d16ae36442d38d9e92030bdc6374185830a3db247fc5a5175123f647e85930b32312a47ecc530b4a313247dcc6318b2163c628484d91f621345a148fb8b5a598a47cc3a71451218e1bb8863215923de47b85a10b3616546c348f791ee2d342c78b4091ef16642c98b3a91eb23d48d18d0091eb58e41d1839f17b123ce86981f491e31c6c18a48ef9a9623ba0b3c1670b26168459548ef9a5a46e46cf48ed859e486432b48d391a62ef21aec367236907fe1ae81fe91d71844b7148e5a29e3eca46ec1db1f79235e9b092de91a7234c5d9432d85f20d4c19648d38ad6286a467c6ed09ea232e1ec8004918f428c93d92de918b0c040b483488deb1bd4a5948c3830a3bd245fc2f9096522e630d94a4916f48a427c48b584be534a458c25d2d812286334868b0efa1aca444d46f296d211e0679434908b25a46948453081a162c423454b827e152c422803490e70e4c8f9970490db1c3c2c9875886bf0d349c186e906022092048c19501210c361af830c90c315f4ab5485d821e13e22a9c14f09de154a24ac85d1082) (q (ReplayFast.packedGroup 6 0x36426f3c53d158d37866f08ab89bc7150c6f0c541155d377e0738ddf103d287e3078d6c942b287c2a08a1480674fa40194ddfa4de11a26eecfc503223e8a48ccdd11232173c7a482ab1fc1376e22193969bb3142c0014dd78dba13d245fc39d117d37562e78efa80e301c456348bf917e28a26e8cdd11fcd374e38c871b14c537462e78fe89b9f039c9a04dcda016173c804454b8a960b62367c6cf274934c6ba593fe997b195ca37971e90772a1465e8aee8fc3190c16c46378e1e20ec398463189925a046af42778b4a132431891eb0fc2229489b85630c6e11046988c3f06ca09da6e5cced0aea33226e4c3672dd1369e2b28a4c917f0e5c1ca8a0489b7312c26d8d828bd31cf445f426fa64e5b820f5d0d703d60b5413744bf9b4e17a225ec4bf097a01b26e3c0692aa1028e34f80a29b8b3fbc1de8fe29b83407c2e7901a9b73173c7fb45e98bd240726c2cd852041369e2e485cb202d028e35380e70145368e3a182610cda1ec41af81c324f1366e2c6954b11dd365634f84688a9315244d44d93a006173c8004d858b92407a6bfcd9f0aee2b826b0c6311129354e3bf90069aa30dbc1ac8a7c8bbf2b045278a7d0bbe2b826a7d3e51a0130be6178cfe98e31a7c6384d4b8cda451a6a4c6410c921ae24afc5bd12be1dea015c005005617cc7364d45a8c6029440f807d094d34deb4194cd143534d66768075193d34b6654807519ed3456b238ae09a230a1c9ff84610cad3426522856714992a5e54b856715a5340e6808075196533ae12e868f05b20a7435b81e919a352846684cd5a90a01e45a049d393a62b4a668d1072d22435a667c4690d71031699b80c508dd32f6b848af2985f30bc6df4cb9976215d45ce4cb59a7215d46cf4217872e085a64ccb711625323e5708c8d94ce2dc453e4a73991a0aa653982a9055e3b8a539ca731dcd32364ab817917f32fe415482af1e712fe679e82ab1f95255e4ab8f7505563cb2485cbf91216333a4a1c69f2add0236900808c88eb19ac32a826d128611d425f90da990f11cc34f865680bb0e2c02e4c7f8e1e0e3417c96ad2145031607080c498e31a9c32b4c6b887610dc35b4c5f85aa086e347821d043648ea628c43b086e1aea418c433106130be5b88cb0883f1d04b149221083d309e8c694d4984b0e648064c2185fe306e180833d1049300e345963097e7074c19d81cc97b74da435b4bd78cd6593a406c389253d0b36166864110190b0690982c087e311cc22483f0859315342a7947a857f0afc1648656979b065c7a24bbf951e2ffa5decf5d05520abc7a74aad8f8a21da1fdc41707f509361268f7a94eb2ab45548a7516e2297a5d9d463299a0752001c87700061f1a168d439266e0b448a04b59972e2d625d7c10325dd2e5e5cb8ae10b5a2b325cbc5950b422b5a5b7c3db03462cd2597ca01140a27bc5b889ec93b308d4248848f28c11156372804a82cf1154acc8167165d1ec637487b085871c4416146ef80321bba484c90925451b9636b86e4905705a44ec42cd8d1a20aa040c0810599246e48d89d4934f19144d34b5b8cd2317a429c5d910a504fe3469602800304fc00046738b76447a15dc7270575079633981e48fd30e3c3f44b5993f228142c989fa96a717642054789ab32059c3c440ad872a02b24e7d46f139d2d060e995570206008a48bc6d3122d225e2de8896967f2cec5f98575181d2cee2c0856b17e12ce62dd87252c420714a304b378396147c0e84b318da248d2596c46f13511e5e1ed87972b71145628a88769657181401042298e7e0de41144b298ad616042be8d1493ab193432284a6845327540ba404f809e08a2587c5bb09452bf63a192b4954b3bbc0c38f5e953f1d0c19f88350dd92a4e77081871e4d2a3e547859d0b262ff2547cc170b22300a544ca890ad615f46024a89981e15c46034a8195022a24556859315412a262c8859d15ad2a065708aa30b522b3253bcf8f269e3eda539c2ab1e1128fe03c94cd06f205d24e7c9cf21b528b622394c48dcb1b943748988945736dc2bb8d988d371a6cb3794fa944b1c249c342cd859a43ca3dec7bd144a341c1cd8cc0944b1ef46124419883223a250ed33728725214a3184472d2927761ec800505a60b3c235493f8bb6176432686452dd9117672d82eb1cba4e1222bc45d1e46115c792445d88b6117484b49138b0615ac60a42eb9f8a060477f40ef81de2772174c2eb05d201b247ec91315c223f45654913922623f449f49d394ca2dc453d4183943a274c0c18f62943b274c7b44a1b9f8a05f47b6463f9356262431f865108d9280e5018ef1030e3d8a501c18102fa3ba24f8c9cf2abd27966d98bc3196636e48118c6293c73f1c7d281932041276e4ed8f6e81b3034c06c8f5293c33e94810819d1e99277e47688a286570cac383837e86570cac1bf49dda7d601b2418c43708dd09161229208894b0354a3b84a4895720c4255496f8ee625ba4edc189200d27660b589d785fe008a4eac5d10215274e0c4817d1f75274650089f513da30444f749cf8cf20a1c32b413d827a3ec24e6cd8d183924be4978fc68c0f1b6c30349ad935a251a4e5ca0d06d62dba4e3c8b126960a724e1c31320f126be4d7858b135e15d45a549c189e226224dfc6df021926f624c8f42934326844fc49bb851e55c24dcc01b00325224a8749b7abb2) (ReplayFast.packedGroup 6 0x11c63919193043e543c30595a91352495c35186ab08e122d6345937524120f6c16e91ef0cda09848cd90ef2c7e4a6c45a82251352248c3ef938d03ea4384a2048b58cda14ec928803d0c22186c70886078e2611dc6ce8cb118c236c439d84c90ba61b1a23bc6f10e5e384c4424457850223d41d891ef26ea25cc2a882dd26de595422b94cd12364dbc9ba91ef05ba154414088f512e60ec4b2a845708ee58da255c9951b39115e36e86df0da20ec49bc868b02d220d43a0866d04c243bc94d860708ae58dc11289210fba113445a84aa8c0f181c9a048f585020b749ba936f26f623d40e183b328b6254c92889870ab253341c0895892a701649bd96eb12a604fc4d449a59b1e338cae88c96932b168c6ac49878cda1a2c02c937b0e82176493587232a1e56a4042899529121aac356934d06fe269247ac2810d1601649bd874105ba4dd49b788f5038216fca4489532336269ca668381130e088c16f86432cea03f44c64987a4a215644acc14f1319254ea8789cc91eb4dd44b9828100b24dec16e936f2e5e4de40ba82232dd603f447a94cd12b123d6b97817501fa5aa4b1b813f26820dfc4c648c7ab7a32b222bc66d05da09744c3829c85030f6c29d828115c223f452786f7146e299a140c55105025b0c140936f17f50a0622b855105ba47bc9ba936f118e254c39f8669119638ac140837905e620e4610954c85034dbc2a88457118e254c465837b1c561cfc1a883db094a14ec17685d1050223d4a738cb5167e1a1489388a710b2428c61a88fb2186314a465c6690e7e26ec04f828f276201f435886cf119611b24a9c95305ba47bc9ba89bb051e0e0436582f2918f115c9b78c510e86231c334837919921946334855105ba47bc32848c788ae4dbc4634c5188ae4dbc463866918a23326715868d18d615640a78a0298a3231c334873f0aa20b748f78c510ca3029c86d926f0032005c32887bb104a38b2628c8c70cd21cfc16e85d1050e3144a7386511c593146a428dbd0d1a1a3c2e096aa918f1dfc6288559029e231a5fdc77f2c7e401a4a9c77f2b05231e3bf892e894b1c3c6f444578aa2115cb6184a48a93099cb4d44a58a92129422b936f0efe231c705891bab3626a2463c77f23de20d43a182dd2682533414194e70b8223bcb1f90928a93115c2a8936f2d861dfc62892411ff9129622b85512d8638a222bc54908ae4a6c0aa82dd02d228fc9b7944088af152433485510e0e0f6c9b788c71c1212940e1874d0d621a8448d88ef08ae5a0c9a4846e92371cfc49f967501fa5a0c6818d351a9e169403a8c96894b01649bd85490aa2231c70486690e0e0b748f7936f0e9a1ac4252959b2aa603f471844a58cd21544383874d0d5a1a84358937b1c121cfc9b7845712a6070448d80852cea51c407e84fd116e3be425288f5297a0bb4a86495380b24dec334873f26de254c49f88f52cea03f477c445780b21cfc2e088ef29125a0c9a480fd08ae05d4b3a8d0f00fe2fec6fe495381822d04b3589531b75231e2a486690aa21c1c39f815705ba0f6c9b7853b1c5e0e140e181bf19921a349038c6b268215640a787bb2d0626646a7870d118e23ea664c5490cd2154438382dd1c5e070c39f936f11de33247128e272d060a1c7028e010c0d332616e8e2f038623bc1ed936f268258acb41934908ae3322717c5490cd21cfc2a882dd26de4dec02c8e2f1c4a1eec718868d2b36111c4e74e318e0e1cfc2e088ef1c4e5a0c03c82871c0a2d04303868f283d38be2a4866905ba4dbc9a08e310d1a31ac2ac814f1c5d38c616e934126ea17044779683263e3fe2717c3db1df24fe46814549a6de38a43bf85491c15194608e85530ca138b62e088ef143538ae2e088ef05d538a69b7877f06fe4a6c4ed4e278b8223bc69b4e25823a4d24328c14f0ca211b2705c5c11c1528ae1a8928c906320c40a78558939b27345608aa314ce29f451a8d8d15b527364e68ced0aee33fa4e6ce111c4a350c5158577139a32c2707d5bf1c1d389664f8c0f1b3236346a64e23875a28d2710c68f05da337a70bcd810e32385a70fc37925f938764528e138aee1e2c7094e1b86f2355a197c38d065e1d7a70bcd291762303cb98965304f1384e9008d969c2336042bb8d8e9c1f56f45ec4e0b91de4082704d6d501ca4ef49a04e07a2f6509a702c079045253320c2d005030a3bfa701d46302f526064c081d0989f1bac6274e018d1e0eda328d49b1bf1191e3238651094d37ce383874e9be33c446eecf7d02f23f4a0c9cfbb03263e5a693cddd2019337628485071f39335e6f98fbd033e3e42618cc3102be312a627c819069d00a601480271dd91b9e36986e90dce233a624cb930a822e2a2a1cdf10a85092677682491e09310e66e854119ad150e68985431a4d14f662185430a7a313a621cc430a8231226ffcfc3201606447d04dfb8bae1c240854def9bde3d021f6c43107d937e632086490d6d152e11b854a86974e0c1a5826d07ad37de056897c97b719ac5ed40a3a992028a6fac6430c961ada6f9c19303323e626f8c5410a7a34726f7cfb9032a3fba6e2cdc51fd936fe5aa857716851af637e86850d7924464888c1e9aff357c6bd85a51acd30be61783da991f35fc6df4c2f991e30bc6bf857719da2dc464f4d399dee06047dd4cc9999234e45b88c7a9bd7323c1ed4de98e26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbd40898e0d0e42131a252c277083e1344631844f1b22055c2d295b904ee2f0c6c88d9f0992107c2688367089e00f43598d9b1ab60f6c22184a50ac6213c3f988592dc618449118db300b632ca2d2cd9f18c60d9c1bc93bd1af636b465981131c1a1c8417b84c689a309dc647444f84ee32d21aec839075a5bdc0a386ca861f363c6ce8caf1ab10a06268928a84ef107c3a186bd04ee0a04187883904ce0eb4b7b88eb29ce10f40a3835111de1b2c0ab835d089e2ea46a0868307b655ac97c8d5f114e22943f991370ac61b3462686f70c6e184491183771b11113e26485630f1a22ac896970519050d766c08c531762353438c912d114e1fcc42c83db2ad65b8c6b386112446365c02d8c9e861f107c35e8277050200f4227835d061e0f6cab585a50d66311cb2c8c068d6745ec25c86690e861c1c9d893bd0bc226ccaa5866129ce1b3c2088819067a2f5c30088ce8b4b2ea45ba8b670e320d9c1cb9615114e22b442c878f2dc60f0430882e117ad0c3eb1a83db094a1d64456878f0b4a0dac1878bcf078b0e5c1e2430f86d658d43ac88a5226e229c42c87f30ae21bdcb7196590c22302c5ff8c07244613242218c190ac607ec0be830e8b4b2dd45b38367042d0d766298c0f0d662ec2140c7430ba20de4130956b277a539c623831f1afe17041b3906e84ef1af4334841f0e860a0445a883904ce03341d6868f2b0a525421e814706ba55ac2d285751a4a2e7468b87070e9a23fc89181fd104a0b84356823707d20874a5e81571a6619f413b48ff8aea34942648d0f11fe44b40c092268b4b1af420f8281116a1a3c3348743107252541ae83ad2b0a051c066826718a62ec4694808f0b4a23fe2e08f1924724c3c9b98e268b4b448c0fe882505c2087447f435d875a20e4ac28147019a099c3a188ef11f6448c0fe882505c2087447f85a5192e0d746c548ff993e36641aec67d06b922d62278e170aea2cfc61f86b31739113e47d88ff0d662442140c6bd0cd2107c1bc8281075a5562140c28106ce30fc2ba8c528503107c35e83db04c20de418f85d10cd21d0c45a8d4b089e511c0fb828120de368c4d8857512fd0a0625288fb12221bdcb0a88a70fe64cbc14048b591de1704837489196ea2dfc37b95868d7b107cb1f88b5070622444d488eb1c22366c38c86bd110e3072475c839019a0eb4b7b938d028e1f6a45ad63f083e1d0c01e8261135202ac7088719116a27148d88d9d09921784a738d59225a110c4528217226e30742b181570d9522d670887190e8615dc4d88c53116a303c41c80cd075a53249b396a90fb6350c0f4912d216e387245ac6fd0d0a0e5cb0a925b114e196c42c8d97244623ac1ed487d87d621f235ec6630aee314c35e8c0e91232f042bb8bb090fb1c247e446e7888e249a359d65907b5107e359841f2ad6336a359cc2f083e34046a786b3277a0d444398c6e8d67372c20fc41f07b62dc464f8c9727f230ac0ae8cfd27dd0cce39e83328c6b303c6058bff02ba32ba303c66b240e18d409f45e18db61b9a2accc2b179e16d462e4477a3da21f46154471a4ae13ea20fcd0307b50e069b388ee8503325c2d28c9e829f15dc676403d8aa20a0408e803d15820a040a78acd09921cec1ed85510a762b7c20f858d0b7e2a8c2388adb07024cb2238c03d23de0a040a78acd0a761cec56084c9083e16fc55184430b1a0f6c56f86f107624dbc2b98a9114ce57d444291370ac6055c36588b4883f0f6c1d8937914ce2b6c2ea86c7149d053e1408551023a00f453e83db0a76053c56f43818cfe0fdca608891050b4e7456c417bad0a299a0a7d5d114cd00f61408551007a047638393a0807b0a0416e937526de00f408e83b1029e1a2c23b95d90c86099c1368549018e31ac4a881ca829f0a0408e83b1007a0fa43a082dd23de4dbc130834f0dbe1ba418086e50d16248c6de8a02823b00f414082dd26de11c41d982850702053c4e685bf0306552c08e80a702fd053e345874105ba17649288559029e05ec9378456850b0a04238868b007a1d049b7866d083e16fc3038285140604740a7893f293611543b386b2850b0b74142842d086e04fc49f8dbc850b15448f793750ab205240a781cd017e52142f094e709720a0c14294f9216e1882303c281083e16fc29d83db0d1618b44d2803d0e824dbc92885590292053c0e68a030cda521487684b905061bfca7c86110c0d107e14084710cda1a2c1d9803d0e820b749b789cd0bb2494420f8559082a053c889818311eb36f4336828f139e34446a4441f85ba1764935872324a2254420f4471807a0a043a082dd26de11dc23883811236156421b843311ea2cb405389ab0c4d246e0a4814f1c06072a23bc5510b7e517c0e786d10dba05249e788b70ab111c61ed82810cda18b4345803d0e824dd49b7853b134a11c447a825d05da5aa4635940f299243d423b90d706fe0a6a23bc7130e464964308861b08ee33fc6ce8cb11b6213242e986f32c1523d601e828126de273445ac2dd24a215640a481cb1372031a238c66d0d160b740e781d10ef6052409a8559002e31ac17680c688af029c86d8ddf08d619ac03e846c807b0a0422b85bf26de23d41d891ef038220d40b488b5007a262c0b585511352246c1eb403d8d164dd416e919324a211c413391210d5a1aa401e4471a99a11c448dc3832719) (ReplayFast.packedGroup 6 0x168e7c381871e31161e7eb81811e31029605287d7014d129e2538fb88ab33ee40be8f66894f060477a41ad835a129a282cdad1319140e501833b1df109e622086650baa093c340827889ff0e5cb249111238d131e3469463240e35121cdc719073512ce109838f05ee324a255cc091b06312cb2c8ba6890b19fc1fb882d10ce12143c88adc88ef1a5416d444fa25a320220fc2ed17310a2e14593ec84f34eb413c42f58d06057422185a905e90e6e387871b19350cce19985750b0e3012199cbf10ae22fba0bdc38702f50cbe17694f92d3e1bfc8b843118de21cba187c397120507fe38781fe82f71bc40bd42f586ae2154b91832e850b42dc92e8201013505ee17e817b2ba1058e6c68c04822334b46d4409b8cf2026a01ec163011a2b0408885bf050a29f41d894810efa0234560816302220a1453e8acd09921cec1d8804907b6581456d8a67007a2b7c378830f146a0e3cabf82f7149d0a1653385bf050a01243be866924d64dac6f98adb146a0d442da428594ce0bf456f83db2ba21bc41c3817b8c4a549c28287fb0f2904460468163009204740468aa31582058c0888acd0886168c17a8adb07ee01241ed84c90e762b7c378963f0ae62a44533817b262a196c14242f587620f6c3898049159a132439d892b15be58fc37885731522303456c85d32402226c44a887b10960bd42b181572a2505ee1fb871d0e8e227444d8867107a56bc1888adc8223023453e8163011a044408e80488223023456f808d15820f6c56686f102f502360b1808d02220ae61d882778516217a088c08d02c61df4088814f851644f2088c163011a1df408883db0346336c9d88dca8223058c04683db0346044408e8d5e8223058c04683db029e1df4088828b29c504464d181a306ae1df42d2841f101205744338111274246943838d73191654a4603414f8efa24ac935838507660f6c2c681a306ae1694405878d0c6a096408e8d670c6234f40ae84fe822313246aa88c70b46110c8ca408d82c600f4345814f011a363c6db8111076236741ed81a31af20ae42df93d30dbe1b6c187827706a211da187d3d30dba1b442df83b12902030489186b109ea440c2514277996236dc60e827704260e3c38e830f0ffe205c8ed95e909562f02187c2130d020e3c264873b0baa1c743f58867255217fc5e085070d8e12aa15cccb102c60ec46ce8d8f0e3a1a2c2278d5908860fdc33f82b9183a099c1878851105a219c24287910bfd0c3e4e2860a8573156417b8c6084ef32c46db8c1d071e084c15c9076822318b40468cff029e36dc0b18d9d02ba32c417e83db02220e6c13b41119b1e3674264871d089e356418783f710a2213c1998867107a22043968510811b058c08886df011a0d4431683b108ef49e4aca408d807a044436886dd07b6068c378808d1136053c2bb8476895744fc2ba8c3e894b54d4881813e88ef21641ed86d11b32327c91e8d970cce5594629441f9b32327c6a684ab181e0fdc33f82132a9e2022046c747011a178a1cdd167135102364d4923101190446b1f816302220f6c9e9814f07363842088c16307b6107c2df96212c46044220fce110c5a053c1ed839b8346131c2bb89a91b3235341fb93150c2618442524111870a1bc40a789a30c5a1cdc01e837f063e41b4747906f083e24040888c9708ee140c8664111870a1bc40d18737031a044440a92b682231fcc3fe88590bfa044496896e30a065b120a7c16307b6053c6c787130e46479c630963f0dee32c418f839b07624f4c6ce873b0992177c60e84b3109e182e18781570d9626a2259c2f7034635e42598db10cce5b9a2efc2f70e461764345952d071e0e0c749866d21de5414106860a8737058c18f814f196258fc63083db19fe0dfca9783b30735053e0b18723029e4f4c01e83db0346131cb1f85df113615dc42c87f30de236046298c9f0e260bdcb7183090c22043cb04925709ed04a617b81288b4b12ac0ae8e0e829f0f6c0d184c702c60f6c316814f0bbe226c2bb8c53193e0e1c2d245df9352303404645a5920204a223bcc6f08ee2f622b7c67110f915663908213071e35da268c4c310ba0c22263c5771acd0c3e227830e873733fc6308c1d196209dc8d7839b12da47b2255cc0f23da327a252d2231b2d113e2558d8e887b15dc607441f8ab230d213bccff183a36dc2da8cb082c709dc527841f02c609dc5608ae1007a23f40248acd0cd21cfc468870707b61bdc70d8a1906ca596451a883904ce0334ac2843d089e19f43418adb154607f410e87ec889f132438c8759114e22943f991370ac6055caa682f52bda458220fc2771bd5103626583da84f7488c56c416384ee2b7c5708ac10e32293c206827b2c7e058c50c8adf149e1bf41c195d5146a5864b2841638dfa09dc5708ac10e321ce44688d1514ce0bdc47e8acd0eba15cc2b784c9114e2a4455987f30966058c56c440d84ee2b7c5278ae11582055c566840d1432358485a440d84ee2b0413d8acd099223f446888350e8610340ab8ae104c2539c6ed8aa2881b09dc206427b84ee177c56f427784ee107c268844f1b22272401e8c6306ce129426386cb183e56e45e182e3049e367c39d8c630cea4ec43598d9b0b82356c221868704f636cc43e83eb2446007427b86ad24724142263cc6306ce0de413093bd069a367c6bd860d1966)) (q (ReplayFast.packedGroup 6 0x49c8ab83b106fe45b436891cc824f4dbc335868b22da1b4413f874f024d09fe581814b220a1ae2093d16d02271b7436884f9015500de18f802906ce051c04680371fda1df41bf83830d160ec413095c6806f051c01b83b102261df41bf4113806e051c3b3831f02ee0d9c3a0811327b22c0c0a581e102363a4407180ff09d611ba089c1470efa051c01b876b26de0c7c014817706ce1d043358e9101560d9c8378df120da0dc43cc4037854e00a40bb8147006e1df4b2a876309b500de0148089063e05dc0a38037012f1df40554037a6de1d045e996550da21d8c01b40899126052c04b81d4806f19ac153936f06ce00dc6f84029863e02240938dad0aa200a40468f671fee044c2b58a1e824f00a4855831f011200a40a3817706ce1d043b287690eda5a1c2ac8e4d1fda57043a484da811300a418f8ffd028e1df40a3836702ee02340148089024e06340e081bd063e1d943b4827f21ce014c034929b1fda0dfc1c18835225243f47ca8ff71fe6142c432427f86ce3fb43a0827f0cea1c1c3dd95b30682510470282dd095509fe229838304e2466c7f7827f2daa182c489427f9f2a3fbc77a8f671e82537c3d1879f0f8a46a437d943c81131db41d88088824f00a418f8ffd063e00a4b438147011a05dc3a087650ed2049c449962904fe136c38384a712ba518c95e85d108c226246dc8ff484ff0d9c7f64127824e060a044d3b1081d00a60a3808d02ee06ac0db8029011202ac33a824990be0866368874c82f33e2c7ec81791e35022615387410ed2049c04441e387ca26aa044d3d92c3a4dbc1b38e91015619d47e98f7d20da37c4089946f292e287c97e815d188500a60a382a7036e06acb0e817706ce00a43b2876f2762136c8394029828e0a9c0db81b503564dbc2df81770e8200a40f18775276219141bf83832a260fa404486d70dd60c041eb860d08e1078e014814702ee06ac0db82a70ed2049e3be84da8053051c0db961d06ce3a448ea814702ee1d040148b03029618340f084f301c611ba014c1470ed205dc2df808d035606d40d881b7054e4dbc3a0818d005223141a4834b10061b5c23840298cd658749b7802906e20d9c83583670b9e41b2014d3f12c3a4dbc1b380290cb2049c356922322fe3774124412786ce152c14c906c806f13e4a378537292d00a633593f1054e58749b783670052166435886ad286603a4179922303c204ec01b934b04fe081c4bd90f503c637747728f211e3e3c1c78e80d3043100de044827106ce00a42298f7304920c14150837501ae0af412f800d084a08cc4bd803707c24dfc3c980230f821e84078812729be3cd22ccd3bd06ce177c8368299269629cc489429986ce177c9de8f73053209241398599189215dca978b7c8c1b052c919460b9fc60abc7a045df9ef23c340bc8fce8b332e04a978b948a6f1f6412f84aa89b70dfc1c1951307d21ba41808922896700bc7b38f951fe63d046ec8ff689572f4c23584f6881f0dfc803417782ee02321b8d46f06e105de34a84b3095605dc0a3868b063e3ff43ba936f0e46422c26d81b124be542c207842f1141136e8ab908d035e14247d844b382ee1df40a344ab828e05dc0a7c77d029d113e6e394f082ef1e0c01e414782ee051c2ef803c82ef051c01e81770c610f161ab836f186d05de0a3803d02ee1664432438184821dfc8f14177828e00f41b388730b0615ac6534147807a05dc93e8177028e1d42177c71f070107fe0d581b71c3d051e0a3836703fe05dc17796cf0ad636a460b8bbb0e265b84171956885df05dc36642a780a2351a0a3c1770c4a19a40ff86e70b8223ac1bc80cd075a05dc1539585028e1f6c365844b078a099c34783ad063e3fe40d3949722420b7c29b85a305de50cc10e814b21a90e0634084b283ff05dc2b5811082ef07fc0bb86bc83ff05dc47d81770d0e4ef41a8856b10e630a20bbc1ff0d2a07fc1c081770b0215ac5948b3b2d9e34acb2c8b9a82ef07fc1c0871906ce16042b58d2b2dc2220c447909d0f1e44b41e481771a190e060ff83810d290e6e38782f9071a4edc9af438186ce16042b586cf0f2234aa0ffc1ff07020e6c2c9859909560f1637388ee87370e041cd83c50ad612aa1e2c39b06ce0e04227860b0ad61c641e296e1042e220ca618bfc878b304c5db9731213e0f12227c57d0ad630145d196591ad90e6e1b3887303fe1cb4373836710e615ac38c8ca52dc2220c84e844e870307fc39f85d106f209849de88eb29ce1834477839b277a0d9c4398381022617047c64381842e2f520ffc3670e5e164c2cc81ff06f64ef426d41ff8e5e16642c9873f0ba20e040ff44db99c2136c3f1472f8fae1cba3f1cd6d143e31fc66c47d78ad60d9c4398c6d194a1e462a08c7e8ea315ac6c346e78cea1b9a397c36710e61cb62b58c948db70cac3a846cf8b0215ac66346cd8ad615f46b846bd8b0215ac61e46b3974e023c69146958b0215ac69146878ad615f4622467f8ad615f46b643a38746309c94f467187624f4c36f96168ca31f8c44246358dee57d2318c5830ad6315a316c2dd123118962c0856b1a5d182e9de84b913661cfc1bd86b311964d6416e94cd0ca1090625c917b0d1a098489f883504820a3cb4745ff8de24f420ffcce1181207fc6c145fd9846070c97d41ad836206b22efc5830ad636aa2d2c1c31b89) (ReplayFast.packedGroup 6 0x466ca20831f01fa59d434f936908ee3fba073c059017f0c7c25340b58316077428240598c6219a401b802900b2038ca19935903c204b405a854b0a6242bc05f81a7293228fc7029207003e177a05fc66901c6078409693590a9642bc298814b054e1cfc07381d517660ffc14380bf0e5e507c347860b29925154b6c40e78cd2038c0f0812d26b2152c8578531286606cc073957b0672131ca4b801b00fa214c20540e78cd21cfc1bd83b70ba20a1c347969f29921cbcb6c9577089212a205ac0590c62038c0f0814b005204b49ac9433054e16ec0d581b7016a55ec08683e9292e4bdc93787db00360d3c42986df0dd6102c29a40b5806e18c402c80e303c2052c014935927be06ac0db831f0169036e18f90bf016b103cab640598c6200dc014832f0e9202d4073820b037a555c02c837b28c6557c1a08bf3233204d49ef84bf07b656e4ab5870f180e58f45d2405980f21cfc2e8822906f20a1c393937b00b256dc2108cd5025e036ca7396370d1e182c234893d2db106f603c873f037e0cec9bd837b092e0f342e887270d1e5a7c111893d00c653e4182934081cf0cbc31880e7112602d4318832f0e920d4418f873f006e00a40e681cf28c65214abd85d1050e4cac1db868f13ba11a40de924f0a763fe411683db06e2340c69a8c7f19a508b62e58ff4837b4bfc25f8796816b18c41978749063e1cfc01b8029031a02d42308079037a07040e19355091e0decaaf94cd02d208b4af890130a4e4044259448fa6aa01e43a4873f0ba208a41bc828720264dc43978797081e3732230c0b504170c7c2ac40b5865e18c405a80e7a1ce03f40308a3e816b224c01485bb0c620cbc3a4873f006e11841c281c9091e0dec05a8605075a0ce419b80e70c0a02d4052810f06a21694267858d063e233c2f084f50e4e14a423583eb044a19ec105863f07b6279496d84dd114e1fcc44882e310e62f6231fc31f0ad624640178bfc88c3224c2dd87490e7e072ca319485283e174414382930d1e182c1a5846b08d21182073c0e70e5e0b2486d46058242047c03094a28b4b13bc28e863e891f224c3a486690e7e55ec2e8828705260edc347969f299251bc1a584630e5e118623096d888c7118c1e74461a502493c09095c100d2180a1a5c51d13110cbe318831f0cd200dc01481dd27d242bc36886d3091e04ac0c18dc5037606fc2a58b3108e249fc21693d72682250c90386cf08c248546fc832f0c0a0d2a247c631063e00a42dd848f0b4a060a247c669215e1b5c36a86d30da2077439f88930242047c025848f00d2019c00f85350d3e1aac6ef872f081622c4ac947939efa061c788479182ee0dd43c1c2612cc91dd65df8a8f26851dae2a5928e8ec74934add82268ea31a7c3a7c0e711111cbe34f841b08d224ea396c66b0e86112c1368c868e334df423987df069d1bee34f8dde8d9f4af487783b682ff05fc3de937717be01d45f646bdab123d9a154c2a91e150c8e1918fec8c6300dc3bf460b85aa5aa4a3145df8e4e102a2ccc7432c7516261b38e4a8ae30a1c14b865688ef1ef40bf8d2d0aea242a207cc690afa15c46cf838d19d907c6aa6826705aa11dc0f8410d89ae0c0408640bf880602fc165825f081d01de0d481a500ee14ca2a5c6d10daa14ca29bc1a9105649e2295c0d308fe4c72199c333030205f477543339de6061c7b24039863e002c19940018072000228cc519191215dc64845198b12569a03bc6eb09ae01da0c5c18b1a71123e28c811f0242007c00e801700d2019c03080a1091e436a28cd3bd2d7e0292247d3e91aae081c24744f39f7a05f47b544eb8cee19d4aa344ab8f76404a24bc74904520dea247d357261104d609781350a322a7cadb447180f2436caa393bd24fd10860e981d1025e56da207c4d50fca26fc01143e5a696443489043cd80b24dec1db8b40878b0e4c38d91ad19e10dd61e68b7686e30f6c6318c2b16e230d2191c8c31ecd0c3e02a8053064508ee64583931af5044e2e8811282ff0e3418740b98476443a01bc77d015600a460185bd0d161c94b2a80b9006d05de1b383c481730dfc1b880b9037e05da05cc029099e060c4499461039a14cc05c80bf092e123c1158a2d132605fa1b8c1b302ef481c42240378052133c39285bd2caa0c7c1bf8741006e06a40dd805926f65184299842d2536102c0bb8dfb272a14ac1e28fec806f00a4267837f0b7a1c94b2a874107ca50cc0d7895f06ea14cc1b8831f06fe0f1401b43e58052133c39285bd0e82060c449853309e2267c4c4437586ce00a4267837f0b7a1c94b2a8741286606bc4af853306ae0dc6278898908422d4a1abc31f006d0d2e0188a88857b0f6c0d18c06829b05341ed4219a15e263436b807780f201da095c121023e4bfc095417786fe05d403c898c828f0d5c4e540379fa605f47be4029805200dc8554029828e00a401b817722da19a410c4177828e00a401b81b702ed09268e6844e82ef19a4124411384c219dc4c789910cad00de0a3877d005302343188147005200dc089831f1ffa06a48ab4113857a051c089808d006e00a40bb8741063e39347fc82990b960b7494d89731fea51044a2830588c227c215ec11305430d9c09342999ff217247fb4127863e3fb2089c1470efa00dcb448147005206a49b781132ca900de18f80371ffa051c014803702ee))) (q (q (ReplayFast.packedGroup 6 0x2de4498182816b02d40148021016e074c51c876b015504d60058178816b02ac05b81d3036e461c0108a39016a4584a8940b7804250c40e940b580160dfc1144037a10a423406c8fd9006e3d6a03bc26124dd00de23f931d0f66203c2db4021801600a443a8135009a0dfc1c1826103a60a9c9f880b7004206940d481a7106a466c01b82cd104e01dc6a584872a0500de846905520f202d47ad4021816e074ca1993f1054e04d41c1837f04c200a40058021069e022436f86eb02f24d64b8d8832804304d41bf80290706002c43a802107022112010c037026a0dfc1d681d3036606bc05b943300520e0c026800b10ea423475790551eb605e43ba82ab01c64d6447a90490a621a240104037826a0dfc1d681d3036602dc1c1866d0052002c43a827f16061a3401b908d209241547ad82ab0ee902de0e993f1026a0e0c138837f0016461c0da81b723360fa47ec905520f23d6c10f80d1055e253c15680b6826b002c10581d303de069c0d48029001621d40f182192932478c09a822982ee41ca09ad19b2a760f9409a421980161e4483941ef801602ac0f7820b86ea41ca0f7c00b0052074c0f184cf20e600a40bb879104c24bf49ac834d035e5aea0f1c00b230e06dc839817725fa0dd20e9c00b1ff9033e067905e83871764393860c830f08941138067121905d639f92ff09e2245c1a5414d852e51bc2b883d1004504d68468775177a416481e82b11ea5036e04180c6819f41747a9905b045e3f4205ac2af0ee901de34694fd0d7100de35c86bb0d1259da019cb6d1706084c5e44031814a4ec4302400b863e00a400580b5147200c401981a52d121dac3568531008a03a435486a105c200dc03b80cf06a2036c0b4816b106a16641e880230efe0de4a1981e12b1e565c205959b16520f6cadc81a31aea08ec17340db8d521ab4358837f06f60a24a198797224a0fc459440cf806602d40d280310052002c51c8531008a152c35486a1215e033c0bb8375106a560429b40cf816a00cc03b96890f2501de014800b016a28e40188033034a5a243b5854b035253dc141828f05da355c03b86df0e4e49e4869817712f6146205ac033016a033c94d9440819f00a401b8033006202d40c3804d00161aa4350877f0e9251046d680fd02ea17844cb40b58062002c01994f7051e1aa435880370efe07747fc822d1fda0d9c0a640338066002c05a9431026900ce00580b501d200a4019812d03c100ce014800b006202d401b80e90d521ac435081e111ee1dfc01981e303a502d605f8031001600dc10590c1039e07340f79463290a09041db4031863e00c405a80db230e510205ac00b0d6200c401480db230e16ec1b080cf0d521ab435080370a0243946d690e701fa4a6c3bf8707249e01a409d873f016a5d3404296750b320f3c2298ff71fea36e40e191a107a5070e21184252111036e005803101b6280c361833281b700c40e180290b76002c35486b10d4200dc449943103165a1c0e580db0efe513402688930d521ab4350874904320dec1f4834f2a1a1b7c37486eb0dca4494ae0853501aa13d210cc2ed0ba2487a06dc04d0b5e1c6490f82ed06f500c618f800b01ca1aa435886a100620784318873f03a6036c0f1c1e31fc9036e014800b006228e407281e1029618c49ef81ab038600dc06d40318016070c35480370c6208a4a7b96d51c120a0c6d6821902d200c420790668453002c01485bb03de070c0e5820b912615620f7c57b283d074e39f80e52ae217446de41c3863e06dc0e981c3094d074e00586a90d621a840e9804d1fca26ec00283d91355074e0e1800b036e1aa401b8183082a077430282ed2af60eda0dec1ef2bdd061e3bf80e78cd202d202cc6690e7e1d42018c58906ce1a1a005c631063e19a401b802900b200c407381bd03a64fc4b4481a7034a00cc2d1800b0682466410582292b362cfc0c3944f0449061e154818712ae3dda114c775072e0e3caeb856b1965082e7bf81871e25002e18f837b2336271c105959b167e11dc005420b8eea0aa49bb90ce83a706f4073803100b218c418f86690e7e00a405a8749288205d6aab88931b5a03f494d81d32e5e133c3ea85310a6605d436f8341059606020dec0e70062016431886690e7e00dc01481a9037e06ec05a874917e60dec1db85d10d1e5a7c12e95b312b60a72073c03100b202fc09a8089006e18c402c8031026a02fc0a5811b01fe005c00f802927b22c0ca19831f0cd21cfc1c281af036600cc1a8874901ce0eb419c85870416566c4ea8b3f0c1a1c3410b81bc8417133c39f87750786204484e818109de11bc2288853081614e43869649037b189465a4181899e233c27a95eb0a6104d618f833281cf0dec67583b680670774857961b0a9500c602c831f006206ac1998631006e19a402c802900624fc40d581b5036e00cc3a482a7063e052c581811b01ce04d40f8871927962cfc154818117f23f3209ac14b023603fc9ec84cf0e7e0dec2e8919b0c1a404c39384f508ee10d45ed40e79e2606047ea403383ba00cc85f93d9028e0d5a018c059063e510407381c3038218c43348059016a00dc01485bb026a0dec1a09199067e1d2418f873f1b5a439c94d84cf00ce233c2f084f50e4e14a41128fef006231c422f8dc680630c7c31f96190062307a09ac669016a0c7c39f85d106f2) (ReplayFast.packedGroup 6 0x11ac06995450892480c962891d09ee13543dc81030e1614d437f861f081504ee00593c88243007c3a188450682539c03496d500164e141c1809d052e076c85580ff0efe1a2c35b80d30546146c017c00b03b600bc6a1411fa2ee171a085c66d29f21abc00e934d021503fe6ca8dce81cf195c2608982817f199c7e440698016076c03480be81633e540c88fb881133ee47a0818f1f2901a600f87430016076c05880690016076c073800b03b601a44c690e700c2019c07e95452536439400f874301fe1a2c08f8121027605bc976933f0e5a31c4044413b8e861524354865681134e3400581db131a224c3c89121043e25ec6c9808882431a2c99f8870823f002c0ed8069131a439420a8ffc81ff1dfc498900680d3007c19d80ff04ee03fc334801f06760cfc1a0800b03b61d0c90192c502f2171c2e285992b3613043ee810301fa01a40f18b2916dd03fe00f833b067e0d0400581db0e860e0c33680ff0d1616640429203258a05bc1ea810301fa047c2e190310f7204ec1ef812082774b1433681db053a4d34a7c9501024301a405a411fab36211207fc3830cda007c1a0800b03b61d0c3bf954901fa439c02992c5104a171a015c00500da21bc09d8ded0be600ac76840b1a80a17846d68cc2811331ec2c58cb080d71224638406995263be40cd8aa4803f002c0ed801f028e0dec727801f06f607bc00581db00d201ac0448069003e0dec0f7800b03b602c2044d3bd0c0a060a035c01f06f6051c0f7800b03b6022420a806b112600e405a4089801605e4034801f06f6051c0f781db03060294114866b0e8251bc6ef96ee80d3007c1bd818a80733ffc2048f96803f002c0ed8039003e17440bb8e4e803f09040ff82310cee1cfc044800b0efa05e42e285c728de090c090811f00d2018400f80ff0142539c2239367097218e49848526848708c401c96be848308c433b80390ea508ee00c8011002e098c41242318112224c01c81ef0016076c0bb81ff04521d049c28231082a08d405a423183fe002c0f780390112224c0bb82290e824e140ed80e88453076c6a941ff8072062e0f7800b03b6062a044c03903de01ae005804d83b6060a01cc1ef0016076c026837f0ba207fc3a4808900d608ec44995c10242047c97f87650e4e019c00e82310b8e0ee4114822323361ac425c8df7007108ee035808906fe07fc3a4804d03de002c0ed8a03051e0a4c14393a1143a19dc2e881db0b8e05e402c94e71a9653e4abb844d00ca018c030927f0c6617d4310872720f608a2035c08906fe07fc3a485d1009a002c2e2806b06fe17440ff87690016076c0f78a0301a608be987855881130dfc0ff87490ba201340f7800b03b61df42e284cf045e224c1a58231011208a2118c00b06fe174402681ef03b64e1405f408980160dfc0ff877d0b8e17140f781db0d621aac25d8089017d08be005837f03fe1df42e284cf02f21d242e8804d03de076c50188b712ee13e411882a30ab108a61dc919b046a37dc6e683db163a01d4589421982ba2c7a105d04d13863eca0ffc37f009a07bc00581db2b0619dc2e8828f050e05e42b88cdf28de333c2448d3083df002c0b841e38e0e12ac9ef41d380c248ca0e1c243294a08220ddcdf50c025ada09ac135163d05e6345868d0b8d05d6878840a826b05745a440ed8f7602aa074c9630169034e14b847d0ae24a5cabb40b59b7e15ac2c18b4a816302940c140899c0e1a345eb80a7014219b4a7c8019002e01ec20d848d104a1b6429a4077929605ac01140378e1e4eac399400b863e002a014d2fb25aa308c0dd854a80431af47f6400b83a6002c014802108f201dc280818d01120694b4481a7299e03a2019c33b06f5008601981d30112069401480b52c36152c0058077299e069c01080370a02063412480b0816b002c01481d3011201dca6781a7034a008401980370a0206349d8844f016342347c58fb11eb63c6c842887708fe01bc069965c811300a4005803303a600dc153943327e201dc044813501c620cc0968bb28113074c0058021006601dc01480370112586c0d7854b026a473497b4089a7624bdc0bc40378a020634b44814b1606022488281b3006d01de0058021005219dc01980b503a6586c03b81a5016101de014800b004219dc05a81d32c3600cc03b8089054e50cc9f88135106604b405840e99f163c6c7d885151eb50226b448088816b0084005807718461b6a03bc00b0042074c0d78677006600a403b961b0163152c3a6407783a6002c01081a925f61b6a019c029001600840e993f1036e06c40da91870b7616f439f80b103fe0fa410180b503e2087c03b93b10e0e03a497b817920f240e482a90491e36070cb0c8273006501de005802103a6461c0db80b103fe4f640bc80e3014e01dc33a834f0dae1d32074c029001600842dd81d3230e02c40ff93b1089e4bdc842817902ea173c84540d18626412205ac3e9054e50cc9f880e914720bcc2a486690d1e553436582df01da1b7c37594a10a6902c600580b106f6051c83940b18016008401485bd03a606dc8c380b1016a21846349078816b44140a58677276237cc4dd81788163002c01080290b7a074c0db81b1036a461c280818d20aa3f647d890791eb603dc9bb80d100e602c43d687c510ee00d47c58175211500860108029001602d409691051ff9)) (q (ReplayFast.packedGroup 6 0x3c9c0cb8f6288af119422f82b684732de4543823919ed0e96543838714e1058e6b58d5d191234ec0b18cd8857b19b415e41ef83de0e94b798b1e88ab0d1c90c919a8107020c15b445194aa01d4520444f998a113668e807518ed11262d696e4884b2af44718af0847f0de4a9b867704c24becab987ab0433018c11f96fe82b7056c10c4423947a28c4514939b144e5a145194421945e28a46088a2685a72b1c5318aaf182229e20a1c1430a8d01a690b82d30745001600280688477001411d406b800a01aa069c00501a5039e00280e688370014306440f800a1cb202cc00500b1102e00286fa8813001422b40a3800a028a148c00505210ffe002845481db001407643f1800a306a062c00501890afe00282be87db001464343e5800a27021efc005139d0f560028afc87a70014abb43d1800a277a1e7c00513790f360029494877b00144cc43b7800a26221d1c00511d90e7e00284c084b7001412d439b800a5bda1c0c0050f71012e002804a86e300143e84361800a20921afc005227d0d5e0029584810b0014042434b800a4d9a1a3c00529910d1600294e6865f00142454107800a041a189c00527090c3e00284ec860b001423442f1800a228a080c00502010b9e0028626859b001489442cb800a149a160c00520250af600290ee856f001432b42af800a1bb2156c61122dd0aae1cb939885530e7c47c42a78e1e1c6c536429d833e3e5214bc07516310a56002874112dd0a0e54a8a5d0e56291203bd38d00ed09fe2d6815b250d098e1b78afa84932c6c5a4824380ea2c42120c3910f2908e60ad890e846300143a19232845f3bbc7cf84591f3508a689d84ae8447442c00280df058108561c68b1a840b238c55e4203871a296a0ffccd71a4d07be58f839f162906560f781950332068479b419583de3f140ca8f4a83df40345e68fbc8387070c10141d384721d8a0e3c353073500a62fe802883231a141d1418b8d0a13fa0bac5a11849053633f9702828f098423a404f88b6013a09dc35318fd04860a38946821719b43d8407d80fa118a072c45f07d9035e3a1835e809f035c258402b8e3a1252002c005054e501a002c005280e53b40158005280e191431e8848805704840024007991a0f6a002d4070c8a175c31e85d928664fc43108005160650c435b40058dc21784a0380ab0ba217742eb93f1040a50cc2ec8621122e1b4c31e800507b21914326864f0bb6042c0728453135612dc93688e70d62207415b946302ea088c003804f05b200aa072d407015650cc2eb85d927e218842e880e51c32501c00292f709ca3792090d4072e76482a072c5d70bb2039409085810af2159c55c8d690c2635aa090c1210afa0852090c5d70bb24c0a085c10b0009047e2e183b10b81042e26f8e1481ff0e4c53040ed852a32f2074c4eb215d03961ed81a3038d034633493ba814f4aac889409da6a62d0a034c4990d1a1244a6e86b880cb33041c38d06809b03447d840318cce43fa017c01f00d200bc2ec863d0bae1ba4327864500620d3402694f7299a557c03280630c421ada026c02f0c9e1ba400f8031068e174420a800b03b63982018c02f0c9e1ba4034801f00621744026809d069e1db4018802f00d21744005800507b219142e388e71376029c40f973b2db1027600283d92a8e557c4d54031805e00c4026876d005e01a400f86e92a26316c076404d9b8600ba018c00b03b6319a017c069003e002c04e802f006201340ed80e501d2060a072d2fd0eda4bea026c031005e0274034800b01ca0134074c0a5277a1812072c01f013a00c49c1802f00d21d0c00592fd04c24bec9c283bb0f7e171402c92bd05da5a7cb6c8cd126ad00c60178069003e1d0c1bc80e901fe00c43a4874b0ed21d94a3780e481ff03a4005802f003e076c1bc809d00d21d0c07f874b0ed251bc11790da81d3007c017837900d2002c074803101fd03a61bc87430e921d2c07485c70cc2539c19e85270b8903a63a180e881ff002c0ed809d125d03a60bc949481a71a74351946e805f0274034801f0e86002c9c2802f03b6060c0698845027610543b487650cd6544c97e946f0dae03960e990da81a7002c0ed818311261dfc074402f813a01a400f874300164e141c1826101a604ec20a877f0ed2539c26d8469008a0c3c01740d380d20e0c14b801f04c202743a1800b270a509c06984150efe1da41f495130e9e55dc18087b1261e053401740d380161d0c9c2800b03b624bc4498963135d027604e8069003e1d0c005866901a61fd43be810b01fe0394a7b86b10d420bc42a4846b023d03fe085809d01a61fd43be866903ba42bc36b93e90016076c0ab8069003e0484b0b92372abe11c432e80ff1b2637441de8dcc8243042c04e80d30fea1df4334800b00d2007c3a1834500b2047c3df846a8217027406987f50cd242bc36b86d1001601a400f87432a8e373c9a092790f0e03943df810a81ff0f6c0d195b916de0af469e870f0f9d034e04e866900d2007c3a183412daa0de4aa380d30d161df466740d380d2007c04e83790e860d04aa394e70016171a04ec09d0016007c06984150efe1a2c07f83750016548a07fc66d21de49e4084954481a7027400581db00d224744ed409d80d20e0c422809d052e5b5400f833f068201e43a1800b29ce048409d80ff0efe1a2c3b286b70b32) (q (ReplayFast.packedGroup 6 0x1143928b13167a00cc58e817b0aea2d546d78b26808b27ec017802d16ae4fb405a402d805a0f6c0198c99163900ce14480332d9e2d52019c9fb0e8a02d2016c9fb016a55ac14483db005a2c743a18af90cd21c1c022804f1602099c3478033164e4ec491183eb07ce42dc1a280c50d5a08dc16c403395f227ec1b5874308a6023c1e6809303b627ec589831f07263c4c01984a681270c7c788404facb22c2a022cb4f15f21bcc2e989fb06d61c3c39c8b0b27261864589805b25320e4c3f787f7213a1fe444792db25a2428c28680f921f500b664c83da804b1c2401183e3017d003601e89fa80131b446eb40039fd6076c7f5800920c606d40db8f5320b2000c81e82d50562002c21040038012418c0db81b5001a086c0018501004a00b49b19060805b000c0718fa90a1641740d8800920c606dc0da800d27c6443ca5086b4804b0034152800301c63ea4004906303563f440da8f53036e06c40c68413004a4184285905d085610bc214905f20ca416c06c802d28961eb4a839055046602e4815826505b500960049063036e06d40d881ab1fa23d4c82c8437086610b482f905b20ba0f2c2fb83fa801b06c410f800920c606ac0db83e90012418c0db9059036208948c9817e8007002483181ab1fa206d47a9807301c63ea407b81b720b206340019061006a1f1c3d7800d20be0364a5893b5289602cc82e903d054a11e4595800920c606ac7e8818d01c63ea407b800320c200d43e387af036a3d4c006905f01b206dc82c8073276a40f4a2582a520ca4b8c9a5902a801b0024831818d03563f4400180f320c1000e0718fa90012418c0d581b720b206d47a981b1031a054c0a8800301d6024a001c18d0012418c0d581b502a2054c7e881b701c63ea40d8905f00060114414851b294e155c87a8f0f004a416c22c8259130a00349d895d9136e26b482b40258a36126c2a987ad155a3dea001c00920c606d482f80d901c63ea40d58f53031a4174067824d082e000c0a0400981c63ea40d8802520c2054c0278fd101523d4c01f80dd001220a4036905f20ba10cc287905b2906206c42b83f881530094830815301c63ea40d880a90a02143c82e882901d64d6c01e40a98152013c0129061031a03ec0a8c437086610b406740fb81c63ea40278fd1004a41840d880fb294e53b4787849720bd03ee028937320a9013e012906102a6038c7d481b1034e3d4c07d905f08fe05447bd93472692136422d85cb20b600f420e85010a9a013c1ee8f0f20ba01144194151834e3d4c07d905f01b20094830815301c63ea40d885ed20ba20a4987905481f706a482c81a71ea60094830815301c63ea40d880eb086e024e4b3806d207a0b541588924804b054404980251fa1024e0718fa90a120634049905f01e7038c7d480f7006a1f0c3db8b0326363dea049c5090b9a024a012d689035241640d38f5301c63ea4284853b0b1a06c47bd80f3004a417c07580fb00da259c246903d05aa0ac449643f9831a16dc126d05d128211ec0da906283634fc47f5414184563dea07dcf7b082610dc218842b20c2416cb68905d02820f2c240850707f2208c3db800b022d038e1fe8f53028a076c0f080fb034a06c4831818d01c603ac787824d1b6a417a1fec14507f903ee07d81450235116e229845b096d130608181a52505126e24d92571ea6036423c946a896f5264787423b8cda08ea0a8c15120a9059e3c481668513007c5b741e5a16e488c9de93b105260a2435581e48967593406844b18cd20d5a255c21305c6093c64944a9a20e5a7a24ccb7919ed125e23f9310810b02140b744958b0629920d1c1072365007e1ed81a3003d0dce1b98376891f17fc265448d80824842245c1070271121e2678707070111deab583bf890e007e6238c8b04fe35ec559801f174a0dac23b8c0705c6093c1ca82ef077e35d41ed812910290a861b2953323f60dda00fc18d1566076c00f8cdb2a3e0de41508c46891316f401e427f84fe121a1d5c745015509fe5598c471ace11dc60383ab031a076c1b3802f04fd11de2448c8b1566002c23b8d7b06a2252443944899566002c623847d83b60a8223bc477166a076c00f8cdb075e322c1c892d6803f311c23e8329003e1e5a23ec47d090f11dc59a447d9ace057c2f1835307161b1496f8d7b231a227c9c4877d1af1007e23b8b3507160ca42f1847d1a7a359c2d5815f08864b7c405878d0ac61b24264887f1abe301c915801f156511f68de8d5f19164b643fd880506b62aca23bc00b15650bd62dd85bd065201d469a8d0319060bd4003447597422e7c5bd817b170911c61d788e525c104ee09d853b05f20d4cb2087f30dee1344b214129872204a21d4c3a90e361bf41b484750e8e188c8938471115911d61d4889f08e31e3c95b446b86d21bf48da83c10c464f0440942599a4a1a5454640cb86b209648c490c710220e241e14083a4ea020c06544238d12186c43c431b84b21c74109831a884328ec1ce8a2900ea289a1d0c38b11b90e765198a3b084228d49ee839d27620e821cec423073a16f43929655073a21d41ce83850b7a1c945148a2705fa4e6c3be8a3b147a1084a9395d1099e1fec29d8463ac961e521ceca29073a12bc1da81db146605c42318fbc88d32b842b38ad688cb5b3cbb04143831a050c50d446382ba057c4f444619eda) (ReplayFast.packedGroup 6 0x1fec267846282a3050c09f83b3029e03cc076866305c605dc8ee918d113e483c0a841798afe0f6a0bbcbe10ae62f920a9c89b10b257d42a0803c82a32fd42b98c1282870ecc0a7814305c62fdc60a85750841050e0a78ba11772159c5e0413f829e03cc4d6413b86da0d6423a81158afe2e3a088cb8d0b6a2ed207dd3f1130103b62df80ed26d603ec088877d196104462df80ed26d61df407680fb22ce0442083c31f001600f45328a6314da163c2a0908681db03ec2df86970e82041c08a8447097219ac903813f02821df40798cbf2e4e32ec658814329221c940e2847317ba1a0465f8c7307ea03b409d90b7099e32dc299853b058504ee2ea813a82872f7465d86810baa32fcb938c73027e0fd43358447094a32740768541058632dc85b813b827632420a0d207088e1a5c3a085450ef2478c8de8247260e0a44252411582821b449d080fb022904460888c7c828316fc07d93ed022904ee39e8cbf185a46bca2e83532b59041e2df926b0efa03ec083811598fa32c4088c567194d041e2df926b0efa03ec6588cbf027e281c1fa8c9d020e20f49948ca6820f16fc935877d01f658145ee83b118e6201ca2e8c2c81f703ec2b4849501f7299c2bb8c9e81ef111c07b40f98cf2097c15b40f78cf20ada079c5bf0762581434b96311352248430340e3ad4a379a06ac4e901aa05dc54240d582ee0da41ac8a42819f19b4176969f03d20a6a056cc5514aa15ac1ed4075901222a4991401f819e007c6d48b4907b6329496488ad15a631543c783672bf9007e06780750cde1c1c06a8d9f193e34d4b87801f015a314a06ac0cf000201d4337870701c603540ed831f0dbe1c9c93b835101ee2d345848b11168e5c3cab28eda81c70ee4088824903b605d206ac0cf0002133c383873f063e076c06280d50ab227e206ac00100ea076c267873f0e0e0abc17f911b0cde038c7fc83f102cd033e000862e80eb076c079872700ea035400080cf06f20c7c07c80f716922d145848af710b62d1a07cc3db1b2e2ec4629885b1b3103deac58525053103ce03a8001099e1c1c39f80f281ab000426787070e7e038c5a484b301aa03ce157852f28c204148d940d58dbe49dc06a407580ea4ef4071802d13f2160459240e383b6000407184b3063e03ae5ac8ff881c7076c000831f0043562c955802081ab090c58d407580ea1c1c39f85fb249e14841ff40cf863e047408883b92e1e3fba03ac35107b2035408e80751b520f6c6528b5f10e501d60008351023a033c5a68b1100ea2c6cabd954b02ce21ca067c351023a033c6548c9f01b31684b7440cf80020d4408e8075019e0344676957b03b6552c18f95991ff103462d08872819f31640888da505ee218cabd8bba818b4aac1db85328173076c058c31f1ff102b61b393012aca2052035c53b249d01960f78064802b0e6463a4001802a04740178b2f023a00541dc80010a3a147c3348179023a171c0359591048a0a8c4ec86b680d700042a7851b0a3e04742e3801500d652349c7918f0d3602b4062406b805e1cfc38380010582147428f8669023a171c00a8235073e07cc26c850106060404058806a80031c1c94792ab005e047400a8b2f2d86076c017811d0b8e005400083b9046a37fc24885cf136901ae7bf8fad12aa0314a478fee802b047426787070e7e005415782c1059614b4a6b806b069e19a41dd831f03b600bc2e3825b073e111c044899c80d7076cabd802f0172171c19c8267117e37343308491046a267200ad6c3002a004406740158b8e1cfc00a93bd067a0d1200ac6df2af6171c267806b002a5b0c067c2ff0602171c19e80b2802b1c1c02a805100a608c400a406b85fe0c04383873f0cde46949f48fc907c60cf4011806b022903167ea8fad031e3d5a05ac0b5001a2b0401e801f14fa0e2c5278a6725b21fec402890725bd000600f80010656012205cc01f143202d40068a7d1582299c09282fd23ba201c3fe824107b5007e05c8ae1016a00f4560800d0002299c1c8812508e2299c0248707003e2a4405a803d000208fc50c8665159a110405c8ae10e76076c006873f073a1fa456d926b0d22464c39185c309161cfc33480d1000a0ef418f8088803f02d400680012762007a05cc0b5159a00f43ab85c5000202d401e81db158200342d39020816b000488a8289000f000443a80012ad60efc3838ae1000e4b5450c83db14ce0e4c0038a4f063e5964711907880ef03042dd83ad019a4e3403b840312c90006000866903ba0122000c77d15c2001c05c80b5007a14040c6874906a21cfc1bc833f14ce293c50c82f7018a2b841c983db009255ac37b84cf055e1c9c56d867d1aca46d41e280370c2e18541728000818b121c23b40b9816a00f405c80c518062b82062c0b9149e02d4533837914322b341a883930e36591451a83ad063e3f542ae887281731d249d08dea816b1df4016801f172e5b0c1ed8ae106a25ba2059c73f0cd20d82054c45d028502762a392ab08c1024e016811d003d023e94192f50e4a041a027c1a30a4a4a72022d2ab0ab100ce387813a805b27ec05a804f163a00b45ab8045051200cc57c89fb0efa4ec4935917316862c9c5a88b010e7609e2027cb13005a2d5c14483db00662be44fd91dd231a227c2658b550efa4ec404e4045805e27ea019c02d16ae27ec1ed82891686))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac400583672a31001e203800682ff192c32180e105e105e64cd806d80da28144f5802d02fe10840c589f30b3a5c340c8915b13de229c42c817913ce0de4500870f0dea27d49de89a083230be41a98190831728040368a0502fe1084342818b005a5c343af88a710b227ac38796e3214a18444fb92cd00da28144ff817f084227acb869143114e1ff439589ec82ff05fc0368b2e831701b45ac417f82f2279c0c5817e831f19dc9608a1d05b1062e1bc90d104ce1a3c25882ed0cb2119c02c8a1d040237e437f893d2d3d05fe0bc89e706f21a3c25882ed0cb24d5c50e84a882f327ac0368a0506ca05fc4fe870103f627b499787ef213a05e20bfca010cde1c144f5836500da28144f69565114e05e65ac970480db266c3be802d02f21c9450089f70a8201b42a8831f211501b6016877d00d905e6345877d0eee0e143fa91a502f227f44f589e706f64ba411441798efa05e41bc87f482f31df44e8802d00db4ec44d04011802201b203bc01100ed05de0088284804b004401240b3802202ca0b6c0110e3105860088c4e82a7004425e415180220fc20a4c01105d103be00880ee82870044415414180220f5a06bc01101ad026e008809a82170044085405f8022017a09fc01103f104ee00894a6822b00441b041118022206207dc0110fc903e600887de81ef00443ed40238022008a076cabf0ad22b2205dc5cf1e8d02366ea8efc81133e544b08fee80af24d45374055807a0a22029c02f22ad0146046802c80271a2c15b40118022002c009404386f20d32009c05500a60c9c0098011023601440eb92030ab1010600085c4807f0afc1dd401180a601440f080bb11c2004402086770ea6010405d88e1008600fc3be841904c2015c347957480af22f405d88e111b201043be841911d21c6c2109149114e216437a96cf11910106459801100a6014402a8057064a22ec1b28fec8023004402088c106a222f420c80ed23ce0ecc46a85b50841010607680bb11c2014c028805500ae0ec41d6837911d2108445988bb2cb22362008c0ed0026004486f88af00a600fc0208055064e0222076c05300a2078402980550176238419388bd04ee23a41c98fee817723442b488cc814f029c4f140a38e821df42af406d8212275c0b64007a59a10ec8a0823d0e4e1a4cae780072d46052403680a30946550c05d86288147001cb518149259a1c9c34995cf0876450411e84bb00d9001e96684cf063a133c26b86e30daa4b348a087270d26573c03080ed09424abc32087dd043a028c356800727da1612003c4a10c82128c178800b041a1dfc8579485037a0dec2578425000e0a9c0c58a0f0af2284a076c4cf0daa4b3450386ab0d4a028e3a685848103053c079831f06fe035483940678b7e02043be80668103000c2238697059a1d0407b959b050e035434b80ed088e16fc90384b900061d041a580f903a60c7c07d400381da16fc34b87410006111c90384b9068a028c3be80f301020c7c1be89ad01f73fb40d981ad12f5028e00185bf00cf49ac0a0400f8a82163c26486351d4a1822001c00300ce16fc848400380ce003c3be80030ac2563c8be8ffc80cf03cc4d680a30e4a57dc0768067070e16fc00780fb23920e1c8ee91ed02ed03ee05191bd2bee019c00780ed01f6101c96686ab161e2ce42c240fba73e2dac2ad8bc68147028c0768067070e0bf4079800f01f64e7c09f89ad02220f045b58813100a203207dc0a301da019c1c380f3001e4c4c84d91c92311028e07680670b7e003c34b962307660304386838705fa0f1c40a88130ffa201418b8315024608340ea82df02ae499a033c0f301da019c07d811502762e2c051803c8277019c07d800f06da132c44f878f0791045603380fb0de203b4079800f292257dc1c2811517c255045c24115935a04461e09155214d03ee03380f302f2332a051c6f102761504afa88850f16132c853813e80cf03cc6668cff0ace33d2007c1112c0a52440a780f305c203b40078067172a2f2c5d68bc717820e1c2a080a316d626b42da40a38b7e5814a4880c125ce0b1c62f93d526ea41d2033c00f0b7e0444a4096052922053c07982e10d2e1d04171806719fe33a45f58d050a82030416d92e7058e59c462f865504d207ac9ea9375014640d41398f1680cf03b48ee835502c1003e076800f00ce079c378897507b5019e00782e306da04440a780f305c2019cb028cfb0b7e517c36894910d2e2f8c67380c105b64f8c16a82c729e644e41fa904b19c9019e2df945f0da25814a4880ed0d2e04545f480c1058e019c07d411599f61bc4265889b10b2545491e95f50c2215045f38cf901820b6c9f185f104d207aa007c1112922053c079813f001e045209fc47504b1003e076838706b20bf42df811128be1c34a4882e1027e003c378817b2a4e2d943fd80c12d160b5209fd32507b504460a780f301da04fc0a18151022211d40a9817b02f1054e076850117261bc40a990a6822305440a1813f07660e140a780f30b7e03b423c811117262e2c5b08b850e2a1bc4853872511362e3c3fe88592d7257d4a8a8b890a7618442678b870a66084c18c411182a2050c09f83b301da044412c8bab001e2d92088c151028604fc1d98385029e03cc2df80ed0e4a05dca9588d32a4204442b98bd082ef0bf45b486f12ba23044a93853b16c6) (ReplayFast.packedGroup 6 0x70c07f846f0d561ac412581528033153406387270cd21c1c3a686dd06f21cfc51284fd021a0f8406d8019081e026416482270412232c069824a81b71b7c01180db01fe03748bf88f281ff518ca4b81cc81bb0fb422f8bda81b71b7c9d4860303e9031e449852526e102ce1f4834f04da051c0599109025e050205ec00b016a086c3ab801b004a12bc1bc86690e7e06c405e87290eae170400584af06a21a2410f937526de0b741798c6b023e254419c81cd01b60ada05ec6692a96566c33088cb082218045eb40b383aa073c06e80c6803719a439f870702220abc17f8151066e041c05980250436002c05a83790e9a245407f84f909ea046c05e8061283e006c06340ff801612bc3ab82af05fe054405f8107122a0cdc1ff84fd023e153c07f8b3702e6507c4b5816081ff4d64a76816d01fd05ce17f800b095e2cdc0e7941f0a46058600d814101fd006e00d840f07dd047e2e0936f05ba2544b1b41118e7e1c1c10d800b004a12bc05a837906a219a4267816102221d340d88345023e087c1ff84e728f24dbc9ba894305e61024b59840f02e6031c0e6421f80160c7c3ab88fd1ba6421c4438a14836302fc07fc56701fd041e2698301055d02ce1bc87070436009439f81b1055e05843ab800b0e7e1c1c15784cf11fa12bc3428dd3070a1d8445387fd0222108c05a91a50166006405f85670506488c1f586ad0d3a1aacb3b846f28c61024a4b862c817f293450b965915a502ce3ab800b0e7e1c1c15784cf11fa1a146e983850ec2229c3fe8111084602d42b780bf01660a0c187811f0ace041c526872b15a106c60058025095e086c1bc82ff0ade002c05a80ff054e0d442b38887142d02f6449841b039500961bc86690e0e099c34783ad019a55341f486df0362009421194e9017906c6aa686df075a05841ae80cd09621c1c39f891528ee06c210dc00b043610841d6954d06ba1b7c42f81e6817b02f416f421b80160de41a8821b0762288c52c8a7105c6093c17b82ef05422bb45738b5b181a2bc40fb8a9b0dee19948fe421b80160de41a883e904364ec42b7877d15ce288c52c8af10de607ec171824f0cbe47f417b8a7084371c1c9d0800b03cf11a454d41dd8cd2077402e40ff948a297407f8a0e8363145c1f284f481ff1c6cb22405d8436087c02e800b14922ae407f81b104fd03fe38786f7031a140407f8a6125b60bdc45387f30ffa216496891db0e622554106861106120c2cac9953103ee2adc2338d6283631bdc6f18a3714c1017610c8ab904361c3c524821f02f2499445388592dc61844456878f01fe06c40a781db078e0b8411481e700b908a65eb85c70161086610c814e843f086c0a7859304fd086e0d8814f157a08662b583be8363053c0d8877d234a0de49e483b11806000c005915723262abc02a8a9d156a2ae42c68ab70992530210bc2612ae654dc10c820683f31b3455e41f3888e096a0f7c1eb2df2365a0f5c5930b5a00b204bc0971099079e2b3856d077d075e2808541203e4a747d241d38a823ff40aa901e835b4474932410f8e4a06b2071c28726f9027622e8a1b021e027202ac05501c637820c5c0ad28ba2a0a0b1cff71fea17347fc40e58e1e4b6c98586f481a3002c0179158819f03841e84097801623f202ec09701ca033c68d8c770e3e01745f7838f0426025c345868101a2342c0b18259112e2c8c0578c3b05ee35f48ed84ab0c221ffc5cc968d0fd60b8415941638e3e0e3c109833510d620048ed8c3a81a3033c68d8c770e3e01745f7838f012e1a0404091bd1a260344662849d1a3e058c61d837905ee12ac5cc4163a1a2058c68c40d1964601745f78c77071e025c0678d1b06520c6c1da835106b2461468f4097819e346c02e8bef0d02348438b8397224e229c3fe8c3b0e5631da02ec09701a23484392805d198a44ec072c77d0b0901760688d212bee2c8c61d80cf06a60174072877d0316347a072c2ed0cda1a3c8de889880bb01745cc40d19876074c34780cf1a362c8c1cc8c770752347c33481e70962347437b8d652286184430988a71a3248bc38280e52aca1adc1b2841e819f07bc69081d7198a07ac5f78267012e1c9c61d868918ee074c59183a91a3e17bc25880d105da0de489889912a4a4e5416880ce81a330ec5cc836501a20efa0f5c1ef1a42347438780971876585445388592dc618440f58d1d0e1e4b3415d8d0a83df025c393858527da00bc5454163987634746898163063e0efc2a885432115058e3be8d1f02c60efa04bc1ef1a420efc2a8831f0a86025c84541ef9876344c68e81d3164616cc6e48a8a83d7074c59141e78eae113a0ebc7570899074e0058a8a83170e2c1e1830d1025053e5588c4503160d440a78cd900162ccc0e2c38b26c20d6a0d8c77d0fe9053e0a78ab0834f1a2c15e414f829e3114005847c829f069c6028351029e35c46b6870f042d053e055814f0e4a2ac40d6c02f27d9053e6b68551029e183c0ed8c40834f069c6b883af04ee0eac6b741a7956231146b681a7077d068e1b492d923f2429a0b1c369248642920a7c1a3029e058a0d1c60f1aba35bc3788c8902f657d466c88850f1649a40d18ba282c706c43be8875038a0ec40b181ad24d507163be868b035a1de20d8c77d26d606b60178ab0834f0d9c00580d91665068e1df97071ade0de40c5cc45063e)) (q (ReplayFast.packedGroup 6 0x342b28a49277a0d444398a408283159c00640eb949a03ac09b8a5681d7000452c8a4d0176291c2d484430d061ce41cb96fb115203ac52496cf14120b8c83f8a5127d20d4426e41078aca0032082c407000e540a071c00108a1037e684800c817700340828a570176342200dc019003502ee52680e301be051a000c145000102062749740800302ec00680010842538c3688a4d0ad24e8452b4001801a000452580bb0102291c2cb8a410e42050452983f7066a21a44178841087e432c5228a492762041a0a0c0bb001a29040008a4b23260ec45218a4d0ace29140568c1102f629249d88a568177290400681790002292c09281db03ae02b2000c725028a050452b93af10ea539452681510e0e133c05d82950001054600681478aca29220a2c00d149a1df42b48a568283293409bc5690019041e52b81058ad22932071c0e3149203ae6d3800c81c7041425c93bd0e0e26cc46588e701c6518c03d837b07c203ac13581070045037e223873f0cea4ef4346959b11ce232c5eb80df00c610d2023c36906a6011c8578a84826b0bec9a6803a8263002c0ed40938092024a064c0c90d1a0bc2097c3530389047e38d965a8233140c4c640dd893e0372089c6f32171023e3a0808e82231d0c089410d8ca605fa083c743020d041639f81de81e719c407940ff800e4f0a075c6550375039e1d681f081bf0f7c1e940dd81be0f3a06dc7a902f10136026820a81a7011ca5e8a7e819704d40ad815919e502f6098813709ae04141c040bb8d161d0438393ed0cd20dc400040b589260e8c0bf832e816700f40164071863e3a3a025d077033a3d5a022d29322ba0514a5792828043003401780210e4a5952010c0490512133c03882a5005a1c943a0800d008a02cc0ed802f063e00841a1804b064650e403c91512b19012e955804b0a6502ce02480b2808b0124942800d005e00b40ed831f008a562a059c93700e301c4057c02f001901c6057869900e20124392800d25721dec1c2802d07b602cc2bb836f241e18ac67681590662431c40895c9193d02ce44f878f172102be03880a5887a0032038c04900e20124049800d005e0124016800d2b461c9491592b90efa33fa038c09318390126005800d816a01c4006818d014a108405783db0de201245708b590efe499417d88a70c222164a8a8a668093029421080af05da19b4347800d031a1d0402483af2aaa466cb548455062653e401d91070bd6186ca74404994ce003453e838b120a01c46a883db0de2012405780b505fa1c54a9392551352221432d817715b102be006818d00e228640578ae116b20f6c0d684ca815f029421080af14fa1a3c05a838313525834335805e815f2864566800d00e20e2c0af8363231a227c20640a5814a29f40068395015e2b84342807107b61bc4387951b1432098405a877f0e860a940c68acd16b215cc54883450b8e4252057c68b014a29f43a182a5001a063403883db0de202bc5608a672a82286433682bd149e0c7c0d18a91252e01b45668aa301063d62057c3db014a29f402484cf149e01c4378868b0e8600341ca82a5031a299c18f9541143219b413080b3015e042c314838115b61c24ba28ad8815f029453e8743054a00340c681db1546020c0578f4081670a940c685b901ce2a8c0578f570eda3d6a052c0b300e10036566802d001a02ec2dd8aa309122b842c6850100e21cdc1ed956b0e1e0bd497c857314fa229c4528a910ffa21643c58a67149e5abc31a8611084e029490085e706a2133447590fb05524b4205dca6700e202ec05a877f15c20e4c5668a4f063e11ac84682e11502478c99640bb801a00b40388725180657e453e84210167032c53340a5952209ec0244099a1ce0062046d5f702f1022e2c78aa080e302d456f406b958203b40388acb0efa0b4c9d8806a80df1a3425c84471366232c37c406d8d2e0d7a035cac104b2159c55f404195e22b84538871500da288c52c8041084a0bdc1b28ae70e0e218c1bb83d90fee223c85290a300d62b2a036caf108ca1092020cae100da0794020406da7d20d445788a2306f601b432486890d1e1a7c34e936915da12bc8b1912501161c441718abd03ee09d432886f480db4fa41bd806d14460d443828a5915e22b5c03789712c0e48bc45c81e903ee184435586ad15da11bc388808b28c65b8c16c888b095e1f9cb7e406f95c20fac2b28abc80db2b840a383eb008338dc0fc403b85da0974b3340278f36220c37a4025870e577200dd6cf0e0e4e84012801b03b60c7c01380eb063e076c04e8167098e129a013c31f00da156405284a6803700940ed870727425b3c18f801a804b1c1c9d080408037552c0b38ff8803301740ee8379001602d410d8025095e006c05f80bd036200642dd954a8033031c18f87270e1a1b7436f87070e7e006428e81e3059613d414080270caa09ac13683390046046401d81cb283e53ac9be403ba4c20782013c1870076002c2578685016a1c1c2c98759114a44dc45487eb0cd21d341bc818d06521cfc1a78385039206dc04c82e111961ac4ac7811b01e20234059802701763d22013c02700de247c3d1879f0f0a1f240b284448167095c15a820f042229aa04cc0990d56246204cc0dd0816246200cc0c70e4e19a4383874d0dbe0de439f80b3067206042a78019023608ac0c3801d002e) (q (ReplayFast.packedGroup 6 0x488c2b38a5c806f1c3c37b90a3006e220c532909d10d901660639502808f01742678707003600640b5800b063e0034019870f0e7e2a043ac88a710b2428c29d928d0aaa493cb67834101325a246dc80611fea436c6e3827d2762117c1f640418036002c019870f0e7e4b343938a810eb2229c3fe885921461bd429d80410032017438384cf055e25342028142808300cc387801b001605cc52d91db041a564a019c01b0016081400d800b03ce01049d840298e261324137401b80b2011c014828927921d2c0198379001a076c00d802f22664b1402d8167098e05dc18f80fd2881016e7fc930f21ca34da019c04700520a24383805b1b3e33b40e1803280b700a4016805b03d63724006405b808e00a40168d01025e003202cc0292d860a22023c029012500c67ca8f4103363fba014c31f0052076c3be8ffc80531cfc0148031008e00bc0ed80590d9a1c1c946805b0b920c7c7fb8ffd045a013c3a580e12b19016e023802f0171016601480470ad62d32023c02903b60c7c7fe804103cd00c618f802900b2076c0188a87005e04ac7fc403186a601640148031008e126202cc029164200a414b404786a6057c018c38b11ad00a601880290b420e6402d80e5014654c2018c0290b4237241cc805b01ca499445388590e1e1bdc3998047115a1e3c1e382e12dc618441a886772a7204440518de300621c1455a91072d9500c650e81db04c24b5402c92d700620eea023c351141a19dc02340a38e0e28ac02dc0d90053051c0e380292cb205e40178b1b15fe001c337831f03b63fe40b3858103e62c92014c1c7005205e42b58b1a8053076c0bc83670ad62bdc1bc8126800f04a40038cf3005233dc02d802f001605c40ed8b1b0efa043c7fe93c513c5016e094800714f500a66768a7b00162c6c2d08dc8800f016c3ab80a30cee0de413080bf0dee03fc0058acf14ca0e4c9868ad1039e163404b8a810802001cb58810501ae4b3401486d5034a04b40dc80e90d5a1aac07741cf80162b3c1bc8a6507264c345688689001a098433b873f146e03942a0805d00322afc38393bd0e4e133cab982af05fe4e5207fc05b0eae028c1bc80bf0cee03fc0068b5902f20e6493280e5114e017442c93bd214a085c00f8abe81ff0de4a9b81db04c21cfc0178367200a5d047f6816727fa0d143c340bf87b62b4c017800b06ce04c45af90048147016c3ab80a307b62b4c017800b03b602c65af80b08147016c0e780a301fe002c50b80bf03f610841d68267063e29941c9902d046e45fc8b540ff8e1e1d5c0ea858d012e059c0eb83990b424c3423b80ff1b31075e57b885b272657ec5a341d590e65ba458840a39b422b3c00581ef2dd22d1202dc05b0126367a02dc05b005e2b5c0178acf15a6028c1d885bf0b7a2a8455f85410f4e24ac56840a3805e299418f817903b60e44af990aa80b7016c051800b0171028e02d8ad7014602e202dc58d00b6002c56b80a387624de45328acf15a62b44309885b1afa285c210837922bd016e02d8b4d03b61df4855405b8b1a167c2cd805b15ae18bc55f405b863e0d9c0ed8fed06f207540518da500b632a2051c31f021e34fc0ed80a3098e1acc77a41d59776043c5d3412983aa0ca40948ad300162d220eac1d5065204a40e38ad700162d320eac11d029e0ca4b78812900165c920e8d08b09c23e2a090c37b02425d020e7c1cb16e60d9c50b41cb86d60d9405d405b8396558c02d41c5871a07120e6c28d2766087441041cb86d657f20e2c399160904ae2ca8cf6825307140c6812907b605c40ed8ad302b200bc7e2859b16be360c392801f025607640a7412986a60e2c09781c707862b5c40a8859247a2b440948a64838b33bc0978ace83870e6410a41bba1761d720adc15b169106c605683290716057c96f880b0f1a570c36d8219157100de1c98036835b41bc3b6906683471a6489041959e82065c7fc4119a556040c9778118830f57d4446851281d7151c0c340318d1e1adca7c803101d5061e0e6817881bf037c50940ff899e03fa0c0c59313a5022e2cb808a82ff06340ed802f089105ee5348cab0ad63282070c743243203841ab80c882a327840a8974082ef1d0c08a826d004502061bf808082e70e941c9820282db1084155838f14e1058633b957b06f21d5410b415b801615ac016415381fa02120a8c26302f1051e2b58178828b160c0bc4137801602ea08fc00b12a903ae31d87e081c707440ca802c80271d04009404b80963eb206fc06f01be288c08e81371441037e03780df0b1a16a4aa58a108037136400d40df801a01bc2b48a21277a0d444398a0a80df037c56b8ad3142e038c25c844722c62b3c32f954b0b1a19ac075806f14f602fc0f9842081d70d441b693bd15a901be379970b071a2b5403a93bd238a01ba071caa101be2b5c0718ad5001a2b4c2fc88a70fe621640758abf214a02ea075c70f277a133c1a88a1701761bdc92e8a6500b62b3a071ca171542037c56b8ad30de2047c53240df942e003408e8ad515a6132c44d889f0fe621643c78a6506da02ec37e82f706e60c1c0fb90b715c6429430e962f158602360468420817702ec0718a42817702b406f80eb084202ec5238a4d0002296438796f5114e229442c878b028a295c378868f0996282417684e32ba50516526800114b202ec52380df0b52) (ReplayFast.packedGroup 6 0x9607a91f1022d0086242883f0441006e06f8a0e802b02d4034401180362b4a003c011001a001c05d8019152d00460088015007a024c02881db0b8a213405480210022005401e8093109a17140ed80070cee1cfc0b88379047e1e0c0c286a102a500860088015007a024c42685c503b60144003948500424d045d7806300c20c94ac64021802200f40ed80a900a10056008800b03b600540108025109a00ac3be901e80570044005801500420094426811d0aa10096005817103b600bc0038011203a3f1416e82eb019652140508019002e04cc29f803e8043002c0038160802b001c00581610016076c017801102e2010a003c011002a00940108379005e002c0ed8171000e00aa021c0430b923f12021c00b019600642a08c31160d00ae0108379002a002c0b881db005e00444838093012e3f12003c00b0ad6001c6198c4b161205642cd8fc4804300ac00c802080574ef40a68476804b0054008802f004a02b400583db06ce076c01593bd200a154480184b50083166c2ca8d828057004400a800b06f205c401781db004a032c7e2884d0e0a4e82012c705002a004400c813703b600841bc8171004a42dc1f582930402280c04d883109e9009600c81370d0e0a22010c13703b600449de82890aa214f46204015802a006e00c80ba802b0054578811d029a003200ac011158e0034569858f0e7e0054554834b08424b0c452880503160de49de8024802b00446e9800d15a62b1c264912d029a229cb6780bb150617a41c68ae30056303457440118e7e005436b86df0dd600440058137001a006400d802100822a045788ad31506064421085651572010c54b84f909ea04041a382ed01ee01f40f689788087004409b80190016003454b8011001604dc010801915e200340208a8100362a0c0c8842115522b4c1a98565157215342a78149002a1b7c36b873f076e0e348ad88a5100a0cb43158075238a1bac51284fd15c60f6438083470bca117c3088df88083004400d80150dae1bac39f86730042002c02140218082004600a8047002200845ac81db063e3fe408585c6808f004401080bb003205e45698a8302e2057c1dc83a08043004400d8171017600640bc800d03b62b4c541859502be0e847e285b90eda06c4554401b802a1b5c70d4011802a1bac36f86d70cee1cfc00d8171226604241ea826125aa004404280790d420a7a00dc01b004100fe582815d1611008633b95790029006e00a86d728420de40ed80150dd61b7c36b873f0efa00bc00d80c5077213ca00ac015021e02ec00c8015090e05340104033876249e200ac033001a02ec00c8af115a60054383802515060d4c362803f02f1005600a84d700661cfc1578727008500ce023800b0512076c019857d00b9011e00581db2d9e00ce18f83b900363fba00ac73f002a1c1c26782af063e1c9c021800b005e076c0238ff902ce08ec0b7803304723ee2023c0150e7e1c1c26782af0e4e010c005802f03b60c7c7fc816703d608ec0b7801e80870c7c00680bb00322bc45748ad314da164c8c1839305ee229c3fe88f10e560834210825d001a2b4c57885932d520bb434782d900860ee41bc818e808707240d98ff8802b0054005813700322b4c01fc1370032002c0838ab8804b159402e4015804a00cc1dc8015006f076c96b403384c2010a012c6770e7e05c40b7808706f249e403c803f0fa500563ad897d0716005200dc01b038a2c341c58c3880370064032400381e6000a00cc01900360ae4019801900361df418f80250016012452d85411d5a3ac436384c914f500ce00d80190efa21d4005806b00320ae400d402789921c4c2ea879d0441009600d800b001a009400d80190652002c02396a509b20be439e86f70a021c4c2628551004e0c7c74f402586a60be419480190036002c37b80370cee01543898541214a2214441888f100a1fc43fc878f28ba10841d9825d063e01641c3803323b6009483a8123041a4d640444059823a298202ac3290032006c005804780d601062de862e806f1df40904033870e1e5200cc01b00160034019870f0dee0064b718883213a5854210803700822a0447e859300aa359453240418036002c019800d0e1e0064b718883213a00dc1949615084217e437b863723065c14020805514bd00de0b9818125b5006601981c70c22006c005800d00661c3c01b867d0d0a1a0c2108041008e033402a8aa7154212c40e68565010e006202ac13f00ee448c5358ad106a20b841c985930375011e67d92cd14e9010600d800b001a00cc37b8097008201ac52d8541146d010604b801b001600cc34284210d060c7c00686f70082299452f85670dce2972020c6850842033413383ad0cfa003439f8393146e41dc2a085c1158a19a408a821d03f900de00d800b001a00cc387818d0dee00dcb5280410a82015404b8abf14c61d6417b88a7078a1fcc2b3811f04b25b6c18440418036002c019800d006e5a94308818d0dee1404020804702e6296c0c08cfb25b60bdc30988a7078a034c3f9811f2af9011e00d800b0066003401b853b0e7e006402e816b0e0e133c0238059055e0bfc07d4059808e006c00c816902d60174280800b0066003401b853b031a1bdc36f80590806008c135805b05ee33c41e288a7023e1fcc3fe830b222e476202dc611001a2994535861314d2)))) (q (q (ReplayFast.packedGroup 6 0x1c943a080171f323e8c1c881a10b6233747978c83220601fc1898253068a08bc63d40178a761b7436885090a16405488184fb01fa48e47fc400fae823ffc7cb8765033e4012004c0030e4a1b7c368808f017a04e48a780af00c2005c96e80c301c5001e001804700221c94006803d00a204940ed839101a64f140044005800e001400183db00221c340078047024a0e44289818710861b04b4b400f80220014001847707b61c8c38686f10ae6061c6568c7b001e0c4408986110065003e008800307b600142d385730de2061c63d8723195a1324386888511061e2c41b84cb0a222dfc1fb806d190500267d287671f31001e0018c9f000e000c03d4007800a000c1ed870d0de21ccc447878f2b920032002c0030e4a02ca001c00700ae002c0088007000600240028145010d00160c6859b03b60012004c00700221504a068a6c800b40743b2901e8007001c001800b00ad000e001872505ba482c002815500224a740048765028a166c7fc40098d160af4004915700a6514c06d4009870a034a002c0070a76004403a800b005e021c2cd80de8007001c008800900060014043859b01aa00bc03a40058042002400180070e4a003c94e874128a240843b981450f520014335857f0ad231e2007c72526ea170c904908c80070024003801b0e4a154429d80110e461c34001800f005615a46518ca51902123c2bf87a70c2231e4019d22302f500ae0498089008213242b38483126600ac25682ac80131d9401980088043001c008859b0b1e2c44007c01100065cb2004c007002200242cd80b5010d002629d80de800f001c010873700221c8c392804d0a82002401b800301160c7c05d800f210e2b44550898b210100de0048011009a1504003872503b605e401b929d0589013601080090ad22b4a004c5830041001e01083ab005e1d9401087230e4a1b7c026826725ba461c0049375015a009c003843505f501363b980210dbe01341a782610065013602687650ee61c8c3928341230e00240aa937512e60342004c7650ede1d040048dc108ae02b2026c7650ee61c8c39286df2c1a4e341a48909044e0c7c02640338b06009e06780ac804301f400180270ee61dbc2c680110e460274019802f0682035c042805d00f2016c221802080671d9436f80332e8200bc00040d7805e021402e807900b6108419a91190441027603e8003004e1d943b980110e461c9436f92dd005e02142a0831f013a262c845409da0f2420c1c7809c80fb009c3b2877300221c940ed926303a601f2013c011004e166c2c78049016b000c05a402780221c8c39280d50ece035c00180d9063e04dc00582f70dee017403c805b1d52009a06fc725063e421c9b78ff881b3002c04240d783b6403403e8541203a05547fc407d872201f206ad1570762456201bc6d102f2166c0928fb5011e4072008c0110e4a00f40168c9701aa0e443b3803681ab00443928c9701aa2ea43918d8b005a0e443818771075e302c10982bd01ae0c7c82440d7acee434cb4e40d584e2004439281cb003200f4a9140118e4a0042069cffd0ece3fba068c2250099033e006809f0ad201ba066c1932009000600089388103000404040578002015a065c00109d1031e00080d4818b000441d40bf80020dd205ac0012e5502c60008912815b00044d440ab80021052054c0012a25028e0008bc4814300044b4409f800202aa04ec0011801026e000959e8133000446d409780021dfa049c001197502260008ca6810f000458b408580022bba03ec00116b901ee0008d9c80f3000456a40778002288203ac00114dd01a60008ac880cb0004542405f80022aea02ec00115d5016e0008aaa80b3000454c40558002237a024c0011695011e0008cb08087000457940418002321201fc001183900ae0008c7c80470004572401f80020dfa00ec001013e0a3c03d89b6803700045c085831415001e003866b06ae112c34782670e6a017c3a188e7060a006c1d683af019e171c0b38001075a099c3a181db003a54dc1a686590046040c0a8401d8002076c94282eb01d600346c2804f2366007409a83828037000433583570d1e099c3a1830500be48dc00d80cd01ee007c16b81bd0705007e000868f0cd6017c91b82ed0705006e3a18455003300041c140118002219407640078d1e19ac236846f0d723884b894001800e0004017828a800f00040058043007e010400d8019002200b400385ad18a5001e016839908ee0004806802b0002001c80293bd06d632e2008c01b008600fc02080190002011c00f8171002201241b59005067605d45844049803600640038b72803f006c021804700320004003801f009205fc57a4049807e01040008007013a2bda00fc01b008600fc020804720421c3c00080070e7e0dac443856b0afa0bac04e814f08162bfc00f84bf05ba0b9a023c01b008600642d085931611010e021801b003249f40004043803600646314041805e000201fc131000100ae942809c80370004005815b0002002c1ed801b16be043c020401b80360f6c000802b0efa15ac6d4402b81a2000200dc7570002002c0ed802f01620f6a008c56b000300340088001000e15942b3801a800300ac0218ab90056010c01f8abd00320002021c11d01760064578803f8176006456980bb0032072c006859310e629b2015c1070021) (ReplayFast.packedGroup 5 0x562a00fc01d002e006c449831f001216340ed958c803b006c449831f00121634194818d0016000c010801f0352052c08d80f1012e3f647ad8fb100e605943e587cd0f8a1ebc01b908529da422c28480348037007400d80218366007e004858d00060c7c010401b803a006c004801f063e09c42c68003031a0ca404b8fd91f163d6c07a807302ca1f343d288471e363ff40d7943327e204ec09e81d10049007600f831f0012163400b81db003a1d0c00d831f001200340ed866d002a08b200fc01f037e004a00fc01b063e00242c6801f000606a4010c0971ff9007e00b80a3063e00242c6800d03b656349ae8163175e1e0c3588ffc803b06547dc401b8016005c1c2831f0012007c00e819d003604c408c8558803f002c18f87430626004c199401d9e5605f40c48f3b01463d5200dcf6102fa06247c980a31f550026004813100120c7c0178ff88013002400d806d0159006e3a18009003610841a580ac80370a9418f809702da423438183bb036e3ff2004c00d04c2002400d8097034e0ec40018021003a070400f803d00ae0e3c96b401d84c20072010c1ab003b0d3c07c80ac8037002418f8271211a00847fe81ab036e06d49f892fd1fb241e47ad816d054a039c048801d1e35002618f81db01723ff40ed831f04c21d0c04b80ab0cda1a2c0d3802b0626002400d808301c200ec03182d70d6e1bbc103861b21ad00ae00b8031007e37ba009c33b0e860c4c015400980261d0c0649213073e002200fc2ed0065003e0078171003e011c02080c7000a003c00b8049016e00e2024c04d001e005c02080c711260124066404d8082060c00240498eda0ee2023c0c72e81010600781da807f040caa2403d884202c4052803e803b5b5400e4037832e14aa019c3af0345000605f8000805b03dc1cd402b87e61e0a014c5232539000e00197288043000c1d891d4803703741114017805a051401681470091004603f9150801f002c002c005002e004403c801f001e032c0388005010a02ec37b82f9001a1cf400d802900d5006e006800500b6164400780cb003e00ac010831f0359005e00b81790056019c0564017801e001400b818d03b60014006800f071600ac03c818d0b2a006a00bc18d002d00ae00280c480430e241c5808c8037057c0b88438802f026c96740118102003a002c00d001e15a4569800514c9003e006809500c9002600192b8800f002c03a40058de20d64b1640038e4a000c059818d000e000c3a0800d03b60dbc00283850ee61d9cba0902125660cec0cb80a706263d32002c007000600341b7818d03b600140088009001e02bc0ff8341031a076c0ff84770e46)) (q (ReplayFast.packedGroup 4 0x108413383450282016200dc019002e0054009807705c6580200cc0050026006400a8077039602ec0038043010a01d418f96590726419c1d68420800f00540098077001a01e439d800f0176072c00c80710036300c0348085099224a4003401b8026006400a80770396548a00ac0050006009a009c0030009004600781db000600647f64009801e006c009801d002a007c0278029015200441678008802b004c00d92ab003a0c4c0ed8a03001a027c8b080150151007e36b804e802b12fc6c286a70029004636b8011069900760ed8013255600740088182803b000c0ed8017001a02b404f806f0b2a3f1418f81948037076c3a0801b02ce397200dc01b097202b200dc7410e86004c1d389071c86059c32380451c65004e00b81db063e562a008c00300310026325865524ea043425040038012163418f80130022002c001801b003a004c8cd401b82da006a00ec0090b1a0044001800b003a05b40608a80803b00242c680110006004c18f801b812e41e2008c013063e002400b801103b6006a008c26100120c7c009801d002e0ff400f819900223ee200fc26100120c7c009801d07fa3fba00ec017003a007c7f781a11e81007e2609613250500762c6804b0342067c799401b853a3fba009c31f0012163400d8893003a005c00f8c650026) (q (ReplayFast.packedGroup 2 0x16b40028739002601dc04c80550e1e006c02d8683088600342e3856510da002402f88a9114e22940ab92c510b244dc22285630142130c35f86c9099a4974011865f20fe0c84210825104aa00b43c0810301fa1ed404b8a768037005400380430e1e006400b80790b5a5c44456878f00ea005400287430036) (ReplayFast.packedGroup 1 0x500060004005831f0021000e001800e800b00540428019002e0054003804300f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32696 : (runProg 6 (evenMask 217) (s32696,get4 s32696 0) p32696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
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
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6523 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  intro h16 h28 h32 h46 h64 h78 h90 h91 h96 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32696 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R Z7447 u16 16),(R u1 Z5 1)⟩,⟨Z897,(R (R Z4748 u78 78) u124 124),Z897,Z897⟩,⟨Z1799,Z5266,Z1799,Z1799⟩,⟨Z2647,(R Z6098 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z213 65),Z3854,(R Z7715 u28 28),(R u65 Z213 65)⟩,⟨Z1104,(R Z4821 u78 78),Z1104,Z1104⟩,⟨Z1995,(R (R Z5456 u91 91) u109 109),Z1995,Z1995⟩,⟨(R u53 Z2819 53),(R Z6450 u28 28),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4114,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z4930 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,(R Z5571 u112 112),Z2189,Z2189⟩,⟨(R u57 Z2955 57),(R (R Z6792 u16 16) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u46 Z661 46),Z4490,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5100 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 Z2363 46),(R (R Z5789 u109 109) u112 112),(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨Z3317,(R Z7120 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,(R (R Z7487 u16 16) u64 64),(R u65 Z33 65)⟩,⟨Z966,(R Z4766 u78 78),Z966,Z966⟩,⟨(R u4 Z1834 4),Z5302,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2716 u124 124),(R Z6190 u28 28),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z276 u78 78),Z3880,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1127,(R (R Z4851 u78 78) u109 109),Z1127,Z1127⟩,⟨Z2024,(R (R Z5482 u91 91) u109 109),Z2024,Z2024⟩,⟨(R u120 Z2894 120),(R Z6514 u28 28),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4190 u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),Z4978,(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124)⟩,⟨Z2223,Z5671,Z2223,Z2223⟩,⟨(R u57 Z3015 57),Z6846,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z725,Z4582,Z725,Z725⟩,⟨Z1567,Z5136,Z1567,Z1567⟩,⟨Z2411,(R (R Z5825 u109 109) u124 124),Z2411,Z2411⟩,⟨Z3373,(R Z7197 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3722,(R Z7579 u28 28),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4784 u78 78) u90 90) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R (R Z5366 u90 90) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),Z6272,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z327,(R Z3996 u78 78),Z327,Z327⟩,⟨Z1158,(R (R Z4869 u78 78) u112 112),Z1158,Z1158⟩,⟨(R Z2078 u112 112),(R (R Z5507 u91 91) u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2918 57),Z6606,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4258 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1481,Z5028,Z1481,Z1481⟩,⟨Z2248,(R Z5718 u112 112),Z2248,Z2248⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6935 u16 16) u28 28),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z746,(R (R Z4664 u112 112) u124 124),Z746,Z746⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z5176 u112 112),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R (R Z2448 u109 109) u112 112),Z5855,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3422,(R Z7301 u16 16),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3778,(R Z7681 u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),(R (R Z4803 u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,(R (R Z5401 u90 90) u112 112),Z1954,Z1954⟩,⟨(R u53 Z2761 53),(R (R Z6346 u16 16) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4044 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1182,(R (R Z4888 u78 78) u112 112),Z1182,Z1182⟩,⟨(R u46 Z2149 46),(R Z5551 u109 109),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2939 121),(R Z6716 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z618,(R Z4346 u91 91),Z618,Z618⟩,⟨Z1508,Z5059,Z1508,Z1508⟩,⟨Z2310,Z5755,Z2310,Z2310⟩,⟨Z3237,(R Z7042 u28 28),Z3237,Z3237⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4722 u124 124),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1743,Z5223,Z1743,Z1743⟩,⟨Z2576,Z6010,Z2576,Z2576⟩,⟨Z3527,(R Z7418 u16 16),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R Z7455 u16 16),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R Z4752 u78 78) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1813,(R Z5277 u109 109),Z1813,Z1813⟩,⟨Z2660,Z6122,Z2660,Z2660⟩⟩,⟨⟨Z225,Z3861,(R Z7725 u28 28),Z225⟩,⟨Z1113,(R Z4838 u78 78),Z1113,Z1113⟩,⟨Z2005,(R (R Z5465 u91 91) u109 109),Z2005,Z2005⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6470,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4130 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1311 u28 28),(R (R Z4944 u90 90) u109 109),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2196,Z5586,Z2196,Z2196⟩,⟨(R u121 Z2980 121),Z6809,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u46 Z671 46),(R Z4522 u109 109),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u32 Z1555 32),Z5105,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2367 46),(R Z5796 u112 112),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3327,(R Z7126 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,Z7503,(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,(R Z4770 u78 78),Z970,Z970⟩,⟨(R u68 Z1848 68),(R (R (R Z5319 u90 90) u91 91) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z6212,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,Z3884,Z281,Z281⟩,⟨Z1134,(R (R Z4856 u78 78) u124 124),Z1134,Z1134⟩,⟨Z2028,(R (R Z5487 u91 91) u109 109),Z2028,Z2028⟩,⟨(R u120 Z2900 120),(R Z6523 u28 28),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z515,Z4210,Z515,Z515⟩,⟨Z1447,Z5000,Z1447,Z1447⟩,⟨Z2232,(R (R Z5680 u109 109) u112 112),Z2232,Z2232⟩,⟨(R (R Z3050 u91 91) u124 124),Z6888,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z734,(R Z4594 u112 112),Z734,Z734⟩,⟨Z1572,(R Z5158 u112 112),Z1572,Z1572⟩,⟨Z2415,(R (R Z5836 u109 109) u124 124),Z2415,Z2415⟩,⟨Z3382,(R Z7237 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3729,(R (R Z7587 u28 28) u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),(R (R Z4789 u78 78) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),(R (R Z5379 u90 90) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),(R Z6302 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z332,(R Z4012 u78 78),Z332,Z332⟩,⟨Z1164,(R Z4874 u78 78),Z1164,Z1164⟩,⟨(R u57 Z2095 57),(R Z5525 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2926 57),(R Z6626 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4282 u90 90) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,(R (R Z5033 u109 109) u124 124),Z1496,Z1496⟩,⟨Z2266,Z5723,Z2266,Z2266⟩,⟨Z3197,(R Z6941 u16 16),Z3197,Z3197⟩⟩,⟨⟨Z751,(R Z4672 u112 112),Z751,Z751⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z5186,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩,⟨(R u46 Z2455 46),Z5962,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3441,Z7310,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3791,(R Z7689 u28 28),(R u68 Z172 68)⟩,⟨(R u117 Z1065 117),(R (R Z4807 u78 78) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1966,(R Z5421 u91 91),Z1966,Z1966⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6362,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4048 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1209,(R (R Z4895 u78 78) u124 124),Z1209,Z1209⟩,⟨Z2166,Z5557,Z2166,Z2166⟩,⟨(R u121 Z2943 121),(R Z6733 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z637,(R Z4368 u91 91),Z637,Z637⟩,⟨(R u32 Z1513 32),(R Z5070 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2351 46),(R Z5762 u109 109),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3245,(R Z7072 u16 16),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z840 65),(R Z4734 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,(R Z5232 u124 124),Z1752,Z1752⟩,⟨Z2585,Z6034,Z2585,Z2585⟩,⟨Z3538,(R Z7429 u16 16),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R Z7468 u16 16),(R u65 Z24 65)⟩,⟨Z930,(R Z4757 u78 78),Z930,Z930⟩,⟨Z1817,(R Z5287 u109 109),Z1817,Z1817⟩,⟨Z2666,Z6142,Z2666,Z2666⟩⟩,⟨⟨Z249,Z3866,(R Z7740 u64 64),Z249⟩,⟨Z1118,(R (R Z4842 u78 78) u112 112),Z1118,Z1118⟩,⟨Z2012,(R Z5471 u91 91),Z2012,Z2012⟩,⟨(R u117 Z2843 117),(R Z6494 u28 28),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z446,Z4154,Z446,Z446⟩,⟨Z1355,(R (R Z4958 u91 91) u109 109),Z1355,Z1355⟩,⟨Z2210,Z5661,Z2210,Z2210⟩,⟨(R u57 Z3001 57),(R Z6829 u28 28),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z717,Z4530,Z717,Z717⟩,⟨(R u32 Z1559 32),Z5110,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2403,(R Z5801 u112 112),Z2403,Z2403⟩,⟨Z3341,(R Z7173 u16 16),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3689,(R Z7515 u28 28),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R Z4775 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),(R Z5331 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),(R Z6234 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z302,(R Z3978 u78 78),Z302,Z302⟩,⟨Z1146,(R (R Z4860 u78 78) u109 109),Z1146,Z1146⟩,⟨Z2052,(R (R Z5492 u91 91) u112 112),Z2052,Z2052⟩,⟨(R u120 Z2905 120),(R (R Z6531 u28 28) u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4226 u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1471,Z5012,Z1471,Z1471⟩,⟨Z2237,(R Z5687 u112 112),Z2237,Z2237⟩,⟨(R (R Z3074 u28 28) u64 64),Z6904,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z738,(R (R Z4624 u109 109) u112 112),Z738,Z738⟩,⟨Z1595,(R (R Z5165 u109 109) u112 112),Z1595,Z1595⟩,⟨Z2419,(R Z5841 u112 112),Z2419,Z2419⟩,⟨Z3388,(R (R Z7247 u28 28) u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3738,(R Z7640 u28 28),(R u68 Z160 68)⟩,⟨(R u53 Z1030 53),(R (R Z4793 u78 78) u90 90),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1919 u109 109),(R Z5389 u90 90),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2749 117),(R Z6314 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4024 u78 78) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1172,(R (R Z4878 u78 78) u109 109),Z1172,Z1172⟩,⟨(R u121 Z2117 121),(R Z5534 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2930 121),Z6646,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4302 u90 90) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1500,(R Z5037 u112 112),Z1500,Z1500⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z5730 u109 109),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R Z3207 u110 110),Z6976,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z755,Z4686,Z755,Z755⟩,⟨(R u65 Z1698 65),(R Z5207 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z5978,Z2507,Z2507⟩,⟨Z3467,(R Z7342 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3806,(R Z7695 u28 28),(R u1 Z180 1)⟩,⟨Z1076,(R (R Z4812 u78 78) u91 91),Z1076,Z1076⟩,⟨Z1973,(R (R Z5428 u91 91) u124 124),Z1973,Z1973⟩,⟨(R u117 Z2785 117),Z6394,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z387,Z4082,Z387,Z387⟩,⟨(R u120 Z1221 120),(R (R Z4902 u78 78) u124 124),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2178,(R Z5561 u109 109),Z2178,Z2178⟩,⟨(R u57 Z2947 57),(R Z6764 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4410 u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1517,(R Z5078 u90 90),Z1517,Z1517⟩,⟨(R u46 Z2355 46),(R Z5767 u109 109),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3255,(R Z7084 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z851 65),(R Z4739 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,(R Z5250 u109 109),Z1762,Z1762⟩,⟨Z2608,(R Z6058 u28 28),Z2608,Z2608⟩,⟨Z3564,(R (R Z7436 u16 16) u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,(R Z7476 u16 16),(R u65 Z29 65)⟩,⟨Z941,(R (R Z4761 u78 78) u112 112),Z941,Z941⟩,⟨(R u4 Z1827 4),(R Z5292 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2680,Z6162,Z2680,Z2680⟩⟩,⟨⟨Z258,Z3875,(R Z7826 u64 64),Z258⟩,⟨Z1123,(R Z4847 u78 78),Z1123,Z1123⟩,⟨Z2018,(R Z5476 u91 91),Z2018,Z2018⟩,⟨(R u117 Z2847 117),(R Z6506 u28 28),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z470,(R Z4178 u124 124),Z470,Z470⟩,⟨(R Z1366 u28 28),(R Z4965 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2219,Z5666,Z2219,Z2219⟩,⟨(R u57 Z3011 57),(R Z6836 u28 28),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z721,(R Z4562 u112 112),Z721,Z721⟩,⟨(R u32 Z1563 32),Z5128,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2407,(R (R Z5818 u109 109) u112 112),Z2407,Z2407⟩,⟨Z3355,(R Z7193 u16 16),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3696,(R (R Z7521 u28 28) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4779 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),(R Z5339 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),(R Z6250 u28 28),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z316,(R (R Z3986 u78 78) u90 90),Z316,Z316⟩,⟨Z1154,(R (R Z4865 u78 78) u124 124),Z1154,Z1154⟩,⟨(R u120 Z2059 120),(R Z5498 u91 91),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2909 120),Z6578,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R Z545 u91 91),Z4246,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1475,(R Z5018 u124 124),Z1475,Z1475⟩,⟨Z2241,(R Z5692 u112 112),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6919,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z742,(R Z4650 u112 112),Z742,Z742⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5170 u109 109),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2444,(R Z5846 u112 112),Z2444,Z2444⟩,⟨Z3415,(R (R Z7296 u16 16) u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3756,(R Z7659 u64 64),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),(R (R Z4798 u78 78) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1937,(R (R Z5396 u90 90) u109 109),Z1937,Z1937⟩,⟨Z2753,(R Z6330 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4040 u78 78) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1178,(R (R Z4883 u78 78) u112 112),Z1178,Z1178⟩,⟨Z2136,(R Z5543 u109 109),Z2136,Z2136⟩,⟨(R u121 Z2935 121),Z6666,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z602,(R Z4322 u91 91),Z602,Z602⟩,⟨(R u32 Z1504 32),Z5045,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5736 u112 112),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3232 u64 64),(R Z6989 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4702,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1712,(R (R Z5215 u91 91) u112 112),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5994,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,(R (R Z7352 u28 28) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3835,(R (R Z7704 u28 28) u64 64),(R u65 Z206 65)⟩,⟨Z1100,(R Z4817 u78 78),Z1100,Z1100⟩,⟨Z1977,(R (R Z5446 u91 91) u109 109),Z1977,Z1977⟩,⟨(R u117 Z2789 117),Z6422,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4094 u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),(R Z4914 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u110 110),(R Z5566 u112 112),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2951 57),(R Z6784 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z657,(R Z4482 u109 109),Z657,Z657⟩,⟨Z1535,(R Z5087 u90 90),Z1535,Z1535⟩,⟨(R u46 Z2359 46),(R Z5772 u112 112),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3261,Z7108,Z3261,Z3261⟩⟩,⟨⟨Z879,(R (R Z4743 u78 78) u109 109),Z879,Z879⟩,⟨Z1787,Z5257,Z1787,Z1787⟩,⟨Z2623,Z6078,Z2623,Z2623⟩,⟨Z3572,(R (R Z7441 u16 16) u28 28),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3589,(R Z7448 u16 16),(R u1 Z14 1)⟩,⟨(R Z911 u90 90),(R Z4749 u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1802,Z5267,Z1802,Z1802⟩,⟨Z2648,Z6102,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z214 65),Z3858,(R (R Z7717 u28 28) u64 64),(R u65 Z214 65)⟩,⟨Z1105,(R (R Z4823 u78 78) u124 124),Z1105,Z1105⟩,⟨Z1998,(R (R Z5457 u91 91) u112 112),Z1998,Z1998⟩,⟨(R u53 Z2820 53),Z6458,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4118,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u91 91),Z4936,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2190,Z5576,Z2190,Z2190⟩,⟨(R u57 Z2956 57),(R Z6795 u28 28),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u46 Z662 46),(R Z4502 u124 124),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5101 u91 91),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u46 Z2364 46),(R (R Z5793 u109 109) u124 124),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3319,(R Z7122 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z7490 u28 28),(R u65 Z34 65)⟩,⟨(R Z967 u91 91),(R Z4767 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1836 4),Z5305,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z6202,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z277,Z3881,Z277,Z277⟩,⟨Z1128,(R (R Z4852 u78 78) u112 112),Z1128,Z1128⟩,⟨Z2025,(R (R Z5483 u91 91) u109 109),Z2025,Z2025⟩,⟨(R u120 Z2896 120),(R Z6515 u28 28),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z493,(R Z4194 u91 91),Z493,Z493⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),Z4992,(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,⟨Z2224,(R Z5672 u109 109),Z2224,Z2224⟩,⟨(R u121 Z3036 121),Z6860,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z729 u16 16),Z4586,(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1568,(R Z5149 u109 109),Z1568,Z1568⟩,⟨Z2412,(R Z5826 u109 109),Z2412,Z2412⟩,⟨Z3375,(R Z7199 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3724,(R Z7580 u28 28),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4785 u78 78) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),(R Z5373 u90 90),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),Z6284,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z328,(R Z4004 u78 78),Z328,Z328⟩,⟨Z1160,(R Z4870 u78 78),Z1160,Z1160⟩,⟨Z2083,(R Z5508 u91 91),Z2083,Z2083⟩,⟨(R u57 Z2920 57),Z6610,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4266 u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1485,(R (R Z5029 u109 109) u112 112),Z1485,Z1485⟩,⟨Z2254,Z5719,Z2254,Z2254⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6936 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z747,(R Z4666 u112 112),Z747,Z747⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z5177 u112 112),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩,⟨(R (R Z2449 u109 109) u112 112),Z5856,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3424,(R Z7302 u16 16),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3780,(R Z7686 u64 64),(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),(R (R Z4804 u78 78) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1957,(R (R Z5402 u90 90) u112 112),Z1957,Z1957⟩,⟨(R u53 Z2762 53),(R (R Z6348 u16 16) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4045 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1184 32),(R (R Z4891 u78 78) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2151,(R Z5552 u112 112),Z2151,Z2151⟩,⟨(R u121 Z2940 121),Z6718,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z619,(R (R Z4358 u91 91) u124 124),Z619,Z619⟩,⟨Z1509,Z5063,Z1509,Z1509⟩,⟨Z2321,Z5756,Z2321,Z2321⟩,⟨Z3242,(R Z7053 u16 16),Z3242,Z3242⟩⟩,⟨⟨Z811,(R Z4726 u124 124),Z811,Z811⟩,⟨Z1746,Z5226,Z1746,Z1746⟩,⟨Z2579,Z6018,Z2579,Z2579⟩,⟨Z3528,(R (R Z7423 u16 16) u28 28),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R Z7456 u16 16),(R u65 Z21 65)⟩,⟨(R Z916 u90 90),(R (R Z4753 u78 78) u91 91),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1814,(R Z5278 u112 112),Z1814,Z1814⟩,⟨Z2661,(R Z6126 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z228,Z3862,(R (R Z7726 u28 28) u64 64),Z228⟩,⟨Z1114,(R Z4839 u78 78),Z1114,Z1114⟩,⟨Z2007,(R (R Z5466 u91 91) u112 112),Z2007,Z2007⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6474,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4134,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1312 u28 28),(R (R Z4945 u90 90) u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2198,Z5653,Z2198,Z2198⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z6818 u28 28),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R u46 Z672 46),(R Z4524 u109 109),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R u32 Z1556 32),Z5106,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u46 Z2368 46),(R Z5797 u112 112),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3331,(R (R Z7127 u28 28) u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3683,(R Z7511 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R Z4772 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),(R (R (R Z5320 u90 90) u91 91) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z6214,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z289,Z3885,Z289,Z289⟩,⟨Z1135,(R Z4857 u78 78),Z1135,Z1135⟩,⟨Z2029,(R (R Z5488 u91 91) u112 112),Z2029,Z2029⟩,⟨(R u120 Z2902 120),(R Z6526 u28 28),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z523,Z4214,Z523,Z523⟩,⟨Z1450,(R Z5004 u109 109),Z1450,Z1450⟩,⟨Z2233,(R (R Z5684 u109 109) u124 124),Z2233,Z2233⟩,⟨Z3060,(R Z6890 u28 28),Z3060,Z3060⟩⟩,⟨⟨Z735,Z4598,Z735,Z735⟩,⟨Z1573,(R Z5162 u124 124),Z1573,Z1573⟩,⟨Z2416,(R Z5837 u109 109),Z2416,Z2416⟩,⟨Z3384,(R Z7238 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3733,Z7602,(R u4 Z153 4)⟩,⟨Z1018,(R (R Z4790 u78 78) u90 90),Z1018,Z1018⟩,⟨(R u117 Z1907 117),(R (R Z5382 u90 90) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),(R (R Z6305 u16 16) u28 28),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z333,(R (R Z4018 u78 78) u109 109),Z333,Z333⟩,⟨Z1165,(R Z4875 u78 78),Z1165,Z1165⟩,⟨(R u57 Z2100 57),(R Z5529 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2927 57),Z6630,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4286 u90 90) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1497,(R Z5034 u109 109),Z1497,Z1497⟩,⟨Z2267,Z5724,Z2267,Z2267⟩,⟨Z3199,(R Z6943 u16 16),Z3199,Z3199⟩⟩,⟨⟨Z752,Z4674,Z752,Z752⟩,⟨(R u1 Z1663 1),(R Z5190 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2456 46),Z5966,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3445,Z7323,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3792,(R Z7691 u28 28),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R (R Z4808 u78 78) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,(R Z5422 u91 91),Z1969,Z1969⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6370,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4062 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1211,(R Z4896 u78 78),Z1211,Z1211⟩,⟨Z2171,Z5558,Z2171,Z2171⟩,⟨(R u121 Z2944 121),(R Z6737 u28 28),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z639,Z4374,Z639,Z639⟩,⟨(R u32 Z1514 32),Z5071,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u46 Z2352 46),(R Z5763 u109 109),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3246,(R Z7073 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4735 u78 78) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z5233,Z1755,Z1755⟩,⟨Z2601,(R Z6042 u16 16),Z2601,Z2601⟩,⟨Z3540,(R (R Z7433 u16 16) u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R Z7469 u16 16),(R u65 Z25 65)⟩,⟨Z935,(R Z4758 u78 78),Z935,Z935⟩,⟨Z1818,(R (R Z5289 u109 109) u124 124),Z1818,Z1818⟩,⟨Z2668,Z6146,Z2668,Z2668⟩⟩,⟨⟨Z250,Z3868,(R Z7767 u64 64),Z250⟩,⟨Z1119,(R Z4843 u78 78),Z1119,Z1119⟩,⟨Z2013,(R Z5472 u91 91),Z2013,Z2013⟩,⟨(R u117 Z2844 117),(R Z6497 u28 28),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z459,(R Z4158 u109 109),Z459,Z459⟩,⟨Z1358,(R (R Z4959 u91 91) u112 112),Z1358,Z1358⟩,⟨Z2212,Z5663,Z2212,Z2212⟩,⟨(R u57 Z3002 57),(R Z6830 u28 28),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z718,Z4546,Z718,Z718⟩,⟨(R u32 Z1560 32),(R Z5112 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2404,Z5802,Z2404,Z2404⟩,⟨Z3351,(R Z7177 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3690,(R Z7516 u28 28),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4776 u78 78) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R (R Z5332 u90 90) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R Z6236 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z303,(R Z3980 u78 78),Z303,Z303⟩,⟨Z1150,(R (R Z4861 u78 78) u112 112),Z1150,Z1150⟩,⟨(R Z2053 u56 56),(R (R Z5493 u91 91) u112 112),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2906 120),Z6538,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z541,Z4230,Z541,Z541⟩,⟨Z1472,(R Z5013 u109 109),Z1472,Z1472⟩,⟨Z2238,(R Z5688 u112 112),Z2238,Z2238⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6906 u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z739,(R (R Z4638 u109 109) u124 124),Z739,Z739⟩,⟨Z1599,(R Z5166 u109 109),Z1599,Z1599⟩,⟨Z2420,(R Z5842 u112 112),Z2420,Z2420⟩,⟨Z3390,(R Z7264 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3739,(R Z7641 u28 28),(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),(R (R Z4794 u78 78) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,(R (R (R Z5390 u90 90) u109 109) u112 112),Z1924,Z1924⟩,⟨(R u117 Z2750 117),(R Z6318 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4026 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1175,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1175,Z1175⟩,⟨(R u121 Z2119 121),(R Z5535 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2932 121),Z6654,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4306 u90 90),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1501 32),(R (R Z5039 u112 112) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2290 u112 112),(R Z5731 u109 109),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R Z3208 u110 110),(R Z6981 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z756,Z4690,Z756,Z756⟩,⟨(R u65 Z1700 65),(R Z5208 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5982,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3488,(R Z7343 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3823,(R (R Z7696 u28 28) u64 64),(R u1 Z186 1)⟩,⟨Z1088,(R Z4814 u78 78),Z1088,Z1088⟩,⟨(R Z1974 u110 110),(R Z5429 u91 91),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2786 117),(R Z6406 u28 28),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4086,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),(R Z4903 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2182,(R (R Z5563 u109 109) u124 124),Z2182,Z2182⟩,⟨(R u57 Z2948 57),(R Z6768 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4414,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1518,(R (R Z5080 u90 90) u109 109),Z1518,Z1518⟩,⟨(R u46 Z2356 46),(R Z5768 u112 112),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3256,Z7085,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z854 65),(R Z4740 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,(R Z5251 u112 112),Z1763,Z1763⟩,⟨Z2609,Z6066,Z2609,Z2609⟩,⟨Z3566,(R (R Z7437 u16 16) u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,(R (R Z7478 u16 16) u64 64),(R u65 Z30 65)⟩,⟨Z944,(R Z4762 u78 78),Z944,Z944⟩,⟨(R u4 Z1828 4),(R (R Z5295 u112 112) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2693 120),Z6170,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z264,Z3876,Z264,Z264⟩,⟨Z1124,(R Z4848 u78 78),Z1124,Z1124⟩,⟨Z2021,(R (R Z5478 u91 91) u124 124),Z2021,Z2021⟩,⟨(R u117 Z2848 117),(R Z6510 u28 28),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4182,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1367,(R Z4971 u109 109),Z1367,Z1367⟩,⟨Z2220,Z5667,Z2220,Z2220⟩,⟨(R u57 Z3012 57),(R (R Z6838 u28 28) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z722,Z4566,Z722,Z722⟩,⟨Z1564,(R Z5130 u109 109),Z1564,Z1564⟩,⟨Z2408,(R (R (R Z5820 u109 109) u112 112) u124 124),Z2408,Z2408⟩,⟨Z3357,(R Z7194 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3716,(R Z7567 u28 28),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4781 u78 78) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R Z5353 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z6262,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z317,(R (R Z3988 u78 78) u90 90),Z317,Z317⟩,⟨Z1155,(R Z4866 u78 78),Z1155,Z1155⟩,⟨(R u120 Z2066 120),(R Z5501 u91 91),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 Z2910 120),Z6580,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z546,Z4250,Z546,Z546⟩,⟨Z1476,(R Z5021 u109 109),Z1476,Z1476⟩,⟨Z2242,(R Z5709 u109 109),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6921 u28 28),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z743,(R Z4652 u112 112),Z743,Z743⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5171 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2445,(R (R Z5850 u112 112) u124 124),Z2445,Z2445⟩,⟨Z3417,(R Z7297 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3757,(R Z7666 u64 64),(R u68 Z165 68)⟩,⟨(R u53 Z1041 53),(R (R Z4799 u78 78) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u46 Z1939 46),(R (R Z5397 u90 90) u112 112),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2758 53),(R Z6338 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4041 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1179,(R (R Z4884 u78 78) u112 112),Z1179,Z1179⟩,⟨Z2140,(R Z5544 u112 112),Z2140,Z2140⟩,⟨(R u121 Z2936 121),Z6678,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z603,(R Z4326 u91 91),Z603,Z603⟩,⟨Z1505,Z5046,Z1505,Z1505⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5737 u112 112),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R Z3233 u64 64),(R (R Z6991 u28 28) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4704,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1729,(R (R Z5219 u91 91) u124 124),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5998,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3500,(R (R Z7400 u16 16) u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3837,(R Z7707 u28 28),(R u65 Z207 65)⟩,⟨Z1101,(R (R Z4818 u78 78) u109 109),Z1101,Z1101⟩,⟨Z1982,(R (R Z5447 u91 91) u112 112),Z1982,Z1982⟩,⟨Z2806,Z6426,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z415 65),Z4098,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),Z4919,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2186,(R Z5567 u112 112),Z2186,Z2186⟩,⟨(R u57 Z2952 57),(R Z6787 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z658,(R Z4484 u109 109),Z658,Z658⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5090 u91 91),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u46 Z2360 46),(R Z5773 u112 112),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3263,(R Z7117 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z882,(R (R Z4744 u78 78) u112 112),Z882,Z882⟩,⟨Z1788,Z5259,Z1788,Z1788⟩,⟨Z2634,Z6080,Z2634,Z2634⟩,⟨Z3574,(R (R Z7442 u16 16) u28 28),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3591,(R Z7450 u16 16),(R u1 Z17 1)⟩,⟨Z913,(R Z4750 u78 78),Z913,Z913⟩,⟨Z1805,(R Z5269 u109 109),Z1805,Z1805⟩,⟨Z2649,(R Z6110 u16 16),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z218 65),Z3859,(R (R Z7722 u28 28) u64 64),(R u65 Z218 65)⟩,⟨Z1108,(R Z4824 u78 78),Z1108,Z1108⟩,⟨Z2003,(R Z5462 u91 91),Z2003,Z2003⟩,⟨(R u53 Z2821 53),Z6462,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4122,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,(R Z4938 u90 90),Z1305,Z1305⟩,⟨Z2193,(R Z5584 u124 124),Z2193,Z2193⟩,⟨(R u121 Z2977 121),Z6796,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z669,Z4514,Z669,Z669⟩,⟨Z1553,Z5103,Z1553,Z1553⟩,⟨(R u46 Z2365 46),(R Z5794 u109 109),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3321,(R Z7123 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7501 u28 28),Z35⟩,⟨(R Z968 u91 91),(R (R Z4768 u78 78) u90 90),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1837 4),(R Z5311 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z6206,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3882,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1129,(R Z4853 u78 78),Z1129,Z1129⟩,⟨Z2026,(R (R (R Z5485 u91 91) u109 109) u124 124),Z2026,Z2026⟩,⟨(R u120 Z2897 120),(R Z6521 u28 28),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z512,(R Z4196 u91 91),Z512,Z512⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z4994 u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2225,(R Z5673 u112 112),Z2225,Z2225⟩,⟨(R u121 Z3037 121),Z6871,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z732,(R Z4590 u109 109),Z732,Z732⟩,⟨Z1569,(R Z5150 u112 112),Z1569,Z1569⟩,⟨Z2413,(R Z5827 u109 109),Z2413,Z2413⟩,⟨Z3376,(R (R Z7201 u16 16) u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3725,(R Z7583 u28 28),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4787 u78 78) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1888 53),(R (R Z5374 u90 90) u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2742 117),(R Z6294 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z329,(R Z4008 u78 78),Z329,Z329⟩,⟨Z1161,(R Z4871 u78 78),Z1161,Z1161⟩,⟨(R u57 Z2086 57),Z5522,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2921 57),Z6618,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4270 u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1487,(R Z5030 u109 109),Z1487,Z1487⟩,⟨Z2261,Z5720,Z2261,Z2261⟩,⟨Z3158,(R Z6937 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z748,(R Z4668 u112 112),Z748,Z748⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5182,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R (R Z2450 u109 109) u112 112),Z5868,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3425,(R Z7304 u16 16),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3784,(R Z7687 u64 64),(R u68 Z170 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1962,(R Z5411 u90 90),Z1962,Z1962⟩,⟨(R u53 Z2763 53),Z6350,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4046 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1196 32),(R Z4892 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u46 Z2154 46),Z5553,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2941 121),Z6721,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z620,(R Z4362 u91 91),Z620,Z620⟩,⟨(R u32 Z1511 32),Z5064,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u46 Z2349 46),(R Z5758 u124 124),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3243,(R Z7057 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R u1 Z814 1),Z4730,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1749,(R Z5227 u109 109),Z1749,Z1749⟩,⟨Z2581,Z6022,Z2581,Z2581⟩,⟨Z3530,(R Z7424 u16 16),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R Z7458 u16 16),(R u65 Z22 65)⟩,⟨Z917,(R Z4754 u78 78),Z917,Z917⟩,⟨Z1815,Z5283,Z1815,Z1815⟩,⟨Z2662,Z6129,Z2662,Z2662⟩⟩,⟨⟨Z243,Z3863,(R (R Z7731 u28 28) u64 64),Z243⟩,⟨Z1115,(R Z4840 u78 78),Z1115,Z1115⟩,⟨Z2008,(R Z5467 u91 91),Z2008,Z2008⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6482,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z436,Z4142,Z436,Z436⟩,⟨Z1313,(R Z4951 u90 90),Z1313,Z1313⟩,⟨Z2202,(R Z5655 u109 109),Z2202,Z2202⟩,⟨Z2999,Z6819,Z2999,Z2999⟩⟩,⟨⟨Z705,(R Z4526 u112 112),Z705,Z705⟩,⟨(R u32 Z1557 32),(R Z5107 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2401,(R (R Z5799 u112 112) u124 124),Z2401,Z2401⟩,⟨Z3337,Z7134,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,(R Z7513 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R Z4773 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),(R (R Z5325 u90 90) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z6222,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z291,Z3886,Z291,Z291⟩,⟨Z1136,(R Z4858 u78 78),Z1136,Z1136⟩,⟨Z2030,(R (R Z5489 u91 91) u112 112),Z2030,Z2030⟩,⟨(R u120 Z2903 120),(R (R Z6529 u28 28) u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z526,Z4220,Z526,Z526⟩,⟨Z1469,(R Z5005 u112 112),Z1469,Z1469⟩,⟨Z2234,(R Z5685 u109 109),Z2234,Z2234⟩,⟨Z3066,Z6892,Z3066,Z3066⟩⟩,⟨⟨Z736,Z4602,Z736,Z736⟩,⟨Z1593,Z5163,Z1593,Z1593⟩,⟨Z2417,(R Z5838 u112 112),Z2417,Z2417⟩,⟨Z3385,(R Z7239 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3735,(R Z7604 u64 64),(R u4 Z154 4)⟩,⟨Z1023,(R (R (R Z4791 u78 78) u90 90) u109 109),Z1023,Z1023⟩,⟨(R u117 Z1909 117),(R (R Z5383 u90 90) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2747 117),(R (R Z6306 u16 16) u28 28),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,(R (R Z4020 u78 78) u109 109),Z334,Z334⟩,⟨Z1167,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1167,Z1167⟩,⟨(R u57 Z2102 57),Z5530,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),Z6634,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4290 u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1498,(R Z5035 u109 109),Z1498,Z1498⟩,⟨Z2270,(R (R Z5725 u109 109) u112 112),Z2270,Z2270⟩,⟨(R Z3205 u110 110),(R (R Z6945 u16 16) u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z753,Z4676,Z753,Z753⟩,⟨(R u65 Z1689 65),(R Z5191 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,(R Z5970 u16 16),Z2459,Z2459⟩,⟨Z3446,(R Z7332 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3801,(R Z7692 u28 28),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1971 u110 110),(R (R Z5423 u91 91) u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6374,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z379 68),Z4066,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u120 Z1212 120),(R Z4897 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2176,(R (R Z5559 u109 109) u112 112),Z2176,Z2176⟩,⟨(R u121 Z2945 121),Z6738,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4382,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1515 32),Z5072,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 Z2353 46),(R (R Z5765 u109 109) u124 124),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3247,(R Z7079 u16 16),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4736 u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1760,Z5234,Z1760,Z1760⟩,⟨Z2602,Z6050,Z2602,Z2602⟩,⟨Z3550,(R (R Z7434 u16 16) u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R Z7471 u16 16),(R u65 Z27 65)⟩,⟨Z938,(R Z4759 u78 78),Z938,Z938⟩,⟨(R u4 Z1822 4),(R Z5290 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2674,Z6150,Z2674,Z2674⟩⟩,⟨⟨Z251,Z3873,(R Z7795 u64 64),Z251⟩,⟨Z1121,(R Z4844 u78 78),Z1121,Z1121⟩,⟨Z2014,(R (R Z5473 u91 91) u109 109),Z2014,Z2014⟩,⟨(R u117 Z2845 117),(R Z6498 u28 28),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z461,(R Z4162 u112 112),Z461,Z461⟩,⟨(R Z1363 u28 28),(R (R Z4963 u91 91) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2215,(R Z5664 u109 109),Z2215,Z2215⟩,⟨(R u57 Z3003 57),(R Z6831 u28 28),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z719,Z4554,Z719,Z719⟩,⟨(R u32 Z1561 32),Z5113,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2405,(R Z5804 u124 124),Z2405,Z2405⟩,⟨Z3352,(R (R Z7191 u16 16) u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3691,(R Z7517 u28 28),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4777 u78 78) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R (R Z5333 u90 90) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),Z6246,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z304,(R Z3982 u78 78),Z304,Z304⟩,⟨Z1151,(R Z4862 u78 78),Z1151,Z1151⟩,⟨(R Z2055 u56 56),(R Z5494 u91 91),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 Z2907 120),Z6558,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z543 u91 91),Z4234,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1473,(R Z5014 u112 112),Z1473,Z1473⟩,⟨Z2239,(R (R Z5690 u112 112) u124 124),Z2239,Z2239⟩,⟨(R (R Z3078 u28 28) u64 64),Z6907,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z740,(R Z4646 u109 109),Z740,Z740⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5167 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2421,(R (R Z5844 u112 112) u124 124),Z2421,Z2421⟩,⟨Z3412,Z7284,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3741,(R (R Z7642 u28 28) u64 64),(R u68 Z162 68)⟩,⟨(R u53 Z1033 53),(R (R (R Z4796 u78 78) u90 90) u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1931,(R (R (R Z5394 u90 90) u109 109) u124 124),Z1931,Z1931⟩,⟨(R u117 Z2751 117),(R Z6322 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4032 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1176,(R (R Z4881 u78 78) u109 109),Z1176,Z1176⟩,⟨(R u121 Z2123 121),Z5541,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),Z6662,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4310 u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1502 32),(R Z5040 u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5733 u112 112),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R Z3209 u110 110),(R Z6982 u28 28),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z757,Z4692,Z757,Z757⟩,⟨(R u65 Z1703 65),(R Z5212 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5985 u28 28),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3489,(R Z7344 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3830,(R Z7700 u28 28),(R u1 Z192 1)⟩,⟨Z1097,(R Z4815 u78 78),Z1097,Z1097⟩,⟨(R Z1975 u110 110),(R Z5430 u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2787 117),Z6414,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4090 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R Z4905 u90 90),Z1235,Z1235⟩,⟨(R Z2183 u110 110),(R Z5564 u109 109),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2949 57),(R (R Z6782 u16 16) u28 28),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4418,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1519,(R (R Z5081 u90 90) u112 112),Z1519,Z1519⟩,⟨(R u46 Z2357 46),(R Z5769 u112 112),(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨Z3258,Z7098,Z3258,Z3258⟩⟩,⟨⟨Z859,(R Z4741 u78 78),Z859,Z859⟩,⟨Z1765,(R Z5255 u124 124),Z1765,Z1765⟩,⟨Z2611,Z6070,Z2611,Z2611⟩,⟨Z3568,(R (R Z7438 u16 16) u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3633,(R Z7480 u16 16),(R u65 Z31 65)⟩,⟨Z956,(R Z4763 u78 78),Z956,Z956⟩,⟨(R u4 Z1831 4),(R Z5296 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2698 120),(R Z6174 u16 16),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z270,Z3877,Z270,Z270⟩,⟨Z1125,(R Z4849 u78 78),Z1125,Z1125⟩,⟨Z2022,(R Z5479 u91 91),Z2022,Z2022⟩,⟨(R u120 Z2890 120),(R Z6512 u28 28),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z488 u78 78),Z4186,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R Z4972 u112 112),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2221,(R Z5669 u124 124),Z2221,Z2221⟩,⟨(R u57 Z3013 57),Z6841,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z723,Z4570,Z723,Z723⟩,⟨Z1565,(R Z5131 u112 112),Z1565,Z1565⟩,⟨Z2409,(R (R Z5821 u109 109) u112 112),Z2409,Z2409⟩,⟨Z3359,(R Z7195 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3719,(R Z7577 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4782 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R (R Z5355 u90 90) u109 109),Z1871,Z1871⟩,⟨(R u117 Z2738 117),Z6266,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z321,(R (R Z3992 u78 78) u91 91),Z321,Z321⟩,⟨Z1156,(R Z4867 u78 78),Z1156,Z1156⟩,⟨(R u120 Z2068 120),(R Z5502 u91 91),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2911 120),Z6590,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u4 Z548 4),Z4252,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1478,(R Z5022 u112 112),Z1478,Z1478⟩,⟨Z2243,(R Z5710 u112 112),Z2243,Z2243⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6923,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z744,(R Z4654 u112 112),Z744,Z744⟩,⟨(R u32 Z1608 32),(R Z5172 u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2446,(R (R Z5851 u112 112) u124 124),Z2446,Z2446⟩,⟨Z3418,(R Z7298 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3763,(R Z7672 u64 64),(R u68 Z166 68)⟩,⟨(R u117 Z1053 117),(R (R Z4801 u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u46 Z1942 46),(R (R Z5398 u90 90) u112 112),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2759 53),(R Z6340 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4042 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1180,(R (R (R Z4886 u78 78) u112 112) u124 124),Z1180,Z1180⟩,⟨Z2145,(R Z5548 u124 124),Z2145,Z2145⟩,⟨(R u121 Z2937 121),Z6682,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z609,(R Z4330 u91 91),Z609,Z609⟩,⟨Z1506,(R Z5054 u124 124),Z1506,Z1506⟩,⟨(R u46 Z2299 46),(R Z5753 u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3234 u64 64),(R Z7008 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z4706,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1734,(R Z5220 u91 91),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6002,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3501,(R (R Z7412 u16 16) u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3840,(R (R Z7711 u28 28) u64 64),(R u65 Z208 65)⟩,⟨Z1102,(R (R Z4819 u78 78) u112 112),Z1102,Z1102⟩,⟨Z1984,(R Z5452 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2817 53),Z6428,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4104,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z4920,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2187 u110 110),(R (R Z5569 u112 112) u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2953 57),(R Z6788 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4486 u112 112),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5094 u91 91) u109 109),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u46 Z2361 46),(R Z5776 u124 124),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u120 Z3292 120),(R Z7118 u28 28),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z885,(R Z4745 u78 78),Z885,Z885⟩,⟨Z1789,(R Z5260 u109 109),Z1789,Z1789⟩,⟨Z2635,Z6090,Z2635,Z2635⟩,⟨Z3575,(R (R (R Z7443 u16 16) u28 28) u64 64),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R (R Z7452 u16 16) u64 64),(R u1 Z18 1)⟩,⟨(R Z914 u90 90),(R Z4751 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1808,(R Z5270 u112 112),Z1808,Z1808⟩,⟨Z2658,Z6114,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z219 65),Z3860,(R Z7724 u28 28),(R u65 Z219 65)⟩,⟨Z1110,(R Z4825 u78 78),Z1110,Z1110⟩,⟨Z2004,(R Z5463 u91 91),Z2004,Z2004⟩,⟨(R u53 Z2822 53),Z6466,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4126 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1310 u28 28),(R Z4943 u90 90),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2194,(R Z5585 u124 124),Z2194,Z2194⟩,⟨(R u121 Z2978 121),Z6808,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u46 Z670 46),Z4520,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u32 Z1554 32),Z5104,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2366 46),(R Z5795 u109 109),(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨Z3323,(R Z7125 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3647,Z7502,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z4769 u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1838 4),(R (R Z5313 u90 90) u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2723 53),Z6210,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3883,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1130,(R Z4854 u78 78),Z1130,Z1130⟩,⟨Z2027,(R (R Z5486 u91 91) u109 109),Z2027,Z2027⟩,⟨(R u120 Z2899 120),(R Z6522 u28 28),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z514,Z4206,Z514,Z514⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z4995 u112 112),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨Z2226,(R Z5677 u124 124),Z2226,Z2226⟩,⟨(R u121 Z3039 121),(R Z6886 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z733,(R Z4592 u109 109),Z733,Z733⟩,⟨Z1571,(R Z5157 u109 109),Z1571,Z1571⟩,⟨Z2414,(R Z5831 u109 109),Z2414,Z2414⟩,⟨Z3380,Z7220,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3727,(R Z7586 u28 28),(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),(R (R Z4788 u78 78) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),(R (R Z5375 u90 90) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2743 117),(R Z6298 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z330,(R Z4010 u78 78),Z330,Z330⟩,⟨Z1163,(R (R Z4873 u78 78) u124 124),Z1163,Z1163⟩,⟨(R u57 Z2089 57),(R Z5524 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2922 57),Z6622,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4274 u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,(R Z5031 u109 109),Z1495,Z1495⟩,⟨Z2264,(R Z5722 u124 124),Z2264,Z2264⟩,⟨(R Z3180 u64 64),(R Z6940 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z749,(R Z4670 u112 112),Z749,Z749⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z5185,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩,⟨(R (R Z2451 u109 109) u112 112),Z5958,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3427,(R (R Z7306 u16 16) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3789,(R Z7688 u28 28),(R u68 Z171 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,(R Z5417 u90 90),Z1963,Z1963⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6358 u28 28),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4047 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1205 u56 56),(R Z4893 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2164,(R Z5556 u124 124),Z2164,Z2164⟩,⟨(R u121 Z2942 121),Z6722,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z621,(R Z4366 u91 91),Z621,Z621⟩,⟨(R u32 Z1512 32),(R Z5066 u112 112),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u46 Z2350 46),(R (R Z5761 u109 109) u112 112),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3244,(R (R Z7071 u16 16) u28 28),Z3244,Z3244⟩⟩,⟨⟨(R u1 Z823 1),(R Z4733 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,(R Z5228 u112 112),Z1750,Z1750⟩,⟨Z2582,(R Z6026 u64 64),Z2582,Z2582⟩,⟨Z3531,(R Z7428 u16 16),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R (R Z7460 u16 16) u64 64),(R u65 Z23 65)⟩,⟨Z928,(R Z4756 u78 78),Z928,Z928⟩,⟨Z1816,(R (R Z5285 u109 109) u112 112),Z1816,Z1816⟩,⟨Z2665,Z6138,Z2665,Z2665⟩⟩,⟨⟨Z248,Z3864,(R (R Z7732 u28 28) u64 64),Z248⟩,⟨Z1116,(R (R Z4841 u78 78) u109 109),Z1116,Z1116⟩,⟨Z2010,(R Z5468 u91 91),Z2010,Z2010⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6493 u28 28),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z440,Z4150,Z440,Z440⟩,⟨(R Z1314 u28 28),(R Z4952 u91 91),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2207,(R Z5656 u112 112),Z2207,Z2207⟩,⟨(R u57 Z3000 57),(R Z6828 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z716,(R Z4528 u112 112),Z716,Z716⟩,⟨(R u32 Z1558 32),(R Z5108 u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2402,(R Z5800 u112 112),Z2402,Z2402⟩,⟨Z3339,(R Z7171 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3686,(R Z7514 u28 28),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R Z4774 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),(R (R Z5326 u90 90) u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2727 53),Z6226,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z301,(R Z3976 u78 78),Z301,Z301⟩,⟨Z1137,(R Z4859 u78 78),Z1137,Z1137⟩,⟨Z2032,(R (R (R Z5491 u91 91) u112 112) u124 124),Z2032,Z2032⟩,⟨(R u120 Z2904 120),(R (R Z6530 u28 28) u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z532,(R Z4222 u109 109),Z532,Z532⟩,⟨Z1470,Z5011,Z1470,Z1470⟩,⟨Z2236,(R Z5686 u109 109),Z2236,Z2236⟩,⟨(R Z3073 u64 64),(R Z6902 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z737,(R (R Z4622 u109 109) u112 112),Z737,Z737⟩,⟨Z1594,Z5164,Z1594,Z1594⟩,⟨Z2418,(R (R Z5840 u112 112) u124 124),Z2418,Z2418⟩,⟨Z3386,(R Z7243 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3737,(R Z7634 u28 28),(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4792 u78 78) u90 90) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),(R (R Z5387 u90 90) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2748 117),(R Z6310 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4022 u78 78) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1169,(R (R Z4877 u78 78) u109 109),Z1169,Z1169⟩,⟨(R u121 Z2112 121),Z5531,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2929 57),Z6642,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4294 u90 90),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,(R Z5036 u112 112),Z1499,Z1499⟩,⟨Z2272,(R (R Z5729 u109 109) u124 124),Z2272,Z2272⟩,⟨Z3206,(R Z6970 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z754,(R Z4682 u124 124),Z754,Z754⟩,⟨(R u65 Z1692 65),(R (R Z5201 u90 90) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2465 46),Z5974,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3465,Z7333,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3803,(R Z7694 u28 28),(R u1 Z176 1)⟩,⟨Z1070,(R (R Z4811 u78 78) u91 91),Z1070,Z1070⟩,⟨(R Z1972 u110 110),(R (R Z5424 u91 91) u112 112),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2784 117),Z6382,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z384,Z4080,Z384,Z384⟩,⟨(R u120 Z1218 120),(R (R Z4901 u78 78) u124 124),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2177,(R Z5560 u109 109),Z2177,Z2177⟩,⟨Z2946,(R Z6749 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4398,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1516 32),(R Z5074 u90 90),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u46 Z2354 46),(R Z5766 u109 109),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3254,(R (R Z7081 u16 16) u64 64),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z849 65),(R Z4737 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z5248,Z1761,Z1761⟩,⟨Z2607,Z6054,Z2607,Z2607⟩,⟨Z3563,(R (R Z7435 u16 16) u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R Z7474 u16 16),(R u65 Z28 65)⟩,⟨Z940,(R (R Z4760 u78 78) u109 109),Z940,Z940⟩,⟨(R u4 Z1825 4),(R Z5291 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2675,Z6158,Z2675,Z2675⟩⟩,⟨⟨Z254,Z3874,Z7805,Z254⟩,⟨Z1122,(R (R Z4846 u78 78) u124 124),Z1122,Z1122⟩,⟨Z2016,(R (R Z5474 u91 91) u112 112),Z2016,Z2016⟩,⟨(R u117 Z2846 117),(R Z6502 u28 28),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z462,Z4166,Z462,Z462⟩,⟨(R Z1364 u28 28),(R Z4964 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2216,(R Z5665 u112 112),Z2216,Z2216⟩,⟨(R u57 Z3010 57),(R Z6834 u28 28),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z720,(R Z4558 u109 109),Z720,Z720⟩,⟨(R u32 Z1562 32),Z5114,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2406,(R (R Z5817 u109 109) u112 112),Z2406,Z2406⟩,⟨Z3353,(R Z7192 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3692,(R Z7520 u28 28),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R Z4778 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),(R Z5338 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),(R Z6249 u28 28),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z307,(R Z3984 u78 78),Z307,Z307⟩,⟨Z1153,(R Z4863 u78 78),Z1153,Z1153⟩,⟨(R Z2056 u56 56),(R Z5497 u91 91),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2908 120),Z6570,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4242 u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1474,Z5015,Z1474,Z1474⟩,⟨Z2240,(R Z5691 u112 112),Z2240,Z2240⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6917 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z741,(R Z4648 u109 109),Z741,Z741⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5169 u109 109) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2423,(R Z5845 u112 112),Z2423,Z2423⟩,⟨Z3413,(R Z7291 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3753,(R Z7651 u64 64),(R u68 Z163 68)⟩,⟨(R u53 Z1036 53),(R (R Z4797 u78 78) u90 90),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u46 Z1935 46),(R (R Z5395 u90 90) u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2752 117),(R Z6326 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4038 u78 78) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1177,(R (R Z4882 u78 78) u109 109),Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z5542,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),Z6664,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z599,(R Z4314 u91 91),Z599,Z599⟩,⟨(R u32 Z1503 32),(R Z5041 u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2292 u124 124),(R (R Z5735 u112 112) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3211,(R Z6983 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4698 u124 124),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1706,(R (R Z5214 u91 91) u109 109),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5986 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,(R Z7350 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3833,(R Z7702 u28 28),(R u65 Z202 65)⟩,⟨Z1098,(R Z4816 u78 78),Z1098,Z1098⟩,⟨(R Z1976 u110 110),(R Z5444 u91 91),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2788 117),Z6418,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4092 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z4913 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2184 u110 110),(R Z5565 u109 109),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z2950 57),(R Z6783 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4474,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1520,(R Z5086 u90 90),Z1520,Z1520⟩,⟨(R u46 Z2358 46),(R (R Z5771 u112 112) u124 124),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3259,(R Z7107 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z864,(R Z4742 u78 78),Z864,Z864⟩,⟨Z1782,Z5256,Z1782,Z1782⟩,⟨Z2613,Z6074,Z2613,Z2613⟩,⟨Z3570,(R (R Z7439 u16 16) u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3639,(R (R Z7482 u16 16) u64 64),(R u65 Z32 65)⟩,⟨(R Z964 u91 91),(R (R Z4765 u78 78) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5297 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2704 120),Z6186,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R Z275 u78 78),Z3879,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1126,(R Z4850 u78 78),Z1126,Z1126⟩,⟨Z2023,(R (R (R Z5481 u91 91) u109 109) u112 112),Z2023,Z2023⟩,⟨(R u120 Z2893 120),(R Z6513 u28 28),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4188,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R Z4976 u124 124),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124)⟩,⟨Z2222,Z5670,Z2222,Z2222⟩,⟨(R u57 Z3014 57),Z6842,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z724,(R Z4578 u124 124),Z724,Z724⟩,⟨Z1566,(R Z5135 u124 124),Z1566,Z1566⟩,⟨Z2410,(R (R Z5822 u109 109) u112 112),Z2410,Z2410⟩,⟨Z3372,(R Z7196 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3721,(R Z7578 u28 28),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4783 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R (R Z5356 u90 90) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),Z6270,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z322,(R Z3994 u78 78),Z322,Z322⟩,⟨Z1157,(R (R Z4868 u78 78) u109 109),Z1157,Z1157⟩,⟨(R u120 Z2072 120),(R (R Z5506 u91 91) u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2917 57),Z6602,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4254 u90 90) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1479,(R Z5026 u124 124),Z1479,Z1479⟩,⟨Z2245,(R Z5717 u109 109),Z2245,Z2245⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6934 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z745,(R (R Z4662 u112 112) u124 124),Z745,Z745⟩,⟨(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R Z5175 u112 112) u124 124),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u32 (R (R Z1627 u16 16) u28 28) 32)⟩,⟨Z2447,(R Z5852 u112 112),Z2447,Z2447⟩,⟨Z3420,(R Z7299 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3776,(R Z7677 u64 64),(R u68 Z167 68)⟩,⟨(R u117 Z1056 117),(R (R Z4802 u78 78) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,(R (R (R Z5400 u90 90) u112 112) u124 124),Z1951,Z1951⟩,⟨(R u53 Z2760 53),(R Z6342 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4043 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1181,(R (R Z4887 u78 78) u112 112),Z1181,Z1181⟩,⟨(R u46 Z2147 46),Z5550,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2938 121),(R Z6708 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z615,(R (R Z4338 u91 91) u109 109),Z615,Z615⟩,⟨Z1507,(R Z5055 u124 124),Z1507,Z1507⟩,⟨(R u46 Z2302 46),(R Z5754 u112 112),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R Z3235 u64 64),(R Z7038 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4708,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1738,(R Z5221 u91 91),Z1738,Z1738⟩,⟨Z2560,Z6006,Z2560,Z2560⟩,⟨Z3505,(R Z7417 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3841,(R Z7713 u28 28),(R u65 Z212 65)⟩,⟨Z1103,(R Z4820 u78 78),Z1103,Z1103⟩,⟨Z1986,(R Z5453 u91 91),Z1986,Z1986⟩,⟨(R u53 Z2818 53),Z6430,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4110 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R Z4929 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2188 u110 110),(R Z5570 u112 112),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2954 57),(R Z6790 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z660,(R Z4488 u112 112),Z660,Z660⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5095 u91 91) u112 112),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u46 Z2362 46),Z5777,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7119 u28 28),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z887,(R Z4746 u78 78),Z887,Z887⟩,⟨Z1790,(R Z5261 u112 112),Z1790,Z1790⟩,⟨Z2639,Z6094,Z2639,Z2639⟩,⟨Z3577,(R Z7444 u16 16),Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32696 ok32696)
