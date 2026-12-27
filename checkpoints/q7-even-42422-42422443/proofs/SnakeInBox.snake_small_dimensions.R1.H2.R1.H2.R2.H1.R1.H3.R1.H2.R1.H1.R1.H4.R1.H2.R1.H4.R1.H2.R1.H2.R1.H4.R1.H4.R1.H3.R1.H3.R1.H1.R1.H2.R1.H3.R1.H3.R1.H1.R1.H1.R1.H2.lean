import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s30205 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 11677761582) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531386380) (lf 1022439170599796748) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735143) (lf 5903633724897170210836) (lf 8523735143) (lf 8523735143))) (node (node (lf 1646737) (lf 15033475168) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 131956428636256) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972254741) (lf 1022408385615937568) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 7305631311597431685142) (lf 7852564565) (lf 7852564565))) (node (node (lf 14027202705) (lf 963882479369502796) (lf 14027202705) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 9371864819434403758126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675210) (lf 120959030550590) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 7674638256163890004000) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 1035926877187244060) (lf 1269787) (lf 1269787)) (node (lf 12685090977) (lf 136347495596090) (lf 12685090977) (lf 12685090977)) (node (lf 13208400238163494748198) (lf 7674539165976971395084) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227961) (lf 127558114213936) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 688182) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 1022399588717477908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792661942320) (lf 990876590349172756) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11476787339) (lf 810742494416699399) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688745) (lf 7527082324569524437036) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110881943) (lf 1022418281489170468) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130791) (lf 999920073622405142) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1080983766262743130) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289750265880) (lf 1144013269854765108) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1576312652513886294) (lf 138003474939984) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3293453) (lf 7305766425083811184672) (lf 3293453) (lf 3293453))) (node (node (lf 33537319477275) (lf 139646432919580) (lf 33537319477275) (lf 33537319477275)) (node (lf 1613893) (lf 1144050653250650170) (lf 1613893) (lf 1613893)) (node (lf 1117020816129196200) (lf 7674638245168773726220) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3211591) (lf 8191291220809935880252) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1613957) (lf 98965106622492) (lf 1613957) (lf 1613957)) (node (lf 90671650296583557193433100) (lf 16107044922) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1071978771065127054) (lf 138003474448404) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 958515) (lf 7010510426915794632724) (lf 958515) (lf 958515))) (node (node (lf 774698310208405636) (lf 1144009971790233646) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833297) (lf 1008900880974118956) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769431) (lf 124809335062566) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114361) (lf 6936768489915630878746) (lf 16712114361) (lf 16712114361))) (node (node (lf 47832446984211) (lf 688156) (lf 47832446984211) (lf 47832446984211)) (node (lf 11584834533905444192282) (lf 8486511179185817124916) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1585320401457315872) (lf 6051171644292049518604) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293463) (lf 1044953871543894048) (lf 3293463) (lf 3293463))) (node (node (lf 11208532131) (lf 1117010363385823260) (lf 11208532131) (lf 11208532131)) (node (lf 15503909063) (lf 8486511197877514797142) (lf 15503909063) (lf 15503909063)) (node (lf 2056429) (lf 5903624714399380570126) (lf 2056429) (lf 2056429)) (node (lf 3277145) (lf 1044953874765119568) (lf 3277145) (lf 3277145)))) (node (node (node (lf 335889) (lf 11678048302) (lf 335889) (lf 335889)) (node (lf 130304812884133) (lf 17046683732) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709085556881) (lf 1022405086678351898) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 990906277163565076) (lf 2023603) (lf 2023603))) (node (node (lf 5435957263) (lf 8926298166) (lf 5435957263) (lf 5435957263)) (node (lf 33538661720085) (lf 95661404373038) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867454455960) (lf 1022431476971077688) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1720444884563640414) (lf 1044953871141240858) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3825410069) (lf 1035922479140667420) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705591) (lf 1080983764853276726) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272225) (lf 7969660049559096819724) (lf 15101272225) (lf 15101272225)) (node (lf 3309863) (lf 1044936279760240678) (lf 3309863) (lf 3309863))) (node (node (lf 810742502000967812) (lf 11543199788) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564335817) (lf 1022398488668962828) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 7010483402019495477262) (lf 7584194637) (lf 7584194637)) (lf 3424613)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 3825606697) (lf 139649654702126) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849485) (lf 1022401787338113038) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974511) (lf 7969669061156398088212) (lf 1974511) (lf 1974511))) (node (node (lf 7379454317793767374980) (lf 15435874311) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155279) (lf 16643981412) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308436063486509076) (lf 1022420480244023328) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16645005492) (lf 7674593214670058078230) (lf 16645005492) (lf 16645005492))) (node (node (lf 1812111379) (lf 1035940073407561804) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 8265105211006091182126) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956382669815962) (lf 1022425980218163268) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 6936804522011184791584) (lf 3514795) (lf 3514795))) (node (node (lf 10404369013426366930962) (lf 3892756508) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1548449) (lf 1080981565829988410) (lf 1548449) (lf 1548449)) (node (lf 135805324288167) (lf 6125039685380314759180) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391803) (lf 990899682509619256) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 3959775243) (lf 819254) (lf 3959775243) (lf 3959775243)) (node (lf 14966989003) (lf 1022408384810631188) (lf 14966989003) (lf 14966989003)) (node (lf 16175194289) (lf 6789122476433113088020) (lf 16175194289) (lf 16175194289))) (node (node (lf 7453250302387237781643) (lf 94566926286892) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 94563637575724) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976533143) (lf 1022431475628900388) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 6789122479731647971354) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801187861) (lf 126452763508836) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 1008905279020417076) (lf 16711622837) (lf 16711622837)) (node (lf 17114603743) (lf 120960775381080) (lf 17114603743) (lf 17114603743)) (node (lf 3244303) (lf 1044939577892519968) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 112156897542172) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 9150548943038434689100) (lf 55531042054213) (lf 55531042054213)) (node (lf 893027) (lf 990893082486964236) (lf 893027) (lf 893027)) (node (lf 3457357) (lf 127558114312252) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 112159112134684) (lf 319495) (lf 319495)) (node (lf 90673421238059478307602444) (lf 117661435084876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192721) (lf 1022413882503069718) (lf 62128917192721) (lf 62128917192721)) (node (lf 811091) (lf 7969822183543728963604) (lf 811091) (lf 811091))) (node (node (lf 1171471) (lf 918833288956182580) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 8265105209906579554348) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 1022424879364341808) (lf 66526963769417) (lf 66526963769417)) (node (lf 136904835801273) (lf 6936804518712649908250) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256777044238889312262) (lf 819228) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4094124085) (lf 123151745237046) (lf 4094124085) (lf 4094124085)) (node (lf 15101321433) (lf 7010402336126691033100) (lf 15101321433) (lf 15101321433)) (node (lf 3178785) (lf 990888686051000356) (lf 3178785) (lf 3178785))) (node (node (lf 12013854883) (lf 1080987063388209180) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 9372062999808240975958) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 7010429358823966933006) (lf 2056431) (lf 2056431)) (node (lf 3490139) (lf 127558114541656) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598057) (lf 442375) (lf 598057) (lf 598057)) (node (lf 8707709976289488486564) (lf 126458199326806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 1022420479841370138) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 127558113984532) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 139646903238710) (lf 3288604689) (lf 3288604689)) (node (lf 103915996995749) (lf 1008901980485500974) (lf 103915996995749) (lf 103915996995749)) (node (lf 1558297154224275530) (lf 1022421581634715708) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 17114783967) (lf 6493992592248802672672) (lf 17114783967) (lf 17114783967))) (node (node (lf 5973155865) (lf 1008901980485435420) (lf 5973155865) (lf 5973155865)) (node (lf 1432213954964668462) (lf 139646433263670) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 827491) (lf 5903633720499123699724) (lf 827491) (lf 827491)) (node (lf 3178801) (lf 990906278371524646) (lf 3178801) (lf 3178801))) (node (node (lf 56628540137507) (lf 123156845821996) (lf 56628540137507) (lf 56628540137507)) (node (lf 6107537483) (lf 1022407284762116108) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 6936723447322287325198) (lf 7315693613) (lf 7315693613)) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 117659824472116) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301325) (lf 1022418280012775438) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911023) (lf 6493947549655459119124) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812062219) (lf 16644087928) (lf 1812062219) (lf 1812062219)) (node (lf 7010555477762724118670) (lf 139653412798566) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 1022431475360464928) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 990895282181341206) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 8926298196) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 8855446057362144362542) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160135155916) (lf 1022439174357893188) (lf 123160135155916) (lf 123160135155916)) (node (lf 3227913) (lf 1044936279357587488) (lf 3227913) (lf 3227913))) (node (node (lf 10403070090) (lf 139646432886812) (lf 10403070090) (lf 10403070090)) (node (lf 1450145) (lf 1080983764853276730) (lf 1450145) (lf 1450145)) (node (lf 9076870068535266394278) (lf 7010483400919983849484) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309885) (lf 127558114279480) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1089541) (lf 8925921287) (lf 1089541) (lf 1089541)) (node (lf 11745452195) (lf 17046683702) (lf 11745452195) (lf 11745452195)) (node (lf 16040845521) (lf 1022421578950361108) (lf 16040845521) (lf 16040845521)) (node (lf 16175145169) (lf 7674566191972782178324) (lf 16175145169) (lf 16175145169))) (node (node (lf 42334217805837) (lf 810743599364210734) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 918828887084318764) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061571222) (lf 1022413883576811558) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693419988264583224) (lf 7674566195271317061658) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 83418980840616371656237060) (lf 1144040758250029158) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638710399027) (lf 1008905279020630068) (lf 34638710399027) (lf 34638710399027)) (node (lf 17114587351) (lf 127558584303704) (lf 17114587351) (lf 17114587351)) (node (lf 3195157) (lf 990899680899006496) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 6711574556) (lf 1318945) (lf 1318945)) (node (lf 109964384813188) (lf 1117012562409111636) (lf 109964384813188) (lf 109964384813188)) (node (lf 909387) (lf 990895281510252556) (lf 909387) (lf 909387)) (node (lf 3342673) (lf 999920076306759742) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1368199) (lf 123151744991239) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 139651667968076) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432137) (lf 1022424877619511318) (lf 14027432137) (lf 14027432137)) (node (lf 2023669) (lf 7674692292762348781588) (lf 2023669) (lf 2023669))) (node (node (lf 96216999387275) (lf 1080962875541815348) (lf 96216999387275) (lf 96216999387275)) (node (lf 3691405347) (lf 8486511174787770613804) (lf 3691405347) (lf 3691405347)) (node (lf 136904298930391) (lf 124809335144496) (lf 136904298930391) (lf 136904298930391)) (node (lf 25502318700) (lf 7674692296060883664922) (lf 25502318700) (lf 25502318700))) (node (node (lf 117657945956486) (lf 17046683676) (lf 117657945956486) (lf 117657945956486)) (node (lf 4094074925) (lf 131948912214070) (lf 4094074925) (lf 4094074925)) (node (lf 123709890961617) (lf 6051198665889813790732) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178789) (lf 1044936279626022948) (lf 3178789) (lf 3178789))) (node (node (lf 88253503491431971867082756) (lf 139646433263644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352521) (lf 9372063002007264231514) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 6789077437138304417806) (lf 1859755) (lf 1859755)) (lf 3318163))) (node (node (node (lf 1384583) (lf 13691314252) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488437388) (lf 123159932829786) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 1022431474957811738) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 7010456384819777716246) (lf 2007157) (lf 2007157))) (node (node (lf 10805715087) (lf 8926167098) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447573) (lf 918829986595946542) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610379350227) (lf 1022435875286089788) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089209) (lf 6494001599448057430048) (lf 2089209) (lf 2089209))) (node (node (lf 14563877015) (lf 98959670804508) (lf 14563877015) (lf 14563877015)) (node (lf 12819341473) (lf 1144050653250650166) (lf 12819341473) (lf 12819341473)) (node (lf 1859747) (lf 990874390789013516) (lf 1859747) (lf 1859747)) (node (lf 3309873) (lf 1044936280431329328) (lf 3309873) (lf 3309873))) (node (node (lf 127005338427555) (lf 98967723868206) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663171) (lf 1022420478901846028) (lf 1663171) (lf 1663171)) (node (lf 16175177933) (lf 990888684574605326) (lf 16175177933) (lf 16175177933)) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 136351522422836) (lf 12416589993) (lf 12416589993)) (node (lf 130306960629901) (lf 1022435872199081998) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974385) (lf 7231817312605183361044) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 17046683655) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 783720896786710572) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110882003) (lf 1022439171941974048) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800631) (lf 990899680227917846) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 1008923970718318597) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136281) (lf 8855473078959908634670) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690034775) (lf 1022439174492110918) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 990895282852429856) (lf 3178765) (lf 3178765))) (node (node (lf 119857170497674) (lf 123151745237020) (lf 119857170497674) (lf 119857170497674)) (node (lf 13356277955) (lf 1144037459110920250) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803241) (lf 990879888347234316) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195205) (lf 7969876248729490063420) (lf 3195205) (lf 3195205)))) (node (node (node (lf 565253) (lf 94566925828124) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 14630469690) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071978771065159878) (lf 1022431474555158548) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8892402629997261095088) (lf 6789140490831622602772) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 81000834017453136398098436) (lf 95666437914670) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16174686383) (lf 1116987273641410604) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 1022424878693253158) (lf 1777753) (lf 1777753)) (node (lf 16712130793) (lf 6789140494130157486106) (lf 16712130793) (lf 16712130793))) (node (node (lf 810731505810817156) (lf 12080021532) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11584834534455804051498) (lf 1144013269855010868) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332690018337) (lf 16846225628) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162391) (lf 1044943975939096608) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164750401552) (lf 139646433132572) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12027664485213765386246) (lf 139646433263700) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 614443) (lf 990906276626694156) (lf 614443) (lf 614443)) (node (lf 3424599) (lf 1044953873959813188) (lf 3424599) (lf 3424599)))) (node (node (node (lf 204807) (lf 131950321729564) (lf 204807) (lf 204807)) (node (lf 130304007577765) (lf 819284) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948553) (lf 120956346195990) (lf 16174948553) (lf 16174948553)) (node (lf 2007219) (lf 7231979442191768993812) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 8926167094) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 9372062976718496792620) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570696) (lf 1022420481854636088) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 208914994790460) (lf 990896381961420826) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 2214797335) (lf 918828887084204060) (lf 2214797335) (lf 2214797335)) (node (lf 12685058221) (lf 1080981565829988406) (lf 12685058221) (lf 12685058221)) (node (lf 123709890896033) (lf 6936642381429482881036) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309861) (lf 990910676283883556) (lf 3309861) (lf 3309861))) (node (node (lf 99517413531813) (lf 1144050653250650140) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638012103) (lf 1144040757645852772) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 6936669404126758780942) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490145))) (node (node (node (lf 1384581) (lf 14362001415) (lf 1384581) (lf 1384581)) (node (lf 26941189316623) (lf 136354072559706) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569923) (lf 138003474497562) (lf 14698569923) (lf 14698569923)) (node (lf 8121131061) (lf 6493974572352735019030) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879456909) (lf 8926298170) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 1008901980485533742) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510733373595) (lf 1022424880303865918) (lf 121510733373595) (lf 121510733373595)) (node (lf 2040049) (lf 6789194540624220913696) (lf 2040049) (lf 2040049))) (node (node (lf 12416458905) (lf 963869282075574300) (lf 12416458905) (lf 12416458905)) (node (lf 1564857) (lf 117653516222522) (lf 1564857) (lf 1564857)) (node (lf 107598678076771388835266596) (lf 6789095450437302304780) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522869) (lf 1044943977012838448) (lf 3522869) (lf 3522869))) (node (node (lf 1035923583082487942) (lf 11677630510) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698504331) (lf 1022431474018287628) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 990906276760911886) (lf 1957999) (lf 1957999)) (lf 3441009))))) (node (node (node (node (node (lf 90119) (lf 3424627) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 126455514972206) (lf 3825541159) (lf 3825541159)) (node (lf 12249124496039062568972) (lf 127558583681036) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927727) (lf 6789077440436839301140) (lf 7449927727) (lf 7449927727))) (node (node (lf 1384601) (lf 15033171975) (lf 1384601) (lf 1384601)) (node (lf 91277957880799342247591950) (lf 136354475212896) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12544308436063486623812) (lf 1022413883174158368) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564533) (lf 7969714098252183502870) (lf 7852564533) (lf 7852564533))) (node (node (lf 7674638256168252850316) (lf 981896877879017548) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424645268) (lf 963865983540953134) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029675162) (lf 124809335259198) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227907) (lf 7969786161343779700768) (lf 3227907) (lf 3227907))) (node (node (lf 32437539397643) (lf 1080962874132037660) (lf 32437539397643) (lf 32437539397643)) (node (lf 1548473) (lf 139646433132602) (lf 1548473) (lf 1548473)) (node (lf 108203214782563297027211302) (lf 7969687071156861091852) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277113) (lf 990895284463042616) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 14362001462) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 1022401787740766228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792527724592) (lf 1044919785877618708) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 13624270987) (lf 94566925910060) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688721) (lf 8264952087519248678956) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441649815) (lf 1022420480512458788) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 127558114000918) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 1117012563281772634) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308765289616048152) (lf 918833285130829876) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025195735) (lf 1022439175163199568) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326221) (lf 7674701306558673305632) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 112155823800348) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530236715075) (lf 963882476215369804) (lf 55530236715075) (lf 55530236715075)) (node (lf 9150666052579047833768) (lf 990888684440387596) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227975) (lf 990910677894496316) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 8925921308) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 16643981370) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071978770662473870) (lf 127558583746580) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 974947) (lf 6936768486617095995412) (lf 974947) (lf 974947))) (node (node (lf 918813498284261508) (lf 1144009971924451374) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686377) (lf 1080958476085788716) (lf 16174686377) (lf 16174686377)) (node (lf 66526963769429) (lf 127558583894054) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712016089) (lf 7674638252865355120666) (lf 16712016089) (lf 16712016089))) (node (node (lf 10256632912558071889926) (lf 14362001436) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548349) (lf 8855446060660679245876) (lf 1548349) (lf 1548349)) (node (lf 123710025212121) (lf 6124958620587021942796) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162395) (lf 999920074293493792) (lf 3162395) (lf 3162395))) (node (node (lf 11476967587) (lf 1008926169741606940) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 8855446079352376918102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 6051198666989325418510) (lf 1941707) (lf 1941707)) (node (lf 3359067) (lf 999920077514719312) (lf 3359067) (lf 3359067)))) (node (node (node (lf 598033) (lf 12080685108) (lf 598033) (lf 598033)) (node (lf 130303739076749) (lf 119861129461846) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178579089) (lf 1022407285701640218) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056419) (lf 990910675210141716) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 131950321729590) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337380) (lf 918829986595913774) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 1022435875017654328) (lf 1794139) (lf 1794139)) (node (lf 1720444884563640382) (lf 999920073890840602) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5972893717) (lf 1080958476085461020) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705583) (lf 1035951066443415606) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101206689) (lf 990873291277369356) (lf 15101206689) (lf 15101206689)) (node (lf 3457325) (lf 990895283255083046) (lf 3457325) (lf 3457325))) (node (node (lf 810742502202318980) (lf 112161729380396) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15638077641) (lf 1022399588180606988) (lf 15638077641) (lf 15638077641)) (node (lf 7584194605) (lf 7674566188674247294990) (lf 7584194605) (lf 7584194605)) (lf 3457381)))) (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 12080037940) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 1022405085873045518) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194287) (lf 990874391325884436) (lf 16175194287) (lf 16175194287))) (node (node (lf 1138699) (lf 15436144742) (lf 1138699) (lf 1138699)) (node (lf 105015105904807) (lf 17046683748) (lf 105015105904807) (lf 105015105904807)) (node (lf 1761367) (lf 1022421579755667488) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 7674674279463350894614) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 1080976069681348684) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930775) (lf 9150548926545760272430) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709890977997) (lf 1022431477776384068) (lf 123709890977997) (lf 123709890977997)) (node (lf 3383707) (lf 7010591498306157215776) (lf 3383707) (lf 3383707))) (node (node (lf 10404369013426366930954) (lf 5637586972) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12416589985) (lf 1117010363385823290) (lf 12416589985) (lf 12416589985)) (node (lf 128108608413863) (lf 6493974566855176880140) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440955) (lf 990906279579484216) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 15435874358) (lf 11745468587) (lf 11745468587)) (node (lf 14966988999) (lf 1022413882368851988) (lf 14966988999) (lf 14966988999)) (node (lf 16175177961) (lf 6936696429023057936404) (lf 16175177961) (lf 16175177961))) (node (node (lf 1155085) (lf 1080958477495304236) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795094032) (lf 963864884029079596) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653068439) (lf 1022435873675477028) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144050661371723990) (lf 6936696432321592819738) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 83417800140907063963435012) (lf 131950321729636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622825) (lf 1080962874132086836) (lf 16711622825) (lf 16711622825)) (node (lf 14967070935) (lf 124809335472216) (lf 14967070935) (lf 14967070935)) (node (lf 3260687) (lf 7305793446681575456800) (lf 3260687) (lf 3260687))) (node (node (lf 33537319477269) (lf 1144026463994478620) (lf 33537319477269) (lf 33537319477269)) (node (lf 55531042086981) (lf 1008923970718318676) (lf 55531042086981) (lf 55531042086981)) (node (lf 893003) (lf 7010609501709550452748) (lf 893003) (lf 893003)) (node (lf 3244369) (lf 990899682912272446) (lf 3244369) (lf 3244369)))) (node (node (node (lf 581639) (lf 8926167068) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 13691027532) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632368042000) (lf 1022418280549646358) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811059) (lf 990893083023835156) (lf 811059) (lf 811059))) (node (node (lf 1215980696489771014) (lf 98961684070407) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3691421747) (lf 963864884968865836) (lf 3691421747) (lf 3691421747)) (node (lf 103971162662587912732344344) (lf 1022425978875985968) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9187586568371679461560) (lf 7010591495007622332442) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 118207768879251) (lf 15435874332) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064438813) (lf 139646432919606) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101321425) (lf 990869992742436876) (lf 15101321425) (lf 15101321425)) (node (lf 3211553) (lf 1044931881579446308) (lf 3211553) (lf 3211553))) (node (node (lf 12013887651) (lf 1144037459110920220) (lf 12013887651) (lf 12013887651)) (node (lf 5973286983) (lf 9371954915616207143002) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 990873291411587086) (lf 1958091) (lf 1958091)) (lf 3162463))) (node (node (node (lf 79791760605869320014184452) (lf 1105974) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 131955757547606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 1022421579353014298) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 5903651740395191353366) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 139646432886791) (lf 5436088337) (lf 5436088337)) (node (lf 103915996995733) (lf 95664222945326) (lf 103915996995733) (lf 103915996995733)) (node (lf 1558297154224275482) (lf 1022424880169648188) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 17114718431) (lf 6789140497428692369440) (lf 17114718431) (lf 17114718431))) (node (node (lf 10268893333) (lf 95664222879772) (lf 10268893333) (lf 10268893333)) (node (lf 17114325167) (lf 1117019159478976566) (lf 17114325167) (lf 17114325167)) (node (lf 843875) (lf 6124994649384040972300) (lf 843875) (lf 843875)) (node (lf 3211569) (lf 990910676418101286) (lf 3211569) (lf 3211569))) (node (node (lf 56628540203047) (lf 11543543852) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256454401242972170) (lf 1022408384273760268) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 893005) (lf 990883187016384526) (lf 893005) (lf 893005)) (lf 3424615)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 119858847760436) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 1022424877082640398) (lf 130306155323533) (lf 130306155323533)) (node (lf 2089199) (lf 6789095454835348815892) (lf 2089199) (lf 2089199))) (node (node (lf 2885902347) (lf 16644104312) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959783715651750) (lf 136355548954736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641470535) (lf 1022435873407041568) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147447) (lf 8191201127926667378710) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 131950321729620) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 9371954891426951331886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832845004) (lf 127558584139844) (lf 14832845004) (lf 14832845004)) (node (lf 3260681) (lf 7010609512704666730528) (lf 3260681) (lf 3260681))) (node (node (lf 119857170497674) (lf 112155286781980) (lf 119857170497674) (lf 119857170497674)) (node (lf 855787295642878112) (lf 123152013983802) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 8781695141208057757862) (lf 7305631306099873546252) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162431) (lf 7674701321951836094524) (lf 3162431) (lf 3162431)))) (node (node (node (lf 106501) (lf 229381) (lf 106501) (lf 106501)) (node (lf 11745452171) (lf 13690830906) (lf 11745452171) (lf 11745452171)) (node (lf 14966988943) (lf 1022424877485293588) (lf 14966988943) (lf 14966988943)) (node (lf 16175145137) (lf 7969714097152671875092) (lf 16175145137) (lf 16175145137))) (node (node (lf 80999653353768227677749252) (lf 95666437537838) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030849709) (lf 94563637608492) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076770979996205891734) (lf 1022418281623388198) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466033208) (lf 7969714100451206758426) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 99516071190675) (lf 1144050653720461432) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638710399003) (lf 98962758074420) (lf 34638710399003) (lf 34638710399003)) (node (lf 1144037465621479638) (lf 124809469722718) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227925) (lf 1044942876427452448) (lf 3227925) (lf 3227925))) (node (node (lf 1297054836503805968) (lf 126450682986524) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 112163408068740) (lf 1144034160575987796) (lf 112163408068740) (lf 112163408068740)) (node (lf 909355) (lf 1044938477038698508) (lf 909355) (lf 909355)) (node (lf 3375445) (lf 7674737355146901635140) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1630343) (lf 8926298140) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 14362001492) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206733) (lf 1022425977131155478) (lf 15101206733) (lf 15101206733)) (node (lf 2056437) (lf 7969840197942238478356) (lf 2056437) (lf 2056437))) (node (node (lf 11745239183) (lf 1144013270325116980) (lf 11745239183) (lf 11745239183)) (node (lf 12148170915) (lf 9371954890327439704108) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509721) (lf 138003474677808) (lf 123709622509721) (lf 123709622509721)) (node (lf 208914994790460) (lf 7969840201240773361690) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 117657878806662) (lf 810742494416699420) (lf 117657878806662) (lf 117657878806662)) (node (lf 4094074909) (lf 139646433132598) (lf 4094074909) (lf 4094074909)) (node (lf 15101305049) (lf 6124985642184786214924) (lf 15101305049) (lf 15101305049)) (node (lf 3195173) (lf 990895283120865316) (lf 3195173) (lf 3195173))) (node (node (lf 88255274378863047984037892) (lf 1080990361923141660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 1035951066443448416) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 7305586271203111387150) (lf 2056395) (lf 2056395)) (lf 3375457))) (node (node (node (lf 1646727) (lf 1089620) (lf 1646727) (lf 1646727)) (node (lf 1433647) (lf 14630551642) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 1022435873004388378) (lf 14698602707) (lf 14698602707)) (node (lf 991349) (lf 7305604289999667413014) (lf 991349) (lf 991349))) (node (node (lf 11879456911) (lf 119855693643834) (lf 11879456911) (lf 11879456911)) (node (lf 101716973625493) (lf 95663149236270) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350219) (lf 124809335242812) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089201) (lf 6789149504627947126816) (lf 2089201) (lf 2089201))) (node (node (lf 10805780629) (lf 98959939239964) (lf 10805780629) (lf 10805780629)) (node (lf 1564861) (lf 112155823800378) (lf 1564861) (lf 1564861)) (node (lf 64328208785445) (lf 5903651734897633214476) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326257) (lf 990895283926171696) (lf 3326257) (lf 3326257))) (node (node (lf 783718705347707014) (lf 11677384750) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1794251) (lf 1022421578413490188) (lf 1794251) (lf 1794251)) (node (lf 16175177901) (lf 990895281644470286) (lf 16175177901) (lf 16175177901)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 139650057355316) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132676) (lf 124809334865934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792662171728) (lf 7305604288900155785236) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11476770955) (lf 17046757502) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 783720898799976492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 127558583844896) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 990900779739562006) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 1008923970718318599) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 9372062977818008420398) (lf 66524279119897) (lf 66524279119897)) (node (lf 69825498701915) (lf 127558584156230) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 8191201133424225517600) (lf 3195149) (lf 3195149))) (node (node (lf 119857170497674) (lf 6711361564) (lf 119857170497674) (lf 119857170497674)) (node (lf 14161584323) (lf 131948912345146) (lf 14161584323) (lf 14161584323)) (node (lf 1117024664621465800) (lf 1044923083875680268) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3260741) (lf 990899682778054716) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1155205) (lf 94567060045852) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 15033172026) (lf 26941055082509) (lf 26941055082509)) (node (lf 999913480043151502) (lf 1022435872601735188) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 974965) (lf 6936714443421567451156) (lf 974965) (lf 974965))) (node (node (lf 95117487743115) (lf 1035923580733145134) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879686313) (lf 1144008871808286764) (lf 11879686313) (lf 11879686313)) (node (lf 53332287348821) (lf 1022425978204897318) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130745) (lf 990882088310046746) (lf 16712130745) (lf 16712130745))) (node (node (lf 98966046916740) (lf 442396) (lf 98966046916740) (lf 98966046916740)) (node (lf 11584834534455804051482) (lf 9150548929844295155764) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332689952801) (lf 127558584352862) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211543) (lf 7969930276531855818784) (lf 3211543) (lf 3211543))) (node (node (lf 123156108083344) (lf 1008923970718318620) (lf 123156108083344) (lf 123156108083344)) (node (lf 14430052551) (lf 1144046255204073556) (lf 14430052551) (lf 14430052551)) (node (lf 13355938164704931299370) (lf 990910674673270796) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3178841) (lf 990906280519008326) (lf 3178841) (lf 3178841)))) (node (node (node (lf 598023) (lf 131948911755271) (lf 598023) (lf 598023)) (node (lf 103915728511117) (lf 15435874388) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174948497) (lf 124809334931478) (lf 16174948497) (lf 16174948497)) (node (lf 2056439) (lf 990896381558767636) (lf 2056439) (lf 2056439))) (node (node (lf 1140973581) (lf 117656670355510) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286629) (lf 810743594062610478) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008925627905540248) (lf 1022421581366280248) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089087) (lf 7969930273233320935450) (lf 2089087) (lf 2089087))) (node (node (lf 3825410071) (lf 94563637493788) (lf 3825410071) (lf 3825410071)) (node (lf 12685050028) (lf 1117010363385823286) (lf 12685050028) (lf 12685050028)) (node (lf 15101304993) (lf 7010429357724455305228) (lf 15101304993) (lf 15101304993)) (node (lf 3162407) (lf 990888686185218086) (lf 3162407) (lf 3162407))) (node (node (lf 6641602578041397330052) (lf 95669054717996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399365) (lf 1144046255204073572) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 7010456380421731205134) (lf 1941613) (lf 1941613)) (lf 3514795))) (node (node (node (lf 1646725) (lf 14362402902) (lf 1646725) (lf 1646725)) (node (lf 34637904994319) (lf 139652607492186) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569875) (lf 1022439171539320858) (lf 14698569875) (lf 14698569875)) (node (lf 958565) (lf 6789122477532624715798) (lf 958565) (lf 958565))) (node (node (lf 14026940557) (lf 131950321729594) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 95664222978094) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610245066955) (lf 1022431477373730878) (lf 122610245066955) (lf 122610245066955)) (node (lf 2040033) (lf 6936768493214165762080) (lf 2040033) (lf 2040033))) (node (node (lf 14563942553) (lf 981883680853491740) (lf 14563942553) (lf 14563942553)) (node (lf 1564849) (lf 123151745450042) (lf 1564849) (lf 1564849)) (node (lf 1892455) (lf 6936669403027247153164) (lf 1892455) (lf 1892455)) (node (lf 3473719) (lf 990906279042613296) (lf 3473719) (lf 3473719))) (node (node (lf 1035923583015338118) (lf 117659421818926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1022435872064864268) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 990910674807488526) (lf 7584211047) (lf 7584211047)) (lf 3457393))))) (node (node (node (node (node (lf 155655) (lf 3473779) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 131953073193006) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 1022398488803180558) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 6936651393026784149524) (lf 8523735087) (lf 8523735087))) (node (node (lf 1646745) (lf 15033491552) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122137102) (lf 139653010145376) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544308436063486623764) (lf 1130500274231050272) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852433461) (lf 990879889018322966) (lf 7852433461) (lf 7852433461))) (node (node (lf 1204243) (lf 1008918475643289676) (lf 1204243) (lf 1204243)) (node (lf 34638441930803) (lf 1008901980485746734) (lf 34638441930803) (lf 34638441930803)) (node (lf 9224371956933029609626) (lf 138003474792510) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 990888685782564896) (lf 3293443) (lf 3293443))) (node (node (lf 50031738724379) (lf 1116991671687872540) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685025441) (lf 981902372551442490) (lf 12685025441) (lf 12685025441)) (node (lf 131407277777095) (lf 990876589812301836) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309881) (lf 7674701319752812838968) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 3959791659) (lf 14630469686) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898083468) (lf 1022405086275698708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194345) (lf 6125039689778361270292) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476885643) (lf 94566925942828) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672361) (lf 8855247897879028072492) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631495) (lf 1022424878559035428) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783975) (lf 6125039693076896153626) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 1144034160575987717) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 98961684119604) (lf 12416622761) (lf 12416622761)) (node (lf 15101321435) (lf 1130525566220091472) (lf 15101321435) (lf 15101321435)) (node (lf 3162383) (lf 7969849211738563002400) (lf 3162383) (lf 3162383))) (node (node (lf 33537051025429) (lf 963882476215304220) (lf 33537051025429) (lf 33537051025429)) (node (lf 55530505150531) (lf 1008918473160163404) (lf 55530505150531) (lf 55530505150531)) (node (lf 1117024664621220008) (lf 6936804511016068513804) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3260743) (lf 8191327249606954909756) (lf 3260743) (lf 3260743)))) (node (node (node (lf 122887) (lf 8925954076) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651596) (lf 17046683706) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 1022405086409916438) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 990888684977258516) (lf 974931) (lf 974931))) (node (node (lf 918828891447050372) (lf 98964972421172) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174686353) (lf 1116987273641623596) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865737) (lf 1022418282294476848) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712016057) (lf 7969786158045244817434) (lf 16712016057) (lf 16712016057))) (node (node (lf 10256777027746147745798) (lf 14630469660) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33539064504365) (lf 5637619766) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321437) (lf 6493893502061884063756) (lf 15101321437) (lf 15101321437)) (node (lf 3195163) (lf 127558114082848) (lf 3195163) (lf 3195163))) (node (node (lf 12013838499) (lf 123152013983772) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 9371954913417183887446) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 6124985643284297842702) (lf 1941675) (lf 1941675)) (node (lf 3391835) (lf 127558114476112) (lf 3391835) (lf 3391835)))) (node (node (node (lf 335897) (lf 442373) (lf 335897) (lf 335897)) (node (lf 130304812884109) (lf 123159664394326) (lf 130304812884109) (lf 130304812884109)) (node (lf 8855446076609772716176) (lf 1022413882771505178) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056403) (lf 1044953870738587668) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 136348368306230) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337364) (lf 95663149203502) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232909905947) (lf 124809335210040) (lf 52232909905947) (lf 52232909905947)) (node (lf 1720444884563509310) (lf 127558114033690) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 3825475609) (lf 1116987273641295900) (lf 3825475609) (lf 3825475609)) (node (lf 69823216672815) (lf 1080987063388209206) (lf 69823216672815) (lf 69823216672815)) (node (lf 8302034753247350751392) (lf 1044916486805815308) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522861) (lf 7674701309857208188966) (lf 3522861) (lf 3522861))) (node (node (lf 1368103) (lf 11543412780) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 1022401787203895308) (lf 15638143177) (lf 15638143177)) (node (lf 893029) (lf 7969714093854136991758) (lf 893029) (lf 893029)) (lf 3539301)))) (node (node (node (node (lf 286731) (lf 3408249) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 12080070708) (lf 11879653543) (lf 11879653543)) (node (lf 114912724033677) (lf 1022407284896333838) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 5903651739295679725588) (lf 17114718439) (lf 17114718439))) (node (node (lf 1006739467) (lf 16107217008) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 131956831289446) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232775721031) (lf 1022424878290599968) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817079) (lf 990893083158052886) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570207763) (lf 123151745449989) (lf 5570207763) (lf 5570207763)) (node (lf 31339772698647) (lf 8265123225404600696878) (lf 31339772698647) (lf 31339772698647)) (node (lf 123160135155916) (lf 1022435875822960708) (lf 123160135155916) (lf 123160135155916)) (node (lf 3178761) (lf 7969822190140798730272) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957988797898440714) (lf 117653515976732) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515697) (lf 1144031961552699450) (lf 1515697) (lf 1515697)) (node (lf 135805189808295) (lf 6789122472035066576908) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506491) (lf 990910677626060856) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 16107044918) (lf 11611234467) (lf 11611234467)) (node (lf 16040730823) (lf 1022418280415428628) (lf 16040730823) (lf 16040730823)) (node (lf 16175177937) (lf 7010483405318030360596) (lf 16175177937) (lf 16175177937))) (node (node (lf 24740957921293) (lf 1116987274514333740) (lf 24740957921293) (lf 24740957921293)) (node (lf 11216124826914660876304) (lf 1008900880973873196) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061571270) (lf 124809335046180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 7010483408616565243930) (lf 2039929) (lf 2039929))) (node (node (lf 83418980732527781374738436) (lf 139646903238756) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622809) (lf 1144013269854797876) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612375) (lf 138003475005528) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293455) (lf 7674728328156437577760) (lf 3293455) (lf 3293455))) (node (node (lf 33537319477261) (lf 117653516222492) (lf 33537319477261) (lf 33537319477261)) (node (lf 97926090784102505085681668) (lf 1144031961552699476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 892971) (lf 7674692288364302270476) (lf 892971) (lf 892971)) (node (lf 3260753) (lf 990906279982137406) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1171591) (lf 117656804573212) (lf 1171591) (lf 1171591)) (node (lf 97318390292621) (lf 131955086458956) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226405969936) (lf 1022420479572934678) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 679987) (lf 1044936278552281108) (lf 679987) (lf 679987))) (node (node (lf 9961448974183116652550) (lf 1008905279020367879) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959857203) (lf 9150548925446248644652) (lf 3959857203) (lf 3959857203)) (node (lf 103972048137830297584074776) (lf 1022431476434206768) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089211) (lf 990893083426488346) (lf 2089211) (lf 2089211))) (node (node (lf 83573018345606) (lf 16107044892) (lf 83573018345606) (lf 83573018345606)) (node (lf 4094124077) (lf 1144026463994478646) (lf 4094124077) (lf 4094124077)) (node (lf 123710025113761) (lf 5682263784414951669772) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244321) (lf 6936804524210208047140) (lf 3244321) (lf 3244321))) (node (node (lf 1351717) (lf 131948912345116) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 9371981937213971415130) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 6051207674188580175886) (lf 1958059) (lf 1958059)) (lf 3244383))) (node (node (node (lf 1187975) (lf 1089594) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 136353804124246) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933443) (lf 1022424877887946778) (lf 5704933443) (lf 5704933443)) (node (lf 1728691) (lf 6125012669280108625942) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 139647037456438) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 1080959575597170734) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224209946) (lf 1022425979681292348) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 17114587327) (lf 7010501426313609642016) (lf 17114587327) (lf 17114587327))) (node (node (lf 10805780631) (lf 1080959575597105180) (lf 10805780631) (lf 10805780631)) (node (lf 17047216302) (lf 1144040757645852726) (lf 17047216302) (lf 17047216302)) (node (lf 1892579) (lf 6936651388628737638412) (lf 1892579) (lf 1892579)) (node (lf 3244337) (lf 127558114132006) (lf 3244337) (lf 3244337))) (node (node (lf 88858040197222780681601030) (lf 136350985551916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679563) (lf 1022413881831981068) (lf 1679563) (lf 1679563)) (node (lf 892973) (lf 7674638246268285353998) (lf 892973) (lf 892973)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 12080414772) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 1022425976594284558) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 6936669407425293664276) (lf 17114718383) (lf 17114718383))) (node (node (lf 5033385995) (lf 17046683653) (lf 5033385995) (lf 5033385995)) (node (lf 8781442908838841073806) (lf 139654083887216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232641372183) (lf 124809335013408) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 7674701301061115166742) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 139646903238740) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1116988373153382446) (lf 1515577) (lf 1515577)) (node (lf 15034196172) (lf 1022435875957178438) (lf 15034196172) (lf 15034196172)) (node (lf 3293449) (lf 7674692299359418548256) (lf 3293449) (lf 3293449))) (node (node (lf 14631002258) (lf 5637619740) (lf 14631002258) (lf 14631002258)) (node (lf 4765294659) (lf 1035951066443415610) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 7674566187574735667212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 7969849227131725791292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 172037) (lf 229383) (lf 172037) (lf 172037)) (node (lf 783720904639398026) (lf 688186) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966939847) (lf 1130511268542185492) (lf 14966939847) (lf 14966939847)) (node (lf 132506789224625) (lf 990879888884105236) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 81000833945388945089052676) (lf 95666437570606) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702697) (lf 963864884029112364) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061472918) (lf 1022420480646676518) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466033208) (lf 990879889286758426) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 810731505810817156) (lf 11543085084) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064487963) (lf 1080962874132299828) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843297) (lf 138003609256030) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 7674737335355692335136) (lf 3277077) (lf 3277077))) (node (node (lf 10625756950164750401552) (lf 131948912214044) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 112163609419908) (lf 123152013983828) (lf 112163609419908) (lf 112163609419908)) (node (lf 811083) (lf 7231979437793722482700) (lf 811083) (lf 811083)) (node (lf 3424597) (lf 7969885260326791331908) (lf 3424597) (lf 3424597)))) (node (node (node (lf 57349) (lf 9060515868) (lf 57349) (lf 57349)) (node (lf 103915728511141) (lf 14630469716) (lf 103915728511141) (lf 103915728511141)) (node (lf 16174948557) (lf 1022431474689376278) (lf 16174948557) (lf 16174948557)) (node (lf 2007267) (lf 990895282047123476) (lf 2007267) (lf 2007267))) (node (node (lf 11745222795) (lf 8925954102) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 1080958476085919788) (lf 12148170899) (lf 12148170899)) (node (lf 136903762043081) (lf 1022439173015715888) (lf 136903762043081) (lf 136903762043081)) (node (lf 25502318652) (lf 990895282449776666) (lf 25502318652) (lf 25502318652))) (node (node (lf 1253401) (lf 94561624227868) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 1008923970718318646) (lf 4094009373) (lf 4094009373)) (node (lf 123709890961569) (lf 6493920523659648335884) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227941) (lf 990896382632509476) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414891845003001860) (lf 1117019159478976540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 1144037459110953056) (lf 14027399367) (lf 14027399367)) (node (lf 2056363) (lf 5903651735997144842254) (lf 2056363) (lf 2056363)) (lf 3408225))) (node (node (node (lf 1187973) (lf 1106004) (lf 1187973) (lf 1187973)) (node (lf 26941189349415) (lf 126458467762266) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134467) (lf 120956614631450) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 990876590483390486) (lf 8121131109) (lf 8121131109))) (node (node (lf 14026940559) (lf 123151745236997) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 963865983540740142) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610379350171) (lf 138003474776124) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089185) (lf 7010510433512864399392) (lf 2089185) (lf 2089185))) (node (node (lf 12416393365) (lf 918833285130780700) (lf 12416393365) (lf 12416393365)) (node (lf 12819308721) (lf 1008918473160097850) (lf 12819308721) (lf 12819308721)) (node (lf 13134604257418382426180) (lf 6125012663782550487052) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3424565) (lf 990896383437815856) (lf 3424565) (lf 3424565))) (node (node (lf 8486285992611741450374) (lf 11677417518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663115) (lf 1022424876948422668) (lf 1663115) (lf 1663115)) (node (lf 15906480301) (lf 990896381156114446) (lf 15906480301) (lf 15906480301)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 475190) (lf 15637881001) (lf 15637881001)) (node (lf 8117504253868195217548) (lf 138003474399246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662171696) (lf 7674539170375017906196) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 13624254603) (lf 783720902088310828) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 9371729710346070769708) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 1022408385884373028) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 990906277297782806) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 1008923973335646294) (lf 14161207443) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 98959939256372) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825498701911) (lf 1022435876628267088) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 1044938478380875808) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 131948912001052) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 139646433263674) (lf 14161600707) (lf 14161600707)) (node (lf 1117024664621465768) (lf 7010510422517748121612) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3342661) (lf 7969930291925018607676) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1220741) (lf 98964972404764) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 819258) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071971074081079438) (lf 120956211978260) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 958563) (lf 7231862348601457147924) (lf 958563) (lf 958563))) (node (node (lf 112711552835723) (lf 1080959577006932014) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686289) (lf 9150503889449974857772) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882133) (lf 1022431475763118118) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114409) (lf 7010510430214329516058) (lf 16712114409) (lf 16712114409))) (node (node (lf 98966248267908) (lf 475164) (lf 98966248267908) (lf 98966248267908)) (node (lf 11584834534455803985946) (lf 8265123228703135580212) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332287299617) (lf 5534662810227242549260) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227927) (lf 990906277968871456) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 117654455762972) (lf 2617548835) (lf 2617548835)) (node (lf 14430036163) (lf 1144050653250650196) (lf 14430036163) (lf 14430036163)) (node (lf 1958125) (lf 127558113918988) (lf 1958125) (lf 1958125)) (node (lf 3211609) (lf 990910678565584966) (lf 3211609) (lf 3211609)))) (node (node (node (lf 598021) (lf 136348502523932) (lf 598021) (lf 598021)) (node (lf 130304007577741) (lf 16107044948) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178579145) (lf 1022439171270885398) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023651) (lf 990899680093700116) (lf 2023651) (lf 2023651))) (node (node (lf 2214731791) (lf 117653515976711) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286613) (lf 810743594331045934) (lf 33538930286613) (lf 33538930286613)) (node (lf 1117015867454570648) (lf 1022424879901212728) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 69826975096895) (lf 990906277566218266) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 5972893719) (lf 963864884028997660) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 1144031961552699446) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 7231790286609372577804) (lf 15101272273) (lf 15101272273)) (node (lf 3211559) (lf 1044931881713664038) (lf 3211559) (lf 3211559))) (node (node (lf 774711505958748292) (lf 98967589650476) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14564270277) (lf 1144050653250650212) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 990876589946519566) (lf 7584194661) (lf 7584194661)) (lf 3375461))) (node (node (node (lf 1253521) (lf 14630838362) (lf 1253521) (lf 1253521)) (node (lf 34637770711055) (lf 15033204832) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369477) (lf 127558583795738) (lf 48933972369477) (lf 48933972369477)) (node (lf 958549) (lf 6936696430122569564182) (lf 958549) (lf 958549))) (node (node (lf 11879587985) (lf 136348368306234) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 1080959575597203502) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245066907) (lf 972881979761164350) (lf 122610245066907) (lf 122610245066907)) (node (lf 1974497) (lf 7010555469509138186272) (lf 1974497) (lf 1974497))) (node (node (lf 14564139161) (lf 1008905279020367900) (lf 14564139161) (lf 14564139161)) (node (lf 1564833) (lf 6711574586) (lf 1564833) (lf 1564833)) (node (lf 13208400242012121219142) (lf 7010456379322219577356) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178809) (lf 990910677089189936) (lf 3178809) (lf 3178809))) (node (node (lf 1384489) (lf 119858445107246) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 124809334849548) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523751535) (lf 127558113935374) (lf 8523751535) (lf 8523751535)) (lf 3482023))))) (node (node (node (node (node (lf 286727) (lf 3539315) (lf 286727) (lf 286727)) (node (lf 3825541157) (lf 136351119769646) (lf 3825541157) (lf 3825541157)) (node (lf 112713566560397) (lf 1022399588314824718) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 7305586274501646270484) (lf 16175194343) (lf 16175194343))) (node (node (lf 1646761) (lf 1106020) (lf 1646761) (lf 1646761)) (node (lf 97318524477583) (lf 16107044964) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308434414017740820) (lf 1022418281220735008) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114357) (lf 7305658333195195957270) (lf 16712114357) (lf 16712114357))) (node (node (lf 1543675923) (lf 112159112331340) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 1116988373153251374) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224362949183415074970) (lf 127558584090686) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3416479) (lf 1044931881311010848) (lf 3416479) (lf 3416479))) (node (node (lf 10404368996933625331722) (lf 1144013269854748700) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1548465) (lf 1008923970718318650) (lf 1548465) (lf 1548465)) (node (lf 135805324288199) (lf 1044919785340747788) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359035) (lf 990896383974686776) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 15033172022) (lf 3959808043) (lf 3959808043)) (node (lf 14027415751) (lf 1022407285298987028) (lf 14027415751) (lf 14027415751)) (node (lf 16175194321) (lf 6493974571253223391252) (lf 16175194321) (lf 16175194321))) (node (node (lf 13624369291) (lf 981879285692973100) (lf 13624369291) (lf 13624369291)) (node (lf 62125695672337) (lf 9371756731943835041836) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653068487) (lf 1022425978070679588) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783959) (lf 6493974574551758274586) (lf 17114783959) (lf 17114783959))) (node (node (lf 29139004465171) (lf 1144034160575987719) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416622745) (lf 963869282075623476) (lf 12416622745) (lf 12416622745)) (node (lf 15101321431) (lf 127558584238160) (lf 15101321431) (lf 15101321431)) (node (lf 3211535) (lf 990896382364074016) (lf 3211535) (lf 3211535))) (node (node (lf 33537051025421) (lf 1008918473160097820) (lf 33537051025421) (lf 33537051025421)) (node (lf 55530505183301) (lf 1117004865827668044) (lf 55530505183301) (lf 55530505183301)) (node (lf 909421) (lf 7010591487311040937996) (lf 909421) (lf 909421)) (node (lf 3342667) (lf 999920076172542012) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 9060171804) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 13690896460) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 1022408384944848918) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 6936804515414115024916) (lf 974899) (lf 974899))) (node (node (lf 918828891648401540) (lf 98964972453940) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8855234388183685070992) (lf 1144008871808499756) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526426865689) (lf 1022420481317765168) (lf 66526426865689) (lf 66526426865689)) (node (lf 16711884985) (lf 990888685379911706) (lf 16711884985) (lf 16711884985))) (node (node (lf 84023517546404981246148614) (lf 15033171996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064504349) (lf 117653516009526) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025212065) (lf 6936615359831718608908) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244315) (lf 6936723459416915230756) (lf 3244315) (lf 3244315))) (node (node (lf 11476983971) (lf 1035951066443415580) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 9372026971011221946454) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 6936642382528994508814) (lf 1958115) (lf 1958115)) (node (lf 3440987) (lf 999920078051590232) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598041) (lf 1089590) (lf 598041) (lf 598041)) (node (lf 6936768500368374268044) (lf 14362116182) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 1022418280818081818) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 999920073488187412) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 139646432886789) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025196665124454420) (lf 981880382318624814) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 50033349713947) (lf 127558584041528) (lf 50033349713947) (lf 50033349713947)) (node (lf 1720444884026638398) (lf 6125057710773940551712) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 5972959257) (lf 1144008871808172060) (lf 5972959257) (lf 5972959257)) (node (lf 1432213954964701238) (lf 1144037459110920246) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1859683) (lf 5682272791614206427148) (lf 1859683) (lf 1859683)) (node (lf 3457327) (lf 990896382766727206) (lf 3457327) (lf 3457327))) (node (node (lf 56628540153895) (lf 117659287601196) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 1022405085738827788) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 990879888481452046) (lf 7315693645) (lf 7315693645)) (lf 3359079)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 12416524455) (lf 12080283700) (lf 12416524455) (lf 12416524455)) (node (lf 130306960662733) (lf 1022413881966198798) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958119) (lf 6125012668180596998164) (lf 1958119) (lf 1958119))) (node (node (lf 1812045835) (lf 16107233392) (lf 1812045835) (lf 1812045835)) (node (lf 105015105872015) (lf 136354877866086) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232775720983) (lf 1022425977802244128) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 7969840199041750106134) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 123151745449991) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 8486511175887282241582) (lf 34638307680295) (lf 34638307680295)) (node (lf 15034196186) (lf 124809335308356) (lf 15034196186) (lf 15034196186)) (node (lf 3211529) (lf 990893083829141536) (lf 3211529) (lf 3211529))) (node (node (lf 10404369013426299748362) (lf 123151745204252) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1515681) (lf 1008926169741606970) (lf 1515681) (lf 1515681)) (node (lf 9076870068535266394310) (lf 6936696424625011425292) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522875) (lf 999920075904106552) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 16643981366) (lf 11611234443) (lf 11611234443)) (node (lf 14027382927) (lf 1022420479438716948) (lf 14027382927) (lf 14027382927)) (node (lf 16175177905) (lf 7305631310497920057364) (lf 16175177905) (lf 16175177905))) (node (node (lf 42333143965709) (lf 1144008872278605868) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524526761) (lf 1144008871808253996) (lf 97318524526761) (lf 97318524526761)) (node (lf 8191327264458147414166) (lf 127558583877668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988264583256) (lf 7305631313796454940698) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 83418980840614172431630340) (lf 139647037456484) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1116994424494424216) (lf 963869282075836468) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17114587355) (lf 1022439175700070488) (lf 17114587355) (lf 17114587355)) (node (lf 3178773) (lf 7969876233336327274528) (lf 3178773) (lf 3178773))) (node (node (lf 33537050976269) (lf 123151745450012) (lf 33537050976269) (lf 33537050976269)) (node (lf 918844288368394372) (lf 1008926169741606996) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909411) (lf 7969840193544191967244) (lf 909411) (lf 909411)) (node (lf 3293521) (lf 990910678028714046) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1237127) (lf 123151744991237) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 136353133035596) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396716473473078722576) (lf 1022421579084578838) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13651122103079349665842) (lf 7010609506107596963860) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1215997189231337478) (lf 98964972798004) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 3959873587) (lf 8265123224305089069100) (lf 3959873587) (lf 3959873587)) (node (lf 103972048137830297449857048) (lf 1022435874480783408) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056411) (lf 7010609509406131847194) (lf 2056411) (lf 2056411))) (node (node (lf 963853893275631750) (lf 16643981340) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124061) (lf 123151745450038) (lf 4094124061) (lf 4094124061)) (node (lf 15101321377) (lf 5903624713299868942348) (lf 15101321377) (lf 15101321377)) (node (lf 3277089) (lf 990893084097576996) (lf 3277089) (lf 3277089))) (node (node (lf 55528894341157) (lf 136347495727132) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 9372026973210245202010) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 6124994650483552600078) (lf 1859787) (lf 1859787)) (lf 3277151))) (node (node (node (lf 1253511) (lf 1105978) (lf 1253511) (lf 1253511)) (node (lf 8707709974640019669132) (lf 139652339056726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933395) (lf 1022425977399590938) (lf 5704933395) (lf 5704933395)) (node (lf 9224480056518695862450) (lf 6936669408524805292054) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9731956877) (lf 112159112134714) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447589) (lf 1144009971319881774) (lf 103916265447589) (lf 103916265447589)) (node (lf 1558295504352788506) (lf 1022431477239513148) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 9408965512754617893054) (lf 990882088712699936) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12416393367) (lf 1144009971319816220) (lf 12416393367) (lf 12416393367)) (node (lf 12819341497) (lf 1144046255204073526) (lf 12819341497) (lf 12819341497)) (node (lf 1859779) (lf 7010438364923710062604) (lf 1859779) (lf 1859779)) (node (lf 3260721) (lf 990893084902883376) (lf 3260721) (lf 3260721))) (node (node (lf 88859811084653856798556166) (lf 139649520484396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698520779) (lf 1022418279878557708) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 7969786151448175050766) (lf 7315497005) (lf 7315497005)) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 126455917625396) (lf 15637749925) (lf 15637749925)) (node (lf 130305886822541) (lf 1022431474152505358) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958063) (lf 7010456383720266088468) (lf 1958063) (lf 1958063))) (node (node (lf 9597722763) (lf 17046741118) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 139654620758136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215151126) (lf 138003474546720) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 990896381692985366) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 981902375437156438) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 1144009971320258606) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 124809335324742) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 7969840204539308245024) (lf 3326217) (lf 3326217))) (node (node (lf 14631002250) (lf 117653516009500) (lf 14631002250) (lf 14631002250)) (node (lf 5033746499) (lf 1080987063388209210) (lf 5033746499) (lf 5033746499)) (node (lf 136905372803303) (lf 7969714092754625363980) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 990896384243122236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 303109) (lf 1105948) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 14362001466) (lf 1417261) (lf 1417261)) (node (lf 14966907023) (lf 1022425976996937748) (lf 14966907023) (lf 14966907023)) (node (lf 16174948529) (lf 1044923084412551188) (lf 16174948529) (lf 16174948529))) (node (node (lf 81000834017446539126980612) (lf 918829990421299246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702673) (lf 1008900880973905964) (lf 11879702673) (lf 11879702673)) (node (lf 9076798001593970114710) (lf 1022421580158320678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988130136120) (lf 1044923084815204378) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 83572884127876) (lf 11677319196) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638576115739) (lf 1116991671688134708) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690018385) (lf 15571116252) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293461) (lf 990900780410650656) (lf 3293461) (lf 3293461))) (node (node (lf 1297089471455625232) (lf 136347495596060) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1630279) (lf 1144037459110920276) (lf 1630279) (lf 1630279)) (node (lf 811051) (lf 990896381021896716) (lf 811051) (lf 811051)) (node (lf 3490133) (lf 1044949475913236548) (lf 3490133) (lf 3490133)))) (node (node (node (lf 139271) (lf 126452897726492) (lf 139271) (lf 139271)) (node (lf 97318390243469) (lf 15033172052) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 1022435872735952918) (lf 14027432081) (lf 14027432081)) (node (lf 2007251) (lf 1044938477575569428) (lf 2007251) (lf 2007251))) (node (node (lf 783705509597364358) (lf 112159112134710) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 98968060313746) (lf 9372026947921477763116) (lf 98968060313746) (lf 98968060313746)) (node (lf 136903762043033) (lf 127558583975984) (lf 136903762043033) (lf 136903762043033)) (node (lf 25502253116) (lf 1044938477978222618) (lf 25502253116) (lf 25502253116))) (node (node (lf 1677910037) (lf 94561892663324) (lf 1677910037) (lf 1677910037)) (node (lf 11658617006051033448476) (lf 1035945568885194806) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15101305041) (lf 6789068428839538032652) (lf 15101305041) (lf 15101305041)) (node (lf 3260709) (lf 990899681167441956) (lf 3260709) (lf 3260709))) (node (node (lf 99517413499043) (lf 1144040757645852700) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270279) (lf 9372063005305799114848) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 6125012664882062114830) (lf 1663147) (lf 1663147)) (lf 3440993))) (node (node (node (lf 1253509) (lf 14362001413) (lf 1253509) (lf 1253509)) (node (lf 34637904994343) (lf 131956025983066) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134419) (lf 124809334964250) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 6125039690877872898070) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805715085) (lf 123151745236999) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 981880382318657582) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733439131) (lf 127558584074300) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712081633) (lf 990883188224344096) (lf 16712081633) (lf 16712081633))) (node (node (lf 14563877013) (lf 98961684070428) (lf 14563877013) (lf 14563877013)) (node (lf 12819308705) (lf 1144026463994478650) (lf 12819308705) (lf 12819308705)) (node (lf 13134604257418382426148) (lf 6493947545257412608012) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3473717) (lf 1044942877501194288) (lf 3473717) (lf 3473717))) (node (node (lf 1035920284480454790) (lf 112161863598126) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504387) (lf 1022425976460066828) (lf 14698504387) (lf 14698504387)) (node (lf 131957301805228) (lf 990900779202691086) (lf 131957301805228) (lf 131957301805228)) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123428) (lf 13690830902) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707800064226900869260) (lf 127558583697422) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 7969687075554907602964) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403045515) (lf 810742499852582956) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688749) (lf 810742494819418156) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653084887) (lf 1022413883442593828) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986667575) (lf 990910675344359446) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 1080981567239487574) (lf 12013756563) (lf 12013756563)) (node (lf 94300641405253634983526424) (lf 98961684086836) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825364451415) (lf 124809335406672) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 7231979448788838760480) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 136347495383068) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 1144046255204073530) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080992019110232232) (lf 6936768482219049484300) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3162439) (lf 990906279847919676) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1351813) (lf 98959536390151) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 15435874362) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978771065159822) (lf 124809334915092) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 958547) (lf 990882087907393556) (lf 958547) (lf 958547))) (node (node (lf 112711552868493) (lf 1116988374025961518) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 963864884029325356) (lf 16174686381) (lf 16174686381)) (node (lf 53332287348809) (lf 1022435873809694758) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114393) (lf 990883187821690906) (lf 16712114393) (lf 16712114393))) (node (node (lf 1237015) (lf 13690830876) (lf 1237015) (lf 1237015)) (node (lf 11584825526706189451290) (lf 1008905279289163828) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1585320401457315920) (lf 5903597691702104670220) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277079) (lf 990910676015448096) (lf 3277079) (lf 3277079))) (node (node (lf 2886000675) (lf 1080981565829988380) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 9371927891819419615318) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941731) (lf 5534689832924518449166) (lf 1941731) (lf 1941731)) (node (lf 3227993) (lf 990910679236673616) (lf 3227993) (lf 3227993)))) (node (node (node (lf 204817) (lf 11678031918) (lf 204817) (lf 204817)) (node (lf 103915460010125) (lf 16643981396) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353741) (lf 127558583762966) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023635) (lf 7969930269934786052116) (lf 2023635) (lf 2023635))) (node (node (lf 3288473615) (lf 123154228576310) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 9371756733043346669614) (lf 31339638464533) (lf 31339638464533)) (node (lf 9150593986187843141784) (lf 1022425979412856888) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 69826438225983) (lf 990910675612794906) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214797333) (lf 1008900880973791260) (lf 2214797333) (lf 2214797333)) (node (lf 34638576148527) (lf 1008926169741606966) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709622460577) (lf 7674512144379207122956) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227943) (lf 7674674288259443916838) (lf 3227943) (lf 3227943))) (node (node (lf 810740302977712260) (lf 11543167020) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638012101) (lf 1022395190134030348) (lf 15638012101) (lf 15638012101)) (node (lf 925805) (lf 6493974567954688507918) (lf 925805) (lf 925805)) (lf 3391845))) (node (node (node (lf 1384593) (lf 15033171973) (lf 1384593) (lf 1384593)) (node (lf 91276186993368266130636814) (lf 126458870415456) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48933972369429) (lf 1022407286104293408) (lf 48933972369429) (lf 48933972369429)) (node (lf 958517) (lf 7010483406417541988374) (lf 958517) (lf 958517))) (node (node (lf 14027071633) (lf 139646903238714) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 1144009971319914542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245001371) (lf 1022435875420307518) (lf 122610245001371) (lf 122610245001371)) (node (lf 139654621692128) (lf 7305703374689027883040) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 7969822190145161576596) (lf 98962757812252) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685090993) (lf 131948912214074) (lf 12685090993) (lf 12685090993)) (node (lf 13208400242012121219110) (lf 7305604284502109274124) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211577) (lf 999920075367235632) (lf 3211577) (lf 3211577))) (node (node (lf 2751782949) (lf 123156980039726) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 138003474382860) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 5682272796012252938260) (lf 7584210991) (lf 7584210991)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p30205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x173c0549056a1ef18042bf50f5809a014414a50938bd2073c12145978d4618242b68597212543ce02984aea16f15c42e881df04d50fd601383f5216d43c66db8e5b03523c9a877c19d03523612876c60907da10fa6eac4d7095d37066ea8d3f03463702875c01b003a064a874c36306be23a2873c8a3113a0d7c45250ad8ad6180c34e90aca1cb19ec871c22721ab0d8c86a50ad83d615fa463c03b007e0d0c87090ad118e0d4445250e1857e09c286ac6051cb140ee33d85e50da53aae2b68eaa8ec71ff43b14fdd83463182752cea71c4e068c6c54e25844e3f726c4cea51b12068c7124eab8b2e1a8486a4e598da6209681d88249b6b147c3704d8f807a00ec0208e591e3e06a46da4d7b8f0e363c0d18eaa8f0f06740d48d7a865b0cb43c347bd89021ef2869c03d007e434a86fcc3117e606a464547e3844e0d7c19c47778fc61ff43bb50dd807600fc159822b04d5436e0e78ca2a1b307fc66150bda17a01aa86bc06b217a02e286ac6070b21434e19482fea1a31ff43f140cb808a032a867c6010af9433622781b70f5a1fcc3a7471190121c4403550cb889e24be497806aa15701ac85581d0a19319ec2f2856905fe0bf40e683430aee1b4c863c7e110222072862c16f0111430e3dd873990261ce2400c81b1002193a859d0b30e791ef6267812d0f7a1cc640a8730a1830d2455b50bf954e0d2455d44cf879e133a85ed0b10e1d42ee3a681b88e5b1dc43e8872ca173041c0a250318f021db238dd0310e3542de1e1844290072044401864e8f7f20243df50b58e921c964098724a16720243a650b1902a1c6a857c30d206942b61a68349113d42ae3a9870e8e2701ac38987c0925f24bc38850a98f7e24be40487aa925b1ca43aac8090ea9065e496892f011106560cb80230329429e112834d0679429615990a38c160a5a850cfcf0cfa16ac368509f840a074284ed08b0a0e176423d8479045e08b4017509b86c21f123dcc8110f71426608080888f1f1e5c3c7509785620a4a84ac2b1052d1fb63fe87eca08f0d8482350938782163a412c8250f0e1b8c3238338a1231f542a0508f9ff2205a846c6950c021b82845c5cf0cd2141a82cc3f30bb11c2e3859058a113115421e508787da106a842c3df01111d0e4098742a1071d3c840c71300d51e0640487808f0b1f443c2507f8b1616823f8c5fd0dc116ee3f885baa0fb17cc83dc3f320e1206633e8b368e0f1c1c40c5049a09241e62d586d6a09f0fa42f5904e8f87209c3e1505989da13ac2d890588fb3020404281ba8f8b1a64372470b904a20a43858707102e1f1483c47098e121f62819c06b20660c8a83cc4ed09d616ac31f86d0a0ef04640a950758bfa1a6437044dd8976125a26cc5ed20ca1b8225ac4d9010a1372257c4b50cbe12ba839c6050d320d9437150718c121762837c3f507e200ba836c6d120d7412c834c6950c021b8a2c1c56b0b05419e2b6860f07821aa42ca5065a0961b5a831c56d0ae207d23f7c70b0fde16ea830c5bb102e209c3f747c98e121f2282fc81b0f8941761fc83f7005d416e3f5882aa0b3191437050578ade15c401747a98ffa1ea282ac61d20a7206440d87f6a0a33f2c3fa504f90521c1c3e288250e16205c368863f09d141362fe86e2a09740ec41247eb90221faa824c4e90c7e1b52823c2cf0671411611382cf0681410e0b8814ca083177c368503f888a186a81ec7c32077209c40b47678ffa1d9a81cc1f30c2207da81bc05103e618448035035864201ac819c7830e271fcc3894303807e082c0e081de85f30be432c8302818300ec12d80c0a06320543a5418b88e6140a0c4c18b00160622817c0e30365045608b81150cdd40b601e868702793c46330866d0959126624c849f0cdd3c1e78382091e2140ae01e81750111129e2c583d9094d40a60e081dca04f0d347f04f35841a082c1344f2b9e560f241e38f2c9e573cd41e68f2a9e7317c42cf4f339e720f1c799428b851640960e38234a047183c810c3ed0bb1404e11590129dcf08041028ee6894f0144253501f80a2083c0444135822604d280ec2090639406e08981750269406611585f5202f0fbc2ec44a783ee00b41e144a5894e129433750158c621192809c6110529404602983d90111403e12f9008a01b402406185f504d1402e1f186c50c62168a804c03b01811d4e40a8752a00f082c8034001801a00040e885e903a9401e02881c103ed1e7e028820d03f11b66409879e865b1c2c40b86d886570cac1968088a00b0f8c04450038cfa1a5c23490019ffe1b6440b870b0f0e1ffc19c85b70c9d3ffe2d485ad0c9e0ce440188110f153ff603e84da9ff7185c2214ff9904e1e1a7fbc2cf0d320d047facfe30dc53f7e7f5853e8b3b167428445ef8bde3f7a7edc5690d0617a47ed4ff3897614fa7f8c73d10121ca27f7c6cf07de141a7eac6cf1fa93fb619482fc9fd73f2c3e94fe98d9e11cc29583f30a013f9e36784730a560fcc2844fe58cfe17b41a886d29fc33f8438588170daa18ec32086e506763f8e414878990361e227f0c787104a0cec32386e49fbf02c41234fdd859a0ce27edc1cf0af13f663e187c50e161c1c40b88291faf1b442d386e09fab0fcc23985089fa719cc2f586d29fa30b3c19f4fcf88d613a27e6c39907a60ec27e5c8271049167623c847b005d166e2cd80870b39) (ReplayFast.packedGroup 6 0x3dea8f0d11f0da9477e87c84b0a26f19fc89b51dd8d2a41a482d87fa904f0f4c41351db837a07428ecc25703b9475e62182e1195d47560c29106a3a719ec8364acb8bca17b456551d18bda1b5a8e7c177027947362348484a39703dc063473b8e621cea8e4c60f0bb1471e07780c6a38b04a417251c38ce61b528e0c67d222146fe38f873488070fa420151bd8d1a1b928ddc5eb0dad46e608c814e8b6319142d884e8a36f17948c951b58dce1b942d3863b0da146ce3469192a36301f409b51af8c1e1aa41e0858ea35b0f942d251ab839e1a0c2bb514388d61a348a151a9869238928d3c6bd0b1d469633e86d4a3471a3c40151a184560a5a8cfc1b10725467611585d895ab17942f68ad4a33711ac2755199894a10f28cbd06f0bb146563b687810645464e368904b0dc91ebe3b887aea3231aa4337518f88a646361f691498c1e45228c5c5b509d1462630986eea30f025c017515d8c2a45728c2c5ed0da12c663028b18a25719fc8954497897a125a8c1c4bd090546060b5814ca2ff15ac34e8802a2fb0d4c8bdc67f0da945e62d486d0a2ef1c5440b5083a10606ca8bac0870106138226ec46909b93fb63438feca2e7175c136517182e205428b7c0f7083d2cae1a9834f165545b603f8083037545ae2d786e0a2d301f42325167870e0a4a8b2c3f30a01458e1bd86eea2c309842ec515f82da05328aec36b0ddd456e398870c902719f4885903d10254566112833ca2af11a4241515587061b2a497c92f0899454e34686731fb145462f2867b0da1453e04d9008a29b075c134514b88d6450a870c3ef21c145261e08438a28f19f434b84bb228345142a04fd99fb213a42d585b12281450e33e90a11fb213a44149142a28b1f543e987071f963f5a8a1c5b10dc14506370913f905244f638386d0a27712e43575139a0961b4a89bc12906a6121c36987b78f6e208289ac60d0d4a0f5c1f2858ea267183435285950b1e08442d25131840a3fda068c23301a20a5a897c21103e544b682f84e8a2570d4c36951298cfa442a893c3ad0f3a01aa892c6750ae9448e051843ca243027c06b511f8e0e203288ec6750d61446e25d9091a142424288cc297053208c40fb51178ee21c3a88ac1750271444e01281909fef1c3c3b882aa8bcf179c7fb51118bda1b4a850d05f0e0e4282887c7390e09443622983ed08710ade15b82b50111442e2f586d0a20f089c88351018bd64404884d03d0da1441e1a786d3211e0cf2882c0ff0375440e24e84dea20311c487ec3e909d143de1db857ca1c3142c28050d78436167a867c2bd0576022285cc677213f130c357509d8e1e1dc41565045895e12b423b814ca01b148c23985009fef0eac2ba4fcf89821aba21dc5cb0875209e1cc83c29037059481a4815897a1aba409c3e91f9d204602590fc901f00cc86b48098d9e4272051c04d01450fd600d83f48b3b1b3c2ce480780764032402c3611fed1ffe2b590f68f0f06ac3c347fd808e42e23fdc56b219d1fce2f990e08fcf00dc84f47e186be41123efc099032116062b585808aeb15a42ba412b806a04aa2bec56b0af9074e01b81d283ab00dc0ea41d1806e07421d6c039075902de01980b6816700cc05940b5806602d205cc0330171051e0238146828b011c0a24149808e05220a1c047028504be01a812e819b011406640cf808a033a0f7c04903dd07b602481ec826300d4098412d806a04b21dcc04b07711f6e40d87de8e2b209c38a47ad904e1f9a3cdc7f30f351d5e3f987568e3f1fcc38f476f8fe61dba395c7f30e551e963f987ac8f471fcc3d2470390121c0a3afc8090ebd1cf6404873c8e672024399479790121e8a3bcc7970ef11d963cb87648f6f1f6c3db45bb8ffa16ea3e8c7fd0ff51f2e408880e8eeb20443ba47b590221ed23cac8110fc10fae3ca83ea8f3b1e543ce47b18f2a1ec23c8c7d10f211dc63e887708ec31f443b047598fa21d623ccc8150f311d1640a87448e03204c38047a790261f2a3c9c8130f251d6e409875a8c9f201c3274717900a193a38ac7ff0c9d0fae3d383ea80d71c5c035470f8e2a01aa386c70f00d51c16386806a80231c1400847038e0600422bfc56b0afd15de2b485768af315a42bc5043809e410a869c68721a543b622a90eca14b08ac8525037841640da81cc0512071030607c80c0a0ef013c83b418b8d9e062a814c20b20510a2e052828aa03700f480d44a78422129a09ac03d0269402e10e900aa1ff026480741f380a207ca0fac05103e907de02881f683f701440fd43c380a60f0a377c6cd0ddd07e602881f883bb00fc0ee45058d9e1412281c6cf0a05142636785088a031b3c28045078d9e141a062c03b0189030e01d80c2873f15bc1cf413b807a04ea09bc03d026d16562b68594829f013c0a74153809e054a0a8c04f02a1035e02680d6818f00ec0634139807a04e20a6c04f029904f601e813c8b2715b42c945918ada16422c7c56d0b1d076e01f81da83c700fc0f141df807e077a0f0c03f03c10ebe02083ae876701041d943b180820ec21dac041076943762f990dca1171b3c845506380a2418a7e6c0411f991c063808010a1fb0f2486540a381ae028405185d8a1f713d40ca4e6b878615bc1ce866e9ad335a470081a31cd502a63378123015143e623a8477005d02a62e880a88f7b058c01c87bc8153)) (q (ReplayFast.packedGroup 6 0x1c4485d50238ada408a913c7cb0d5d489638e80b2a447039415480b321621daa910c6e30b660ce223fc7750f96200c172847f0d65078e10b81e2a4330f7c1d747d78fae14fa90bc5fd242b1784223861aa427089419c521184d209bc15e80c2a413198417d519d8bbe1b5a3edc7db0fed42167e586e2a0ab0d3c36b4feb8cbe1b2a79ccfcb0dc13ca633f83490da53c867f586e09e3f41443704eed8bbe27e46f0c67d0da1052e01480230296477a6c7c0dd03652b3616f81d0823b047408d866e958b025c07790090186035c202c3ed0c2e101255fc1f1125b184414948278052457a212c5bd0b96107a20ec4250b8610723f3c419081217623cec12b063a1d763c287368eb305cc09b47478f56112a391c75b03da09cc06b444182120674096443b8876110238cc60d0ddd192e1d6879d0e45166604184de8b0b0404232457b80fa137a269c41108c911860a1800f03d9109e21384c309822afa213cac509762b32202c5f523390ed60bd84de874f046482143a38bbe41520f7c5c30bae09a20e9c3250725071620284130bb1049e1038037008e056c8404019878a006477e812702023c8c1e483cd1e423c7c1cc83af24263c940e98f270a8607120e9c0191dfa049c0808f2307923c849098f2509a60f140e2849d09b5071600c8efd024e040479183cd1e3e03e46c880f31bc23ca41e48f2124263c9426983ed087e16143258826824f006477e92131e4a134c1e281271e3e0f1c1e68f291e423c8c10d8635202200ec0e2842d085e109c3a384230b8a3ce42fa858b05360b1a0e2c1271e3e3ca400c8efd079a3c8c31a92131e4a0f142ae8464824f006477e84d30082049c79183c91e423ca410d9010824f3c9c1e2840b076900661e280191b22049c79083c9078e3c8c78f840d0769049e1e280191b22049c79183cd1e3e0e641d784151e4d049e26992131e4a0f142bd8f2924261b0c79240199e520064776803f24263c9426983c5042e049c78f83b5076200841cc84610111049e9098f250d860f3479192131e4a134c1e2921709c101a608f866e80cf19bc02ec1c503bd016e10581f28033134c00c8e2d00b64874756405b8476016c0938f1f079a3c8c031808f016e0fec90c405b824e3c7c794823b03de0064716806704223bd40de80690e3a1c643aa87e703a60b641d184d300ba016c09c8135020a1c040478eac824f3ca411d81ef003238b403382111dea06f4269806300d20f1409b813d0056044c16c83af1d5a07441fd808f0eaa1d62033c03d09a60f14044801d026d006679481ef0476134c1e280671e4e006477a81bd024e3c7c6c783a71bc2023413c859920220224790802107920ebc2058f228b33018c034821d1e160b7c0e8892d01990e9e9098f2509a60f140269085074e484479143a78aa2102c270859908c9049e1e383cd1e423c8c3ae81ef1e52019c79380191dea06f411d806300ba016c034808d04f248843f381d3024e0e8c1d387030eb31c7405b4019a4263c9426983c500a2084404480191b1e0f1c1e68f211e46162c1e1848b094610bc73f92091bc1019e79481ef0476484c79284d300ce018c1e29215001a003c0de80b31dea1c7402882110e6642140958f1f05be1d6478586c909c1485679481ef0476484c79284d3078a1c8416f8f0b043a1b2427087591e3e48548424759a4263c941e692171e451c86033806300d207443ac87370e42487e095800b016548561e2802107611f3e0338063001a003c3e7457b8aba13820f7cf2904760f1490a8f1f078e0f347908f2301ea37840f7921f244209e42bd521f9e3e0f3479183c71e4201a41e281d3037a15ee77a858b243d07be90a8f1f079a3c8c07a8de1078e3c8411d83c5074e487c2bd858b1dea06f40f7522180c61d44392920aa43f01fc22d859ea43b044c09b521b8d920cba90ad2131e4a134c1e283b1076a0e64230cf2107923c8c2309214a433484c7928f270aa2145290bc5511e4d485636184e08f9f02cc8df812c8ebb10bc6f0472b8e561f3a0f7c06300d209e404681ef016e42c43ae44d389a63c94909c3cf1e3e0f4479183c507963c841cc9217075d483e04c80c289a7134c79183cd242548363ac873689a7157479484d30d8612d239dc12b0e760512269c07d09a648349078f1f242a3c8c90bc40b1e4d485690792139e3e0f14908c3c91e420e641d8520f89ae020c1e283c7079a3ca47908f23078211542d1520d878a3ca490690151e4548361e283c9079a3c841de83af1e3d482e04680cca413019c03187fd0e7e1cac065808b011a36440618411082a3c8c1e68f1e8e8f0f142a884110816364478f83c71e4210bc6f0808d2412020c0b8817d02ee39fc7858e2d0e8e0f0426b85a2a41337841e2864b09b51d1e0338063020e032c394873d02860c342538ef48c97023403380630916128c73f80cb0e521cf40a287fd020a04dc7164187821e061c0a2873d0e8d190e321864b240f1b8c902cfe30671480e10981dea0ab41543685201a0de47228ffc21503b942160209084a3fb0f4429e80eb219530d601a8039186947ee23984b0a3f3147c8a94f9d9f4a3e7429d8f16a3ef169c37151f58e2a202a8f9c2cf200147c68638574a3df037c06e8f00a3db024406551eb81d603846ef51e9806a00e401b8e3ca3cf31542478d22a3cb3c148f1cf7d0a7a) (ReplayFast.packedGroup 6 0x104e36784130132422c9a25395a72a106a9d3c6ad0dfd4e961a689988af3207c8688578a74717742ba53a188e614b4280539f804e00ac23c81910a0d4e7607b939b813240229ccc5df1e514e5e3399244a72b17d4804841ca69342043e084cc82434d241e14069824201a29c9c2510bb14e461ca9366a71f06f40f6538d803a00540bb83e101114e2e1eb8088a713067c01980eb270f05649a75385809642ea9c1c3fb08954b5e07d92d6a54304ac950872ea7030b7c19142718aaa05ec270426784ce171413847a38e7e1e8c1dc537f8e72051a7f8cff102854df60dc921f0e954dee0119008a43705f490d537989ea143a859d29b216606da9bbc39507714dd60d1936aa6e70f641e15371882a030a9b7c0f701854db609587310e9606ca1e9c39907a60eba05ac0e707fe02d29b5c08f01694da6353853123114d9e1e483b88e831e143a05365811a036c0655363812e03bc0615361842e40429afc89b112e02229aec099100d4d6e0899330a6b3005400e8088a6af004c00d8088a6ab045409b521fa162487a9a9c75d02614d4603e808109c14d3e0239082a05b04e48168114a69b1a8c35083c2a24f012c1ca9126a02b0f8c2ab9014a69708742d053498c1e1642408c207006e05940758810a68f0bc488a444182be11029a2c09b013a176299ec4a126794d0e1ef83b0a4a7082c929534181060542096c03502594cfe4cd834912fd4cf60b891b88f4303bc8044799878e0e541dc83ad0f321e8299dc49102894c2608482df025509261019308848309042d68248a673151c0dd533780924cd6387878506394cce103830b06394cc60bb81369ffb02047fe532f804a035a996c1ff037a075292cc0e924b140160809004a65700e41e790809a9b024406647878f0e35340d08d58a653254449e8363126d4bee97d81ad03422f92993c5d10ae24c4c061807f01f24c960ef8268a647124462f532197f214f45fd4cff99fe14f467d531f9a6214e469d531d813e415a98dcc730a7a31c2989c5d126254c66670853d19c54c5e6138ca119b20b84616531581ba305a989c26f240609b2988cc2502c6324a987c3ff01ce02e2986c2dd02c204aa985c157020e050a984c30906394c1e68983cd1a4d436686c8caea60b003c0e8530385c2476a980c6330b3530ee0b3815f187504b6840873502594bfe077809701ad4bf60b2856d021e06cc3a4873902860c348038cc2a5f731a40cf8bf08e8f1c443a352f9835a300a97bccd9035a2fba97ac03f007609ba974c5d10cd615c432a826d04d249bc97452f399ee068463e4c6799b2068463352f181c633b604780b298df33b40d08c6ea40715c490152ef82ee1382976c39119354bae07680df182d4ba617e81dea5c733dc66b8d07198631f413b830925c54b9e07b92e582e606ea971c33315c14b860b58111026d2c7e1868b1e984f4b8461782db184d4b8616e82df194530a665a82dd18514b7e84e804b191d4b7604181d902794b6e2ab84d2a5b333bc29e8cf0a5af104406152d5807200dc65252d3a5a606ac0d08c22a5a730bc0ce8c68a59b4b3438652d181c603ac5fc52cf8e221c3438e921f8e62487a966c73102614b2e1c68268a59310541d952c78e221ca406552c5806a00e461952bda57a2fc40d48c2ea57b06ac95e52c3803601b406152c18b8e173c21c42f385e649c295fcf3503ed4af60d68be0a577326c95ccd270a7a34c295bcd2707a234c295accd70402330a697c049198521061eb88409a47348c6498c990a6e3242691cd2f1a3a14e46914d2f8a7a14ec69752b3987614f461c52b1991a067463652af9922067463852ad833a1ef608487bca55709e460f52a982b2057c62b925d187549a603a9268a54f05cc09e52a5822604ea92ec16b24b94a8e39280cca5431ce40a152718ae249c294fcce119ba0ffc5f7529d8046030a94dc15902894a66025804718a54a5e074909ca52b008c09c52938cba19a4259842b09614a462b6857103ed4a3e64a928d9a3e14f4695528b8b7213ba944c571042e077a943cc8d0902324a942c1850a3211c427552838ade0ec2420c56d0ade12741e1483d907a2104044440b88160f6c1d75281861a3112937c03d24dd49fe6578c4305be339a93ec1750279346668c8976a4f72ff40d48c3ea4f349b436544d381f6134a92cc71124b149de88b82a8a4eb0c0c149527380a6110a938c21503bd34666438c7f05be309262ecd191a5e124462e526f8226026482b526d8ada49ae04280830b3d49a603f80fd01ee42da933c5fd0d1a1b8a932c51f0a362e1a5c2cb850a3a2e3a83fc3d920fd1c4e38984caa4c71c3c3c2901ca4c316f42e28296a4bf1e8c3e0525d822204e283fc21120fd496e1f9843ea4b31d340db5257841e07da92ac11102d6053a929c1c103b5494607c90088b1f1654897858ea34f1a848d3866ea2df03fc8b7524f8c6e0e4a790c4c30d1a3c842a0524d81e24482925c6990dc545261f684552291492679c880aa123130c84852478d2e11c47ec5245a2721b82921c07d02a149060b6814ea47f1a44260923d8da248ee88f86aea47315f435783b7097212b291bc3c1235e48a425b85952086084491ac02903e548ce29686eea4630edc2228438a45f05bc0a847ad8f5a205a916c81f0fa2186a915c473095948a61e086a9095936d634b8db4a177))) (q (q (ReplayFast.packedGroup 6 0x19baa5bc9a707562712a5ad08f214d52ce28b9192a96314547f454af833a394aa56c03f007a0c02a55c615246552a62979188a4671a9c91954a783023f9a2c7c3c10d52183c2c754a58c0a44e2a34c6d528d2205aa51c22b0be6410e15990428c87145c1f6860908aa45242028439172a2be41db90690c0207ac32154a18c12115431c549f8a3e452a5c2cb852285527630286e2a8a7422ca298506a9371154a3f9492a93317f42ef9138a10b421440b505ba2a22712327c6cf0c164062321d05b0b0516de2db864f10061e3c41592208b6f16dc3214e25a7b238928a1cb8f22862e6205bc08d01b602da9f5c60b27d50f761ee84e0a92f17c4020803b291d51469da9450a92b140432f86ee88ff11fc40e543388aa50ca6dac4551b69514e23c847b28a61762a49c5f108aa50aaa48c53114c9523e22a948d87da107aa45d15117254a8608381572541522688781449ae706bc6b954878fda517a8fac69123ea2052a18c469286152161f78420a34715ac8d154838cfa179a3bcc779104552063328669275d50ce1f686090be210e48768fcd2866107aa3fc7a1087950ce05e80bf01ad505e9a280c48807205c3e1941708d620743da881f0f5250cc201547d9b6208ec7a9547b8b9e19ba800c2cf0cfa400282ec2d320b951e60c284eea8ef4ec433754758cfa11a434d547387e61412800c469200151c67e684389fd7195c7f5546f83463662a36c1610909196632c86610d95400634f9000a8d71abc23e9124a8d33fe43e1846b030a5112a33c19d090951962398fe90aa648a22cac05100a61652a31c5fb0c3947ce34991f2a8c307040fa545f8bf61a3c2bf545da1a25102a2dc6a724555166084812a890f00d401c8486a8af1a3c358469b8ad61a6aa2ac115027500463b08010a8a708cc118802ea8a301a40c8544f8d0243442f3544d89023cfaa25d3b70c715126239866ea88f148c91548158cee2052a22c4ef0b720cf2a05c6772815460e2349182a88716e419f50598c2e4162a20c3ab224950fe0c08504a87b008c09b543b8c2e10e240ac691102950e604280830b491f6e3ed861aa86f0674766543589de16d440154338346121a34dc69b1005164630686a50b2150c625e848488ff19dc23f542f8b86175c137541d87da5072a16c03f0076099a013c0270056064290cc39b2431125e3488496a8570fb421050178be2405aa14c2f9284f084c0ee54259caa36c40d48f18a84706bc78c542182ea4872a0fc1a51d515076229843e882f391476381a31b45101e20384170bb1505e2359416a8373b34787819f1b5150660d581ad1ac9505e1f484eea82b4d140615413835606b46ab54118e4a4f3a908d211013209baa07c0f9018d50362ff861ca8171a4425e86b2a8133c14722819d1d8d0efe02983bf005d501e07d939aa80b185c14951238b9a17442eb9122a80709b49b18290a80311ac277504384da4d8c8d04f119e22410c25b53ff88d620029fec083041e04dc17f512d8be218241f690ed08721e847e6841e9b6b0fb42f890ed0f4210823bdcdb508e2147c8968828862702640624281844e0b3c0f5831305021d9c3bd52098ca248228a6c22d22994fee1b08a20a7f348bc0a8816b05f94fde0e693f2a7eb16cc37153f38bca19ec2bb505d8cda0b5482e8508a7e317d421153ef869e0d344ad53ed843a16929f5c22b0be6176289cd1390dc54fa6794908f2351484e166834524254f9e18b93dd8d261ac2995c3cb265548062b692008337174c0cd513f8bbe44fa9cbc5df27b9449e1e39126a34f15b48d352e98b7e4ba23cec1610f3947f60b391fc9cd7014c7354ff58d323fd28abc67d22ad4cce0ac9332a4cb1a349cb4b85a4ca2e12993c5bf264d052e03b814a9b1f05946c746438b5e190a88dc519223542de2df90b6a7c30b3c9f053df8c1a4f7a925c5fd24954f260ae93c8a77705849dd530982c24c22209c4110825032e07080caa677057499d539f87ee4e7a981c1ff26054aa60b392a8959b081c566511d8d1e44729f2c2172795486e10e921aa3b707fc8ed52698b7e49a2892c5dd22494c4e2df9312a5e3067c978520b81b6482a8ecc21323b147be07091eea3d703b48f54ad58bbe2b523ffc6950ffd1ff60ab87fc8ff71a543fd52a381be0aac95187688f43025c3d053e387ba4a0a38cc6a50e3140de0e09036a05300fc8144ff586c23fd482353e1844a0d8419c53df8d4a163a0cdc069014e066a89fd13f24954ec616a93b0a7bb44e492553db8352391a9ecc78f10461b529ebc18509d94f563f6857ea7a7169c2d69206a7a30f9427042f582ea04f417a9354a79f0f440768704a79b03ec06353cb87be16829e4c491021e051a9e3c6172241497e2468537278e497c26553c7891a0ee2995c039009605749e2932b0e521cfc066800b26754f16023815d0e214f0e2e1843ea783185c21e53bf82d21c429dec5f30c714d6609b813d00464d640ec90088f9f03e49cd40f381e64482390c7cf0e414eee16f8130a77303ec208920ea76f16f42e682688e9f1dbc3a75005843640129dac0a7014a17629d9c101043618d416353b185a600ba02dc1c100b54ebe30483ed0be217629d6c2d305aa41ba9d5c0f301454ea6829861e9fe347b40878ff08af71c9439c80cb0016050a14cc0810af50a4614c85cd05211fbe2b585fb0fdd) (ReplayFast.packedGroup 6 0x29c24d3c6db274d0cf635686db0dfe2e5419e869303060d7433b89a7102e3f2c7fc89c3067a2dd24e1c9c3171e53ec5c34b7583060d743498677134e205c7e586e30b661f1428b8ff90a2a28ec167834107e650fa4d3d10b0daa269c1a78b74867b0cf45cac693030619dc235835d0b5e0b3c51d4ac9905216de3839150867b0cf436d836d03050cf65ca8a710db61a4c0c1835d0cee2e4c16794f7178215b419e864f1592257c23485b697830b3c4e28bd3069e4f4c83645b7869e16da5cac1830d260d7433b8a3b128e0b3c1a785e5227216cc1964b87869e488208dc11b02a50cb619683388b5f53ac2d485af210a1b425b2c1810fc12d8e167869316ab177c33b86d11236207c40e90d10f9651aa588c5fd272d0b8e3ba82e2961f19dca184b098c2a425253fc52f0e3116d62da87c32801272e14f83a2931f01f41634969871a50a248dc56922ee454248cc31705960d4c8e247eb877a0e7a3e3c17903751e2e23991908c8f0d8416785010a0e145c0c08fe30dc9190e1128ff48c1b00a40c844038d261fac3e5945f06121ac219ac4730a5653cc7f341838cee060c51d8403066a1bcc5b285df0da220743e5881526d22d5219ac183147618342018335059e19dc5388a8108d6177c368881d22fe524453f460d8de6100a24bc81d102e200c3e1918a8807289c19a86770d260d845e5860d08d60b3c40e881710061f0c2da94d328010cd633b83350806125c5aa86910de62d943238642892f100c19a8a6508d21e2c40e87b90f9651d4a058a7f06161c6428b84968f1719dca6489468807100c5134643a992263a201c33506c22f141b0867708061836a6489ca880711a41b082cf0d2619dc40e88030ad22f5219ac677066a52ac91986f30bf218342018b6515d22d8c2ef86d10746207c13b948688070d7c5888b0f0bbe1b440f3c81f103a1fb43e581e6866b289c1b08a84863304740a941e9860a1ac20f3d4570612517a0c5c4730a121f1c0c54183970e100c33b83350f161bcc4b486430306263c5aa94c9097a1a4491d4183859e2c2416786930cee0d3ca64900123e6207c40e8817123624645e18bc108de11b43f687d10f963fe42ef85fb28be187430d94bf0d5e0cec0f381e90632060c38093ce961347d44dd496988e652ac919852d0b9614240c08969131e2d9457485df220d25a616794cb102e3fe419d87e1069e25a23c5c3350cee1e2c4c78b6716c641aca644acfa00e09a23c5c78b15091f1e1f785148f170b3c34986770f160d3ca6f94c88f170cd44e39069172a20a219ac3350e3214b433b87c7131e1e2c40e94c88f8f251c1a7900114c90cd635686ff0cee0cf425a87c7131e2d545b3834f299211a425e86912006207440b87b51f963fe419a94dc8f8f0cf43e389cb178a0d3c80047c7859e53dc34986ad067a12d42b686cf0cee340428a8faf0f8e33f425e8605159e2c22680c2cf29ee1a4c19e856d0cee1f1c67e864f0b5e1814a75846916110cf633b8d01131e2d9c1a794c90d1a205c7e58ff90dc616cca53833c9a0319dc3498a851a0252c267ec6e319fa20a42d6913c9a03181c2b686cf202e088467e85a72326145c8a44cfd8dc63fd4414834f172b1c1c82d4b87972a2e1ca67948a972b2d2434984030cee1ab467e8b951a021bcca55923329962be42fc881f03d64f52680cb9920da17945c94cfd99fa14b438c4cfd8dfe2e64a4588171f961f1428b8fe9229214525c2c815227a203259ec5fd227d1f1e35684b50cee2b24a7c87c6959f0fcc9f547c795a62b2423494ea8c8f207c40e87ed0f96191c5b1878b8e3214b4a638b548c8f19dc2fd88150afa1abc5aa83b7097214b4a2d46438d5a12d42b58cfd097a2f02201c6770a1e3404201864308d651a434988030f161f1c40e8acf0c8e53aca6586f31731191e0c28646959f53aca6586f31395191e94583408c87100c2878b8f13862d7ca7b834f159e3e5c1ac8383167a0c5c7c344038a1e340c68286770d5a191ca7d9469059e2664a6686ff22862e645c2864316ea17ac885840307562e4a321c5170c8636d2a66c6f3299951a64c79469169153ee5c782cf16bd53e625e8cfca8d719dca3554f7844a0d34a62908f0671533633b82cf172e177c36893692999524638c94c7292153d633b85e69fc73f8c1a054f38d520f0491494f1874e12daa77c5b30681410e3059019208553b610881f8a9d720044018829103a47daa3ac7cb28ea0c14a0554e98d1a1fc2896c455225947d633b846923e94dbe04c936e8eef073c8d5877705cd539e304845529363f3420d520786c618141139206a96b4ed40c847a5863a1e0c3d2844aa38315a43468677105a20ac86887cb1f2b51ac4014f25869a52d48e04335a8ce0cd479283891f2953962e6826ca9c717cc13554e1903a1ed424251f7a3ee1b4218dc677098e0c6c35954df902e3f2c7fc9220a9bb1b8c2d9833ca9b744ec91454d98be609b2a6bc6010b052e165c28b98a1ab0d3411285ed21a9535628f8a64a8d30d3ca3454d3830a272aa68c3632939533ea63881ca4c7082493154cb8da2532c2ef8b96a99b2074a638a64a9971b4436a85df069e2722a64c34f0da9531e3e58814a98b0d348e04e2586923892a61c2cd22ee3ca2a60c81d22a152fe33b940b28ae2f02a5ec65520520beaa5dc0c50626027428354b98d4e)) (q (ReplayFast.packedGroup 6 0x4fd629792f0a7cf14c48ae4a5994b21a1c54453d58d320b929d3c365167947163058cfc94b3471452c53978ce2195ca6d533783024bc61f98508a517177c6f0525f87de1422923c41f0a2948f63079236904b18141138363069e209479051f78096012461e51f58da2177c5cd4489806a00e424451f38a8214fc0b280eb2669478688f9128a0b3416428451c5947a060c51451ab8d1e177c91e47ad8bbe517c3d686d0a33f2da40c18b9ca32f414437151418cfa130c3469140a32310e48c7c3d70785462e089809f0321459615f94d8a2133fdc10486b0a1fb17ac322863b221243f28a4c51d0d2e1fc27ecc6971fb1450e28d914aa26b143c20d4b758cee2dd2230c73d0ebe1182855c25b0f9d427e337806909ee066284ac173026904be0b18109025d42161f68455083541ae3149344a0b70f2c92f42e39fca0d440e782e3103910062dc8400a0b302740625047860e468a80cd3f3202f431c8a85003a17a4bc25c9c60b04560acc5c9826c9f2b19aca5e4f218cfa53226c7c6cf203134a60d4942299fb1b3c80b4c758a36491a0a5c06f029531660d08d8e8f171b3c3c54c3d8d2a535a5c3c5f1291d2d562f491aa937f00dc99b45a9864a16a24dec2b119f926c603f85a4934b0d7c50445b58c1e496a2d4c21705f1060e4d286f50de6060c2d484690b6a19dc34982cf136226fc5aa89bc96c714bc8b245a98cee1a4c16789a516c6060c61e85a9170e1b4261ec6771236200c40e94c90da2177c37989cc9797145c8ae4a018a3206148cd45b5934a1bcc2da496d970e45422dac5b5134a14b435386770d260b3c8ae896d069e532440b8ff90fc628145aa8a0092db16d419a8b6303061a4c4b685df13a72e1c6f0496d934a16d429686a722ba274c4b68a8713992f0e1af8a0496c71bd44d249a78dea24624d2c9a70dfa060c4d286770d2626c65c394c8934f269c1a08b631515269e1a08a94934b0d044a845b5934a16d433b89a713622e5e1b5936893fb423c3f149b1869e532440b8ff90fc627f24d3c945134b16d43798693059e2e5c0c189a7030a143c0ca8c751349269e349867708d62e5c0c184c30b6a122c35682cf0a1e269c4d8856b1a52252c89a84e102aa05dc0b88c3d0e7631625cbc6f50b6b0d042da8a7a971f17ec30d45b58cee0d0434982cf08d6246c2da89d095bf0d7c56f45b5830a11aca64881d102e16d44014b87a23e42e2543d1510f5a42b24d8c91b1006207436885df150d269633b89a4934f1a4c18b834923c21aca4d2d3ff101a42e23f1c2cf0fc51cee083873a92f7089c19c496b8d522e5a405c2b30c711926304843c8c8f17f430d45af8d9e15b430890188a071b3c82c43418c920d045e1834f12690d065e1834f0ce60d8434982cf0682140c2d785eb20b516be1f9897a8a070b3c1b086930ce616bc233834107de25ec2d385ad100a060428485170bca191c4058bc3069e3e545e586db134e0afc4b589b109861acc18a850292f716bc23391930da2145c40b85091f963fe4823496b8bea0afc8a6942d07de19cc405860b045643d4134826d03b202f45c7859d0a2e464c3578fe70bca13044de464786c21a4c339880b17860d241a78f95213e25da281c36d233e3c821a0c3411f2a139629a850e86832f0c1a7867306c21a4c16786470bd6139488591930b5e205c28b84671f963fe437185b30682060428189448c8f2f0c1a7867306c21a4c16790030c8e268c2d784691fd22692323d00307de269ca4b897b17860d3c3398bcb06c21a4c167906b12d6089c5c3864692d725ac2d784670a021794a59506b857e0fbc2fa86cf0c1608ac87a945304d207645c749a79f2a14d44d34b8f8bea0afc134860b21ea193c5c7837925d1416e2f289a8a0072f0c1a7894517860d3c3398f9506c21a4c80185e5129125ee5e18349069e19cc7ca83610d260b3c4ba905b12f60fbc2d784670c8e14042d694b2a0b72f0c1a4834f0ce60d8434990030bca25fa405c80d10161c1c7e591f6a08f1b8c0c094eea08718248cb50038a36464a7f1c36116793e561b08f950ce62cf27cacf9517860d3c4a64f958dfa2f0c1a78946971f08ac2f986cf178a410c2b6900689cb464c88585af09ca205c7e58ff9171d3e1e1f985250a1119261a68bc289cf192427382250bc616ea6dacf27035a36da681c6750d5d34069f5836c954b3404552834712c534061a2834b130533f6115826897ab19e49f34bd38c2e46825e5c34317852f16115860b05660a4a5e1c693178504be8ad812e978719cc1724bc1830a50d25cbc3c1096d23d630485f108aa0e1c31c42e5859e0d849e986d305ca23d25cacda51e12067c7644b93a6c60a5212cc07f00fa0cba125c24b04b217625c7d3f506812e1e23385ae970b149c8c745238a4651925bac5df170924660c18a2691ef1f2c33b85691f2923d69e99138867b11ac2d742e5902e16cc7fc904685a30fb4a7342a3824a0be2150c6771231060e5c78183172a04a416583170cee0d4c1728775103a532a0c1c183067a0dac5ca8677170e20340c1835d16ea207c40b90d11ff20a84167834f0672089c4ff42a18d2619dc47a88f717262be45cb91250bfe2d541d186af27e60ea416882a1053e0a8c26390aa972b26644e48b6313892e3e379833c970f1c1c5bad4c929150cf619e8a848f1715b43c549c3830a) (ReplayFast.packedGroup 6 0x27e43d289e4953717fc4fc45b78b6e0fec5b28b6303d116de4e583ef0b6e07a432b8651295214bc2848a5922a2207c86893f3039a205c7fc818106ba429c1bd8ab327de2a6c3f18aa8956717d41ac8ab3014a09a2559c3590322044ca0045b794b22d942f281e90cae2dec57985ff0b6e187430d829f088a111c309852f07e62acc21f843916e614242fa91211f9a02fc20f45b78b6e1fda7e7c34d214e2efe847903a96cb1bd40f44485839a40620f4c1e9090a29824dfc6911f9d1a1e0c1834d155d12b60768746890b29648a8844916ca1a4c2568bbf103a1f2c40a84850d0e26fc37f4bc7898e51b435b4b65895a20743e58bc70892060c33886af149e20540f48a3f16ca43825e3c671095a112440e87cb0d5e293c5df8815137f07a45ae8b8516d912b624281e9095a17ec54a44ad8ce22964224881d0f96207c86885e50d1e15d4357847d1236131c25c896d123244741d488150fa21fb424281e90cae19442bf857d060e0edc4df861b178e149c25649bf88921a3c40f87ed0afe20743e5867114b2434488e8ac927e607a416c89bf01da0e8c5b74bbf94b250a44e5496d8d1e25b2242c48503d229648a8881f21a2520c5284653838608d2242c4490ca62efc1d0845f149e246452c83a90072455c2eb85f103d20b6433885e50546378440f881d21a21ed43e590b90d6e19143498ac9090a058422a841f0136094c80480d923821e0c44c9080977f296433885e523e23782329ca590ce2179480b81e90ca6455c2248a590ce22efc37e82a2977f0e842eb85cd068640ec40e87cb102a2efc37e891921721a3c5e68455170e0f04129947e8ca7194c8ab86fd0a1e17c4a49825305a1194e329851721c642b2329c45522ae175c2f881e90892296433886550ca6179415191512142207c40690d1102a15d41d0841f158a43b42938a6ea4731a3c91c42a3949e24642f28de1103e207486887b50f964fcc85c86b7039a191418a82a309094e5e2f29017a02e15d28abc6550ca64eba22fc5f108be44ee1f7850b083543865c6818316b9272e52384491466060c50f479d8986508c40e87b50912208438487cb103e43442f290b90aea4fcc35b86450d260ea4103848523e600143ce47a58bfe272a291c6570ca214c491e41e98a461e940f4913b0a2e112452c865721c20d0419a8a230a3a455c9fd50e194b2148c3d281e92276112432b8a1d066a43828abc4bd22ad1e963d281e92276148c28b844914b2195c870868d287d438628b8341146e12f428e91571232438451947a583d244ec291851708921a3452c86570f4a50fc1a09396a87f508c40f881d21a21f2ca7a90b927f7287c8708918a72f287451f913b08922964a11911b903e20743f687cb0ffe0c2488e47a588921e945158341147d1e96291851708921a3433886570ca2446a0f4d13b0a4611243468a5905b219c49cb851b08d6147c48c91511236207c40e881721a21f443e58fcb0f4a1124346867128622d949fd834103d228faa18ca23068228da9fdc6fd14594e5e51c8449068228928abc3ab22521edc8ab41e98d1a07a48344af5a72e2bd28e0cac906391e962f2868d0bfa431c892861d0c36340c93393f30d620ea410280ed098e0c143d250c7a882431c89451b79f9641ca89dc449225b28d41a08a20969f2dec1a08b4ea237477483483b7105612b43e5913aa1c7195432984052259433612380e504852b2610393f2949f130c48c477b87d21dea4e9c16701d64332291ca590a462b24846452394b253043e58a4f08921a3429189d3123228fca638449146e2d9629393968a472d94224834113a6293c48c868d14b217948a5903b24ca20743008a251456531c2918a22a137044c0c84b658892274c527891914b20d3c84d833116ca1bf44a6509b889219c434691b714b12d968e094e8949f2964224868d16ca293c1a7834113152d962248a5921362d945bf509b959253a25b2c9d30dfa2dea4cac355069a2652527d03b102e3f2c9fd86e493a7293c224868d16ca1b842d389d314692d965648a58949f293c414870714b217945b24a4f88921a341a086e10b4e293c5b2cde120aa2502527c449103a1f2c34690b91441112652c911b22a2205c7e5943f149e50c484d911b287e1a1c3388a590bca0d3c8718a0722a2205c3e1943514f214d422486550ca6145c28e8a6d16ca3fa2a1ac185286950fe3438a42a1371a1c4a74a4fa136293aa1ac51b0e15508e2f28de0a39b12ec8e6511ba236508a172c34d05c950c63439431150550ce28485470a0d50c637e8448a46f1a64517511b8de61122856d43322592d961f9851527d644b2527c687145d280634b949e889319c4343844914862a4c7f18a2e8fab17f4373444994b2179452794230d0e195c52f83ed0892281c6f087d5102e29e47fc852f0a12290c5b28a2e8fab1a1c52f846b140e184c52c85e50ad219c432b86511bc2207c40e87ed148628bc16790ad10062a3c34f8a6d0a6248da224c6871526297c527942305b219c432a86530ca210141b5915d0dea27b452194a926d2145c54194c514f229b4850881d102e11ac25d911b0faa1ed43e1853f090a466c500844927fd293e527868714bd2d8e32b851516c5293e52c8687149e50a68a8944f103d508e3438a96a8030de417c53ff82124db60af936ca26b186c1d084452269)))) (q (q (q (ReplayFast.packedGroup 6 0x15b42b8830d2501309e2b68571184e4a0665a81f7042233da613c8c319b20b642b8830d189a4a040a6808302d6077c613528185b2230c66c8111184e4a2467b4cdb95fe2e74596834f130d2e761a9834913412a9e4618d0706f62a9a57fc655118619ac17d81cd12a20d3c80c8b9c92df2bfc1a7896e996f336c65b830d189d2f669408c80950f336464381ab25ee49bc61649d793ae2f645438b9c97b315b454849d793ae15b42b8827303f607ac9e549d7859e15b45ec89d7177e25ea4ebc56d069e275a9e5c36d196d2aee1af8a3f03d62bfa461c3830ba20de42e3838d24ae0a4c1c78abb0ada330c67b8cd71936341c461827715fe2bbc4608333062231f462f811920ae026497c896ea63b51ac4b352f5a4ba317a205c56f081515e62f2867b0af2454292bc56d0ae2495a943c56d0ade14ac1e1493197ea2fec2408be0858316fc2e892f50b8e022416093bd27c209a2461c8ed126207ac46151f3a50e30928cfc2f124f92f7698e8cce95771b1455d4adf95be2cb256ccb2106922d2a55dc56d0ae208740fb859b0b4247cc9e583c507ca0e0c37e838f28d22edc96c8687289e073480c8bdd233e2ee2343cad915761a1c56354698ada166c30c8571046e2b24a34946b25b151a6a34946da8d6259c1a78abaa8d70d341aa89a0a8d34b546448cf119de328c65a816701d601240ff90ca9fbb3f74611c1a9033e308aa33c21b16c9509e2b89426a8cb320c11c8c88a8b71c1c81d5449a4e209a285fd449217d513e2e885bf057e09a2a24c351069a2cb29e5c56d043a4f2a88ed11f223907d610881f498c7318c632823b17c9510663f8c8705b632227eecfdd184950fe1f28b64a80308348314aa78b7e17441348aa719ad4ff6040807f16c94fee6628ca104762fba64fc2070412327a553c6550cd60bec6738caf19ee0b6c11c8aa6a7df197432a86310d954f8601f85d10b7e09b40ec80fb0111128e2b6856f09460f0a9e1c35121b54b6696c8c88a7571f4481f538b868606ac979935b18854d861ac81dca63b30ac2408cc8a5570844831523f8ada4886040807f0b3d48162fd90038cf60e8a12ac57104aa509a1b3cc8d17ea31b4071815f20050a0e08c931c84ff059481a832101ba03a43be827f05061e4c1138366a3f34aac6614bb7976e2a0a8f9c3e316c9474e071815f035206ca5dbc919176d470648c8a82a36f16f49e151ab86a20d5441e519b88e247e28acc67323552f5e1f98bd6a2af184c1f68442a1131824029804d07da422289bc3d707c210e289ac60907e61b3c31c93ab08791de61a98af685cf0d4c8be877905cd44ae01f9360a24b013c02984b69e23198478843ab875644da871c2b104d5438632f9188a15b13d429950a78186031c2f99344a143014c9c5440d87da10341cc843ca12309641c95087945e0d9450350619f2e36dc0d78e5aa02f0fcc284865f22b90a161a5915884ff0a142d9827ea0030d3411283631fc3181431d4fd986c2400272cc34f1fc1369e0d48daa97af184c2214bcb87aa0f0a5e4c29d05210fe60f486cf0b9e0fe4a3b4b918d9e51ec2844b898ad21794830903a96f7205c36b4b7381f640525b2c56d0b412d8e8db881696c343445aa4b598f1e208c36b463b9cb218ec32092048c771b8c31d8e58960b0d349f04afd86c2492a57bc5df0da52bd634c922095e71b4c320833e95db1d8c40f86d695cf484c3c788231fc91e76115879c9593085c0ee4ac1a68a0302559cda7033e3c2a555c4710a3e3f6252cc68502520b9a46ec5eb22551e7630a90968e67026401747038bca474a35bc6cf2891112622486d28ce3293c5eb84bb179119460f4803f007a0bfa2dbca370306288a291c1e905f60bd41804449a11e0cfa1f4c20b27f907a63388a59089207a41f48691097a48ec8a844898d221aba02cc7330e06016409542a386e64da20f4c44914b20fa45b29423103a1f2c3388a4f03d21a4c35741e994b211241f48b65123225b4151848904e607a42918a2a854716dc1f48449054619445ac42a389120fa42248a590ce22d9415183590f4a2ad40c18aaa8ca3060c5c4448983d21bd424483e903d2112432886b703061bcc5ac46b78ca212240f486f31711194624481e90ca21adc296915d03d21e743798aec8f3b07a41f4844903061bcc57e46b789120fa422486b70f3a2b9c0c18af68f3b29641f484491232508c40e87cb12da0b64338879d0a2e27cc1f484490d26060c57a8a3e8d6f29641f484491232508c40e81e905b219c432886b717961e7235bc1e907d2112435b86f316c11ade0c186f3172112260f486f5089229642ee83e903d20b6433886511232293ca11881f103a208430990d10f6a1f2c38489e5091242e435b869315922acc377851723e64da446e4ab38dea0dcc1514a9b800e07424f2c3a90ae91e76261846b0f6a454484888170f86466ca33879c87d316dc1f48a5c93970d3c19645b78de607a21f4c5b707d2112452c85e503d219c4328923f27ce294a2dbcb6514ad0fa62248b6514b217942b486710b6e272c5d78b7b160a089c2ff89e5174a45441f4906093cb0fb42ff85e522a21e9440f8ac121a21f442fa91352249272e52c85e513ca454440f87d11536186c22389ca93cb279452c844916ca16dc2f285f50a1e454440f90d10fa244941d08a9b0c36111484349e58ce2) (ReplayFast.packedGroup 6 0x4bfc270838f24ae32e44758cc904020124364803517ea2aec1b344e191d6332492b8cb9006a01241bb8753064208041c78c8d02be342c3648b6f04f2304c1398c270e221eac890808100fa47f42278d0d0a6a1b1c2704b6f984e1b247fb4abb8ae208dc11d91ff194923ae55d8b6f182632745fa808d06ee1d4c92b8cb90642012436490b1006a057c4758ca503fe4b1a64ec37f0ae24764652925719720ddc3a9873119d60b84981823724a202646368109034a04ac0af8aba96df0ddc3a9925719720c84398804d193a32941c58c8d02be2dbc01d809720ae04145538ceb05c206ac0954b6fa4ae32e41bb8753064232746528bf516de0dfc6754c9d809a08641bb90b10ae200fc93881dd23b20bbc16c823717ea33ac0d7921f19da055c636828318a12dbe11f93028643342c2b880ed01c2039c6648c1317ea2a9c8ec832119d6329411b93028d930f143644377a4ae0dda55dc38b19191b262b686c91a151dae011814c86ef1dac67c837706ea33221bbc76b19f22aec0748376957732e41008abb0d8a344a55dc76b19f232e402480350ada2aec38683c52696344a55dc15f06ef0ddc64646c987a24c1c68686c926951dae65c876b04ee2aea3b5ccb90ed60e34664820116de342c07682ab184f15b430c8d130d8a166a5b7c56d16db402c6894abb99922aec6894b69891615b42b7848f092a34348c78d08957715b4362930085b730cc9408cb90cd615b432a831505b62bbc0f58ca505fe0b7c4c042db85b605945a542db9576314416d8b4a95774b8455d4b4b8722323257fd2e118a1118606784610e512aee18a8aef15760c241bd8cf88947128c6844aef8cd6195412a82fd24052aee6198161040632940de82df03da1d6c3be831c93af1ab44d2c56d2601239e1e29467260d1d8612f87a08643025c92842db91ce0c341018049063a0c844d28ca525aa06f416d81ed19d61d6c3b0876913ae037407180e918262fd46648aa7812e03024ebc6ad0e1e0f14689856d0b36519c30c82ab1991239e186877d0e721d6c473800f028526961868203063a25be16c88eda512344a10dc21b0c66167a475c255284e33ac11b81ad0165239e101830d03d9230e14d9281052d1fe61c18cea8c07339c65782db19ed160606e80e9181d12160ce908284ff230c476827f0b02180c9448485189a2a2c1ae85c70ba2286c52281cf134a425c4f7460391da0d742c0827f148a26943fc8a1b1186180a40dc5c70ba231348b347f98b8e17442b6900724060a4a2c0c58111861fe44738b1711d616042b6857103f623b413f881b06122bfc65a48eb8cd6195417b90c891cf09fc476835f1489206e2c0856d11da09fc2b881fb118615fc2b685810ae207ec4618cb311da09fc55d87f915920d644b78cd88ff323b42b685710b0207ec461866b04fe195417f87f919660c449708c4a8ff3230c476827f0caa19ac17f856d0ae216040fd830b06124b84623458191da0d7446185c70ba219ac2b685710caa09cc2c090f505260a5c0fb9007189a07f417d82ff06b24f2c3d0838904fe23b44618cd7090a31f46018c9b011e08ec0cf92228b0323b41ae88c305620e1c2c047e98c3a414c57b460399ce49fc18592f48b03171c2e8866b0caa3e5417d9427052515fe6738309198512166508caf0612313464e427f84fe0e1c5a5857f16de0afc5579427069a12122bfc27f070e15b45b6857f15de180c5b485e5053a230c33586550c3a1fe43fb87950e0e4fcc81d81cd05f62b622bfc27f118619ac32a82b1155e509c1c382fb15b212165b488c30cd6195417d90da84ff09fc2b68b6d11ce23ac5b488c30ae219ec2428b6f0df22dc43478ce719ae15fc0f281fb200e09cc6138343071240ec64d881f103a059407487ed0f9644242c083cb0d5d121613f856d16da239c4758b691186197432a8ce719ae08242bf9007090a309c347838916e2326c36580e910364f8c5a983a91a2515fe13f8cd711da0d742e385d10526330c13b8aee890b15b45b685fb16d20794803857f184e1fa41a1945a84ff09fc24247678ada1bec37e859a84ff2da433d85e50b8e23b41ae85d1189a0a4c577856d16da180c1a183892076207c40e90d10ece1fb43e887cb27e615d413f86fd0df218c45b38b710d1e1abc2bf8277199a14f4641427f8ada2db43018c4d11ce23ac47688c316de166c30e861b0d5a081413b83cd196609fc64049918bf60e8a476c9d71186197432a8aa711da1b2c683837306fa33dc64d938b132123b62b689d716da2a9c37c8b6f0bf62da437d8b6711d223b4361926d244e12141bd8391200a33fe67f8c8a890b121461352278bca0d0c1b983892076322c67f93ab103d2a9e4eb8b690cf615b45b68b710d1e2a9c980859b0dfa18c45b38485184e0d0c1b983892076322c67d881d0a7a489a613cb691186174433585bf0caa309a86dd0db164112162428b68954f275c5b48d0706e612145534c2784d20bec55793c31641275e613838713ad4a062b68571041a07da5eccbd9190d32c69408cb0a79700f42b8856f013e044c0174cdb86e60a5a4ebc9d7184e0dcc66d4bdb8bbe17945ed4cdb8b8e174466d829293af275c50452f7859e08941965281861a312266dcd07189b15b42b8821103ed309e66d88c30cd619549408c4d184e4b8417e4c27984e286a940c8c319b2)) (q (ReplayFast.packedGroup 6 0x23ac086928707b2344a0c7cb4b191a304c06e89d704fe23ac271810d001630cc295925518a205640c78c6d215a343a0c7c10f012247b47f8872706821d140c74b4b91d604340058c330b8e173c0b98ae583761f6407f80f1250e10f24ebc10d0a5e23aa364c56d0d9104460889056931350f4804496f801630cc32e86550d960ca492b838306f2406c92e8cb919d633e46368c5111db0ccc188898891d7143c68747f983421fe2400c6310b351efe0b9871fa2de06ea251c411279904366878d11001630cc08684a30e3e4d6c6868539191a1cae0b991048e3f19ac32a865d0cd20d9a251cd11021a128c686872b001630cc32e86690cd6195428784e317224ee45fa87330e3e304a399c04d27951cae245848d09c2342238fcd1126ca1cac29046c98b36344a270c56d0ade2f2a251c00b18661974334866b0caa128a086c10d1a1634440058c330cba19a433586550a6e3434251d35b06cf2e44287410d801630cc2e385cf021a32340b981bb01e210fa190c10f16d2051218fc0f103750b6e088803d009e415c2e385cf012e10fa086c00b186604340e8c15915fd04366888d0b01d6002c61981b70e921d3439c87bf021a3434998800b186604140888c5116d24a6a086cd0b07a204340a3c4cb149e1332086cd11001630cc2458b6924aa3142007c0eb001630cc089935b1a1a059c0db874d0f02043416c800f28423372086c00b027630ca007c1670ada15c400781fd040607dc65c400f801630cc089831d1a26313465c830d23023142005c00f001607445fa8147191a4ac468793b91a160b6c688853b02190b6e16d800f0016051c95893791a1d0b6e29a810d801e002c0a38c8d1a1e043466480e906ce337495881d117ea05843ef90fb020a04646888c5116d242ca0a3c1470ab6343a0a3c1d117ea03dc0a3810d19920d9c66e81610b8e17441be8cf922da06ec948816d02f632e41498c511a1a09dc1848249020e2b94574877d09764dfa0e8c00f001606a464681af0ab104c62ad8c8c821b003c005810d17ea06a45a5410d8722003c0058c8d256206ac8558cea801f0d9c66e81250412081c6648aef1949002e0868d0b06ce33740b0800b18a2041c0988bf5028e04ac39a800f0eae0c820a3c36719ba15c416c82df05ba3294675825f03c104c60058c51020e0434685836719ba0584073800f02560b64098400f820e011c685836719ba058401a856d0ade1cbc39a873921020f1498383c91a120f0c2458147061a313465c400b821a342c1b38cdd02c2049401a804f09461b243c187350e3e138460980450e1a1d4c0058ca505be4c240958c6d020a003c0e880b317ea08ec66482db10020c7a059c5710ade00ec399400b821a342c38f803509460d9c66e816109c2304c022870d21621b2439a804f0ae215bc01f88ed05b204ac082800b021200bc636809917ea02cc11b8ac91a2513863648735009e0d9c66e816109c2329401f828318da04244b7812a89c31b2439a84e119920434685871f0946013c1b38cdd02c200d416f9309025631b4002800f05061c3401d875317ea08ec0e844e1809e0d9c66e8161024a2bbc65282df261204ac636810509c20a0a38fc0ed01d62d2c66446c9821a342c3ab86c9064303b407083211992304c65c8287841a0a1c83146c9806a043468584a306ce33740b09081009232e41b38cdd0d920c0c65282df107d1b26092866b0ada195480382fe89470f141e883c9094634321b8c08303b904360868c6d02120d9c66e81610d920b6409587370f0a0494335865505fe0bf42b690071972092467c871f06e2323238fc10d18da04241b38cdd0d920b64092866b0caa0bfc0b0812b0e621d2c57788ea8d930434636810906ce33740b086c902561cc43a5871f191a275c475c8eb1991275e1b3810d18da042466e81610d9204ac39b878503aa0c8c400c9d71a251c7e1c88801194a0434636810906ce33740b086c902561cd438f8cc916da2fd411d873a96db2db49e684111a1d2db64008ca5021a31b4084836719ba0584364812b0e6a1d5c11b91db197231346894801821a31b4084836719ba0584364812b0e6e1e140928aef0606332465c901d06120df467c473b811e039405946c986ce3374098c2df11da3292086c36719ba0434646813105ba15661c48cea82630d9c092866b0caa04c417f86c919ba156416d89708ab332945fa85d10b7e3324135823b12a504c647683670cd6049432a82fd021a323466e85cf0ab2314409892a08ab303fc0b68119037649042ac900d032904361b38cdd02c2049408680e901c603746648bf518262bbc01d90ab009a10cc14193171a2231445b4873a83ab15b40fe82091a26332431a83e30b3d04361b38cdd02c204340d941318ada15c48038cb9061a314408c814d01064d82086c36719ba159c0ea8ca511da0b641b38cdd024a159c0ea8ca515de3324104874d0f021d2c3988161006a04ac0988323063a0014086810b0d2619dc3888801098a203435741d58e9a1e043a587530e62058401a820705be4eec0958323063a0014007810d02161a4c33b871103a2075438a85e90fba279255dc57115920d6494443678ada2db41b348eb81d206ca364d3b91a1d138603b814c86ef0a24890436786ee1d4c01a92571972012419088eb199208041c78c8d02be2dbc13982791826) (ReplayFast.packedGroup 6 0x2f8c177813f17be0a2607080df17f20a245f6413f80022f9c09f837f97f203b419bc39117d90bbe1778bf901da2fb4000839117cd0bbe0008be7066e0bbc1db85c70b9e145c221433780160e545f1873317ca043c03142ef8a9a3002000c0e305de000496882898b02300a09fc42f17ee12542198c0080030bbc07580d90cd615c432a803b23b200044758aa71952013404b828719de32f409f837f18e20cdc0888289060230e467d82e1066628321bfc57123b232a49378c39260608dc3e7433781d6000462a82ef11d60a1c65e8aa719de036463881a1031223b467d4189812e0a2209fc0eb000215c417791d9195223ac1438cbd037a013401d809720ae0414553805f00c203643a887570e6a04fc62a872301260c3467d837519c104fe677803b07b604449698c3905c204aa049c06101b20c44391406380be018c1d9400181ba0bbc0008581183d000600093b9009a0f6c01d809720ae041409f8c5a8003102c026803b012e415c08282ef050e16042b891d900ae017c031806101b2002c01c865d0b8e159c219842f1a76346c62f8cc318fa32bc1ca8111051206f462186ef1a0e067413f86dd0dbe0dfc095872f0e6a1b643a187010eae0ee404a809300024cb4249851f0b7615cc0c483370e2d0dfe621857123b232bc170927f06fe33da144c28901ad16061f186348817025c026803b20ae041496b813e87671e8c0a2413f827e017c031800b086610bc4088d17028a0e543d142ef81d203ac2c08bf5199a025c96b8cd0830f15b4318818e8193038c22091bf16d9003e2e785c7184d002e00593e3001615bc9a1800e80cb15c495a91d921b1003e63683b300ca01840fe800f0016061c20580c90ae24ae46218c5d24e2077416c82ef046e33dc0d58c8d26fa300a646c00f076631742b891d924ae4ad2636c3b3001e0bcc62ed25721b10ece1d98d3098a31c348588b6d833e4daa426d25716dd04b60ce812c8767002c7e680c90016061c2058d2701d64ae40b392b70ade346c025884d180600cc03587b127060eca426c00b030e15bc964400f8016061c2b7884d001e4b24601412d821204b2426c1fd0ada15c4673820303ee330a007c84d01922db4005818708164adc00780c901c600cc0058fcd270a346a007c0c9001606a40cf8c43001e31f2426c0c90016061c20592b8900315b4400471b8ada31445b240b98e3602e22a7c54f1099314e1028209195e0bcc6734c51a7de167a0c3c1871a6d30ce63b819d187d309e029843c982731dc0d08cf28223013c088474f83721d3c1544bf581d2038c5f64bcb82ce056462b4b6f8096012465d49cf939e345a5b6c1671377059467148eb81d64c522a7cd312646346a064c00b1376032447580f10b8e173c0dd85630a9e51c25b4c571169745b40ef40c9830e032460f4aff8df2167a0c3c187001526ee4dd800a95cb322c63f8287190206f4082809701de3094334866b0caa3114091831121561c8c64483010e5e1d44170930302560d2c58e49d785ee4a22395c5e9069a4392046c08d254515362a6872a8c6b15b431a49d587964efa31ac63521ad273e695849118b526ee0c38c9a92df25bc0d281a317e125be5f081a7185d23ae0429282909f0df437748119a66345c24a8c5a8e8b19ec9cb472798ba15662ac848d091e314a2accd15092a315a1edc04f023202ca064c00b01920f6c941432182f606ea10dc5c70b9e10f20e8c56d0435063e361859a8193032400585c70b9e3f3421e41878ade4d0a098c5450a21003e089800e8183171c21f400fa506021409b400b9a1e030409880c10016155c685400b801631b40608535001d002e0608545001630cc9708d11030e030429a8c5106421ce43a485571a1603ac0db41878016074461941478cba19a402780530965043602691868183002c61980c1191a05cc08688eb0b8e173c57240c1801630cc57f85591a1a059c08688eb1a1e13d4636818f09c614ac06092871a1212444dd81870a7a022c0478d0b25ae2fd2060c559031e03040a383e312dd156608688eb001630cc0bb852b09b60f94689418f9a1e063c06088eb021a002c619865d0caa13d4636855926621d6464681a1033e33ac5fa841101f64d1c80a86ca8ab3043447584f518da063c01192d717ea067c0d385591919063e0058c33028e32340b9818f01ee06ea0eac3592011063e08688eb1a1e13d46368147191a2fd40d38558828f343c08680c111d613d463681d51a16002c619818f1a1a0f446898aff02ce043c393814721864a6a393c56d0ade122c24893731a110756685853d1a1a063e3618d12818323ac086800b1866171c2e785bf13ae09fc5a58c8d031e2a0c3a281d51a1614f46868d0f25de4cc427a83e50a2a008c63686ff083e068431c80c119d507560c78b4b191a043447589d704fe1d143938cdd03aa343c27a8c6d0dfe06840cf86190c6e33ac5fa8cc906e6104496b936319f2022c60987f984f64a8a3a2c5170ada275484688290e0e45444e74727831e343c4a7810d11d613d46368b4b0ff23232364c3e125dd15e62088514831f23ac086818f0a5612d20c7c18f021a10cc6868d1316963234685853d0d9203ac3938d090796059c0c7804b0ada4c046648745138a213c85d82050af11d1630c8d0b009a002c61993cb18da06846758383157633744088ca48e4f))) (q (q (ReplayFast.packedGroup 6 0x24848a1869911c500c600a821910e600c402a8a012286204c1d586951216165c4844055802a004c18d8030802b0864439928b102e3f2c40f87d10bbe17f429a801300aa186c223805920ea00521d5c01310e6245c409890080ab14d4009803b00820154287841c80ab0864439928b103e1f442ef85e6802b237c22388d6802721cc33e821910da004c00a82e500621be4471401590da004c1a682190bfa190c433401390da21cc01d803f0e2e08ac86e805506b2438c2ed85f50026005448f83b310b2242c46884690755005602a834310e619f410c8af7102e3f2c57e863511c1004e01f803b0456438c2e18015002611cc29581910a111c5e43688730cfa086438b9041102e3f2c57e88a28e2f00c437c88aa8e031bec28a46dd905a1f4432342e58d320b9231ac2190bfa08ac8a8881f0fa2179401d803f008218d446b85f504d60a7430f8445291918d6a1488728bcf111432345618bfa187219bc361069a4bda18dc6f912410c1637d80318432224431a83370ac217b410c88910ce61a341398031060a20c446a834d298a207c40e90d10ec61f2c4f2831b2852235ca4b88e30bfa340c35883a302d21b7218dc9e50f96089434682cd039e424c18d88f7219a442223fcb61103d0c16182856106aa224410c834110890c1610c88910d1a0cdc1a0903b103e20748688701060a23dc47d803b00822e1ca7a88ee860b224418a8337043240ec40f90d10d1a15842b4847f0ce600ec02082c9060a194458888d1170e179c464470191220cdc10c903b103a1f2c34686730d611b7e0f48383295911fe7f28351062e0b2c23f4337866e224236ec2a724c50cde19b89108ac3224410c85610c6b23c41a088d88ae70d4c41c4561912208642b9834300aa15822b9c8910ce600ec01f8573114a08ac86e82b111f609ac57b85f5103e23bca2e88f88ae7086444886730d1a0d0445190dd00aa238c1ac8af7118a207c40e82cd11c2434447b45678bfa177c92243b3876622a22b0c5611149158e0e790188ac30d04451454d888e48b2205c3ed08450ee626086911a050ece86e892a871738cc6cb81a31d650e168999118843308643788896870338d4a378eb485df3cc4a268e3484330bbc10c437f9ab238ac0cf8e1486ef059472443758d4e47ea177c8910de621cc17788fb0306238a177c873134e21cc177881d25150bbe43987cb05dd0cde470818311f10bbe33b90b9137e1a2c34993e711b50a262f285ed1151086647489151266060c47f4059920a146c4814057a3c2205202ac2b128590016028804d0bae172c14d400380aa002400380050006015c17081af00b248920c4cacd241a4c220bcc07f01064a54804413fa07246840f940d9a39e07a49aa4093a38226ba031c24d229d018628a925f0a1d017e000805f188a018462a80ed07223122030c06100c615e402f8c5a80c3000402f8c4500c6002c1d085cf0b7e158c62a80e1180e4d8c2ad841a80bf017c030856300c6018406c93cd08221e84049810c81b305e403080d90b0234da06cc05f02f2062409f806100c6036408685bf0ba209a4335865504320bf45b44219a6c605cc228935883130e2402f417980c615e4030413f871e017a086ccd101be306a030c06300c2002c1d085cf0b7e106c9b18d1f01c2306a030c05f00c603642e7866900c2483c28a94330a25018603080938722017a030c06100be018c06c865d0b8e173c334866b0cc615b432a8093015e048c086850f03761f6427a817b029639ac21c410d80160e842df913b03290186031805f00c2043406c80230b7e173c00583a10186106c0b9855b037504360b9866b0ae219540578139012647641c282fa80c3017c0318061015e0e2c049d2eb181e0384666406185e6017c03180d90ba2008c1c0838b100d017e031800101b21974334866b0ae2017c6308061192203840768c0b1906013404b8287015e1e848ec8aa71902048c11b8c890126473c649810d043240ac64d818907b2322c64784b306660c442488b46821b3224a208bd9163a0d3c4b840618002018c0868001027e018a02fc00100c6017c0bc8c9080bf018c000805f00c203642b880e101da302c64180af0e6647641bb8ae482f34ee464a413f815e302c06f8288821b008c96b8c948127000463f8287190206f4335865505b20bec8ed875101260dd464540af807615c42b7810c80c7018c072813f02f20bbc94984e1066e332c62480e5199e12440008c8301b24b94072800b07422f744d680af0f310cde177858100024bb2177c2ef00c505e6031817905df039c0008c9101ca0e44666417985de018c07280db181e10bc0bc817b07c204fc32e8669086612dc26d42ef872205e603180e50002320c0008178827f018c000813f05de157c2a88c9485df039c0008561192104fe32e8669027e149c258413f80c604fc07280010ac60a2664181798b02326a09fc13f00c6039c00085c70b9e324468f8547087104fe03180e70ada15bc27093731a4d018e0318bf700022f9c09f8bdf01be0cda09fc00117ce10bc1bf406397c604fc5f0810702f21254005839500c505e609f800117ce30041448bdf05de2fe40768bed050e2fac0bc83b30a8e2ff20bccbe117c6002c1d0866b0caa05e40bd8aef17de24c45f482ff05be2c7a1d9c00117ce03640dd42ef98020a242198bde827f) (ReplayFast.packedGroup 6 0x134029843b113600842998053009a0fcc21e86090bf215cc442887b111e452441690d10fa24854438841b0742177c443867b0ae9008644d804d00a610ec28b8fe9004221c443e90fd209e4234370888b0bf21aa42ca402180a601341f685730836008403983b08ae716f42e1843c89df4a2c8259148895708941a68af2890b06f40c4447d834a4c3217fc1e905fd117e01a80e909090ff61fe8a4f150612ec53643fd94ae294c2608a5e82df05bc0a6815109560472195c01306550fd60198c508757058416f831c865b19cc33e8bb0851319cc33f881885031aec360806881b305dc06c4243813e0fd2120c7410291089e13d82791ecd088e6f88deb04ee37d210cc2b123420a4481b93b6839f178c111829f048502b605682a70481065e5dc81cf0d0617a41668225068a2d543bb87dd0fca3fe43b2833f048e068c4dc40e182ba056c7c6407b950a289c1b08a3a802f067c00b407983d20b5418040778f1a1e3c3e4882320f213ba03ac26704da01060e181de807f004c02790c4807b0384067403b86164c2a00bc03301c64e1a009c3ab00260b2436f8650802700ec33d8041002600f447488b3002e065c451401787fa005a01ec03d00ea0d3401f4075807e00f400b834f07fa20e201fc03d007640ec40b8ff9007e20743e58017062a19ec9ee403f80ea004c45f87e311c900f601e9151007500f646a807511fa1a4c00b8315007619ec2f28569103e207486887cb100615d435a847d11e1005e1d5803b0cf60104009803d007e0be400b88ff116a08643d286f311f5005e1d5803f007a0be41ac83430076089c03b83ab007e00f417c834300f2004c00b81f300ea00ec33d804100f60a0446088b3117e1bcc45e85a50b2240ec0f388ba85030eac01f803d05f20d6400990e7007619ec874835f032f1bcc3d288e280ef2efc19c407580ea0eac01d867b0bca0104009803d007e0ca486982f905920d0c1ac82270de22304874832c80eb010437888fe807723e41d58041002601dc03a803d0076005c01f807900f615cc144819706b2117c0f988e105f21fcc14e835f062a0ca49f6892b0b2217fc140892885130a2445445e78fc6423c7e9428985120d342b988e116b21f8a2b9c01310bd117e1d5835928590ff601d803f07060e3413343ab8756218c009885f0bbe219c436835f27d10eae1d5888c85031a7414043b3a23e2f521d5c3fd07560ecc1a1804108be004c45c88f9292e1f8c42989070f1e208c46e445f8de623a21fec04100260ff437988c087fb0eac02086f311fe179487493e887671be402083b30de624ca1d9c03b007e1fcc02083ab0de622bc020835100ee01d401f807900f623a419783171e9a073c0cb43ab80821bcc469433d835206746bb42278026089c112889c866f0b34903431b89f20662020c3370082004c18d88b51fc622ca19bc67d0cf6244218dc041063623c446a867d274d0c6e02085df06c601641a7884b008217f433e913f10850b9633e8b3c816304a4587405986c60eaa02ac6970635010619e805900aa004c02088b1113a158c45c404180aa016402088a9113e15cc81d88171f9641cc451404180b201044678fe5102e3f2c83988e0808301dc03a807900f646ac1118605008201dc03a807900f640ec5c4881f21a20b9405883fd1fb620f2172d03b102e3f2c839881f0ec6010411185eb048e073c462405980aa004c02c82e51139016602a80410bd6181402c88a911f2088c1a6833680b3016433d90d507660d5442243b38cf6435481d88171f9641cc46a4055846e016401d803f00aa0d0c3f9405580aa179c22f8605076601042f591390d3223622f3c67b0cfe233a22fc3b30082004c458867f0be617ac01d803f057e231c45a826b059a088419643b380260ecc1b1885e8767004c45a836511a901060098041067a525c45b88c907660d8c47743b3920e179400988b727d223ba19ec05512250106020833d00b3004c02c834306b20864144889d21ce0eae1138fe080b300f401d803f0fe60be402c88a2867b010401e803f11560d6447182f900b30ca402c40418026010445e892b0cf6435447d433786c618ea020c01300820b9645c88b5116619ec1724041807601045c389070e5623ba18dc51d0dc1015602a831b0df2004c45988e50c0a1a3419b86e306c6235219bc03b008220a43839129170e235a18dc05511c50c161b191a880ab004c02a88bd20e620a438391511255015600980550df222fc1a088b480ab1be402a830520e620a438391290076010418d8b8711910c6e33e918500b10c1683988290f120d9434c91a90df223f44148707225220ac3e587750cfa010418b82a10d66293c22f884880ab015437c830512460d0447943058d32450c37e91c080ab015434c867d002622f449088d106ca0b2c19e40558cfa015402c85ed066e1a6433e8013060a0d0c45a836529490c160f486990cfa004ca5682c9116a23cc1b2833c80b300ec01f80590682086445287f311f508661ac88a480b300ec01f8a93115a0d643f940558d3219f4009803d007e434c19482c905f20d0c1ac8055113a229445390e7044e11ac7ff832c80ab01e4009801703e619f42f686d3066e207447988fb08d63aac8bf8a3e80631fc400ad04b2081004e18288810432004c28d80548027005410c801310e600ec0208031170e)) (q (ReplayFast.packedGroup 6 0x2bce02580491d0d2bb602480451b9d2b9601a92cc86ef240c1bb415782c2057c0ab8e7a864b076419282f88c47188c07180eb1b41188e6c580e71e01036e3118ddf01b6362a56fc16502b2380a563c04d01de0222557d1ef23d637b2311c0e301ba3512310c6230b4e18823f4c5df0ce61fa254ec5fd0c8e23bc8cb43bf85a60b5444283bf073d102e2058464953340ec33d91f094e3034c0814a4f813e029414882112071184630880a491e7056c479479b82be1e6a4fbc16126a60c8a4f2d1950551275606f8de293a700940ee49c38392401c18049a79f8a14f47e4498f808a374a499c0df01ca34fa0e0c885005e0704180492b86521bfa3cdc16302ae3a0a272c15902ce3822220c27704f637121d6c4a902a50b8608782e082db17c4842412d82da24ac64b86cf09c900260af8441025a1cd4004879b075924ae367853512561b3c29a850f126525a60b884de926714ec690492986da0e4a18fc3d9087105b60b689290ba6172429a89330a6e25a40bd831e92d31b3c2878d2c926714d4367892b8a1e34d218fd13709b505b618f86650cb605b40bd84b0863f174c2e4831e9253349436786cd0cca196c2e985c9118e24a4258817b063f10fc29a831e925314d40b6831f0ba6172421f49238d9a1b3c29949218b7e173c20f47919b2e069c759477f8efe3dbc1028f4e8eff081c1048f488ea71d043a982011ec11d4e7b88741840608247ae4737840e4e020a1c20706164ccc3be877f0e721d4c982814286af0694a2c83330e6e1e441ab403b82ae0c2c01d87410639247e50f836513ed246e8e08a568f0f0dfc0d68786922f1aa42594915834a069c6a7437f9af60dfa230c27908c1244e07d90a683d707ac3b24615927a18544a883611275185649e89110c2a1bcc4a64911926e0d7c49d461586ba198430a86ef12761bc44a7869312224da44a14911929e19cc28b866105924104a54894508e2125a423c34d108d242e2fd923892133fe47e582cf06c22bd2483c5ed200124160ae84910999240e0b1816702d238a2052c09f014a0a5a480c035259d23fe02d82110f9123f6041898e91f712ec8a4851d1fbd23e670b8ead035235f247bcf271cb6067476c42d7804a0b5a462c8c513c107260e481f691e705840b28e0091e300a409c48ef8d321a5434b8b5691db0d7c1b18b4c91d7068c0cf8e2c91d30c2c7f848e58de214ca471c947138628ea45fc8c7117e2a12470c3ed11bf183c21e42d780460b5a39dc51b0e7620a484645e982ca17a245fd4d514e122e645c8d911e2606bc71648b9917e06ac45c48dd8d0215da46dc3450696261c1b08970832f2ce456381971705231e4638a7b0a3229ba463c51d0a36298a455c8ab1415231646288c691b323645cc8b6706be2c4a46cc8d915f20d945a448d986c60d8457448d791a2287246ac9f511a70d8450448d186c60d7c51848cf84ee27ca016c02d04692326043808309b5231e557835f153923161b1836115311cee3c4905f030a4f5c27585b90e75230633f834927a90cde1a38336917f369c72748bd85a607721fcc02500fe07ca1fbc3f707f122ee29181e9010608549aa82fc917338b40d68d5a8d670c5c34986b2916f06bc6c648b5810a45a2459c217043a0bfa2f0c5e1088e2e3a00ac015229122c630085fd163122be1ef839b076122b656f88ab86c20d9456e47c985f60b4c0f9464b808e4f241e5910e8b230d242c840b5816a0ffc32545b18a3622ac37286e70f9216c2230c20108c105261858148915720bc410851b23690cee326833a915305a499a48a787c61192008c04900221c8a2f5c5eb06aa2bb42f748a5853e5032451c0c5018e008c8d8489f806600dc01c80351c7e354420a8e3c85cf19fc173489d8bbe41948a444878cfa121c3db904091371a8ca23473b8c9a0cfa243c46b090d0b860ad830b10261d0480e411181ca080485e873a820f4c0c17087570e6a041a009c01302210a0e009828287f3004c1fc489780264282448c013208522360099452877f004c1df488b80264172443c0132759221600993b09103004c802487380264802436c01323bd219e00990f8856f004c15b4863802642da054c0130151217e00990ce9013004c4044859802641ba429c01320ad1676009859c9097004c80f484980264042017c013005d02260098088908b1b3c0ca4843840208247af483d84da08bc0c848398bca19d48a8911b20d920c636694b8904719a432f86650cae0c6240cc01307c24262409c15b028520461e889d28fd70e1c4b444ab8bda12aa3f2c04b13a91f763368f108f4b19cc3d247ad92322d3a171c67f05c51e8e2f98b928f3b19ec48d469d8c121a72341c5d50d050fa60f483e88f33199406c471b87c61c6a3c7c16d03751e360b693388ef319fc3bc47778cee460a3b2c6730f591d4628e9146820f055c083447d821211f2395c3c726ed000e11f80028e4707fc9c743758a5a0dd223ac4750fd51c5e2978bd68dc70dac3ce41b586d606d217dc1e905f50c060f4830085fb07a417e468983d21a2236fc00125f91ad611594028d3b0fb4a4d42d18be20b42341c5c5224519460f493f88c871aa491e463b8cfe38920cdc5cf033518d601c9126836b08ac58440cb819614ec85a81b48bd3082492c4107820e04aa2c8c7070f120b3479485ad067115d65b1910a8043) (q (ReplayFast.packedGroup 6 0x43c70646bf90b250ea0c5c18b0a1d103e2078c6c85470a8c37f4425821e4a6a207c9050a2a143c1f786a30d7e1b3c20784d51fce14ac0348e15004e06441d8809f084a10fa323cd4b0dae207c86887d10c8e2a2c50d8b5513dd10b644c91f71111103e48285151c724de428786cf081e1afc351945100d21adc21687dc9c732414716cfe70a1d38864a78951127a0d0449d4905920a31b61518a998c321bfa482c6c31a6e3fa436184d70d4646bc37883890d7e3884482819515bd241669c9354819703ac06548118a7a20421bbc15f06ed234e2f28a988e6f058439b48a5879624122f1c35f11a50c6e053831a8757178c452428d840e0eaa050c0a105191d6607b8758918731b4060489b8b8e230a192c359064913960af84e48f33134444d44758cbe1e62141c04d05050fc61f88474978f08ac87146778cee2f1a097c035025d0fd607183f4911b1b3c4464ded988237b464b4e21928a252c4a889411c4238964a289510a36251a710c6952295385e0cf8bfc9c2b01a43ef47dba68a1f6a705c359131137de02580451bed33260258cc89c131b5c33e94e09b0f25944ab834112a92ede36193d0974309ec067472d95061eb45db40cf81be033c39682a88183173c06040b7816e0a7c9054b7184f236723edcd87201115de3ed857696332c6477482071df10a3614690249637421c58d8ba106be2dc258dd0871635380e12f900f00fe07726fac56f0ada173c2e391909be316f42e282929bdb067463c4deb9f4e3b8c0d08f429a1b37ac6868e3503423882686cdeb035634326f5ce551e32067476a4de382ca05647464ddf927a24d481389509ba733d40d08c789b9f0fb42b9841a8333044c0cc4dcb8fbe2f626e2c7cf17b136f60af8e4a95e327d446989f295c723642238ae316020d845784db9910a0d6a6afc5fd11de3c7c30f4d4b8bba178c4f54d459b96352c0d18ddc9a7f00940e3880693c703d48904759a53a1d62499cd3f1e890d2e4f1834b1465036e49980da997b32f40cf819d1aad2e4e5c98e1d1a8a3ac25c9cb931a8a067c6af4b93972638c26d9c8850601369e4a78d9b928224ec0c1893c805b101c01683b09b2f02f44298d869b2b071c0f94d878bea094c2ec433d867a3a92557c5fb0bfe280a499c0e9126527560268ac5012e214a0decaaf13a900460de80109b030b7c01d4d659ef6359406f8df89acb35947bd4d7d8342067472b4d7b833e36e226fc07300de137a688c0c304ca4d1212dc25b281d2456944826a870324541c04227a55e30e2111c227044634447ba4d77827240b401190091a5135ce49e89411e4a24d20fbc1f72809066e92d819b087d357679e8e61035236e2689cf731a263c126aacd731aba35540d68e429ae73bec6c581af1c4d14361f983ed0a19359674e8f8b1ed237e46b1c15b08c135760d481ab1b3d32ce1c182fe994b32946598db1033e3b52659c1a11965072680381c905fd34fe73481a91b7932e669f8f0497af32e45eb4cc9808e3a6a5f2cbe51aba388a19eccc9067a067c6aa4d5d8352361a6a8ced71cae068c6d94d4f93be0a7c4f94d45833a06a46c04b6d96da372a69fcda30352391269ac5bf0b9e106a694c5bf0b9e108a45ec2fd117a0be2692cf3d1f3e06b46dc4d13835a368a461c5d11185344613e8f5a908f13d4288483b908e20ea429c66b0cd2214a687c22d0b3934360d28eb49a17221417e4b578d221a4c3478b569a1301cc03784da88c30c342304cfb91c63b5267cc3730ddd24e637a8938931f011c4c74ceb85a60bfa66ec04b008e3a0249cc6f1096924568778e21033e358a2bfc57f26691e1e0be832e8c7724dc49e863b12710dfe3c3837f122a35cc7064cc9867a384265ecd790352384a65cd4191b6606a472b4599810e1662611c52f0a212f960ce819f1ac92f867ee8be718462f840ce8be4996706b46c24ca59e3236640d38eb4993b35c40d48e0a817302e4817499992fa0d244cc4c8d933e0d244c24c8ba68a094c81080c2844f089c1114c6d9082086a62ec3ed27e131460b29032984f00940ef426f8b7e17441374c07849a09742ec4bf78b7e17441364bf59e8a36f40d68fa897df4e540614bed9ca206747684beb9e8a3ea40d58e6897c7170c8b94bdf8b7a53925eccbdf17b238d25efd425035a06ac6b14bd99a5236625ebcf1d1c6e06bc6cd4b899e7a2e2476e4adf9e8a3b940ce8e6882af2b7c0ab4bbf8d9a51425d8ce371b36068c75b424f849e45825c9c1a31b292e260ce8e60884317d42104b6d8352352a574c85908792b8e571844715d12da6131939285af0b5c3374b67869227825acc15f02ca3932584c035007200cc6ae405d83be017458446238c462d624c7c04b131d2d8e10482051c71055e0ab8e0102b638a23a9c1fd03f21d4a57acaf91ee22be457a4b618092011c73b462381d2188a5acc62301da03946ca4b4f806a00dc0198d50969b0f5c8814b4987da10f2188c3111f0a3a541868f6486230c4474583091d110c4618583111ebd2d1e18583111de52ce610482011de5214e091885295db011c5764af3808e2bca557c0e9155d2c7e1848e7693ab2754557474f81d21d3a56fc15f15bd2c6610282091dd5275607689d495f308141048af91ea12c4e7bb83c71ef12bd657c8af4961315c43374af986061d4a57ac2071e9527de10382df13ed) (ReplayFast.packedGroup 6 0x2c0e01385bd0dfe4d8c3ef920f087a02045814b07838203d423184ff06f61b3c583826d04560db2583c0270dfe4d8c3ef920f013200a4040807f1a16077c9db843d16074d3403486bd12212b861a7835314192b2e59589830692267207ac6cf01ea17fe202836c81eb11140e088b5156a487455c8bd906f6099c0e68acb0cda11ec7f582fd107a229c5d683030bb6273407a9013126e17fc30d87f70e0e2b82565cab9116a48745ec83f3088a140428b8aca95c311648204acb86ba099c0e6836d045609b42ed89cd0dba1f5680c89d08dbb1b743ea49cda032273255cc0fb241d2ad60e086fe936302044d84a0591de1b82455c8ab173a2d541a48a04955328b41b08a40934f2c5c22c89a706a2005459349a7802a2ad2476c1f911da111c4d34a8d918a2d541a68a0591ae2b824d3c3111461267e6af8447123d266e5028a9480cf099c48886b900cd24464d38f4480cf1af410b80668af715ec3a448059a96357a343c35d0d0e20146a58a9d13de24447928fcf177124465c684bb17051a1e51689111a961f548258686900b2a34269908d0c0220a440287071736508c5bf4995932a03a406e8dee932b3c0c06f8de492b33ebc29c8f26820f3d547cb8e971ece041c72d48ab915622b459045b794a616dc536491196a612ec5ae46879bc22aa48138b4488c3118426184bb1615118658384c11605116633e867b0cfe2cca168cf811f223db46fe84611d4507060e0845905a1194e835925088b3398422c81c10be252141f786870f9e194a343c45903820fbc15f86538be2106c013863ba6862b5a0e0c63b1cc207043438d0c8383116470a84630c76194c730931d0c160ae428b86f90d9e4e7c6f1865f09f611ec488888d072649846f8831505ea03540e08e488d0f228c65246538c7611647308e150df20db45658b148c77116423185170df2385436784ff0c760ae430593eb0626194c5ec942102260e4ca5a835d0bb60d541a7868715f62ae2329c46309fe1b3c9f582b90df2194c70a931d0c160ae423185170df2244458a839303a6029430a942103220c0401481dc92230d746c385ed069a2bec4cf46539c2a4c740c084630a2e32344ad91410986478c6eb823d12b2015c4ae463b88b218ec189891117b2508408989948397194c11a81cb05f526563678609296a18bc494491186da4ca458a463b88b21be423182bf0c7617cc27f86cf0c124ef401394b502262f649b1843d26e6161c34480688c7711642f986cf0c124ed401394b5022618ec03c8d0b039a0de480c8b151222266a22cc4551cae1b3c1f986090a0e11ec22c862d1119116632f866d08b611644ca88bb01120c9c74449958276343431d495b932a256a4c3cb9d130d395e37c845b241e18243678e5717b23882744c36d249d0fde17d92090cda0fdc2834e878bb24d143294e618c120fcc2f98808959723141a689f511ae2d546e4482f905e1c2441487071bc23fcc5654a9f86aa2a7a724d0bf191a19cc34686b11c9220342d3913c9caf044c31694b49c9b2c5c506835113c12c5e1a4834d13b92c567d78fad0a7a3c9a57dc67323652bae58b8aeb15f60d0458a4e498d1a49243584e45a64e02649894e41a54a0c4c5ec4e3f91f6250a5d6d221114d19c63388bad098212ec5de4de387e6141a070cde301c23a1271ec65905f538e67d18f190a723e9a70acfa31e3214f47cf446388c6385429c853b1f7d118e79f8f430a6e3cf222ec46308ba022270acfc30a7a3f1a706c1132969376e367907c83af075c2914dd79b760c4c76f4d998c4e36626e4ca97148a28c40c18a609a9317cc83843bf83d211cc1df4d4393f227cc0c189f4993b1e8406293cd013a10fa5b8cc9d1d0918ee994863a96db2db46f34b0196022dc413b827b1a852dc65b88d48960311040d1827984f209dc13d8dd684f3376c13c8ebc8883110472082791b9123b658088ed16ed2a8616f823b1541366631685d8989f17b46274c6d87ca0f8431c4c4f844a11225ddcbbb1e0a03946cc4bbb81d2038c6d143dd82ee0f725cfc00b078e346a12ac5c70b7e15c412a8ac90c712d46005803900be316c023815b021e522259ac04d00a610ea4bdc97b067208944ed4a0594820d8c5024ad78be25282482c6f10df22412046c27b01191836012860c920b2cd40598343120a0d645a889b515862b5c5bf4905966a02cc1a1890506862cd40598b51a34a205c520890914592cd60598a9495af17b482a881712122d42482cb3516fe19fc9ea8b5089a72e7c5dd8f2515ad103e00583a1260e326c6938c0318fa4e2462f43a7877a00ba0c7c5df27524672059c387016502de2fe85fb152102ce30c840f120a171c1b980b30dfe48cc28740b38706103c32e866b06e6186448280b71c720e9c2b693e3031e0e2464d935b16b24c1c334857109161bc428a93791242449469d80b30132041470188c305fe03bc89087a115ea09cc11b84d3008e313c62a853b00f5134e000800b00721c1438787390ee24a6c1548c48874f4f8c1ed81879242145205bc389120a103c71c935b0c320e9c32e818707c2134c334851526f20fec25b842f016d2d562f1836513e902de66b8c9b1806310c60f80b723a5238651e890914510efe1df878a8ba717042e9841e91130f0447047fd950624645d240b78e921d2c39290b1016d1f7688787fd028a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x251a06ec2f5002a14cc6f1847b02a62a145328a3b14ae0b5c7ec80dc85770aec1aa834f156d0d166e5894685eb145c0c0801500f62a144a38e5914750b5e4a3834f147503767d18f1902ce3c647488df301ba15ec0db42d193320d3c1a98b2885774e944af42b5871a0bea145c7df023e044c7f6872c850328ec54289e9120e27fa0e0c1c106a243020e0cb29069a2a8a0cbc197098612ec4e04197832e26da05cc15d0171065e26089ac81d303ec15d93cc817305a473d4015802a07040cb80b906f60a2c15a8e38817307040cb8015050248bc4638deb24aa38e405c8ee31e86399c7c780e902120b749b64107820e37ea140c1c1002a0a040cb837b071a0a2c4638deb1d423e3c185893a83af325c0eb8d208577453c0e24281838200540cb8e3905020a2c15ac8c71bd63b8c199893c8503065c0e0801506f202e44638deb1e863f1c7508f8f128620cc07484bf04124e1a131cdd3192d075e29e8d2c838300540ca4197802a14ca083cdf90a7a379a071c39302fe217a05ccf7f1efa14e4782406781c602e200ac19700ce070436781d70dfe00546868ca511460fbc7f786570cda197c23c82f528aa4d5436588bb0a4601f49a189d3272900560e081d71c2a118c0cb824b263a145c4ad867d002a041c018425192b619f400a899712ba0d144bc424b933a0d344b141d7832e019c0e086cf07e6141c28286570cbe0a04686935500fa22d42188ca5082640220cbc0670382065c68681d7125649f20ebc1c100ce065c686824b0dfe075c1f78fef0bea106c23c93431fd5075e03381970382343465286ff04a20fdc1768de30cbe11ec0eb8fea84a304ec09e80290046045c041807d0a0e030c0ef942e84971b3c1f985070a0a195c32f9355116a17d42188808832f070414086ff032e0a04231851703821bfc70a80670d9e378c33684fb08f63fac1288421056a0fdc7f681cd026e273493585df0c1e092c1c9835d0faa17f437386dd105a111c86889a311ba26a2128cfeb08f6118c27d865f0cda4e7c28b8e1503ae0ad42fa93430835075e36783f71fda075c1288263026e21cc93542b59596261c2fe82b506ba0e4c14e845907450ad6373882d10521f44383921713264e644ba4281838211144a1894d12a223ec4a04101810a0cba033c0670382040437f81978d8a2442080c06703820a04a03819702010a1622b82b4832f2f64495901a82030a0403381c1050a38e41bc892b263a0a2c0cb8100850b070403386ff065213f436782848503070403382810dfe0ca480d8bd901f62ae415ac45106550a06033837905022ad2145c9591f610a0619486cf05164ca410c809f05020642145c6cf12b23ec427e828585021aec36082d703210936552899c832f236c1a889728203255c1b0895480cf0704033810108c638541458393162a13fc367824d05760ad430b82d11b8a065c08993c11f9a0a12168d31d134e185417e82fb0226444c0ee42bb951a51ac462428b8382019c080846306ba13f427f86cf06da118c30b85170dfe06046ef819727823f34142811f0d790a163ef94b5083a17da0cbcac5013e426c5ec41078d322632080c1c1020e1bfc1c983f300ce41dc08085010cda11ec7f5888102fe4a940c882fb004a2b22080c107072607040338517053a501c22281810202065c12686210fee1fd43c487071f960a144f784ab14890a1683a9149144509365548a94832f36d47cb4101820e0e4c0e0806702020ad40c08197129a093408992a5032218544e982fa849b0ad422288bd049a191a0cbc5171bbd0406215843109fa145c37f839302020a7422286cf27660b1c47e86590426469c17d81351b8a25344028950820f0dec1ae81c107e6019c0c086ff032e1404336847b1fd606440128ac905f6041a0cbc1c106ba019ca0384450302145c0cb8bd91a260a14089921d1a960644041802503ba1b744f7946b28f9065e03381c1030211141ae836d0a2e1bfc21882851a9610ac21984fd0d9e0a2c2e282952052065c35c86dd0592259c4dc94f71341065e37f835d0302196471e91a70576259c0cb8f2513410aee1ae82851a962a72145c1c10302019c222836d0a2e1bfc218842b086613f483b86cf296a140c08f811304420a2c35c91a702ae1a1c4ca82d0850b134c51687c510521e244178b7f15860a144da424da17e269c5654107a54a372c6b940f595b20d4c1ea836315b5019e0e0806701ea118c27f8b150dfe0e4c15882bd0d9e41dc08382bb0bea108420d824d07be408c86b42bb8dfe1b3c27e86b9241e266c30a8d2515c6111c468891f16ed041e58a8e1507260ac415d829d020e108412b8e3d1155041e58a899b08c6145c45585df03d21b2c350899f11d903d60e080670dfe0e4c36780f507de17d408385011fd622bc1f190d70846093481141078382019c1c980f50d9e041a2c2cb9d069e2cb21eac3531639041e2fa907708621144a5a885f022605fa07ac6ff07260ac415e82370d9e22d455c8585114e0fcc8dc83d51fd6196490e850117b210c412591a70f3e4ca4083406780ce1b3c2ff4067838203d437f837b08c613f403392a50d9e2c1c13382ed0d792c1e0338b0382261f7a35ec9110d731af435c866e80cf41dc07a8463004e2c1c2de81c10dfe13f427f837b0d9e05fc581836d14e2019c68582fd064a027c32c88490879) (ReplayFast.packedGroup 6 0x17c00582ad213a1db41e68781062230e4670828d1951139630c8f33213a32146418d9888a3139422841ff9dce3bc40ff8ee8933f09ec7fb499d82b638124cdcee1033a3992484c9091b11266612982650bb10e9e59a83a7087520161118804932f3b940d28e68910336c44408ed4932b3e0c72581a51d99264e73a8ddd1d8e130c75f486d895e014c3548abf10d9240e115890304d5263634a8b6a85df379c79b8f3105de037c31a490f9db23c9c0cf8db6921b3b7c6dd819f1e7d1c4e5418919121a243c3894035971237dc083827b006a00f629e8e63033a3b7a01ace351e7e00f401a941092c7398c7c68f591b023a7a3cdc3d107923ef220ecde71dee3a1478784c31e0900ee742841d1e1e38d401d8f2688a31e6c228815d1c0125664b189591f81261e4c38d61033e387a4c3c1a9033a360a484c9091aa6067c7074909835206746ba48c5918a3a9a323c6471211259e4b38f3b079e3cb24b3c3d1079a3cba225c44b12c70f444b14903a34240dc148437786ee240c4b341458e0a49dc38887390e9a05140db8e7891fb23f478b4979806a00dc71d433786a60cda05cc167017123ae78b88eb1da523b64768e7c92cf3c340b081651c65258e1e68fb892bb25649a4495b87960f3c7d94959879e3eda266c3d1089642a426648af915e3c5a4abcf131d9e067472749559da636bc0d18e529223244471581631e2d24861e883cd1f31247e02480451bd124460b3815f1ca524265f68f1491fb52bc769401980322d1c58f8e7a91f7381473781a31ad90af690782bd062523e697d8c888293056c0a448b7916e38a2476ce05035235b2475c19f1b5d236e70981a11c51174e21085d30229234693b82f504f637a2463ced11ca2068c6d648c5834a389a45ed27d027a473c93c94549177083c81c48af9ca606a46d746478c8e06840d58e1c8c8f3ac40d28e308c43191c310427d9ec63e5c13e8df28e270f4438948ab9d92391c0ce8f08829704f409d91cf029513361e884cc8a6f14e429b8f14914f3e942488e9280c703e403187e69103068c72a48739e7e379c13d846090bf390c6cf81a31d8101d62fa8074909705f426d48338c16528a417cfbb09223a72359c4c10d6520b6952813b08f63fba28ccfa10a7a3c6a24bc6f3152511c62388519092d19e633c86b288271a343398030866f0d3c54f4305a2fa207440b87cb1ff20c1434686af2172118419b8412860b2e2c1828b0a9027177c275480f8c0a1362402c353069e2b7224ac6970a3a181437088290e0e45f2246c48d092a3a3a3fccf051d8e067c6d147f59e1e50dc72547db9c963c3c0d48da88fab36949ed8f088f8b18243d090ed19391e2634b87888f6f19cc820479fa3a2470c8dd8abc857b0af484847898d1a1a645ad4777a6e610ea3a1c6730d5d1cbe33e867317011aee3398691059a1aec8be46e784d60d6a36ec7b70eed1b4e414870723851b061b08699059e0d3c35c46bd869e177c826805910521c1c77646bb902e1f0c40e847117811ae648493d316f51a863db8b0e8c9b19f433d8b7c86773fe43e186a1030a0ceca2244ed830a13ac2d584ec8b731d94823945689d71b4c40b87c3030a13b427585b90c9a1122350cb0d0fc62d7a343c67f2985196633e846922ee3c82269ccbd09a5191e32381a1034a38da323ce2303563ada310ced71afa3c7230ac177169917fe34f82cf100517de79e8d7b1db915ee2bd8c948b6b30cc64a457b9c2e31da291d2d31911141684492c289f723e44758d91033a356a269ce291b1a068c75444c381be358a068d03901a112fe7678e4f034636aa255c4590a0d11f66d28e4703463b2220cc4191a22031a20cc4190fb5116636785c30b960fbca0a4457891e1234740445189ca1e6c7194431806a456c23e43458066082411e8344869328e41a48a12863307a418c442180160e84490441d9e1e38d416f8eee87ef00d40198d5884a309441fb4413970213045bc43f79746130c5d443df87be130c25d8b3a87bf2cbc2608b3687ab350c5034371845649d21a2c0ed068a111c84e43518caa1974365418d821211f4199872f0e860632048c0910ff104864258120868b03b4104880e865710e49e3843a85eb09dc100927685af104409687e681cf17142e6863880332d846c880191cfe3c2c7918ef505ae00cc07390ae85af3bd41018f0a84a3130425d8ba684971b3c1f98d0f1a91065e185881282a70d445b340e3802a038c45f85331a65038e00a80e305ae33ca071c0152116002c1d0827f01c6054c69a94071a51054e679908b0cd61954334865d0ada15c4a5d819702a6325494686f9175a092c365832904a1065e5ec8e41284248741b882fa82a7065c69540e3a116002c1d086550b7e19742e8866b02a634d4694816d017e11441ed926f0dfe0cac7f680e30d960dec944826882a7422c33586550cba39140a986ff1fda0ca493c921c82a739142e885bf242207642e386f922ca0afc55c920f0c7202045b240dd936244aa00ac0dd02a60054a3988be802b00540a980dd1bd6251a145c88b05f9054e0ca8181002a054c03d89e914ae3c9451d415382a6037400a86ff05ea0ca414583f30a0219b423d8feb115e3fb40c88c5d243a027c45a85b524d50bd600a80dd07e6140423d92a50689054e00a86f912350376299801505ea03743678ac5194a)) (q (ReplayFast.packedGroup 6 0xa8c1b682c78be61e8c1158ace85471b3c1f780bd105a04ec09e92d7005602142958ad707862d945628648819f033c52140b3816624e207ec0fd25c906b64758791035a06846c14265834638ba12ecc9318e6067c5fd417993c227bc4ef834113d9033e0c28a78811b03dc3e340759982316c60d84c319c900d60ca808d0a661bcc37586ed006a0e248b687d9072205e4953807501e2033c1338371184e035a03ac195006a0e241c78179011a14cc37986ed07224a9c13e87d922da01d4067c3370b4a354203ad16d032a08dc03a90611a8a105c13d8209019d01d603a851082f300d404683890a661bcc07b92e7037650e431340638efe0ff44b18fae806b02342998939006a0e1c0ca80630a1e3292031c035070e023429986eb1246065403181790f420ac497f40639a1a04840314179806a03e41c3808d0a661bb437586f31246065410f9009229e05e401182c7027250e414d8ac325222b2a10fc1510ada166c46d415184ba03e4491941507da301a01ac08d0a6624e401a40c39856320c0ce8c64806b00d404685330de60654061925d157a50e40a841f987a214f444185e88187023429986ed01860e0c01a81950a1e506c48789d30616288c5058a2f143a1aec51241b58b362af201ac08d0a66030c1ad823707061bcc491819504a6099401a936325fe10cc21b8ac5204609cc00581210b362bd401c925d256e4a6402f81b524ee02e49548c92836b166c66b4035811a14cc061835b07061bb437586f3032a06d40fc80350242490c15141218a1e16d201ac0c30706023429986f30dd61bb41ad81b503f20ddc132825f04a608dc4918195024215b48118999026210d4214940911ee1dfc5d0803511c63772090c5330de6166c299835b036a097c1c186ed0dd6048403f821f054615c40fd42a384ca248c64541f986b6099412989230a6607e42b690231332505421a807d11e24f7a0fcc59b24ba0d6c12f8121157e087a090c75306b607e4129892301ea10ac21489990016017c68d8d3118be335c60f91f9265503d60ca81bd132614443f38d3118be307c63e8ce71a0e02e447440c3811a14cc37683930dd21bcc0ca80c301ea143c68640f58a6644540ba802b065e021c03f821d024244ca061c0c3032a0a8a061d27d0725023629880c301ea0c8407880ff01ee12741c7837d07220e2423e86ff0c32143c19b808d1f2d03d629880f48caf0dc4929462d84460f52313c1950a1e265c7d4447d97be2f8c21e427d956a11f207ac0c3071e0df41c486ff04fa0654953850f132a2204a499061066e20cc07a45858782245a13ec6ff0c12030c1c7837d07220e2407b878f04fa18b4318929308aa196c332941484fb03dc3c792e70c1245b40ca850f132a16144ea8a6504fa472c85393bd2512513a2c2cc4118f2069467a427d87da222432481f9076e161413e83d4869729445198a1f06963fd21b2c3d51b920d941b18a1c8547166c31041d7952605265168a9506822902061c48b032a145c28780c3116e32941c0890f06860e0c1c3835b24ba506c11b89d3061605245108a1d14162894342881281872b4c06182a2838b23dc2da8a9f28121dfc1fd81c5171200ec25482ef007a246a01dc03b12c614f448d40c38a1e2b4c1c3838306b6097c3bf825306e6065430480c328122a7c2da8ded11ee2b144cc93af086a10a4853891b26a200d2061c60904a6497432b813b027a473c0118085010601f432d891b0c4e030c5b283ed03ae2662569c50f032a3434489813b027a01f45688023018600ac15f863b02d92b4629886fe9597065419b80e91595264e0ca841d11c6264a39dc27f19fe2d545158a1d0e762892031c0630a212b2e70a8cfa95870654288806311b74bcc64d465b8a0a182456b80c7018617cc9de80250046026c949842b1122196c2594101843a04042d248ab91b622aa481d2611205261e6bf8e1b03523aba1c5c98707152afe0fc81fb010623c255ecbe51761195e32b86650cbe19a4a2a4aad93d62ab4569883915a12ade69e80911acd0cee46c833a9353381c0ce8e728fbb2c246b48f2b0fb90cee54189a9102e3f2c19d91bd17312ad655a81a7035e384a55acd57034a35e2554c039006e3d5a0fac58b03e9244e09e813b00fa4dea20ecd6512261072552c08d20c12a8e1c1838f17b102367c18f731be636c4104808c953f2a7c0b28dbc953f3c3c0b08e3494af39747c48fab1eae360474c4913a3ca041c29e8e9f1ed6130c7c646278c6234e43134787a4361e1c10a8a56841f083c09f46278c4e4a4c0e289129327264c766458581ea1612546cded275d2996852914f2145295e2f9944a82931fe41048bbb121e0ab43b6873d0292274e7428d71033e39d245bc37d06e632923eac7d5282622da4c6c68d0d3226324e6c9d3139a36324e9c1a1035a35e246dc8db0356507a45bc8b71e1127360d38ea89383259c1e681a1035638624d4d1c315050c5e4d380e7277a201c79a860728c103d658d831701e922b61488bc50f410c5e18b88ac933b05a40b08e528c9705844ce45379b423b0c0cf8f0080673bfc6c58efd1df23c0c73c8ea71de200cc18482030172192a28ccf9d0a6e14624d3d12f00b634fa4d0c53d03423b1244fd28916d11e06962889f186a2da22c2c58523ba0d3c51f43c98a7a0f341e48fb48623333429d8cd4851b) (ReplayFast.packedGroup 6 0x1aaa0edc9f31462203c4ef41b195663b2a0d1c62b1579064e0258047135233720a8cc6d12d1040695e8be7191206bc61240a7814e13fc0c940fda4f63252071c6250c5652d2046ca8313fe1e944f4403f8852366201ac0250036008c1178890801b00d4006808d007e03f407191cf02a2244c080415181c6003404680fd007e00d415f81510dfe14b4375821e82a3003401a808d007e03f407191cf0203105c0d640e3a54a023204dc52f0dfd02360068391006a14bc01a800d007e023404d86ff0d9e0afca0785f1066e148c329409b801a00d401f808d09ea1f3c04d852d0dd605442b6930117d5026e15f86fe811b0dfc27a8bd8807f0e1c006c00d0136023493e809b001a00d4367851701c6096401f80c7229e0e0c68683370a461f9c2fc86eb01e305e46e485ed09b2499491b403f806a14bc37f803501c600341c18d0d09e60de404d85790c421b3c0d892ff037a191c3c385f30c32343408b823703460964312821d08fa2d944d3832f007e4d14853815515da4dc43c0810113820f5484e80f103fd06c611585f328924faa0d1c085010e0cba080d1e901da255c4888921123e234417a82051e8d03c613c819d0881038e01a852f001a0e0c01a84f501c604045f540e38136003412c939b06f20e0c15e80990c1a00d427a84ff0d9e11545f783a100162b149f5820f0f0e20147cb8e1500f5026e006927d0135035e7c988111e25026e1c1838f154643ec1bf400d806a14bc006404183e60a8a014c6ed072500561e383cf1a29003637f800d0fb200a401a86cf01ae005407b878f037627540378041013613cc07191cb229e1b3c3249287275d038e01a80d7002a003407b81bb00de026c279802900821b3c3c789d50fb206c428b852b0c924a1c9f5872d01c6118433883df0cfe125418240e38a820f546e487d30c0a1e2479c409b8d9e422c22c85070c12429c2f894811012453a020c0f722da0e2402084a325ae17cc012809b26490106367908b0c121154853401581ae18640068029006a005413e8041066e217c1fb820901c6231c07681a301e21e3c190864b12aa0f440ed82731fee011c47d41db83b625bc63441db8c121b3c051862b1aa1068e19b885f118e03b413e820907ee18640d181db008a26744aa83d1133e0df425f41db866e22043ec82708347371c6a381a31bb1038e020801501ae00a419b86311aa1010600a800d22da099c020916481af00d427f86cf001a035c9ce87df003a45b41c492e927d62b1407b809909ea0df40718bef074217cc18b82230e8a2baa071c00d01ae11549b740d78c1a00d427a8027001a1f648b6802901ae005419b8f8303b6038c0f183af1ea639547b98db11f363e7c1ff8aa083c717c4a4240e3801a005406b803509ea0cdc21980290c320df455240d7806a13d427f800d22da1b3c2f9886327d649341c4883d246a0df431640158712003637f8029006a003427a801517b20d6c00a8035001a13d401480d70c6224ca06bc035001a13d4014801517b217cc30493bd06e614dc06b85d11229035e11b861909ea32e43ed82090c4618246ae85f329262f6401383f30a561b3ca5a93b51bb6093c08c8b4f02ae035c040810305320ebc21b891b0792332484e40d782ae1864156876d0eaa035c341841d07a642741e68a56802b00d400686ff0fbe007427a852b03c6038c9cd829906b60052071c1e30c120fcc367899901c5078e27a800b074205b49078ab926c60204943821a81c71f7c00e84f50a56033625a80e2801b1bfc01481e306fe00d41ad860909a62f841bf83f30a561b3c12793eb1bb608bc116800d0c622af2006cb4f046e182430c833d04120dfc3118b93277a0ab41b9876d0ed21dcc3af87250f62003421b80d705320e2c1e887e5089e261c29e82651b25003627d82090c9207d44848b01061207b4391800d019a37046a081a91b85094e1ea8179053e075a0f1c6ff006a1b3c30481e308aa116c85386690955078e304803507e600a40f186cf1a1a422c4cc835a83c7182430c803507e614ac01486cf04a61e841ad8337037a192445581170c8e08242d283fb082a2b5c0f184b512f20ddc490892f094e247a2d2c523282e18ac31042538c1200d41f9852b0d9e17cc9de85a50726094c4cc81390ade4dcc324881b25fd169630493bd07e61b3c44f8373289e340229bc5f30c162f1432b8bc6895703ec2bc908b0955130e8e2836c88fb189444f4117822e23140d081ab1c210f261e48966886b2c641048b63040a067475c441d808e01140038dbf1b9a2b346e841179df6390c0ce8ec080534a9401480350276145408b8de288332bcc31180b900661064408884312b6427220ccb391e564272019c6230a6e204401941ef81ce161c3244029a54a00a495391cf03de0d6c0d68035082f14ac1fe41ef827600ac37f802903de23d49a18b8683df00a401a92a7027a020c431864f125104e62b686cf07e64722014c0351226145c37f802906860dcc0f781391226094c2b68dda8273244c37f9363214a145c09c42a3844610744ff41ef8686244c36783ef017e20b409e808303de04e42b68607083107be45692910c9d04e66e483d505121b5440b8fcb211a41cc51540298052020c09e40298be64b9c1c986cf054615b43038417282a01f409c802903be07bc68044178b5e0db2151d2e70726))) (q (q (ReplayFast.packedGroup 6 0x26e0708cc90ff2506c4878bbb0bee026c3cd887f2195018e18b803b1146018a04dc9d30bee2434170853d1d69018e1f98041001a00ec178941b070e1fe49cf86ff05ee00b40f48d990a0e197c23a847326aa0274042862b07623d1455485f703f22432020c03b001a0bac0f48195108a13f433786e9108a00340f4803b05d6065427e866f25c2044c053860d21f6462c178802d00821e2c24f8373070e1bfc6cc90a303f60a8a020c6ff070e2114006803b022600b40f482eb032a13f433792e1014e009c87d918b05e20dcc6cc90a30c92185490e808507861634151403d890218d201dc03d013600ec366802d00821bac3f34041807a308c01d403d870e00ec366809b062e010437983fb0f4200b400681e901e250241b983830dd61fd420380e9052e08245c48063153e23dc48d84590166071401e82e9094a0bba031c373005a0c5c04d87a10076003436680f100821bcc37580e9080e1ba41c18dcf06320a5c47b845901662b7c0bf80dd00c503c601d86cd013600340f487df014b1ba4034404180760c5c04d87a1005a096c06380c5279a0094011837307061bac14b936900fa01fc14c814f008100ee1c3803a813b248c107403b87060c5c01683430076145428786ff0a2e33f42fc80f080771bfc016803b151a0dcc37f802d062e026c3d090a32736501c3ef807f023248d49a882a280770dcc016831701361e8400686ff214607a418980c7018a4f34a0487f5013a2e2410480a50a6619246f688f7093a129425482e9007502965c4850726a211cc48d8b15007a21ca04dc0a50a1e026c00680a5062e045433386cf124614441c18387170e2b5c17f93e52052419a08ac6f3014a43ec01680db1fce068c10740dba75e1442052c02d001a0c5c0f48381108a0dcc8788383070e32e406d86ff0dd61ba40348191013e02945b6827b07a9036e1c087db01b6065427f8845004e00340f482d90de636643118021022a027c0c8888500d20bfc295820f0d5616f431584372052164a08ac619197243c48518b6d04f6235415540db91e64cf41bb40a18e822c4c99a402d8b9a17542e2800d062e07a40508ac10f4203a48a7807d005a0bac58180db060a19bc374807f0102175c37f80e70b42161c46f40db8baa036c08a86e926a904562eb85cd0baa466429940db8bae17541868506805b028406d83170b9a17540168115032e1bcc074914f04e2246c4d8827d04f23d020cbc31726a2453a08ac02d062e028400683730b9a17542e29417082a453c036807f010203a43d08ac1268a175c1c186ff01ce045417f866d05a636e42d08235073e162c14841158bae17342ea85c51d0e40a4148402d862e00342ea85cd0b8a02849a2914f282e036c07485d708362b04016811526a21bcc036807f01021e841c186e9032e0b4c6dc823507320e120cbc5cd0baa03a45c485c5229e01b49a281e90cde0bfc0e1886712360ff401e8f3e822b17342e285d5268a175c1b7836b1d0e10a2016c5c50b9a175407485d7282e106c8a7806d01021e849a2800d03d210f42068885094a14cc446802c81b70c5c050914f00fe17342ea85c501d21e845609345001a07a43068191046a01a42eb85cd06e60a4488c858d11bd02861c3800d01b6047422081970baa4b8417582f1062e07a416c86f30dd20364337830528361fe4104821d022a028419781ff063a1e144e9890f008e0b845138a2f10ca1c3c2648ede822b1754970811d001a07a433783050ff2045414881ff1a9e28b208ac5d5001a07a43378305022a175c2e28051038e06d4119802f073a0e6c9aa8423116a4f020dac5d5001a07a408a83e91b2904762e685d50b8a383206dc387001a0c5c0cb841d21f6110427d86db05b20cf4227838309a6036c050890904ee0c2451680b306ee09243be879306d1036e0068197083a43ec22786e90baa07a406d811d075a053404281b484832a4c2608a6a81b7036c0068317032e107487d8441089e0e0c269833d09f60b641278273048202cc138838a836b44cc0da424189a60824120830a849f13ec22c8d4f049e071c0ff4459945a2f0c520444f8de6065a220c6ed032d10a66758234883b17342e2800d03d20e043748bbe832f0c5c1a181970dfe05e428a8dc9170e0e848e888d311c2205a20bc1ff24c50fde22a851485570824155903106390f7e0ed83c996aa178c522421d82ca08720a8c4a102a10cbe21986228617134c1048157203a0c2c6b48ab7033e06a46ff42418f061dbc15541978baa00340f482d9032e0e0417882eb25c2506c1978533091612644e980e106e60e1c48787f90616090480e432f8baa0e042eb85cd0b8a141c32f9355010601bc03e888d01460dcc1c38d950c59065e2e685d50b8a003418b93b50c1a064411a810505aa046408982730dfe186415c837307061f6c17f819708662b2407341979972082487880db05561db439e819716e10c5e1ac800c861b197c9aa430589e2143a156c00b07420c4ca038d3484fb3cec76d819d1cbd09e629e899a811b023454041ff83fe0c2c1848d6b1cda067c73b41ff83fe0c346ce8ef5033e3af2138c3fd04cb14b4287424f849e242418488ce849f44bc55e422f945e1304511421f939a2e5210ec15b02d23a0a107d07b0a6507fe73f8d6f033e39c20f7c1ef0d261a6454b41ef945e1a3451841e383de) (ReplayFast.packedGroup 6 0x1c3c3b888e501e3171c2e8829519a214bc1b68223055103a607080fd0b6a002c1d080990b9e2fbc69b86f9247d038637d80e10af24de45f040e18df64de437d850f0a560382073cc091816067460240e18ada15bc070835126e60ddc0058227079a02945f0821b25fe1e845538273046e097c06180ed086a038e0058039055249dc3b6804b000e1d5466f8ca7159a30da070c383014903760b48167190d036e64c8c7b033e300206ccc9f1989033602380cc81af324c0ae8c44819b017c00583a1260e00e43a38d1d23ce2572023c049008e311a05cc05f1892333c6658ccd09221332052c52325a631840d28c24813b4bec47c8be7034e318201fc07300da1192015c00d005a00fc015809d03d21b34970816f1a1a0bf433082650631027604e80a4807f00ac01680b901ae00fc016802b017200340f492e102de0be417e82d5029a01f406680c704ae0362066c02d001a07a4015816f25c20bf416a83ad0172035c6868ac50822033206cc02d005602e400681e902de4b8417e82d5029a01f4853860b1251035e08c87de81730294970837e814b43ec9708bd880571bcc015409d81321b340f480a50321024600e806f026d00ae048802d005600fe367850f04c500ae015803f0a2a027407c82bf01b1027601f850f0a5600fc015802d001a07a428a85f10a1e13cc2bc8ac5012212d404e80b9229e01f41fe817903c60d549aa88fc81732b5c562864901ae02fc1b6839303a60c9c424403f812200ac0168d0d007e03e415f914f275e228a01fc02b017200b40488d0d001a2b1430480db0be24ebc1f68ad708aa00fc115822d0c9207d41b6862c81b7141445190a70be6453401a808100fe03ec9a888670c7216142d040d9a29e4eba06bd3eb045613cc06d40cd8812192205cc02d0a0a0332048c02b013200b400681e9108a43ec0ca8191004e2b14581801d05aa01e46858215019a1e2c4e183790122095c6e24091915a0372015c6f300560e3401680d9194a38b401680d901723294048924f01c206b4015821f057e0ae406b805b03fe08bc14040d7805a036400680b9194a024492780e1035a00ac10f82bf05720b0c30c87c903fe08bc06b40e1801a07a41ee84b52662127c2e9851481230dec015c0b9005a003406c8ca501220e4c0e981750a2a143c09b85f107de00ac00e845d0c76107a06bc07b0576035a048c02d01b202e4652800d03d214542f8850f07de038420f83dd035a1b3c379835d0a2e03a417680e30f164f94073809081c700b406c8ca50a2a17c428783ef01c2107c05c851706ba1bcc1ee81ad01c6193c1b640e98fe638b4071c91b0ce2109c3c486e506aa412c8e840e1805a03641fb8ca481bb088c4f989f514120d0450340d98172044c01690fb108a038c5fa40b9805a2f649bc837e805b0e2401640a78b8e16fc0a8409b81fa42ac2da406380e601c45b2403b8ada15c40fd843317a500ce0198c8702b63112019c15902ca312a016c00d00661bfc1c18063005a00ec29681950135018e1c38062811b28b42b6857103f6116465b4063811a00cc0068359005a002c1d085cf0b7e0b641b983830dfe14c42978195096a048417b80a711361e8420f813100c5029e0ca856d0b361d4c05387a1081d029e2b8856d03f6166c2e385d10cc6264c28880f5084102360198ad108661114019800d06b200b42e385d10ada0d0c28b8373052e023456a86d7103e20843e887090a7e0904557861a80eb14f498d819f17f100ce019802d0a56065403a809ba5c2048203ac387005a0dcc379800d006614ac0ca838306b2171c2df834305b2145c03a82550c72206c19d809b0f42143c031409b8ada230c39d40758b8e17442b685710866115414b813103f601d46684033805a0e0c0068033007749541ac866b0ae20bfc9a081dc80670e1c01683730de609fc006878900be14cc30c8359001600e41d085c70ba216fc2b685710ade0d0c16c8383014e422c01d82550c7231349b984b516de086c3d0825d017200cc1e78419082e4fea01dc5170866128c14b809b036207ec01d40a7805a0e0c00683590b8e19ac2df856d0ade029c12a863905fe4dcc8c5821a814f00b41b990fb0b8e17442b6857108660a5c0fd862c808303fc3c7842b064212ca016c389005900fe0f480210c1200fc9a284a5077a221201fc6090d3a505a01dc1ff03b500b618b802d007600fc02086cf0a1e003436686ff070e0dcc2e485c105e2248c56b845502da50ac34e83dd0f4212a41e0829729da0a8a020c03f001a00ec175802d03d20104182866f0dd24ebc37f4041870e0dcc01f8041001a00ec17b82f1005a0c5c97093af0dfe1bac37480d9014e1e840748407052e06f46e7877f01c20a8c554808d20fe479458a810712b2011413d87111dca1ca46a640a7801a4b8416c80628123130c06d403f8082003401d82f705e20c5c1b98387007e1b3436786ff0a22186464b8c7919a61dfc6828091033e30748e38bfe807f145401f409ba1460f7a01fc38706e60104006803b05ee0bc40168317007e1bac37480d905b24b8403187a1018e03149e6829707f20a8a031c7f92836243c04d89d2807f0e1c1b98041001a00ec17b82eb05e200b418b81e905b21bfc031877f007d026e0ad82e11d6a361475d823b028500fe30c92e10a6618242528499007e026c3d08573282d)) (q (ReplayFast.packedGroup 6 0xe407e8851217504460b682f3034205d41c1826f022233ca0bac16d033a067c07d81751311067e2e8919f05e6067a0d0c19d02da0bcc0d0838304de1b1467b811186523932083c00b007233c4634810717e2328c6638cb5079e08ec024811083434b5c0118329222906760d0819c834b34d40b7d28f02dd06863628383257206820d1ccab0a7a32a20d0c6fb19ee0ca4168416d8d8a05b469b419f8b7e4b2a0cec6c5193505b63628c9b071a1bec0b6819d07064ee42e885bf04da19ac362815b06024de467b931f05a106760ce86c51a6d03960008c8301ca2f9a0cec6fb02da15e400c851507f60ca41c180c9262620ec14240c9801632246788c2f18d22fc424080c881fb006435680fd001505b61c6816c832f002c676930f18e1061e9908be682df002ca5b89ae82db038c2e885bf02aa1b141949257070649c495a826902da393496c416d9a5e03c20aecc0b182e14f460c415b8ae247fa0aac001192203b46414015802a002a0a8cc93188a2294647414399764cec65f41079912059c67840fd992630943de8c6081f3002c6448cf1185e4ab463440f1819a0064356800b0072420485d87c1192600ec26740d981b2327c1028ca081af2f2c06b40dd81ba26ec64940e98096011460a40e380160f341e78d1c819b30ec988403b80160e848f94019819a00ec00c86fb0cd615c4363839101c60bec0748bf722da0772074c0190d8e19ac06680e305fa00ec37d92e681c7006401d86c3019a1bec1909269066e33da066c3890077006401d80e3019a4d6c04e40cd81c600ec06680190df615e49ad810681c7006437d8905007605dc06683e109b5026e3618d368077033401d8101014a4ee46798c95035630fa01dc5cf0cd2038c01d8501032a16d201dc0190df6241447280190df603341f0890501c6212c33580fd01f616d487f82ff055a08dc04d8433001615b42b7918f1a2e0f1c26d81712532017c0aa80390d860dcc57a803b222e03c2071c0190d8e038c0748be1019a19ac07c82ff15de15b42b780190df624148c785c70b9e174422189e306b20dcc814829281f315b42b780190df624148c785c70b9e16fc22189e306b60e1c1b98371178d03a6071813117c1038e37d8579019b006437d80e3019a24149ad810700321bec066890501c64d6c04e8177027a135433585710d8e0bec9ac807f03ba02fc28a40cd8032038c066800b0742173c2df841f0df614542bd87331185033600c86c701c64954019856d0ade463c94c805f02ee002c1d080e9260e1bec35680390cd615c406682d926b63ff44c4835905f647640778c530e1e1e1464d832318cd03be6638c650342320a071c00b074203a498380190df61ab401c865d0cd217442df80e301f2241489284d509ae040405283db00be230c97f80ef0f422b1c13982af046e07f479a935d008e08540198a8724ee32c481a40f981c637d400c40e380321bec00583a10cd61b1c07c80e3120a029417e93791a6a391415640f980160e842e785bf01fa2f8420f884681c7006437d800b0742173c071809901f2038c098c6fb26f1038e11380a500321b1c420800b074203a4983866b11864bfc07787a1012e2a9c139900f046e030c17f80ed15f2038c5ac8c9a81f33ff45f740e98d860062066d1cf003102e612f8ac88033006407480f8811b0d3c326915123e9006606685c70ada15c42b780190172044c399808d06a2030438d83e300e200bc12192e125250236066808d017302e400c86fb0cd201842bd40b9803203342e385cf01721ccc939926e803304c41a880cd0032044c09b86f924d904c60668019011b0ca480d4075812249ba00cc0cd25c203a41a880cd017202744eb85170df61ab42e885bf0ada1bc437c838706e609fc626881b04d622c40468d4b00321114949861b20a2281200cc27f006602741a1857b04ba145c00583a10b9e16fc2b6841f0a2214ac477828103b601d400c40b981d20d4406680b925c2325409389d71825049e02f800b0ada15bc6958c77195a339462d83cf040e049c087873f16a24cec24593731a2d048656482fb122502e62b680e90df20d44090866b019a1bc409882fb042e167c1e28571159208dc8ec8393247e49b489581150df61ab4970851500be00cc94c83fb189a0db41398143029e02e464189a11999053e005803924ee2ce41048c668287002c01c8c8919e2336467781f9198d04c632e86630caa22f2090c0e906a21be4936923f019a382c32a865d0df2033433188bc822b10445b9410798263252074c0cd065249f2066c0cd01d203e6070835081d30e3c06640e18df615b43ec916d15fd033637d800b0cba19a407080e9019a03f469583db096230fc6998c9518b6120429c848f1755033606681010cba195407c915501ff174433585bf0ada1604805871b1166085c37340f9819a1bec07ac00b0742061a066c0e901c21bec356865d0cd219ac331856d0ade19542bc83db1a4612c422892c126e639ac36580c101024bfc3d0936307f603d407c9189051e019406640f58b8e16fc40540e981c21bec32e86690cd619545c8812081c303d407480e101fa16d4378865d0caa1b2c07d86fb0df203e62e8892b24e20e0c1c6935c81eb038407e85b507b615b4074929308564a6421982ad046e114402f800b1a560f3c37d80392016160438d81fd0422) (q (ReplayFast.packedGroup 6 0x25f42238d26822b4274088c239047a2fa2083c15f02b2308207cc57104be03e207fc04b1a3500f601e809b002d03f617f86e681f30bdc0f0403d802e00f42688904807b00f400b91cf02ee04dc01185531ffa23249c6851503aa108201ec387007902ee05a9082807b005c01e8551120a02ec464805c81e3097c25140bb802e00f41f0803b0ba219ac2df82ff0df24b6c373403d870e00f205ac15f017500f637880b50b8e00f42e8837300ba082c14980192652341a02ec65d0cd2198c2b8865526c2017205ac6f1016a005c2a98905215a37d205ac66b00760bfc1ad80170aa6241405a40bb82ca30b205ac5d10b7e09ac2e385cf0cc6342428a91711b2d00f6361801680771b1c00bc03b002e04441a886fb0032002c1d085cf0b7e00f490e8091010649bc38d841f02dd00f601d811106a2005c01e871b00eb020c90e403d8076005c37d800b0742173c2df8075248d00ee00b811106a21bec00583a10ba219ac2df803b007a0bf494480b5251e1c6c9f783e30b0201fc9ae840a816b044401e83510cd60bf49449317003217442df80b5088a4fbc2c0811504d2002c1d0856d12fe26044bb898312a61a045ee89311a9617ec11d8576816b005c01d81311a4500f601d8017022203741a886fb00160e842df856d016a4a3c38d93ef07c601fc0fe8bad08160fec1ed805f2526138468b8d2b007a30fa05ad3790a2a348c20880fe807704441a886fb003219ac01d82fd25124c5c4be403b82221bec00c838701ba002c01c810f138a21444d781cd00760ea406c808f800242ea00bc0190df604441a88017011e1c6c108821727de02d400583a10b7e01fc1f1840b010626240888351011e1c6c10b801700321ab40058d2b19ca32b461f848113ed02d611b8ce518ee049c6568cc125c2121461f408f802e1bec00c800b0742069200bc11106a200642e885bf01e203e400b871b0b020454108821704da041c088866b06a21c6c10b82fb0b024fbc22280190ada497412692931a960e4c378835d153a09fa00bc66b01f203c408883510032002c1d085cf0b7e15c405d81d107b203f496c8121083e061c0478ac905f60dec67f801719223184a2083ff06662c8a00bc00b0742173c2df841f2636068c00b8333047e081c94f8ab0811f061c00580e3046e04cc6498c9118c2323c987808f072a1c7405a879709764d9a099c237030e00040cb90b10e9603740d9412f81d20a1c5b7412182220d4432a865d017618cc07c80f10cd6198c2b891d905f622f207ec6fb022203f405d410fa032271207ec3510c660a7400c856d138a271c90289c88177038c2e8866b01f203c408880dd06a200642df857101fa4b6405d826d030e2b2417d80d9002e3244643944118fe519464188a10689005e071931b002e497409740bb81f2044433580f106a215c409080fd022203e40aa80f101ba0d4437d80190ba216fc1349289042e0b6405d80bf82a202fc6438209190502fe98d8217251215b42b8856f25c2024428a812f017a02fc087802f036604cc3a4900710921ce40a141518406080466240bb846e0554071811101ba0d4400c86ad001600e40098c8719060c8c4f2878304e6420495580491901004e071800b00724e1c097801302d6025c05d884901d2420a07ec0f902221bec00c856d138a271c1c986f106ba1c0c13f40f98ada006437d811106a20d0c07880f9088a4fbc2e885810b7e275c08a826b01fa19a497080610a1e4a4c297827f128238fc4a640fd92be271c4e485ed23a217ec91640f9870e1bec00583a10b9e16fc923811101e203f41ad82d906a2275c06c815501c6037400c86ad001600e43d080f902ba0114840878302a2038c0058039008a420a07cc11101e203f41ad82d906a2275c06c815501c6037437d80190d5a002c01c885121021e0c07c81518646321a07cc85101c603e207ec35901c60554078811106a2275c06c80fd02a23244649800b0072497462293c50f56195432e86fb0cc6145445e83fb0c3211320a8d25d01c600640058039270e04be62a853d18ad04262b6897f0e06260207ec0f106b2002c01c811101ba1bec00c885121021f042b683510d5a15bc92e80f9192605449a4848b26e503e60058039217503c608880dd06a21bec00c800b0742174433585bf0ada03f417e9289262e03c438d93ef0b0204540fe8bad04d20fec0ba895312fe25dc41f8c6307520fd449840f181e204441a8866b05fa4a2498b86fb00321ab4084837b01f233fc96c812b18c200ec1998b24825700040ce410982220d44319829d0cd60bf4944931701ba1bec00c86ad046e04bc0848c250076321c4fb8c7e8213038c005803900024acc98d81a3021204ac39a87310eae067c1039318833f2a6c386412f8ada2cfc5a08b3116861a044c840f181c604441a8866b05fa4a2498b86fb02aa0364097819f119a03c2097cc93184a318401d812e833f055400c819da5664ffc98d40f9838203e207ec11106a217442df80fd0e36160408a821704d60672097c8cb025d067608883510cd622cc1ad40fd8df6002c1d085cf0b7e03f4923416d8902002207ec1110df60d442b8851507f60e1c05c8019022205d400080e301b205b407e41758cd60bfc01d8d1882db036407180190d5a002c959931b034600242408ce326121d7439b40fd8222037437d80190016) (ReplayFast.packedGroup 6 0x1c00b802d0012171c2e8866b0b7e0bfc1ad826b007615e431c403b8cd60bfc00b86ff016649fc4c14029800e005c00483e522ea2d92011c0290dfd002601d80230012001c00b800b0742173c33585bf0a2a143c9bc916f09c60e3c3c682fd10a60034045837d19ee310c6838ce7031a31f201dc0230012001c00b85c70ba219ac2df857126f2029401d839305fa0d74376827f0dfe042431c93170af209b40f0403b800e002401193790ba219ac28a83fb0b8e16fc01d86390af209b4064815b0602393201dc0170dfe09c469840238012001c01180170cd615b41c782fd001a4a24049931712ee261401d897e8047005c4008009000e19ac2b6851526f21084052809325b2008c17e9289267e323498b8977007725b44c04023802e2004052809300764b64066856d0ae24d2c04083d906f233fc0118ac924e208dc16c835702563182011c5c70ba216fc2b88269100e1e840118ae88013002400385150a1e4de401e8579071200f4215801507f6005c016800b0072171c2e880cd01ca0e0c1b9804300ba07f41058b6f05261c3485880670de64ca46188bf326ea31aa033c0170cba52a437f40438ba219ac2df80fc807b005c016809307124aea004c0070a1e13d428a838907f6005c01680931002038c005815500760e0c55d80d902ea4c6c09581a300120b7c2408ce280774acc61240078aae154c003403382b60bf200cc00b0072023a003c55b00324b842a280190066108400385cf0cd215c42b78101019a144c2848283023200bc04587671936349c69d80cb183d00660198545007600642a284210cba19a433586551722144a01dc5450066108400385cf0cd20404289850900761d9c0219427071a00f2021c10101ae002c67b8c9b1a4e300c66b823d07fe019a01dc4210cd62fdc722838d05f900ce01d854505b6151401d800701c6005c00580390cba19a42e8866b0cc616fc2b685710caa017c06b84b1008600cc98091d9071a0bec95f804702b21c1439c813d027602140828e6b0e4e326c94d8c5e8067001c01d926f0a8a010c2e885bf04d20bcc0198767193631f462f86df19cd00ce2e885bf04d202bc0ec82f3046e151406b805f24de038c2e380ef0066507494892ff008e09cc0a740af8ae204da021c7a1018100ee003865d0cd219ac2b8865500760f6c05285451722144c1fd8043053a4764180838d262e1bf4099404387b6038c005866b02aa02bc17e876715ea010a057c15507b6038c00592570ece0194021cd311936310c0b68c7c807700ec021409b802e17449388259100d010e334866b024602bc2a280c0807b19ac1808017262e25cc4bb89710306261200cc7330181001e00384210a8a173c33485130a12006414180c080330e1c334865d0962171c2e785d10cd6198c2b685710caa0dcc06084391cd6020404381f72241001e003926f070e151416d80f90706151401983fb0cd2197425880d701b205540718535001600e42e3866b0cc615b42b78655221a4dcc73580872522011c382874718fa1ce46488c551a3a479c2124007870e151429a865d0cd219ac32a838300320f6c5c8851307f61d9c00387610f4208dc06c80cd25fe09cc01e81750e9e335a01ec15500160e8411380c308961ebc154400787b615c4003805d1c06020c3b5400782aa19ac17f80d906b608dc01e8045000e039c6088c05181a0624604403d819a038c005803900d61c443d8874d007a06e40ba403d80160e8422582268033006401dc03b0a16065201dc54500674d8c06040198a8a19a432e80170b8e174433586551722048c429851306e61d9c37a86fd015e02f414b825319ad005e00b803b02f600642af9104803300ec04d803b002e155400583a10b9e16fc00c87bf0a290066019803b002e1be436185550d8e05ec00583a10b9e16fc38f866b05fa005c00c857102422d2c98b403b80760d44070801680770e3c00b40338712005e01d8019002e1b0c01e805102b2014c5cf8043009e326c005803900be00cc841403d802e026c00b8131024e00ec05d803d0285056667382031985050e0bb866b0ae2473c17d91d90426206407a41338ada25fc4c09205130504c601d80bb15de00f498b866b05fe0a7400c86f90de209fc2b6897f1302260c3009002824f005c268855d0a9237d207dc20715c902ee093800b074202ec69a8d2901f6005c01e866b007604c417e817707c24d6417d41318ae204c409981e1026f4b740ef41338176002c1d081271a5204c400b81771a6a03ec01e85bf0cba174433182691aed04c605d8c950176005c01d86c315ea00f40008131026502ee01e80170cd602ec01d813705fa15441f0817709b64d6c2a88e2c826f005c8e7803b0ae200f42e885bf024e02ec208826d03c24c5c00b86c315ea0394099c019001604dc4bf83a912ed02ee00b803b017619ac01e86c30aa60bf4970935b05b21ab4334806110824a640998c5319ad02ee0aa801700160e8401d86c3260e2bd40a18303239e04dc00583a1002e1b0c983803d02aa006464d8ce71852012405d414380160e8401d80170d862bd498385bf007a055409385d104d2050c98b81368287244c210413380160e849838155007204ca09bc0190d5a002c01c883f0267339c6288c9a826333cc67282dd187d049e00b86c30e0234da05dc00b007202ea090c9751306))))) (q (q (q (ReplayFast.packedGroup 6 0xcc180833700c9008e00a8019802e200402f40158006002400380170cba171c2df8019002a18e442786fe802b000c0098009002e174433585bf0ada166c1c782fd251200a2009c3890007004c01181010012000c00a866b00ce2bbc17e931704de25fc4a98cf700764062033c38d0005005600b85c70b9e160418f94668027000c2b891d90046004c3358301002e002c1d080670f9e128c05288e7071a4c5c41f801480cf001c0048003057e010e00b865d0b8e00f68b186fe80470e1c001c5d10b7e008c021803d04da040407280331936335c67b811113d604440058caf1886300c8eb82050006057c48083a90e4101968eb8952807b008c335804300ca0bf403380330606002400380170b8e16fc00c86390dfe1b8c01e40678046010c64d85d10b7e09a400480070946335c69d8cf71a4e32bc62182390a7606ac4af406580460024003865d0b8e16fc0329271003218e449583790ddd019602180230cd6326c180800100ca029467b8c4318fa475c9ff40658132026a021c02300860dcc02e820b0ba2171c1498009000e018437981cd0b7e18e400c80171c4209fc86f8b55203228a2021c5bf0b8e008c003800900c218e400c83830085018600b865d0b8e33e437f4023802e2004011805f8842001c28a4023802e2004004856d0046085c2d083d92581008e01180170ada166c00485d10b7e00a613487c48047005c400800701ea19ac011802907060bfc1ad404b802e4ff2014c02307060dcc00b856d0b361bcc11b8028807b4bfc060402981b2005c2b6859b0c3220040048007001600e4334806107b6055c626872d008e0a341888c82804715c405c4019800e15e200accf71936339c6578c4318fa000405a8207086100260048391007a002400c8029000e008c00a804b00be509c00b86c9085604bc02f920305b203745cf800b00720dec1588c9b19ce341ca00800102b215fa02fc29d0c6e017a01ec009002e001c011866b0ae2003402582fb23b243ec04e40198052008c00a8009000e002c1d09307007a012c0a180dd19364a040ac8d2f2572006202fc66b05f6180c099404b871a002201ec007002e00340148023001219ac2b8803d013a476415a403b847e300a014c03b000e00240118029053a19ac31b838d05fa2bbc98b81328077001c0048023002a00ec1c68aee8077002c1d093070052005c335856d06020e3498b883f12fa26144bf8981193625b400080b5188632bc07d8ce68053005c3358571001a04048ec830080470e1c00440158012004e00b89a480130024003801302e6441401180150012004c003803d071e0df42e385d122da4a44149856d0ae207ec9718ce6804700240098007002e200497380f4802b0e24009c009000e005c2e385bf002612d4977850f0a5a31b437f40138052002400380170b8e16fc2b880130076008c06e86190c7210ac00a804b0946039402f81e103ba40a416c81fd249e1bcc1b68b6f001600e41d082731fee4b846628cb10141017e005803901b203fc66b811519ed012e2df85c70c72186400580390742173c2e8856d046e2fdc13492d724de104404b80e9058e017c0258c831816037c272405f8ada07f4a308064809700040058039252e1c446638cc518ca303c3a68c588077004c0148009002e17442df856d062a0bcc1348c9b0076128c66b8cf7022227ac025896512c244748a8404b99ee4be464d403b800e33dc95c82ba802700a40048007002e002c01c866b0ada15c42cd880101c6055402f80dd0096004c56482fb01b24974626803b008e420ca20401381ba055400b856d0b36001c5fb944f24de073410b810f017e005c2b685a107b208dc0aa80e30b361864005803900264b7c641404b802e15b42cd8619001600e43358571001a0bec5648217046e168497483d901de019c025909d0412319c643406798de323a02fc0171002001c07a85d1002e002417980290ada4d2c1ec85bf04d220043d0821a80830e0c2df85c70c72186400580390742173c2e8823706b2497457a805f2532139484e934f189100a600380090052005c01686f3002e388201ec00700160e842e785bf108e49bc20f4029802e00b400583a10ada166c66b8c9b18a60e0c673816500524c1c2158b9e805300040058039106a420a004c0090052001c00b865d0b8e19a42df803d18da0ed403380410c71019e00b916d16c900f601e80090052001c00b856d0b36019c0198bf701ee0c8201ec389005100ce335857100660782014c009108200f45cf8029000e005c2e3866b0b7e15c404282fd00462bd431c80a72532022c0f081df17ee1664208852b0a2102160038009005200f44208b9f002e171c2df817d109a021463680a724ae4ad4045815b24e20854160408b80be005c00580390cd60c040068c9b020e420a042c841109a2e7c00b800b007215b437f86ed00ce056c9388215046e270c6218cd71936341c661815f00020bd2033c0170ba219ac2df830104d2003466b8cf7195e475c11c8952807b00a40048007002e19ac2b683e50b362d949a588b3042e003498b803b802e15b44c2897f130225c4379883904fd00a60039379000e0024014838310822e7c00b802d0cba171c334866b0cc616fc32a803b007a18e405380f1086602a201ec0170dfe01740598c4319ae326c6738c7d03fa216c0b0845e8077) (ReplayFast.packedGroup 6 0x207c40b87631f9641341ae8025157a13e430680270c2e10fc21c809f0322221403487eb0d5616344968221069617bc0e68cb300f10096063940f00fe009201dc0010a261b3c1ac801506ba08645628bd6802b413400a88290e0e02348dd4017800216dc3c485fd0d9e00ec01c904d0dc2207c40e835d0fda1ed41f98617087e10e456280d5157a13dc83b8191023e005c726835b115e123c476401780020edc30b822b05620a4c34481e50cde163400b8c3d151e296c0588a6880831e2436d802306ca0f5433986bd002a15d450e403b90521c1c01cc289208100ce82c8abc802f28643b28a168027144c00986fb0a8a005c9708473096212bc35483d90b4601d47ea40178002004c37d85450a2600cc089811d004e005c0c84033800200cc0f486cf1f0e197ca1c9354806f0d3c397403382764a9423d92f0805b0d940f7904c80271bec2898013066a166a009c6fb00260062014d0410cfa19cc4db40138df6144c36785350a8a1bd40098033005216a402184f90002009c02088b90b5207a401b80390bfa00b42ef836502f20d543cf881f0fa2158414e8393008a027c0c88db3007601a2022c0010c1a07a49308291138622ec2c49450805b0d94158802c8087222c145837f06020e349b181cd022e00dc80c8043004a05e414f83d4808708645758a3d14522a24525834f0bcd00a600980330a260d0c1c1838706b200a430685130d9e00dc01c85fd02f21e7c40f87d107560f54527800102f2009c0f48885213e0bfc01dc6ab0b12073449682210bd60d2a014c88b05fe073445981e9006e00e42ef87890bfa05e43cf881f102e1d8c3e88fcb039e02b42b0861b0fe20f54152802507160f4401485091722175c2e586ab0b120a4a014c38b06ee208c0bf802914e22122014cb09032649640144025a6c603140638291004a0342019c2d90a260d741bc837b06e60ddc17c82fd051616a4013836d20ee2214139804102fe027c58486231aaa1f54081820922564d5c4c783c5266a49dc7fb90810f060c8c349803906aa0d0439794988027004c019803a808326c4907403b806e00e43c485fd00760af4020829d05120e8a020c8b90f1200dc1c983150512410440e87cb0d6200f65218361145d00ee1ae904d10521c1c00a8289221500ce289801309f20e1c1b9834300660d6a01cca9714a229bc02b8a60806f2a4c5358a5d00ae2932009c513006e0dfc9b183f325e210fc8db84790b9a004a01bc51306860e1c1b9835b07e600ce01681d71b9207bc1b28289293100b630b822b052641fc21c402988ae1f72011ca4314be20945034019929e250c49f80571281005e04f91b7002500565238a4d05ca287a009c1390eed004659a86be801f046c328400b8c821222004cdf10d69001e6e28d0c800700dc0084001800634dc00480070002012c19040078006001c69b800b0742000c69a80171001001e0018d3700060024000804b000e4b9461f40078006001c5fe80170016003c1ff88011a3d003e0018d2b001612040038bfd0096000400b865d0cd22e944d18251035e33cc016878f0961001e00b856d0b36186400580031a560f3c000803923964d8c3ac8237057e306c0868c3f19a201140b1909d04120e3c672400180060004004801722ea34dc00b943e8003001c001801700160e8400088011a69000600b88010012005c001928f0ffa038c2b6856f192a34ac68f800102ce003c9b983d920fe122ca33934b19820544389400f8006002c00480171506246464a8d2b02ce345c00784cb0f761b649c8400f8012005c54189190006002c5da83a5192a34ac0b38d1720b60ffc5fe8675139e0f6c8459101175d002637e80170ada166c003cd370007001c004800300de01b40dd40098006001c004801700c6014c027865d0cd2449426f8727002a2472004c00f0006006c00492d70025003e00180170ada217442a8857001e19cc8a8868f097248ea009c0070006005c016809d09ea43aa007c147002e018c029804f0a9d0026001804d001d001e2e38003009a173c02985450885000e00983910026002400380170cba171c00186370079000e00c8003002600240038d2300861bcc1bd82b9057e0aec46c8ce880330e1c0094015a63e326a001c0030012001c00b865d0cd212d497783d725c212da009c003000e00640b99105002a000c00c80130012001c2e385cf0cd219ac2df8571084218e4288850922da425401181dd00c20e3c17d402386b22fda00cc01301ca000c0048007002e002c01c865d0cd2174433586630b7e15b42b88655002a0064136802305e60774814808703fa4bbc06e92e10962011c7358d3b173e156438286d90e56346a011c0130ba216fc00c826d002a000c00480070cba171c3358c9b19ee008c377837905760bec8e7931e8047004c2e885bf04da335c67b81110012000c00380170b8e15b437f86390d924c7c5568a828033005400980030012001c00b865d0b8e19a433585bf0ae2195403086390d921bcc1c180dd00320bdc02e814b03c2020c2708135173e01045c888bf01b5006600b8003000e16fc2e380150012018431c86c90de60dcc00985d104d6326c28785cf0cd21744284873321464c7c14040158032004e00380030cd6195433480090cba49bc1b3400380060e4400985d10b7e005413680230066335c67b81110cd6)) (q (ReplayFast.packedGroup 6 0x1bac223809d10e1007e002806f00da01c4039801f013e4d7a00fc875003621ec00280a1140221f200dc01b000a028a00ec37305f9006e002801d0036007c01081911c59007e2988005003a006c00f804d074d001601f854b00fe0144002886080ff02a4037807100da01cc056935f0bfa00fc43e845310e21dec03f887a80a302b4037807100da01cc9af805110e221d433e857510d50146056803f01220144026850b04460a74037807100da01cc9af80a90bfa177c01f84450c3e1fdc383845310e244a443a40058122014c02680051ff502b637a803e8153029c447403f814e223c0368073007e0244222883700de0144026807126be21bc2ef85fd069e01640c78bc910c100fe053883700a6013401f87170a62223c03d886f10fa21ec2ef9285207a4152048c01d01520df40488373106e0dfc68684112585013e029804f105e3efa054c01b0321029e37c886b00de01c403680730de64d7c449834110dd02962ee8b8e80ff15742a5807e8147149c59a40a18a4a2cd204fc52916690276029804d1691026637c894c804b0094044c6fd013100968d783e520ce0844354860f0b2a00944b581710112027421d80d30c850276012896b02e246bc04e86a90c1e16541f290670422022422d91ac813b1b0c8d74025a35e2edc24d84770cca419c354860f0b2a01f404e843910b207c421c85c3004a10ea04ecdd5235e18c404dd439235d02668d79067042213448d6409793fa1b52009c1e9110a004a01fc04d00a62cd48ab803e81270d3c4fe9054811f1a7c23840679e52447c33c40018be61b3c000806680d3151c034408d84121872045c7d1242d021e164804a80f7246c3788a7d0cf6251c51d834f00f6021c54286f31501021e54086f90f5a2a0a03dca2700f62c44542408583564db2041ca3f030a252a040ca8f0306296a02dc20d00b501fe02790f280971a8c02540798bf61fa203ac0090ac9016e02d87c880d3150c004401188ee07c40084035891a229a004c5570011000600080348057000401540678002092a032c00105ad018e000865280c300046cc405f8002352202ec0011061015e00091348097000435b404980024ed2023c0011b1d010e000840480670004281402d80024faa013c0011589009600080a2804700042ec4013800219ba004c0090026008c285894480471bd437e86fb0a8a004c004802512a2009c4a685df231a008a013ca01128500964dc89b7136a1a34339919b208226b440e88171f96463482689b30806262a009c6f5002500663e585df0cfa17eca31876522b2515c8d182010092131430d83070065004e37e8009004e004c37d801910521c1c0128a93011a470a00cc52703ae2e144c68025209a207c40e87ed005a185c88683b7007a19cc3fd8015003100ce07688a880332e14515401380121bec00c80270a161bf4019881f0fa2004c5d98bd1179e177c493892507f614d45c28bcd0bf645643b294630c36131c021401380121bec0098026808b0d3c275401380321bf4019881d0f961ed440f87d107f614d45c2889511322a5c5308a95152202dc009846b0bbe4564a31861b0cee010e10084c5095900ce5ed86d0804f002437d850b0dfa00cc013832d14ee29e452a8a630f12410425e881d00831f2c6818a72804f009c28f85b680672a5c5378a6116ea2a52013c7892296294c8cd8a5e803319cc33e8bbc80131bd401380090a260f4c00c87991c41006601386fb0031009e37a80090a2615140198473004d00ce2a2800907a6144c37d83a1008600cc21d802726c613dc90c8abc80671bf40198040804f0f4c1f9802725e1010e5288a9714c229bc36e9128804f009c1d78081065500de1f9943a80530d541a789e080131bf400440178d1e00ea004c017129a002437d80170dea27644d589b9218e2742004c00925c2005c37d85df0a26151401b847309621aa4011c94f129600a4339906d0046207201bc125129e250c4a086a10051005e37d8037002d010636d81d6807717ec2be4037806e002437d92e10a2600ec1ba8dc8807700dc00486fb024a1bd45288a9714de29843509128806f1bec004854525c2144c01b8473096212bc34586a9076e00e43399041103e207440b87ed1f961fec8268015145500e652f8a2f007a0b9201bc6fb001200ce3c48125004a207440b87b51f96413401e85b7161e44b2012d19d006e4102004c6fb00121bd471040239276100c4a540098df6002400bca930dea0522004c0090df61bd46e44013952e1d9454840098026151437d85350011005657e8403147d002600b86db0bfa144c0f780230072009427c800902f20c4c1aa91d1103e205c3f68fcb209a1b841ae8bd71612122c4ac84e307060e1c1bb8623002a18441df4015885a14843e687a70e221d240db8f0680130d6419282b1002a0d7410c8009013e0efc4e1402583d211cc4458abd00661424012878b26c60c9411582b10b960de40e4829480731b6c0f7851308e600e440f88170fda3f2c826835d004a00ec1ad831317ad00ee30682730916256411b822b056200ec58489030c46027c0c8810502321144436842d028a2f5c1c18af480774d8c907829100fe04fa012cabd006614249b182b10b964682011c6db03de008c1b286730d7a2cf450e401780021e2436d85fd0a261b3c020801703d200ec0bc835523a2) (ReplayFast.packedGroup 6 0x285433d8a0d27aa282a04cc2cd02a60cfa012c6190049013630c804c8073026401c4001800200e2003c00700710186030803880bf017c01c402d805a00e2064c5970071031e37c8038818b17cc01c40c38de600e2060c6fd0071029e34c914280a3146c8bd80a7102e20a43e180510dc102fe25d92a1021613749b687b901d61f5a059c04900ca200c40b80b28073290401c8a95017228b201cc6f1007100962988024800f001c00940bd8792235c578407d94622274511402181aa0082034c34d189d009629a80a90782009403e8477095e053428683ed22be01a2002c2310466001205dd151151502e63608012816f00a400940b5a11a20a4383917d0025015e0c29435207a015a03bc56900ed02ce31e917880e31f443f686190c2614c40388a3f00371a3c00d40b18a9a442a057c52f21c24fd2053d05f0e0e4122022c0450025027e1a78012807300e4549404d8982003c120401180220132018c51b00610276339904103ce2cf204dc093002502562e085d504d10016367809b0009020e8398a1c80f3020c53a407586d60f52035c00f092d00260048a2a802301d483383c10a4e004200bc7cb0fa21fb42f68225089217ec34780790fde468c00b94570d5e178415282a7072e025427383cb02d20fac035408994f6020651c80ad144901de23486810bfd01967e5916b0e2900e65168a410306297200ac0151b9100d61a98012802b004c00786730bbe1b4440b8fcb29d2145c933881d0f96207c3f6803500720cd4216801510ca2874515834f013e007c031c61713e500e60079431102a44b201aca3915fa2892007c013001e00d4032919d102e1f0c37686e90a2e290c544867b014e52a453c403580b62a62007c00f006a2a5c0f78063006100d600985df145e00d4517801322ba1a2c35286a7151e29b42b58a43059e196452f4035940e024c521400f80722a5c0098a2f001e290c50c8779103e1fb440e82cb0cfe177c0498a0722ba1a2c35286a7151e29b42fd869b092615f2007ca2f00722a5c00985df00ca467440b8ff9001e0d644f68a43044a024c7e88a070302405c067400f802600e454b8065233a207c3f68a2f0bbe290c0498a0722ba1a2c35286a7151e29b449c800f0bf600d42be4065869e290a02dc05b00c719ec544405b80261bd454b8a43069e4f54517402187e2008202bc6d50dae18fc32085ad00ee0cfa026c527078202242c784af104e0132029c7750542004a027c00d0025012640e882b1fad00ae3d987b51f9620747eb4009810228fa003c6fd00f60e4437c86fd00560afc0048387000e18dc31786330c520ae416182c5025a118c0318177194a225c02480570331002600486fd0a1d00261c886f9009e0ae400480f30c5218dc92d400980a6002404e4053858a0afc8a7940f07221be402786fd0c52019403d400980a60e448e7800900f61be402782bf066e18dc1c3851880a702bc1c886f9009e014c03d80b1016a495431b83910df2013c15c82bf025a0e1c1c6837b00c6087c02d80b2816b1be41c8804f015e014c0c540b38a3207fc05140b1831612d2057c84507224d6c004807b07224d6c08986f9009e0ae415f8387071a18a431786370a320cdc02481cb0636008a027c04f005502b61b082cf0d321ae203fc18500fd018e317806281530094914407da35e419c10883c1004a183c221828f03e61aa4822807d265d029e1a784ec811b023454540a3943a0d344ef40a195c2004a04fc68d06c61b4ca4e409d870e0e441bf409b88f6008204cc2b30456538a048ca1b0ac627ba046ca4514c225440c28a1b059a0d1c03f8817207501fe3e18ff9288611aca3c40758a4e022491440738a3601ea00cc46b003101c635485310782009404d904480df0cd451f406d845600ca034c8b508c5014632284e8804b0f04012401380d224d402888171ff2004c4a8893b160a24f2034c051102e3f2c0098951127601a4839893680d324ec009895100a2205c7e5893d06c2492c4a685f31c4201b411586f700d101b66cd894f0026254402888171f9624ec83a809880d3004c0198e2480a715142ab855b0aa60132028d1511291004e3788da6800b00140094001800a0002027c00500d10136002807480130014004403f800a221a01dc005056d00be002859c80430014017401d8042288c298801c804300743788a2f0ce6177c368881d0f9614a44df807a803b24ec43288690c260074515801f0041007600e80218de228ba00ec02113e61c641ae801d144a177c33991d514390086352915c803f19cc2ef86d1103a1f2c40f87d10fda15ac2fd876522b21a3ca3194570036023430d816907ce4f3c2dd875b04ea06fc0f6401d8de2177c1f9852f0c2628bc33986d1103a1ed43e58021003e4bc47f38a210cda197c511940b01622c3c00e86ee804328bca4a93a10a02288c3368a21281602c4587801d862a282c092801c803f06042ef8a2f0ce61b4440e87cb103e1fb429784f7003e1a9c19a890b1455007e2ef8a2f0ce61b4440f87d10fda0fcc297861314461a4400d8a2b0e320d741b58a1d220e27ca00dc5fb007648c430d4005809a014c002843b004220dc00d801f00f621ec053888f00de01b4038807326be22741a7886e8043014c02686eb0e2e008400f8005013a1442010c01b003e01ec053888f10f600140108939009e))) (q (q (ReplayFast.packedGroup 6 0x286c33f807b0026025c504917d103e1f4440e80050d9e009c01c844715160294548833514de01dc5304005800229ec04680038002001400180c7017620743e581ef00f600040638a9721722982002c0c30007001400e80070006003c0058b57000a01ec00b804d0f6e003c011881c802f003c36686730bbe28dc43b887914d20b3c2fd81eb002627ec058834f20aa292440f881d102e010c00b89e68017001c0028003001e19cc03d85df0042410400d80250e32007428b800b008a28da012c0050042006c001800f0ce64104003807b06d6004c40b87c3004a28749428a22804b177c0058025146d002e0078693103a1f2c339804d001611c2012c09313f500860028007000601ec0098a7f003a003c2ef87b7103a1f2c03a8093146e0ee451e401b800e000c007867300f641045128a63103a1a4c0268040800f0014001800f0ce601ec820881d0f96001c9b48b97003a00942dc85df1406026c51f4007800a01ec003802526d1001e0f4800508ce0174001800f0ce6410440f801d0fa21fb400785df0c2614c45cb803f00e2006c04d8a02800b000c0008dc88007000400186f1146229bc34f8a45059e2984234879d1515000e378800300022912001c3290bbe000400180050cfa4a2c40f881d102e43443788a3114f60b3c235917f1522419c8d78a8b11ba520c0e68a51000e01fc0094007868651b447f82b1012a010a002c6f100022982001c0010de228c453081e900960b5416986a30de2000494588171ff23f9c0c080030fc22822001c1e900022a2c00183351521000e945881f0fa2434433e80a5274611141d080211fce14ac30b819a800301ec00081e90006001401485fd00564a2c277881f102e1fb47e58afd000e288c33083351fce14ac515805f0d2a43da015c005013e00140568a2080530014001800105b201ec014802d005e288443488651446028c4ef867d0d2e147425d875108d246942f68907044a451401584830a7e3824059881f079a03ac05f815f03521d8c1229131048d00be03d800100060014014802d018a28845118a290cfa1a5c28e84690bca00bc8c98331016500b636781e90db62884514803107e60cd40168a2b017a1c0a018c9df0cfa0cd47f38a2b030225b40348087145d00be51485e500b201b44f9402981720012011c7cb0e8500160028a1c800f138c36d801509de012c5114005800a000c000807b146a001c28e8a371fd2008c40b8fcb20e627d430b80130a2a011c014400785b2001c51b806f211a20a43838023a2a228f2003c6990cfa01243dc802b228a13743a88ff3239a05040758084800b28d4002807b234a20743e58699018e42e4521400580f6469440b8fcb20e627d440f87ed0cfa1a6400184e300021b6c44e80150ace2c4451b86a30a2e0d7419a8fe7147e017c1de8005000d000e0018a3900f6000c50e80a71469000e00180b91449000e00180cd00f5000e04f807b000628e450e8699147a19ec01880c6800728e403980cb0db607bc1a18a1d148619cc0248795016e1b6c0628a3d0bca2bec1e493f71379000636d803d00020d24044400180f602840018023005e19fc36a881d0f96000450e8335146e1acc0638a4280030284166807b1182000c0118001005e19fc36a88171ff23f2c1f9833514461a5c28e805500ca16cc23380990302142400980c7001900be36d889d066a28dc460807c8003028403d802300061b6c01788c100020cd403e400180060cd4050802f1182288c063807b014200bc166867f00461b5440b8ff91f9601542d9833f0302013c000402f814219fc03d80230daa205c7e586cf000600bc519803507e60cd40168a3713ea181402a40358116207a017c0a10cfe008c36a88171f96000c2d7808313e9008e01a80a08007000c7268051014219fc36d86d5102e3f2c83480bd00f60144050867f0006393436a88171f96423402b83f30d9e145c30080550d2a15ac30b802f0046176c01b8a3713ce0b34343806908ce4cda01bc07b014201440018e4d0c0219fc36a88171f9601548468057005e0fcc367906906ba145c40f87ed007a1b6c7f38007006e017c351801500c1001e30b86950c021b6c1db83bb0b060794149829b000e0e1c1c8803b085e2a6426b8518805f0fcc33f86d5102e3f2c834908d0a2e3fe440f87ed0d2a18041108231046600bc0c0809913c228dc03c83b70b062874184830f05c628f203cc67f0daa205c7e5908d0a2e0fcc1188233005e287402f86a3148620e451e405f88e653c491540578006393401e8080800700f4050800314722304512400380a2028405a80510d2a15ac050807b0a2e14741f9800300023f9c28485df146e119c3434003830201ec28e86cf00a20284009917d102e3f2c8348003146e3fa436d8515008602f2001c0a1002645f440b8ff91f9620743ba881f0fda2b841f986cf0d2a15ac33f88c1059a534419f8803044208a402f8057008627e452c846f08da000c3ff405780f6022c50f4051814228fc4608a2a807b01ec050867f00e6014436888171f9616c4064803d00e6454c233807b014201cc06480350cfe014436888171f9642343e1870b18ea138c009807900ae00340548a36819300d406480cd80ae004a064c67f00a21b4440b8fcb211a31d451b8a3f019241d450e40cb8826003a028c5a70b5600d402840a18142) (ReplayFast.packedGroup 4 0x19cc0038a0b141a27741679111044a01a440b81811ff20ce43f1835d13e22e5c0578a11011e284a003c67300f600140008003000e002c50e89df059a3f94034818126d2288c3488471015e2892005c0030002001403d80071c9a003c00593690019002e005835f13b617b403384c126d227ea007c6730006001472686d500f600040028b970ce620743e586b313ce11fc533400d8ce6003a005c67300162e5c006800f93c228dc7f2911f0d6500363398591101a1acc57389e680170b2c339800b27b225ea005c9e107663f92003ce4d01860d743398af7103a205c3e58ff917aa287490989de800b000400180050512004c570800d0186003c003800f0f6e20743e5801d17aa003a003c7b7103e1fb45058a0d012e27c41b586e30e320794a2f8a16800b1bc4000c003000200140488a8a800b00140008a310006286c003800b0d9e0b2c33f800100f6004c1a9917d103e1ea4522809714120ac44de8267276e176c06285f50156009c8d08a5106ba111c20089ca8017000c0008a1b14620b2c0e6801305ce04a45304007800a000c0008a1b146219fc1a18a45012e2824115800704c200ca003c0030002286c5188a45068619fc04b8a090c2e00045188a450686000c50d867f012e28241158387000a011c66d800114a228c452283430006)) (q (ReplayFast.packedGroup 2 0x2434687b7102e3f2c826881f0fa21fb42ef91f7013a517ca31801f04ee018a002c0010006016c33982d9000a001c00a87b71556207c40e87d10016027443280191441002e00380098bfa177c0009431001240fc008400781820002002cdc900071bec000c00100061bc403540038002000c0028e4d00f6) (q (ReplayFast.packedGroup 1 0x16c0038a61143628c43db80531039001e0018015000e28840028a0f0002000c02d83b30f6d001e000800300b61a34500848722961edc28b881f0fa2) (ReplayFast.packedGroup 0 0x86f50002030400280010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30205 : (runProg 6 (evenMask 217) (s30205,get4 s30205 0) p30205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h46 h52 h62 h64 h78 h79 h91 h93 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s30205 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1948 u46 46),Z6018,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2817 53),Z7038,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4094 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,(R (R Z5038 u15 15) u79 79),Z1151,Z1151⟩,⟨Z2151,Z6298,Z2151,Z2151⟩,⟨(R u57 Z2954 57),Z7195,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4478,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1339,Z5257,Z1339,Z1339⟩,⟨Z2342,(R Z6585 u46 46),Z2342,Z2342⟩,⟨Z3317,Z7428,Z3317,Z3317⟩⟩,⟨⟨Z599,(R Z4794 u78 78),Z599,Z599⟩,⟨(R u96 Z1644 96),(R (R Z5548 u93 93) u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2637 u52 52),Z6773,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3583,(R (R Z7683 u46 46) u52 52),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),Z1023,Z1023⟩,⟨Z1974,Z6102,Z1974,Z1974⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z7064 u46 46),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z4127,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1189,Z5076,Z1189,Z1189⟩,⟨Z2222,Z6358,Z2222,Z2222⟩,⟨(R u121 Z3027 121),(R Z7287 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4634,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1419 u32 32),(R Z5326 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z6660 u46 46),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3378,Z7454,Z3378,Z3378⟩⟩,⟨⟨Z655,(R (R Z4825 u78 78) u93 93),Z655,Z655⟩,⟨Z1712,(R Z5585 u93 93),Z1712,Z1712⟩,⟨(R Z2716 u114 114),Z6823,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3644,Z7756,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3988 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1097,(R (R (R Z4975 u15 15) u79 79) u93 93),Z1097,Z1097⟩,⟨(R u103 Z2028 103),(R Z6156 u46 46),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2918 57),Z7098,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4250,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1224,(R Z5150 u106 106),Z1224,Z1224⟩,⟨Z2248,(R Z6434 u46 46),Z2248,Z2248⟩,⟨(R u128 Z3091 128),Z7333,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z509,(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),Z509,Z509⟩,⟨(R Z1473 u61 61),Z5398,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6717,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3428,(R Z7481 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z840 65),(R Z4873 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1808 103),Z5797,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2739 117),Z6886,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3729,(R Z7835 u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4056 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1120,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1120,Z1120⟩,⟨Z2071,Z6234,Z2071,Z2071⟩,⟨(R u121 Z2938 121),(R Z7159 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4346 u91 91) u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1305,(R (R Z5208 u91 91) u93 93),Z1305,Z1305⟩,⟨(R Z2294 u106 106),Z6510,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7390 u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4763 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1566,(R Z5484 u91 91),Z1566,Z1566⟩,⟨(R u128 Z2499 128),Z6743,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3505,(R Z7586 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R Z915 u114 114),(R (R (R Z4907 u15 15) u79 79) u93 93),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u68 Z1862 68),Z5958,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),Z6937,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R (R Z4936 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1959,Z6038,Z1959,Z1959⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7048,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4103 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1163,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1163,Z1163⟩,⟨(R Z2162 u46 46),Z6310,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R (R Z2998 u106 106) u114 114) u126 126),Z7221,(R (R (R Z2998 u106 106) u114 114) u126 126),(R (R (R Z2998 u106 106) u114 114) u126 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4494,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,Z5278,Z1346,Z1346⟩,⟨Z2347,Z6602,Z2347,Z2347⟩,⟨Z3337,Z7434,Z3337,Z3337⟩⟩,⟨⟨(R Z622 u15 15),(R (R (R Z4799 u78 78) u91 91) u93 93),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5555 u93 93),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2648,Z6780,Z2648,Z2648⟩,⟨Z3591,(R Z7708 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2005 103),Z6118,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u128 Z2894 128),Z7071,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z225,(R Z4166 u114 114),Z225,Z225⟩,⟨(R Z1203 u32 32),(R (R Z5092 u91 91) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2233,Z6378,Z2233,Z2233⟩,⟨(R u121 Z3039 121),Z7296,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z459,(R Z4674 u114 114),Z459,Z459⟩,⟨(R u96 Z1433 96),(R Z5333 u93 93),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u103 Z2435 103),(R Z6673 u46 46),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3385,(R Z7459 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z663,(R (R Z4843 u78 78) u114 114),Z663,Z663⟩,⟨Z1726,Z5677,Z1726,Z1726⟩,⟨(R u53 Z2722 53),(R Z6835 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3675,(R (R Z7764 u46 46) u52 52),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4002 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1102,(R (R Z4993 u15 15) u79 79),Z1102,Z1102⟩,⟨Z2050,Z6186,Z2050,Z2050⟩,⟨(R u57 Z2926 57),Z7123,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z281,Z4266,Z281,Z281⟩,⟨Z1235,Z5158,Z1235,Z1235⟩,⟨Z2259,Z6462,Z2259,Z2259⟩,⟨Z3098,Z7343,Z3098,Z3098⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u62 Z1507 62),(R (R Z5424 u91 91) u93 93),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u128 Z2486 128),Z6722,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3469,(R Z7508 u46 46),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z851 65),(R Z4885 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),Z5815,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),Z6892,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3739,(R (R Z7844 u46 46) u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4063 u15 15) u79 79) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1124,(R (R Z5024 u15 15) u79 79),Z1124,Z1124⟩,⟨(R u57 Z2086 57),Z6254,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),(R (R Z7168 u46 46) u52 52),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4366 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1319,(R Z5215 u91 91),Z1319,Z1319⟩,⟨(R (R Z2316 u46 46) u61 61),Z6534,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u128 Z3243 128),Z7399,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4777 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5498 u91 91) u114 114),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6749,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3545,(R Z7619 u46 46),Z3545,Z3545⟩⟩,⟨⟨Z932,(R (R Z4914 u15 15) u79 79),Z932,Z932⟩,⟨(R u53 Z1879 53),Z5974,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),Z6961,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R (R Z4943 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1965,Z6058,Z1965,Z1965⟩,⟨(R u117 Z2845 117),Z7056,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4110 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1176,(R (R Z5050 u15 15) u79 79),Z1176,Z1176⟩,⟨Z2198,Z6326,Z2198,Z2198⟩,⟨(R u57 Z3002 57),(R Z7253 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4566 u106 106) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z5294,Z1358,Z1358⟩,⟨(R (R Z2398 u78 78) u126 126),Z6618,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3353,(R Z7442 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R (R Z4812 u78 78) u91 91),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5562 u93 93),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2661,Z6784,Z2661,Z2661⟩,⟨Z3603,(R (R Z7728 u46 46) u52 52),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z35,(R Z3915 u91 91),Z35,Z35⟩,⟨(R u117 Z1062 117),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2011 103),Z6134,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u128 Z2902 128),Z7076,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z248,Z4190,Z248,Z248⟩,⟨(R u96 Z1210 96),(R Z5103 u93 93),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2238,Z6402,Z2238,Z2238⟩,⟨(R (R Z3074 u52 52) u64 64),Z7301,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨Z466,Z4708,Z466,Z466⟩,⟨Z1448,(R Z5375 u106 106),Z1448,Z1448⟩,⟨(R u103 Z2444 103),(R Z6682 u52 52),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3413,(R Z7464 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z758,(R (R (R Z4862 u78 78) u106 106) u114 114),Z758,Z758⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5765 u106 106),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u53 Z2728 53),(R Z6844 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3696,(R Z7791 u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4023 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,(R (R Z5001 u15 15) u79 79),Z1108,Z1108⟩,⟨(R u103 Z2057 103),Z6202,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2930 121),Z7131,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z310,Z4298,Z310,Z310⟩,⟨(R u57 Z1250 57),Z5173,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2274,(R Z6478 u46 46),Z2274,Z2274⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7356,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4750 u15 15) u78 78) u79 79),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u62 Z1518 62),(R (R Z5469 u91 91) u106 106),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2491,Z6734,Z2491,Z2491⟩,⟨Z3488,(R Z7520 u52 52),Z3488,Z3488⟩⟩,⟨⟨Z885,(R (R Z4893 u78 78) u114 114),Z885,Z885⟩,⟨(R u4 Z1836 4),Z5836,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),Z6906,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4076 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1128,(R (R Z5029 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u57 Z2095 57),Z6270,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2946,Z7179,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4382 u93 93) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1326,(R Z5223 u93 93),Z1326,Z1326⟩,⟨Z2322,Z6550,Z2322,Z2322⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7411,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4784 u78 78) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1635 96),(R Z5507 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6760 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3550,(R Z7641 u52 52),Z3550,Z3550⟩⟩,⟨⟨Z956,(R (R Z4921 u15 15) u79 79),Z956,Z956⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5990,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2782 117),(R Z6978 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R (R Z4949 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1970,Z6082,Z1970,Z1970⟩,⟨Z2859,Z7060,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4119 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1180,(R Z5058 u91 91),Z1180,Z1180⟩,⟨Z2216,Z6338,Z2216,Z2216⟩,⟨(R u57 Z3012 57),(R Z7268 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4593,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1404,Z5303,Z1404,Z1404⟩,⟨Z2402,Z6642,Z2402,Z2402⟩,⟨Z3372,(R Z7449 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4819 u78 78) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1689 65),(R Z5571 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2710,(R Z6789 u46 46),Z2710,Z2710⟩,⟨Z3633,Z7743,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3978 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R (R (R Z4971 u15 15) u79 79) u93 93),Z1087,Z1087⟩,⟨(R u103 Z2024 103),Z6146,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2908,Z7084,Z2908,Z2908⟩⟩,⟨⟨Z254,(R Z4230 u114 114),Z254,Z254⟩,⟨(R u96 Z1217 96),(R Z5112 u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2242,Z6418,Z2242,Z2242⟩,⟨(R u128 Z3083 128),Z7309,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4735 u15 15) u78 78) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1469 u61 61),(R Z5381 u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2461,(R (R Z6696 u46 46) u52 52),Z2461,Z2461⟩,⟨Z3422,(R Z7472 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4867 u78 78) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1787 u39 39),(R (R Z5778 u106 106) u114 114),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2735 53),(R Z6870 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3719,(R Z7810 u52 52),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4034 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1115,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z1115,Z1115⟩,⟨(R u103 Z2062 103),(R Z6217 u46 46),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2934 121),Z7137,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z334,(R (R Z4330 u91 91) u106 106),Z334,Z334⟩,⟨Z1288,Z5191,Z1288,Z1288⟩,⟨(R Z2289 u106 106),Z6494,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7366 u46 46),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4756 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1537 96),(R Z5477 u91 91),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2495,Z6738,Z2495,Z2495⟩,⟨Z3495,(R Z7557 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z901,(R Z4902 u78 78),Z901,Z901⟩,⟨(R u68 Z1854 68),(R Z5856 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),Z6922,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4087 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1135,(R (R Z5033 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u121 Z2126 121),(R Z6280 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2950 57),Z7190,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4398 u93 93) u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1335,(R Z5228 u93 93),Z1335,Z1335⟩,⟨Z2330,Z6570,Z2330,Z2330⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7423,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4790 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5542 u93 93) u106 106),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2585,Z6768,Z2585,Z2585⟩,⟨Z3570,(R Z7671 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4927 u15 15) u79 79) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1917 117),Z6006,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,(R Z7023 u46 46),Z2806,Z2806⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3837,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R (R Z4932 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1949 u46 46),(R Z6022 u52 52),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2819 53),Z7042,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4095 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1152,(R (R Z5039 u15 15) u79 79),Z1152,Z1152⟩,⟨(R Z2157 u46 46),Z6302,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2955 57),Z7197,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z384,Z4482,Z384,Z384⟩,⟨Z1340,(R Z5268 u106 106),Z1340,Z1340⟩,⟨Z2344,(R Z6586 u46 46),Z2344,Z2344⟩,⟨Z3321,Z7429,Z3321,Z3321⟩⟩,⟨⟨Z607,(R Z4795 u78 78),Z607,Z607⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5550 u93 93) u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2639,Z6774,Z2639,Z2639⟩,⟨Z3585,(R Z7693 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1975,Z6106,Z1975,Z1975⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7066 u52 52),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4130 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1192,Z5081,Z1192,Z1192⟩,⟨Z2224,Z6362,Z2224,Z2224⟩,⟨(R u121 Z3028 121),(R (R Z7288 u46 46) u52 52),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z436,Z4638,Z436,Z436⟩,⟨(R Z1420 u32 32),(R Z5328 u93 93),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2428,Z6662,Z2428,Z2428⟩,⟨Z3380,Z7455,Z3380,Z3380⟩⟩,⟨⟨Z657,(R (R Z4839 u78 78) u106 106),Z657,Z657⟩,⟨Z1715,(R Z5663 u106 106),Z1715,Z1715⟩,⟨Z2717,(R Z6825 u46 46),Z2717,Z2717⟩,⟨Z3645,(R Z7759 u46 46),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3990 u78 78) u91 91),Z88,Z88⟩,⟨Z1098,(R (R (R Z4976 u15 15) u79 79) u93 93),Z1098,Z1098⟩,⟨(R u103 Z2029 103),(R Z6162 u52 52),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2920 57),Z7108,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4252,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1226 96),(R Z5153 u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2254,(R Z6442 u52 52),Z2254,Z2254⟩,⟨(R u128 Z3095 128),Z7337,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4742 u15 15) u78 78) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1500,Z5399,Z1500,Z1500⟩,⟨Z2481,Z6718,Z2481,Z2481⟩,⟨Z3441,(R Z7483 u46 46),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z843 65),(R Z4876 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z5798,Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z6887,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3733,(R Z7837 u46 46),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4058 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1121,(R (R Z5021 u15 15) u79 79),Z1121,Z1121⟩,⟨Z2072,Z6238,Z2072,Z2072⟩,⟨(R u121 Z2939 121),(R Z7163 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4354 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1310,(R Z5210 u91 91),Z1310,Z1310⟩,⟨Z2295,Z6514,Z2295,Z2295⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7392 u46 46),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4764 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1568,(R Z5489 u91 91),Z1568,Z1568⟩,⟨(R u128 Z2500 128),(R Z6744 u46 46),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3531,(R Z7593 u46 46),Z3531,Z3531⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z4909 u15 15) u79 79),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u68 Z1863 68),Z5962,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2757 53),Z6940,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R (R (R Z4937 u15 15) u79 79) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,Z6042,Z1961,Z1961⟩,⟨(R u117 Z2836 117),(R Z7049 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z175,(R (R Z4104 u15 15) u79 79),Z175,Z175⟩,⟨Z1166,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1166,Z1166⟩,⟨Z2189,Z6314,Z2189,Z2189⟩,⟨Z2999,Z7242,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z395 1),Z4498,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1347,Z5282,Z1347,Z1347⟩,⟨Z2376,Z6606,Z2376,Z2376⟩,⟨Z3341,Z7435,Z3341,Z3341⟩⟩,⟨⟨(R Z623 u15 15),(R (R (R Z4803 u78 78) u91 91) u106 106),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u96 Z1649 96),(R Z5556 u93 93),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2649,Z6781,Z2649,Z2649⟩,⟨Z3593,(R Z7719 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2008 103),Z6122,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u128 Z2896 128),Z7072,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z228,Z4174,Z228,Z228⟩,⟨(R Z1207 u32 32),(R Z5093 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2234,Z6382,Z2234,Z2234⟩,⟨(R Z3050 u91 91),Z7297,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z461,(R Z4678 u114 114),Z461,Z461⟩,⟨(R u96 Z1438 96),(R Z5336 u93 93),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u103 Z2438 103),(R Z6674 u46 46),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3386,Z7461,Z3386,Z3386⟩⟩,⟨⟨Z664,(R Z4848 u78 78),Z664,Z664⟩,⟨Z1729,(R Z5754 u106 106),Z1729,Z1729⟩,⟨(R u53 Z2724 53),Z6839,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3691,(R Z7772 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4010 u78 78) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1103,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1103,Z1103⟩,⟨(R Z2052 u39 39),Z6190,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2927 57),(R Z7124 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4275 u106 106),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 Z1239 57),(R Z5159 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2264,Z6466,Z2264,Z2264⟩,⟨Z3102,Z7344,Z3102,Z3102⟩⟩,⟨⟨Z523,(R (R (R Z4746 u15 15) u78 78) u79 79),Z523,Z523⟩,⟨Z1508,(R (R Z5430 u91 91) u93 93),Z1508,Z1508⟩,⟨(R u128 Z2488 128),(R Z6727 u46 46),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3470,(R Z7510 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z854 65),(R Z4888 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1827 4),Z5822,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),(R Z6897 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3750⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1125,(R (R Z5025 u15 15) u79 79),Z1125,Z1125⟩,⟨(R u57 Z2089 57),Z6258,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2943 121),Z7173,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4367 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1320,(R (R Z5216 u91 91) u114 114),Z1320,Z1320⟩,⟨(R (R Z2318 u46 46) u61 61),Z6538,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u128 Z3245 128),Z7400,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4778 u78 78) u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1588 96),(R Z5500 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6751,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3546,(R Z7623 u46 46),Z3546,Z3546⟩⟩,⟨⟨Z935,(R (R (R Z4915 u15 15) u79 79) u114 114),Z935,Z935⟩,⟨(R Z1893 u39 39),Z5978,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6967 u46 46),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R (R Z4944 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1966,Z6070,Z1966,Z1966⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7057,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4112 u15 15) u79 79),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1177,(R (R Z5051 u15 15) u79 79),Z1177,Z1177⟩,⟨Z2200,Z6330,Z2200,Z2200⟩,⟨(R u57 Z3003 57),Z7254,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4574 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1363,Z5297,Z1363,Z1363⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z6622 u52 52),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3355,Z7444,Z3355,Z3355⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4814 u78 78) u93 93),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1653 96),(R (R Z5566 u93 93) u114 114),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2662,Z6786,Z2662,Z2662⟩,⟨Z3606,Z7735,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z3973 u15 15) u78 78) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4967 u15 15) u79 79) u93 93),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2012 103),Z6138,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u128 Z2903 128),Z7077,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z249,(R Z4194 u91 91),Z249,Z249⟩,⟨Z1212,(R (R Z5105 u93 93) u106 106),Z1212,Z1212⟩,⟨Z2239,Z6406,Z2239,Z2239⟩,⟨(R Z3075 u64 64),Z7302,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z469,Z4726,Z469,Z469⟩,⟨Z1450,(R (R Z5376 u106 106) u114 114),Z1450,Z1450⟩,⟨(R Z2450 u79 79),(R Z6690 u46 46),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3415,(R Z7466 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4863 u78 78) u106 106),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5767 u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u53 Z2729 53),(R Z6846 u52 52),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3707,Z7797,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4026 u78 78) u114 114),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1110,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1110,Z1110⟩,⟨(R u103 Z2058 103),Z6206,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2931 121),Z7132,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u103 Z317 103),Z4310,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u121 Z1270 121),Z5177,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2275,(R Z6480 u46 46),Z2275,Z2275⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7357,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4752 u78 78),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u62 Z1519 62),(R (R Z5472 u91 91) u106 106),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u128 Z2492 128),Z6735,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3489,(R Z7527 u46 46),Z3489,Z3489⟩⟩,⟨⟨Z887,(R Z4894 u78 78),Z887,Z887⟩,⟨(R u68 Z1848 68),(R Z5838 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),Z6910,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1129,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1129,Z1129⟩,⟨(R u121 Z2121 121),Z6274,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7181,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4390 u93 93),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1328,(R (R Z5225 u93 93) u106 106),Z1328,Z1328⟩,⟨Z2323,(R Z6554 u46 46),Z2323,Z2323⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7412,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4785 u78 78) u93 93),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5522 u93 93) u106 106),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2580,Z6764,Z2580,Z2580⟩,⟨Z3551,(R Z7648 u46 46),Z3551,Z3551⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4922 u15 15) u79 79) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5994,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2783 117),(R Z6997 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R (R Z4951 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1971,(R Z6086 u46 46),Z1971,Z1971⟩,⟨(R (R Z2880 u52 52) u64 64),Z7061,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4120 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1181,(R Z5063 u106 106),Z1181,Z1181⟩,⟨Z2219,(R Z6342 u52 52),Z2219,Z2219⟩,⟨(R u57 Z3013 57),(R Z7274 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4595,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1410,Z5311,Z1410,Z1410⟩,⟨Z2404,(R Z6646 u52 52),Z2404,Z2404⟩,⟨Z3373,Z7450,Z3373,Z3373⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R (R Z4820 u78 78) u93 93) u114 114),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u65 Z1694 65),(R (R Z5573 u93 93) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2713 u114 114),(R Z6791 u52 52),(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3637,(R Z7744 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3980 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R (R (R Z4972 u15 15) u79 79) u93 93),Z1088,Z1088⟩,⟨(R u103 Z2025 103),Z6150,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z2914 57),Z7085,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z257,Z4234,Z257,Z257⟩,⟨(R u96 Z1219 96),(R Z5114 u93 93),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2243,Z6422,Z2243,Z2243⟩,⟨(R u128 Z3085 128),(R Z7316 u46 46),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1470 u61 61),Z5387,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2463,(R Z6702 u52 52),Z2463,Z2463⟩,⟨Z3424,Z7474,Z3424,Z3424⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4869 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u103 Z1796 103),(R Z5785 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6874 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3725,(R Z7819 u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4035 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1116,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1116,Z1116⟩,⟨(R u103 Z2066 103),(R Z6218 u46 46),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2935 121),(R Z7141 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4334 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1299,(R Z5193 u91 91),Z1299,Z1299⟩,⟨(R Z2290 u106 106),Z6498,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3211,Z7383,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4758 u78 78) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1551 u78 78) u93 93) u126 126),(R Z5478 u91 91),(R (R (R Z1551 u78 78) u93 93) u126 126),(R (R (R Z1551 u78 78) u93 93) u126 126)⟩,⟨(R u128 Z2496 128),Z6739,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3498,(R Z7574 u46 46),Z3498,Z3498⟩⟩,⟨⟨Z911,(R (R Z4904 u15 15) u79 79),Z911,Z911⟩,⟨(R u68 Z1857 68),(R Z5859 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,Z6923,Z2753,Z2753⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4088 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1137,(R (R Z5035 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u121 Z2128 121),Z6282,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7191,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4406 u93 93),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,(R (R Z5229 u93 93) u114 114),Z1336,Z1336⟩,⟨Z2332,Z6578,Z2332,Z2332⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7424,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4791 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5544 u93 93) u106 106),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2613,Z6769,Z2613,Z2613⟩,⟨Z3577,(R Z7674 u46 46),Z3577,Z3577⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4928 u15 15) u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨(R u53 Z2807 53),(R Z7027 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3839,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R (R Z4933 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1954,Z6030,Z1954,Z1954⟩,⟨(R u53 Z2821 53),Z7043,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4096 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1154,(R (R Z5041 u15 15) u79 79),Z1154,Z1154⟩,⟨(R Z2159 u46 46),Z6304,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2956 57),(R Z7198 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z387,Z4486,Z387,Z387⟩,⟨Z1342,(R Z5270 u106 106),Z1342,Z1342⟩,⟨Z2345,(R Z6588 u46 46),Z2345,Z2345⟩,⟨Z3325,(R Z7430 u46 46),Z3325,Z3325⟩⟩,⟨⟨Z609,(R Z4796 u78 78),Z609,Z609⟩,⟨(R u96 Z1646 96),(R Z5551 u93 93),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2645,(R Z6775 u46 46),Z2645,Z2645⟩,⟨Z3586,Z7699,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1976,Z6110,Z1976,Z1976⟩,⟨(R u128 Z2890 128),Z7069,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4134 u93 93),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1195,Z5084,Z1195,Z1195⟩,⟨Z2226,Z6370,Z2226,Z2226⟩,⟨(R u121 Z3036 121),Z7294,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z440,Z4645,Z440,Z440⟩,⟨(R u96 Z1431 96),(R (R Z5330 u93 93) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u103 Z2429 103),Z6664,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3382,Z7456,Z3382,Z3382⟩⟩,⟨⟨Z658,(R Z4840 u78 78),Z658,Z658⟩,⟨Z1718,(R Z5665 u106 106),Z1718,Z1718⟩,⟨(R Z2718 u114 114),Z6829,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3647,Z7760,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3994 u78 78) u93 93),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,(R (R (R Z4978 u15 15) u79 79) u93 93),Z1100,Z1100⟩,⟨Z2030,Z6174,Z2030,Z2030⟩,⟨(R u57 Z2921 57),(R Z7114 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4254 u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1228 96),(R Z5154 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2256,Z6450,Z2256,Z2256⟩,⟨(R u128 Z3096 128),Z7338,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4743 u15 15) u78 78) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1505,(R (R (R Z5421 u91 91) u93 93) u106 106),Z1505,Z1505⟩,⟨(R u128 Z2483 128),Z6719,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3443,(R (R Z7484 u46 46) u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4883 u78 78) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z5801,Z1818,Z1818⟩,⟨(R u117 Z2741 117),Z6888,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3735,(R (R Z7838 u46 46) u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4061 u15 15) u79 79) u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1122,(R (R Z5022 u15 15) u79 79),Z1122,Z1122⟩,⟨Z2082,Z6246,Z2082,Z2082⟩,⟨(R u121 Z2940 121),(R Z7165 u52 52),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4358 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1311,(R (R Z5212 u91 91) u106 106),Z1311,Z1311⟩,⟨Z2308,(R Z6518 u46 46),Z2308,Z2308⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7393 u46 46) u52 52),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4765 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1571,(R Z5490 u91 91),Z1571,Z1571⟩,⟨Z2502,(R Z6746 u52 52),Z2502,Z2502⟩,⟨Z3534,Z7599,Z3534,Z3534⟩⟩,⟨⟨Z917,(R (R (R Z4911 u15 15) u79 79) u106 106),Z917,Z917⟩,⟨(R u68 Z1864 68),Z5966,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6941,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R (R (R Z4938 u15 15) u79 79) u93 93),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1963,Z6046,Z1963,Z1963⟩,⟨(R u117 Z2843 117),Z7053,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4106 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1167,(R (R Z5047 u15 15) u79 79),Z1167,Z1167⟩,⟨Z2194,Z6318,Z2194,Z2194⟩,⟨(R u57 Z3000 57),(R Z7244 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4561 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1349,Z5285,Z1349,Z1349⟩,⟨(R (R Z2395 u106 106) u126 126),Z6610,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3351,Z7439,Z3351,Z3351⟩⟩,⟨⟨Z624,(R (R Z4804 u78 78) u91 91),Z624,Z624⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5558 u93 93),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2659,Z6782,Z2659,Z2659⟩,⟨Z3595,(R Z7723 u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2009 103),Z6126,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u128 Z2899 128),Z7073,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z242,Z4178,Z242,Z242⟩,⟨(R Z1208 u32 32),(R Z5095 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2236,(R Z6386 u46 46),Z2236,Z2236⟩,⟨Z3052,Z7298,Z3052,Z3052⟩⟩,⟨⟨Z462,(R Z4690 u114 114),Z462,Z462⟩,⟨(R u96 Z1439 96),(R Z5339 u93 93),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2439,(R Z6676 u46 46),Z2439,Z2439⟩,⟨Z3388,Z7462,Z3388,Z3388⟩⟩,⟨⟨Z666,(R (R Z4859 u78 78) u106 106),Z666,Z666⟩,⟨Z1734,(R Z5760 u106 106),Z1734,Z1734⟩,⟨(R u53 Z2725 53),Z6842,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3692,(R Z7783 u46 46),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4016 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,(R (R Z4998 u15 15) u79 79),Z1105,Z1105⟩,⟨(R Z2053 u39 39),Z6194,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2928 57),(R Z7126 u52 52),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z304 u39 39),Z4287,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u57 Z1242 57),Z5162,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2267,Z6470,Z2267,Z2267⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7349 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z4747 u15 15) u78 78) u79 79),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u62 Z1509 62),(R Z5453 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2489,Z6732,Z2489,Z2489⟩,⟨Z3471,Z7512,Z3471,Z3471⟩⟩,⟨⟨Z864,(R (R Z4890 u78 78) u114 114),Z864,Z864⟩,⟨(R u4 Z1831 4),Z5831,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),Z6903,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3753⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4066 u15 15) u79 79) u93 93),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1126,(R (R Z5026 u15 15) u79 79),Z1126,Z1126⟩,⟨(R u57 Z2091 57),Z6262,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2944 121),Z7175,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4368 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1322,(R Z5218 u91 91),Z1322,Z1322⟩,⟨(R (R Z2319 u46 46) u61 61),Z6542,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u128 Z3247 128),Z7402,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4780 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u93 93),(R Z5502 u91 91),(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R (R Z1605 u79 79) u91 91) u93 93)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6754,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3547,(R (R Z7628 u46 46) u52 52),Z3547,Z3547⟩⟩,⟨⟨Z938,(R (R Z4918 u15 15) u79 79),Z938,Z938⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5982,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6976,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4946 u15 15) u79 79) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1968,Z6074,Z1968,Z1968⟩,⟨(R u117 Z2847 117),Z7058,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4117 u15 15) u79 79),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1178,(R (R Z5053 u15 15) u79 79),Z1178,Z1178⟩,⟨Z2207,(R Z6334 u46 46),Z2207,Z2207⟩,⟨(R u57 Z3010 57),Z7259,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4586 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,(R Z5300 u114 114),Z1394,Z1394⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6634,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3357,Z7447,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u93 93),(R (R (R Z4816 u78 78) u93 93) u106 106),(R (R (R Z648 u78 78) u79 79) u93 93),(R (R (R Z648 u78 78) u79 79) u93 93)⟩,⟨(R u1 Z1663 1),(R Z5567 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z6787,Z2665,Z2665⟩,⟨Z3613,Z7736,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z3975 u15 15) u78 78) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1070 u93 93),(R (R (R (R Z4969 u15 15) u79 79) u93 93) u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u103 Z2014 103),Z6140,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2904,(R Z7078 u46 46),Z2904,Z2904⟩⟩,⟨⟨Z250,(R Z4198 u93 93),Z250,Z250⟩,⟨(R u96 Z1213 96),(R Z5106 u93 93),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2240,Z6410,Z2240,Z2240⟩,⟨(R Z3076 u52 52),(R Z7303 u46 46),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4733 u15 15) u78 78) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1453,(R Z5378 u106 106),Z1453,Z1453⟩,⟨Z2454,(R Z6692 u46 46),Z2454,Z2454⟩,⟨Z3417,Z7468,Z3417,Z3417⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4864 u78 78) u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5768 u106 106) u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u53 Z2731 53),Z6848,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3710,Z7798,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4028 u78 78) u114 114),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1113,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1113,Z1113⟩,⟨(R u103 Z2059 103),Z6210,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2932 121),(R Z7133 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4314 u91 91) u93 93),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u121 Z1271 121),(R Z5179 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2276,Z6482,Z2276,Z2276⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7358 u46 46),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4753 u78 78) u91 91),Z546,Z546⟩,⟨(R u62 Z1520 62),(R Z5474 u91 91),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2493,Z6736,Z2493,Z2493⟩,⟨Z3491,(R Z7535 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z888,(R Z4895 u78 78),Z888,Z888⟩,⟨(R u68 Z1851 68),(R Z5842 u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2750 117),Z6917,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1130,(R (R Z5031 u15 15) u79 79),Z1130,Z1130⟩,⟨(R u121 Z2123 121),(R Z6277 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),(R Z7184 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4393 u93 93),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1330,(R Z5226 u93 93),Z1330,Z1330⟩,⟨Z2325,(R Z6556 u46 46),Z2325,Z2325⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7414,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4787 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1637 96),(R Z5525 u93 93),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2581 u52 52),Z6766,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3566,(R Z7656 u46 46),Z3566,Z3566⟩⟩,⟨⟨Z966,(R (R (R Z4923 u15 15) u79 79) u93 93),Z966,Z966⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5998,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2789 117),(R Z7005 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z4952 u15 15) u79 79) u91 91) u93 93),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1972,(R Z6088 u46 46),Z1972,Z1972⟩,⟨(R (R Z2881 u52 52) u64 64),Z7062,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z4122,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1182,Z5072,Z1182,Z1182⟩,⟨Z2220,Z6350,Z2220,Z2220⟩,⟨(R u57 Z3014 57),(R Z7279 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4596,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1415 u32 32),(R (R Z5313 u91 91) u93 93),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2407,Z6654,Z2407,Z2407⟩,⟨Z3375,(R Z7451 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z653,(R (R Z4822 u78 78) u93 93),Z653,Z653⟩,⟨(R u65 Z1700 65),(R (R Z5576 u93 93) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2714 u114 114),Z6809,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3641,Z7754,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3986 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R (R (R (R Z4973 u15 15) u79 79) u93 93) u114 114),Z1090,Z1090⟩,⟨(R u103 Z2026 103),(R Z6153 u46 46),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2916 57),Z7087,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z264,Z4238,Z264,Z264⟩,⟨(R u96 Z1222 96),Z5135,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2245,Z6426,Z2245,Z2245⟩,⟨(R u128 Z3089 128),Z7323,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R (R Z4737 u15 15) u78 78) u79 79) u93 93),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1471 u61 61),Z5390,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2472,Z6714,Z2472,Z2472⟩,⟨Z3425,(R Z7475 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4870 u78 78) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1802 103),(R Z5787 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2737 117),(R (R Z6879 u46 46) u52 52),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3726,(R Z7823 u46 46),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4040 u78 78),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1118,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1118,Z1118⟩,⟨Z2068,Z6222,Z2068,Z2068⟩,⟨(R u121 Z2936 121),(R Z7148 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4335 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1300,(R Z5194 u93 93),Z1300,Z1300⟩,⟨(R Z2291 u106 106),Z6502,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3230,(R Z7384 u46 46),Z3230,Z3230⟩⟩,⟨⟨(R u4 Z555 4),(R Z4759 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1553,(R Z5480 u91 91),Z1553,Z1553⟩,⟨(R u128 Z2497 128),Z6740,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3500,(R Z7576 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z4905 u15 15) u79 79),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u68 Z1859 68),(R Z5861 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),(R Z6928 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4092 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1146,(R (R (R Z5036 u15 15) u79 79) u114 114),Z1146,Z1146⟩,⟨Z2138,(R Z6286 u52 52),Z2138,Z2138⟩,⟨(R u62 (R u57 Z2952 57) 62),Z7192,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4410 u93 93),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1337,(R Z5231 u93 93),Z1337,Z1337⟩,⟨Z2334,Z6581,Z2334,Z2334⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7425,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4792 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R (R Z5545 u93 93) u106 106) u114 114),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2634 u52 52),Z6770,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3581,(R Z7678 u46 46),Z3581,Z3581⟩⟩,⟨⟨Z970,(R (R Z4929 u15 15) u79 79),Z970,Z970⟩,⟨Z1931,(R Z6014 u46 46),Z1931,Z1931⟩,⟨(R u53 Z2808 53),(R (R Z7032 u46 46) u52 52),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3841,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z984 4),(R (R Z4934 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1957,Z6034,Z1957,Z1957⟩,⟨(R u117 Z2833 117),Z7046,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R (R Z4100 u15 15) u79 79) u114 114),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1161,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1161,Z1161⟩,⟨(R Z2161 u46 46),Z6306,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2976 121),Z7220,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4490 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1343,(R Z5274 u106 106),Z1343,Z1343⟩,⟨Z2346,(R Z6594 u52 52),Z2346,Z2346⟩,⟨Z3331,(R Z7432 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R Z621 u15 15),(R Z4798 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5552 u93 93),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2647,(R Z6777 u52 52),Z2647,Z2647⟩,⟨Z3589,(R Z7701 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2004 103),Z6114,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u128 Z2893 128),Z7070,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z219 65),Z4158,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1198,Z5087,Z1198,Z1198⟩,⟨Z2232,Z6374,Z2232,Z2232⟩,⟨(R u121 Z3037 121),Z7295,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z446,Z4647,Z446,Z446⟩,⟨(R u96 Z1432 96),(R Z5331 u93 93),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u103 Z2432 103),(R Z6666 u52 52),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3384,(R Z7457 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z660,(R Z4842 u78 78),Z660,Z660⟩,⟨Z1724,(R Z5669 u106 106),Z1724,Z1724⟩,⟨(R u53 Z2721 53),Z6830,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3670,(R Z7763 u46 46),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3996 u78 78) u93 93),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1101,Z1101⟩,⟨Z2044,Z6182,Z2044,Z2044⟩,⟨(R u57 Z2922 57),Z7118,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4258 u93 93),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1231,(R Z5156 u106 106),Z1231,Z1231⟩,⟨Z2258,Z6454,Z2258,Z2258⟩,⟨(R u128 Z3097 128),(R Z7339 u46 46),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z517,(R (R (R Z4744 u15 15) u78 78) u79 79),Z517,Z517⟩,⟨Z1506,(R (R Z5422 u91 91) u93 93),Z1506,Z1506⟩,⟨Z2484,Z6721,Z2484,Z2484⟩,⟨Z3445,Z7491,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z849 65),(R Z4884 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),Z5813,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),Z6891,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3737,(R Z7843 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1123,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1123,Z1123⟩,⟨Z2083,Z6250,Z2083,Z2083⟩,⟨(R u121 Z2941 121),(R Z7167 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4365 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1313,(R Z5214 u91 91),Z1313,Z1313⟩,⟨Z2313,(R Z6526 u52 52),Z2313,Z2313⟩,⟨(R (R Z3235 u61 61) u64 64),Z7398,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4767 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5493 u91 91),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2507,Z6748,Z2507,Z2507⟩,⟨Z3540,(R Z7601 u46 46),Z3540,Z3540⟩⟩,⟨⟨Z926,(R (R Z4912 u15 15) u79 79),Z926,Z926⟩,⟨Z1871,Z5970,Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R Z6942 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1964,Z6054,Z1964,Z1964⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7055,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4108 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1172,(R (R Z5048 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2196,Z6322,Z2196,Z2196⟩,⟨(R u57 Z3001 57),Z7252,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4563 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,Z5293,Z1352,Z1352⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z6614 u46 46),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨Z3352,(R Z7440 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4806 u78 78) u91 91),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5559 u93 93),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2660,Z6783,Z2660,Z2660⟩,⟨Z3596,(R Z7727 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2010 103),Z6130,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u128 Z2900 128),Z7075,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z243,Z4186,Z243,Z243⟩,⟨Z1209,(R Z5101 u91 91),Z1209,Z1209⟩,⟨Z2237,(R Z6394 u52 52),Z2237,Z2237⟩,⟨(R (R Z3073 u52 52) u64 64),Z7300,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z464,(R Z4692 u114 114),Z464,Z464⟩,⟨(R Z1444 u91 91),(R Z5373 u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u103 Z2441 103),Z6678,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3412,Z7463,Z3412,Z3412⟩⟩,⟨⟨Z669,(R (R Z4861 u78 78) u106 106),Z669,Z669⟩,⟨(R Z1760 u106 106),(R Z5761 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2726 53),Z6843,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3694,(R Z7787 u46 46),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4021 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1107,(R (R Z4999 u15 15) u79 79),Z1107,Z1107⟩,⟨(R Z2055 u39 39),Z6198,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R u57 Z2929 57) u61 61),Z7128,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4290 u114 114),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u57 Z1248 57),Z5165,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2268,Z6474,Z2268,Z2268⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7353,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4748 u15 15) u78 78) u79 79),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u62 Z1510 62),(R (R Z5466 u91 91) u106 106),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u128 Z2490 128),Z6733,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3472,(R Z7518 u46 46),Z3472,Z3472⟩⟩,⟨⟨Z882,(R (R Z4891 u78 78) u114 114),Z882,Z882⟩,⟨(R u4 Z1833 4),Z5834,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),Z6904,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4068 u15 15) u79 79) u93 93),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1127,(R (R Z5028 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u57 Z2093 57),Z6266,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2945 121),Z7178,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4374 u93 93),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1325,(R Z5221 u91 91),Z1325,Z1325⟩,⟨(R (R Z2320 u46 46) u61 61),Z6546,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3263,(R Z7407 u46 46),Z3263,Z3263⟩⟩,⟨⟨(R u68 Z580 68),(R Z4783 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1633 96),(R Z5505 u91 91),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6755,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3548,(R Z7639 u46 46),Z3548,Z3548⟩⟩,⟨⟨Z940,(R (R Z4920 u15 15) u79 79),Z940,Z940⟩,⟨(R u117 Z1905 117),Z5986,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2763 53),Z6977,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R (R Z4947 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1969,Z6078,Z1969,Z1969⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7059,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4118 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1179,(R (R Z5055 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2212,(R Z6336 u46 46),Z2212,Z2212⟩,⟨(R u57 Z3011 57),(R Z7261 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4590,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1398,(R Z5302 u114 114),Z1398,Z1398⟩,⟨Z2401,(R Z6638 u46 46),Z2401,Z2401⟩,⟨Z3359,Z7448,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R (R Z4817 u78 78) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R u1 Z1672 1),(R Z5568 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2697,Z6788,Z2697,Z2697⟩,⟨Z3620,(R Z7737 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,(R (R (R Z4970 u15 15) u79 79) u93 93),Z1076,Z1076⟩,⟨(R u103 Z2021 103),Z6142,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u128 Z2905 128),(R Z7080 u52 52),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z251,Z4206,Z251,Z251⟩,⟨(R u96 Z1216 96),(R Z5108 u93 93),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2241,Z6414,Z2241,Z2241⟩,⟨(R (R Z3078 u52 52) u64 64),(R Z7305 u52 52),(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4734 u15 15) u78 78) u79 79),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1459,(R Z5379 u106 106),Z1459,Z1459⟩,⟨Z2459,(R (R Z6694 u46 46) u52 52),Z2459,Z2459⟩,⟨Z3418,(R Z7470 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4865 u78 78) u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1765,(R Z5773 u106 106),Z1765,Z1765⟩,⟨(R u53 Z2732 53),(R Z6852 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3713,(R Z7806 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4032 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1114,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1114,Z1114⟩,⟨(R u103 Z2060 103),Z6214,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2933 121),(R Z7135 u52 52),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4322 u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1282 u91 91) u93 93),Z5189,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2278,(R Z6486 u52 52),Z2278,Z2278⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7360 u52 52),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4754 u78 78) u93 93),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1521 u32 32),(R Z5476 u91 91),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u128 Z2494 128),Z6737,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3493,(R Z7542 u46 46),Z3493,Z3493⟩⟩,⟨⟨Z895,(R Z4897 u78 78),Z895,Z895⟩,⟨(R u68 Z1853 68),Z5851,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),Z6919,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4085 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1134,(R (R Z5032 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u121 Z2125 121),(R Z6278 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2949 57),Z7189,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4395 u93 93),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1331,(R Z5227 u93 93),Z1331,Z1331⟩,⟨Z2328,(R Z6562 u52 52),Z2328,Z2328⟩,⟨(R u128 Z3307 128),(R Z7419 u46 46),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4789 u78 78) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1638 96),(R Z5531 u93 93),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2582 u52 52),Z6767,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3568,(R Z7665 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4925 u15 15) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1914 117),Z6002,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2805 u114 114) u126 126),(R Z7018 u46 46),(R (R Z2805 u114 114) u126 126),(R (R Z2805 u114 114) u126 126)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1018,Z1018⟩,⟨Z1973,(R Z6094 u52 52),Z1973,Z1973⟩,⟨(R Z2883 u64 64),Z7063,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),Z4126,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1186,(R Z5074 u93 93),Z1186,Z1186⟩,⟨Z2221,Z6354,Z2221,Z2221⟩,⟨(R u57 Z3015 57),(R Z7283 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4606,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1418,(R (R Z5317 u91 91) u106 106),Z1418,Z1418⟩,⟨Z2413,(R Z6658 u46 46),Z2413,Z2413⟩,⟨Z3376,Z7453,Z3376,Z3376⟩⟩,⟨⟨Z654,(R (R Z4823 u78 78) u93 93),Z654,Z654⟩,⟨Z1706,(R Z5583 u93 93),Z1706,Z1706⟩,⟨(R Z2715 u114 114),Z6819,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3642,(R Z7755 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3987 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R (R (R Z4974 u15 15) u79 79) u93 93),Z1093,Z1093⟩,⟨(R u103 Z2027 103),(R Z6154 u46 46),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2917 57),(R Z7091 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z270,Z4242,Z270,Z270⟩,⟨(R u96 Z1223 96),(R Z5148 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2247,Z6430,Z2247,Z2247⟩,⟨(R u128 Z3090 128),(R Z7328 u46 46),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z493,(R (R (R Z4739 u15 15) u78 78) u79 79),Z493,Z493⟩,⟨(R Z1472 u61 61),(R Z5397 u114 114),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6716,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3427,(R Z7479 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z823 1),(R Z4872 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z5795,Z1805,Z1805⟩,⟨(R u117 Z2738 117),Z6884,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3727,(R Z7833 u46 46),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4054 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1119,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1119,Z1119⟩,⟨Z2070,(R Z6226 u52 52),Z2070,Z2070⟩,⟨(R u121 Z2937 121),Z7158,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4342 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,Z5207,Z1302,Z1302⟩,⟨Z2293,Z6506,Z2293,Z2293⟩,⟨Z3231,(R Z7388 u46 46),Z3231,Z3231⟩⟩,⟨⟨(R u4 Z557 4),(R Z4761 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1564,(R Z5481 u91 91),Z1564,Z1564⟩,⟨Z2498,Z6742,Z2498,Z2498⟩,⟨Z3501,Z7582,Z3501,Z3501⟩⟩,⟨⟨(R Z914 u114 114),(R (R (R Z4906 u15 15) u79 79) u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u68 Z1860 68),Z5954,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6934,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4093 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1150,(R (R Z5037 u15 15) u79 79),Z1150,Z1150⟩,⟨Z2140,Z6294,Z2140,Z2140⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7193,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4418 u93 93),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1338,(R Z5234 u93 93),Z1338,Z1338⟩,⟨Z2336,Z6582,Z2336,Z2336⟩,⟨(R u128 (R Z3311 u126 126) 128),Z7427,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨Z595,(R (R Z4793 u78 78) u114 114),Z595,Z595⟩,⟨(R u96 Z1643 96),(R (R Z5547 u93 93) u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2635 u52 52),Z6772,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3582,(R Z7682 u46 46),Z3582,Z3582⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4930 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,(R Z6016 u46 46),Z1937,Z1937⟩,⟨(R u53 Z2810 53),Z7037,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30205 ok30205)
