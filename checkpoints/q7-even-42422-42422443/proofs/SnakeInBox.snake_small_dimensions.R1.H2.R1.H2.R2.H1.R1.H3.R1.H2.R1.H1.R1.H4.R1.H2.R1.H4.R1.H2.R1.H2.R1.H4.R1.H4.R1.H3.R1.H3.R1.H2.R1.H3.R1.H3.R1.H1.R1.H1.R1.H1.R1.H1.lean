import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s34476 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 96767761055776) (lf 90117)) (node (lf 127005338427555) (lf 783720898799976492) (lf 127005338427555) (lf 127005338427555)) (node (lf 62127843434513) (lf 138546787237942) (lf 62127843434513) (lf 62127843434513)) (node (lf 1859755) (lf 1022405086409916438) (lf 1859755) (lf 1859755))) (node (node (lf 1646737) (lf 3408249) (lf 11811651632) (lf 1646737)) (node (lf 26941189316623) (lf 8486484153190006341676) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798001593970114710) (lf 9150566947541339553850) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 679987) (lf 16846127196) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 102266661453829) (lf 122059750096976) (lf 12013707411)) (node (lf 31339772796951) (lf 1116988373153202222) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232909938767) (lf 136355548954736) (lf 52232909938767) (lf 52232909938767)) (node (lf 136905574121688) (lf 8560009904213916385294) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 990879889287708812) (lf 15436128358) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 13624729795) (lf 138550545711182) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 9371927891819419615318) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293463) (lf 7010483406417541988374) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1138823) (lf 3359067) (lf 120957017227296) (lf 1138823)) (node (lf 11342766245) (lf 1080962878159061036) (lf 11342766245) (lf 11342766245)) (node (lf 5704933395) (lf 1135026961187029046) (lf 5704933395) (lf 5704933395)) (node (lf 16980484269) (lf 1022431475360464928) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476885643) (lf 3408255) (lf 13288128568) (lf 11476885643)) (node (lf 105015105904783) (lf 12081020974) (lf 105015105904783) (lf 105015105904783)) (node (lf 136903762043081) (lf 14362001486) (lf 136903762043081) (lf 136903762043081)) (node (lf 1728691) (lf 84671790792716) (lf 1728691) (lf 1728691))) (node (node (lf 5838675991) (lf 131953475846151) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 9150566940944269787182) (lf 1531963) (lf 1531963)) (node (lf 139652943790294) (lf 1135024762163740750) (lf 139652943790294) (lf 139652943790294)) (node (lf 114852565098911132447113276) (lf 9529950222) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4228079639) (lf 125351037091847) (lf 4228079639) (lf 4228079639)) (node (lf 98531217821732469624815622) (lf 1035947773143072858) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 9150612001129799385178) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522861) (lf 990874387568099350) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1220741) (lf 3457381) (lf 114360215797796) (lf 1220741)) (node (lf 3959775243) (lf 9150422824656682041388) (lf 3959775243) (lf 3959775243)) (node (lf 51132995510293) (lf 12482936890) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040911023) (lf 15235072038) (lf 16040911023) (lf 16040911023))) (node (node (lf 783705509597364358) (lf 963864887317676076) (lf 999917870841004092) (lf 783705509597364358)) (node (lf 132503030849709) (lf 95663954509870) (lf 132503030849709) (lf 132503030849709)) (node (lf 104576584825608357357895706) (lf 16912449620) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023543) (lf 118756651761676) (lf 2023543) (lf 2023543))) (node (node (lf 3825410069) (lf 136348368306230) (lf 3825410069) (lf 3825410069)) (node (lf 173726931304492) (lf 12080283702) (lf 173726931304492) (lf 173726931304492)) (node (lf 827491) (lf 1135039055815114830) (lf 827491) (lf 827491)) (node (lf 1148555360443547838) (lf 127552879132686) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1297089471455625232) (lf 136347495596039) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973352521) (lf 1135033562015170662) (lf 5973352521) (lf 5973352521)) (node (lf 136904835899593) (lf 1144046255204073568) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211577) (lf 8560289131788860375062) (lf 3211577) (lf 3211577)))) (node (node (node (lf 335889) (lf 3285391) (lf 7674701309857208188966) (lf 335889)) (node (lf 59927477723173) (lf 1035922479140945964) (lf 59927477723173) (lf 59927477723173)) (node (lf 135804653084887) (lf 1116994970222968890) (lf 135804653084887) (lf 135804653084887)) (node (lf 132506789224625) (lf 16845881406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805715087) (lf 11678031918) (lf 127556100358206) (lf 10805715087)) (node (lf 12550840499) (lf 9371783754641110941742) (lf 12550840499) (lf 12550840499)) (node (lf 68725987057755) (lf 139652607492186) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577781975) (lf 82472901722126) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 1105998) (lf 14698111115) (lf 14698111115)) (node (lf 17114325167) (lf 1135009372759359546) (lf 17114325167) (lf 17114325167)) (node (lf 128108474179749) (lf 138546787385428) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195149) (lf 114359142055956) (lf 3195149) (lf 3195149))) (node (node (lf 125906229436579) (lf 1035953267681312868) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107521035) (lf 14630469686) (lf 6107521035) (lf 6107521035)) (node (lf 909387) (lf 15234859020) (lf 909387) (lf 909387)) (node (lf 3178821) (lf 7674701303260138422298) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548871) (lf 3490133) (lf 999887084515196960) (lf 548871)) (node (lf 1035923583082487942) (lf 9150368781461153497132) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12396716465226540187664) (lf 131948912214070) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1941613) (lf 10067140630) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793767374980) (lf 3506553) (lf 114361021104176) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 1026915279752134700) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332287348809) (lf 1080966172667281466) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007267) (lf 15571116136) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 1474693) (lf 122060286967896) (lf 14161207443)) (node (lf 34638307680295) (lf 95663954755630) (lf 34638307680295) (lf 34638307680295)) (node (lf 6376087631) (lf 139654620758136) (lf 6376087631) (lf 6376087631)) (node (lf 1007707) (lf 738668408241160206) (lf 1007707) (lf 1007707))) (node (node (lf 120957017686156) (lf 16644104312) (lf 120957017686156) (lf 120957017686156)) (node (lf 55531042054213) (lf 125356405981268) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 1135024762163822678) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178785) (lf 8191075027137100775446) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3490139) (lf 747687702123823140) (lf 1204363)) (node (lf 15637749925) (lf 11543167020) (lf 15637749925) (lf 15637749925)) (node (lf 14698602707) (lf 138546787385398) (lf 14698602707) (lf 14698602707)) (node (lf 7584211023) (lf 1044959918857977888) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 14496235576) (lf 9887652990688889487364)) (node (lf 8781505959783715651750) (lf 98967724228654) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136354006220952) (lf 15435874382) (lf 136354006220952) (lf 136354006220952)) (node (lf 8121131109) (lf 90169349013516) (lf 8121131109) (lf 8121131109))) (node (node (lf 118207768879251) (lf 139650057412734) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550665754) (lf 1135002771931267118) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690018385) (lf 1035947767908483150) (lf 53332690018385) (lf 53332690018385)) (node (lf 139105000063196) (lf 8191210130727875624974) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 6375858203) (lf 136347495546887) (lf 6375858203) (lf 6375858203)) (node (lf 963880284776317062) (lf 1144034164200161370) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807751456828358694338600) (lf 9298194960918998990938) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457327) (lf 7969849206241004863510) (lf 3457327) (lf 3457327)))) (node (node (node (lf 122887) (lf 3424615) (lf 792724797640802342) (lf 122887)) (node (lf 11745452195) (lf 11543412780) (lf 11745452195) (lf 11745452195)) (node (lf 102762974726248130400518164) (lf 125356808634426) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129454063665) (lf 16845766704) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 1035922481355735084) (lf 14898937916) (lf 1187857)) (node (lf 11879686313) (lf 1116988373153005614) (lf 11879686313) (lf 11879686313)) (node (lf 122610379350219) (lf 125358687682646) (lf 122610379350219) (lf 122610379350219)) (node (lf 8121147447) (lf 5903624714399380570126) (lf 8121147447) (lf 8121147447))) (node (node (lf 5973155865) (lf 138547525812278) (lf 5973155865) (lf 5973155865)) (node (lf 34638576148527) (lf 126455917625398) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892579) (lf 1026938369496236116) (lf 1892579) (lf 1892579)) (node (lf 3227907) (lf 8191075026037589147668) (lf 3227907) (lf 3227907))) (node (node (lf 2617548835) (lf 1135024762902249558) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 1144052855897833596) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579048063176) (lf 9298276037806919712880) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359035) (lf 7231844337501482516506) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598057) (lf 3457393) (lf 8117504232420335550502) (lf 598057)) (node (lf 95119232770189) (lf 94564443127852) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976631495) (lf 1026922976333430842) (lf 122609976631495) (lf 122609976631495)) (node (lf 1085498367919390896) (lf 13288366150) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879456909) (lf 981880382318559239) (lf 114362363281476) (lf 11879456909)) (node (lf 12550824083) (lf 119858445107246) (lf 12550824083) (lf 12550824083)) (node (lf 16913244378) (lf 16643981408) (lf 16913244378) (lf 16913244378)) (node (lf 13872496543863466164312) (lf 7674539167076483022862) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 981886983751221386) (lf 1106004) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12752126112) (lf 14362771542) (lf 12752126112) (lf 12752126112)) (node (lf 9003056068993060733092) (lf 1117018059967332436) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326221) (lf 122055723565076) (lf 3326221) (lf 3326221))) (node (node (lf 8412490009117514285188) (lf 1117019160485757030) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535523139599) (lf 16107044918) (lf 44535523139599) (lf 44535523139599)) (node (lf 614443) (lf 1022405085873045518) (lf 614443) (lf 614443)) (node (lf 3342661) (lf 114359544709146) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3473751) (lf 104464342564896) (lf 286739)) (node (lf 3288670247) (lf 12081004588) (lf 3288670247) (lf 3288670247)) (node (lf 131955422724240) (lf 1080981565829988406) (lf 131955422724240) (lf 131955422724240)) (node (lf 8389501029) (lf 1022438072027676698) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812062219) (lf 3391869) (lf 122057602613296) (lf 1812062219)) (node (lf 105015240155307) (lf 1135001672419639340) (lf 105015240155307) (lf 105015240155307)) (node (lf 53332287332377) (lf 9150611983537613340730) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023651) (lf 639588116927201292) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 12080283655) (lf 127558247841886) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 8043744282121173909550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523604055) (lf 6443139150) (lf 8523604055) (lf 8523604055)) (node (lf 2056411) (lf 91268994875406) (lf 2056411) (lf 2056411))) (node (node (lf 6375612443) (lf 16912539772) (lf 6375612443) (lf 6375612443)) (node (lf 11953940565910847266820) (lf 138550545711188) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 57731273498665) (lf 9372081014206750490710) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195173) (lf 90170020102166) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3408225) (lf 96768029491236) (lf 1597587)) (node (lf 3154485291) (lf 94564442882092) (lf 3154485291) (lf 3154485291)) (node (lf 14698569875) (lf 1144039658134208566) (lf 14698569875) (lf 14698569875)) (node (lf 7449927727) (lf 1022431475628900388) (lf 7449927727) (lf 7449927727))) (node (node (lf 11611021453) (lf 98967590314028) (lf 15570108472) (lf 11611021453)) (node (lf 8781505959233624260750) (lf 1135006073821823022) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 17046683726) (lf 1794139) (lf 1794139)) (node (lf 7852564565) (lf 8191147079233580695564) (lf 7852564565) (lf 7852564565))) (node (node (lf 117657945956486) (lf 9060335670) (lf 117657945956486) (lf 117657945956486)) (node (lf 105015911276715) (lf 9298194936729743179822) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332555800609) (lf 1144034160575987790) (lf 53332555800609) (lf 53332555800609)) (node (lf 14093884496544902398014) (lf 8117504219226196017166) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375858191) (lf 139647037456462) (lf 6375858191) (lf 6375858191)) (node (lf 1646665) (lf 138550545711200) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 9372081016405773746266) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244337) (lf 108861718052886) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1171591) (lf 3178857) (lf 96768163708966) (lf 1171591)) (node (lf 12550758539) (lf 125355869110316) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215151174) (lf 138550948364346) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510795824) (lf 2056248) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435957263) (lf 98967724531758) (lf 7969930293024530235454) (lf 5435957263)) (node (lf 16174686377) (lf 837765193840148526) (lf 16174686377) (lf 16174686377)) (node (lf 122610245001371) (lf 138552827412566) (lf 122610245001371) (lf 122610245001371)) (node (lf 7986798679) (lf 7010438366023221690382) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 102263641718842) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705583) (lf 12483723322) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 1026940568519524436) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 91269397528596) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 1135026961925505114) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 963872580610506806) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579047833768) (lf 1022401787203895308) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506491) (lf 8560009910810986151962) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253511) (lf 3359091) (lf 8191345251910836518950) (lf 1253511)) (node (lf 130303739076749) (lf 1144008871808499756) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976533143) (lf 1144016568389894202) (lf 122609976533143) (lf 122609976533143)) (node (lf 958563) (lf 1022439175163199568) (lf 958563) (lf 958563))) (node (node (lf 14027202705) (lf 1035923580867362862) (lf 114362497499206) (lf 14027202705)) (node (lf 99517749035156) (lf 136351119769646) (lf 99517749035156) (lf 99517749035156)) (node (lf 69825498701915) (lf 131956697071716) (lf 69825498701915) (lf 69825498701915)) (node (lf 13872496542763149099064) (lf 84671925010446) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10403094669) (lf 14362402902) (lf 10403094669) (lf 10403094669)) (node (lf 12752126112) (lf 15436513382) (lf 12752126112) (lf 12752126112)) (node (lf 108203214782563847118798918) (lf 1135039055815114836) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227925) (lf 7231817313704694988822) (lf 3227925) (lf 3227925))) (node (node (lf 1368103) (lf 1144046255808168048) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 5637783606) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056429) (lf 1130525561790906382) (lf 2056429) (lf 2056429)) (node (lf 3260743) (lf 8560289133987883630618) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 8191291205416773091360) (lf 1138821)) (node (lf 3825541157) (lf 981883686356729900) (lf 3825541157) (lf 3825541157)) (node (lf 1728595) (lf 119853210615862) (lf 1728595) (lf 1728595)) (node (lf 16980517101) (lf 16845586458) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624254603) (lf 3506557) (lf 491576) (lf 13624254603)) (node (lf 131403519221927) (lf 9298276000423524368428) (lf 131403519221927) (lf 131403519221927)) (node (lf 103971162662587912732344344) (lf 9372026955618059157562) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056403) (lf 6051207673089068548108) (lf 2056403) (lf 2056403))) (node (node (lf 12147925139) (lf 125356405981191) (lf 12147925139) (lf 12147925139)) (node (lf 1405154423445192728) (lf 981880382721572910) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14967062742) (lf 138546787287118) (lf 14967062742) (lf 14967062742)) (node (lf 14020088513050675347548) (lf 990869989521555470) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4228128783) (lf 17046757502) (lf 4228128783) (lf 4228128783)) (node (lf 125357748953220) (lf 1080981570393604182) (lf 125357748953220) (lf 125357748953220)) (node (lf 66528037642341) (lf 1135026961187078234) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162407) (lf 8191147084731138834454) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3514795) (lf 11006345252) (lf 172037)) (node (lf 3154468899) (lf 837764093925867564) (lf 3154468899) (lf 3154468899)) (node (lf 51132995625029) (lf 1135043453861691446) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175194343) (lf 1022425978204897318) (lf 16175194343) (lf 16175194343))) (node (node (lf 43433863553039) (lf 11543085063) (lf 999906875724562492) (lf 43433863553039)) (node (lf 11216124826914795094032) (lf 95662746550318) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232909840411) (lf 15301640276) (lf 52232909840411) (lf 52232909840411)) (node (lf 16980549861) (lf 999876089398919180) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797335) (lf 9060483126) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998013082) (lf 9372080992216517935150) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12986944728738600517664) (lf 138546787385422) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 140204310257855) (lf 8191345238716696985614) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10551960982613441822734) (lf 9060483156) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 7047028807) (lf 1117018063994028132) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 1144039658134208608) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424567) (lf 114359276273686) (lf 3424567) (lf 3424567)))) (node (node (node (lf 139271) (lf 3359083) (lf 11140530214) (lf 139271)) (node (lf 33538393350181) (lf 139649520484396) (lf 33538393350181) (lf 33538393350181)) (node (lf 122610110882003) (lf 981886979388588090) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507191877809) (lf 972881979761164350) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288604689) (lf 95661135872007) (lf 8560262132181328658494) (lf 3288604689)) (node (lf 3959873587) (lf 8412553062806469427246) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 126458467762266) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16712130791) (lf 7969669057857863204878) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107389979) (lf 1080966174210916410) (lf 6107389979) (lf 6107389979)) (node (lf 8523341879) (lf 981886985428484154) (lf 8523341879) (lf 8523341879)) (node (lf 130307766132933) (lf 1144034160575987796) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227913) (lf 9932603412) (lf 3227913) (lf 3227913))) (node (node (lf 10773096719422698307588) (lf 131950321729632) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638143177) (lf 1144016568389681206) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 1022421578413490188) (lf 893003) (lf 893003)) (node (lf 3277117) (lf 96767358402586) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1253509) (lf 3506547) (lf 999895880608186416) (lf 1253509)) (node (lf 1062946280693907596) (lf 8855401020266358947884) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8191327264458147414166) (lf 9298122885732774887482) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974931) (lf 14496325720) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 1135002772669693998) (lf 127556637229126) (lf 1812127763)) (node (lf 1098977826827436180) (lf 981880382318821422) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510338135) (lf 131956831289446) (lf 6510338135) (lf 6510338135)) (node (lf 136905708437736) (lf 7231844330904412749838) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14832378005) (lf 15301640197) (lf 14832378005) (lf 14832378005)) (node (lf 5570601027) (lf 17047126142) (lf 5570601027) (lf 5570601027)) (node (lf 131407277777063) (lf 8412697199984778100822) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162391) (lf 8191048005539336503318) (lf 3162391) (lf 3162391))) (node (node (lf 88859811084653856798556166) (lf 810743601981407276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644899552838074382) (lf 125351037091894) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056431) (lf 1044959918052671508) (lf 2056431) (lf 2056431)) (node (lf 3490127) (lf 90170691190816) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 999887084515164192) (lf 548869)) (node (lf 783718705347707014) (lf 8043564137036567134252) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 62128917192777) (lf 117653516222518) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056363) (lf 972859989528608790) (lf 2056363) (lf 2056363))) (node (node (lf 1384601) (lf 3424633) (lf 104465416306736) (lf 1384601)) (node (lf 25841409253391) (lf 8855419034664868462636) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777753) (lf 9298140900131284402234) (lf 1777753) (lf 1777753)) (node (lf 111830139851395718072385586) (lf 14898978910) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161191059) (lf 102266662068282) (lf 127557308317776) (lf 14161191059)) (node (lf 34638441930791) (lf 1135002771931119662) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825364451415) (lf 138554572243056) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056315) (lf 87970459942926) (lf 2056315) (lf 2056315))) (node (node (lf 120957017735316) (lf 16107233392) (lf 120957017735316) (lf 120957017735316)) (node (lf 14161600707) (lf 139650057355342) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 1026938369496318038) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408159) (lf 7231844335302459260950) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1204359) (lf 3391835) (lf 8560289137286418513952) (lf 1204359)) (node (lf 11879653543) (lf 1116991675178090540) (lf 11879653543) (lf 11879653543)) (node (lf 6107619411) (lf 125351037239350) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 1022435873407041568) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3441023) (lf 990906273405468728) (lf 13624369291)) (node (lf 105015105872015) (lf 98967724081198) (lf 105015105872015) (lf 105015105872015)) (node (lf 136903762043033) (lf 14630469710) (lf 136903762043033) (lf 136903762043033)) (node (lf 9224480056518695862450) (lf 87970325725196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 47832447000599) (lf 136351522422791) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638710399027) (lf 9298140893534214635566) (lf 34638710399027) (lf 34638710399027)) (node (lf 53332690051161) (lf 1144031961552699470) (lf 53332690051161) (lf 53332690051161)) (node (lf 1139548161054703836) (lf 7674701296663068655630) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6375563287) (lf 125353386082382) (lf 6375563287) (lf 6375563287)) (node (lf 118210990497987) (lf 1080983769416859738) (lf 118210990497987) (lf 118210990497987)) (node (lf 66528037642313) (lf 9371972930014716657754) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 999881586957058070) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1351813) (lf 3506533) (lf 118758262374436) (lf 1351813)) (node (lf 11745468587) (lf 9297996777246626889772) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726248130400632900) (lf 117660227125306) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718383) (lf 16845684774) (lf 17114718383) (lf 17114718383))) (node (node (lf 79174434898054) (lf 1026915279751708677) (lf 14496235580) (lf 79174434898054)) (node (lf 11879702697) (lf 1026916379263418414) (lf 11879702697) (lf 11879702697)) (node (lf 104576584816600607743361050) (lf 17046683732) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523817079) (lf 8191345237617185357836) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893717) (lf 136348502523958) (lf 5972893717) (lf 5972893717)) (node (lf 173731159187514) (lf 117659824472118) (lf 173731159187514) (lf 173731159187514)) (node (lf 843875) (lf 1135043453861691470) (lf 843875) (lf 843875)) (node (lf 1148555359906676926) (lf 82473304375316) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1319065) (lf 138547525812308) (lf 1319065) (lf 1319065)) (node (lf 7047094345) (lf 1117024661063794800) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899561) (lf 1144052852273938528) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227961) (lf 122055857782806) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598033) (lf 3375473) (lf 7969849215037097885734) (lf 598033)) (node (lf 90673421238059478307651620) (lf 1135001672419491884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122610110881943) (lf 1135009369000886330) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919587536) (lf 15235317828) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11879456911) (lf 11678048302) (lf 108864805060676) (lf 11879456911)) (node (lf 12148170915) (lf 11677581358) (lf 12148170915) (lf 12148170915)) (node (lf 68725718605909) (lf 15301640288) (lf 68725718605909) (lf 68725718605909)) (node (lf 2039929) (lf 5903651735997144842254) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 688133) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866543) (lf 1144016572014116922) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229124) (lf 139646433230932) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244301) (lf 118757188632596) (lf 3244301) (lf 3244301))) (node (node (lf 99517413531813) (lf 1117018059967332359) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698504387) (lf 786486) (lf 14698504387) (lf 14698504387)) (node (lf 909355) (lf 16845471756) (lf 909355) (lf 909355)) (node (lf 3195205) (lf 7969849208440028119066) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 10737909792) (lf 155659)) (node (lf 1035923583015338118) (lf 9297942734051098345516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396716473473078722576) (lf 136347495596086) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584194661) (lf 15234940950) (lf 7584194661) (lf 7584194661))) (node (node (lf 1138699) (lf 3187075) (lf 118759067680816) (lf 1138699)) (node (lf 91277957943850287122137102) (lf 1035922479141093420) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 66526963769431) (lf 1135009369001033786) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007251) (lf 6051171644292049518604) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 1474567) (lf 127557845188696) (lf 12013756563)) (node (lf 34638307680279) (lf 1080959575597416494) (lf 34638307680279) (lf 34638307680279)) (node (lf 8523604059) (lf 139654889193596) (lf 8523604059) (lf 8523604059)) (node (lf 1007675) (lf 90169483231246) (lf 1007675) (lf 1007675))) (node (node (lf 2214813719) (lf 16912449541) (lf 2214813719) (lf 2214813719)) (node (lf 11953868501719538221060) (lf 126455917625428) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1908841) (lf 1144031961552781398) (lf 1908841) (lf 1908841)) (node (lf 3211553) (lf 8560009908611962896406) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3539291) (lf 7010510435711887654948) (lf 1335435)) (node (lf 15637815465) (lf 94563234922540) (lf 15637815465) (lf 15637815465)) (node (lf 14430134467) (lf 139646433230902) (lf 14430134467) (lf 14430134467)) (node (lf 7584210991) (lf 10738229280) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206973497100812292) (lf 9060139013) (lf 999920069864292408) (lf 1206973497100812292)) (node (lf 8781442908838841073806) (lf 1026919682764734510) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1117012018962432152) (lf 16107044942) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121131093) (lf 7010510422517748121612) (lf 8121131093) (lf 8121131093))) (node (node (lf 83573018345606) (lf 102263641554998) (lf 83573018345606) (lf 83573018345606)) (node (lf 94905178124558541550600218) (lf 8486529190285791756334) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690018337) (lf 1080983764853276750) (lf 53332690018337) (lf 53332690018337)) (node (lf 2089087) (lf 104463134605326) (lf 2089087) (lf 2089087))) (node (node (lf 4228046863) (lf 136348502523982) (lf 4228046863) (lf 4228046863)) (node (lf 1035937878814244998) (lf 125356405981280) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807751488355205353373736) (lf 9298239996915272777818) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506479) (lf 8191210135125922136086) (lf 3506479) (lf 3506479)))) (node (node (node (lf 188423) (lf 3457383) (lf 7010555472807673069606) (lf 188423)) (node (lf 12550791339) (lf 117659287601196) (lf 12550791339) (lf 12550791339)) (node (lf 1761367) (lf 126456320278586) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992464) (lf 138003608223800) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1140973581) (lf 1080958477629521964) (lf 15570108476) (lf 1140973581)) (node (lf 11879686289) (lf 1135002771930923054) (lf 11879686289) (lf 11879686289)) (node (lf 122610379350171) (lf 126458199326806) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800679) (lf 81373390077966) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 139647037456438) (lf 10268893333) (lf 10268893333)) (node (lf 4228341815) (lf 136351522422838) (lf 4228341815) (lf 4228341815)) (node (lf 1859779) (lf 1080981565829988436) (lf 1859779) (lf 1859779)) (node (lf 3416479) (lf 87970862596116) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 119855827910746) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 12482723894) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063144) (lf 9372081032898448162936) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391803) (lf 7674566195271317061658) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605869320014184452) (lf 3482023) (lf 8191291208715307974694) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 1080958476085788716) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631447) (lf 1080966172667183162) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367650955440) (lf 15235334214) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14026940557) (lf 981880385338818606) (lf 8560262135479863541828) (lf 14026940557)) (node (lf 837768498751226002) (lf 11677728814) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1826911) (lf 16912449632) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164280) (lf 7969687072256372719630) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805797013) (lf 14362001413) (lf 10805797013) (lf 10805797013)) (node (lf 1556656) (lf 14631207002) (lf 1556656) (lf 1556656)) (node (lf 9003074083391570215076) (lf 1080990361923141716) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162383) (lf 127553281785876) (lf 3162383) (lf 3162383))) (node (node (lf 8412526037914533249156) (lf 1135033558995271782) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 52232238784583) (lf 16643981366) (lf 52232238784583) (lf 52232238784583)) (node (lf 109412288176133264657432618) (lf 1022413881966198798) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3162439) (lf 118757591285786) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3490135) (lf 8191237162221244547104) (lf 548883)) (node (lf 3825541159) (lf 98967589863468) (lf 3825541159) (lf 3825541159)) (node (lf 16107839632) (lf 1117010363385823286) (lf 16107839632) (lf 16107839632)) (node (lf 7315693613) (lf 1130525562596212762) (lf 7315693613) (lf 7315693613))) (node (node (lf 9597722763) (lf 3416479) (lf 127555160834096) (lf 9597722763)) (node (lf 97318524510351) (lf 1144008871808598060) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526426865737) (lf 9298185936127558189114) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023635) (lf 78074720927756) (lf 2023635) (lf 2023635))) (node (node (lf 1243006692703223812) (lf 12080685152) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93696104730988573316399126) (lf 963865984212058158) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523604047) (lf 126450682986574) (lf 8523604047) (lf 8523604047)) (node (lf 2056379) (lf 792711603769704462) (lf 2056379) (lf 2056379))) (node (node (lf 2214780943) (lf 17046683653) (lf 2214780943) (lf 2214780943)) (node (lf 109964384813188) (lf 139650057355348) (lf 109964384813188) (lf 109964384813188)) (node (lf 66528037642343) (lf 1026940568519573594) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227941) (lf 7674593214670058078230) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3440993) (lf 11006312484) (lf 1597603)) (node (lf 3020251171) (lf 1135001672419295276) (lf 3020251171) (lf 3020251171)) (node (lf 981902380672499858) (lf 1117019159478976566) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523735119) (lf 1044959919126413348) (lf 8523735119) (lf 8523735119))) (node (node (lf 774698310208405636) (lf 94567060127788) (lf 882809985133166652) (lf 774698310208405636)) (node (lf 1450033) (lf 1144013273076580398) (lf 1450033) (lf 1450033)) (node (lf 52233044189211) (lf 14362001492) (lf 52233044189211) (lf 52233044189211)) (node (lf 16980582645) (lf 96766418878476) (lf 16980582645) (lf 16980582645))) (node (node (lf 117657878806662) (lf 9060384822) (lf 117657878806662) (lf 117657878806662)) (node (lf 105015911211163) (lf 9298239972726016966702) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555735073) (lf 126450683084878) (lf 53332555735073) (lf 53332555735073)) (node (lf 14093884496544365527102) (lf 8191291195521168441358) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613844508694) (lf 119852807913477) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 4899528773) (lf 139650057355360) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803303) (lf 1035953265466703968) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260721) (lf 7969930271034297679894) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3228009) (lf 936839987327336486) (lf 1237127)) (node (lf 6862972516324592599178) (lf 131952938975276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103367511432038939215151126) (lf 139650460008506) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488242360368) (lf 124809065988156) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214731789) (lf 98967723819015) (lf 114361960628286) (lf 2214731789)) (node (lf 16174686353) (lf 7896044228741662457902) (lf 16174686353) (lf 16174686353)) (node (lf 9224371956933029675210) (lf 139652339056726) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986798647) (lf 7231799294908138962958) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877013) (lf 963872583899070522) (lf 14563877013) (lf 14563877013)) (node (lf 8523341883) (lf 102266661617722) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 1035947767908483156) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3383707) (lf 8191147083631627206676) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 125351037239303) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 102261024309302) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052578913616040) (lf 1022407284762116108) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522875) (lf 87971265249306) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384583) (lf 3391859) (lf 120957419880486) (lf 1384583)) (node (lf 792728653582860428) (lf 8043744281021662281772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804653068439) (lf 963872581281824826) (lf 135804653068439) (lf 135804653068439)) (node (lf 958547) (lf 15235416144) (lf 958547) (lf 958547))) (node (node (lf 1204243) (lf 1080959577141149742) (lf 118760544075846) (lf 1204243)) (node (lf 134152566751396) (lf 138550143057966) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510338139) (lf 136354743648356) (lf 6510338139) (lf 6510338139)) (node (lf 136905775456473) (lf 6125039686479826386958) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14832328853) (lf 14630821978) (lf 14832328853) (lf 14832328853)) (node (lf 1441952) (lf 16107602032) (lf 1441952) (lf 1441952)) (node (lf 108203214782563847118798886) (lf 1135043453861691476) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277077) (lf 7674539171474529533974) (lf 3277077) (lf 3277077))) (node (node (lf 30239724216359) (lf 1135043454599921784) (lf 30239724216359) (lf 30239724216359)) (node (lf 52232104501263) (lf 117653516173366) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941707) (lf 15234875406) (lf 1941707) (lf 1941707)) (node (lf 3342663) (lf 122056126218266) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 114359947362336) (lf 1204357)) (node (lf 3825606697) (lf 98967590010924) (lf 3825606697) (lf 3825606697)) (node (lf 5839167571) (lf 1026940568519524406) (lf 5839167571) (lf 5839167571)) (node (lf 16175177901) (lf 1022407286104293408) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403045515) (lf 3539325) (lf 936853181466918968) (lf 10403045515)) (node (lf 105015240155279) (lf 9372062976718496792620) (lf 105015240155279) (lf 105015240155279)) (node (lf 103972048106303450790821912) (lf 9298276008120105762874) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056371) (lf 6124994649384040972300) (lf 2056371) (lf 2056371))) (node (node (lf 12147957909) (lf 125356406268004) (lf 12147957909) (lf 12147957909)) (node (lf 1405189058262908952) (lf 8412697177994545545262) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 139652943790294) (lf 981902372551442510) (lf 139652943790294) (lf 139652943790294)) (node (lf 14020088513050675347516) (lf 9529917454) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6375612431) (lf 117656804573262) (lf 6375612431) (lf 6375612431)) (node (lf 1630279) (lf 1135024765922148438) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 1144034160576036954) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227943) (lf 96767089967126) (lf 3227943) (lf 3227943)))) (node (node (node (lf 303109) (lf 3375461) (lf 104464611000356) (lf 303109)) (node (lf 3959808043) (lf 837764094328520748) (lf 3959808043) (lf 3959808043)) (node (lf 51133264076869) (lf 1144050653250650166) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114734831) (lf 1022431475763118118) (lf 17114734831) (lf 17114734831))) (node (node (lf 5301985295) (lf 11543830572) (lf 13153894460) (lf 5301985295)) (node (lf 11216124826914660876304) (lf 95663149203502) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 50033349713947) (lf 15435874388) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980549813) (lf 9395732492) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410071) (lf 125353386082358) (lf 3825410071) (lf 3825410071)) (node (lf 1126002723126591642) (lf 102266661453878) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738600452128) (lf 139646433230926) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 140203773386943) (lf 120955809267726) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1318945) (lf 125351037140999) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 1135032462503542884) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803301) (lf 1080990361923141728) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473719) (lf 118757322850326) (lf 3473719) (lf 3473719)))) (node (node (node (lf 204807) (lf 3391851) (lf 855775192826740774) (lf 204807)) (node (lf 26941055082509) (lf 94563637772332) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441748167) (lf 102261024473146) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856721) (lf 990896378270679102) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5436088337) (lf 95666571755566) (lf 118760007204926) (lf 5436088337)) (node (lf 3691405347) (lf 8855274920576303972398) (lf 3691405347) (lf 3691405347)) (node (lf 9224371956382669815962) (lf 131956025983066) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130775) (lf 8117243010447808053262) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 1116994971229945914) (lf 12550627475) (lf 12550627475)) (node (lf 8523341871) (lf 102266661765178) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132901) (lf 126450683084884) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260681) (lf 104463537258516) (lf 3260681) (lf 3260681))) (node (node (lf 10773348921001831055364) (lf 131950455947360) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663051) (lf 639030) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 1022425976460066828) (lf 892971) (lf 892971)) (node (lf 3309885) (lf 10335223834) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1384581) (lf 3539315) (lf 1044931877552980016) (lf 1384581)) (node (lf 1062944631225090188) (lf 9150548925446248644652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571222) (lf 9371909862027747311674) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974899) (lf 15235481688) (lf 974899) (lf 974899))) (node (node (lf 5570256915) (lf 1144009971924451374) (lf 8560262142076933308496) (lf 5570256915)) (node (lf 134152566636692) (lf 1026916379263615022) (lf 134152566636692) (lf 134152566636692)) (node (lf 69825498701903) (lf 136354877866086) (lf 69825498701903) (lf 69825498701903)) (node (lf 136905708437720) (lf 7674566188674247294990) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14832377997) (lf 15301640199) (lf 14832377997) (lf 14832377997)) (node (lf 13356277955) (lf 119858847760462) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 8855419057754612645974) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211543) (lf 8559982887014198624278) (lf 3211543) (lf 3211543))) (node (node (lf 88859811120682653817520134) (lf 783720896786710572) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 126450682937398) (lf 1712209) (lf 1712209)) (node (lf 1958091) (lf 15234924564) (lf 1958091) (lf 1958091)) (node (lf 3211601) (lf 7010510433512864399392) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 10737877024) (lf 90119)) (node (lf 8486285992611741450374) (lf 783720899605282860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192721) (lf 119852807913526) (lf 62128917192721) (lf 62128917192721)) (node (lf 1663147) (lf 1022438071759241238) (lf 1663147) (lf 1663147))) (node (node (lf 1646745) (lf 3449251) (lf 107763951239216) (lf 1646745)) (node (lf 34637770711055) (lf 9150566939844758159404) (lf 34637770711055) (lf 34637770711055)) (node (lf 53332287348821) (lf 1026922976333529146) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023669) (lf 15235530846) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 102266661453831) (lf 8191345279398627213400) (lf 10403111059)) (node (lf 34638441930775) (lf 963865983540953134) (lf 34638441930775) (lf 34638441930775)) (node (lf 6376087639) (lf 139654083887216) (lf 6376087639) (lf 6376087639)) (node (lf 1024123) (lf 6125057700878335901710) (lf 1024123) (lf 1024123))) (node (node (lf 120957017735308) (lf 16643981317) (lf 120957017735308) (lf 120957017735308)) (node (lf 8338874188302428700867) (lf 119858847760468) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8781695141208057757862) (lf 1035945568885276758) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490079) (lf 7674566193072293806102) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335431) (lf 3440987) (lf 122056528871456) (lf 1335431)) (node (lf 15637749927) (lf 1135006073687605292) (lf 15637749927) (lf 15637749927)) (node (lf 6107586627) (lf 131948912312374) (lf 6107586627) (lf 6107586627)) (node (lf 7584211047) (lf 1022439171941974048) (lf 7584211047) (lf 7584211047))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 999913472794427448) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 98967724130350) (lf 131404458745999) (lf 131404458745999)) (node (lf 136354006221000) (lf 786510) (lf 136354006221000) (lf 136354006221000)) (node (lf 2007157) (lf 6125057699778824273932) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 138550545711111) (lf 5838921751) (lf 5838921751)) (node (lf 34638710399003) (lf 1035923578652721198) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690051153) (lf 119853210615886) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105000128748) (lf 7969849201842958352398) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 4228079631) (lf 126452897726542) (lf 4228079631) (lf 4228079631)) (node (lf 127008023060679) (lf 1117012566435889242) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 8855473103149164445786) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408175) (lf 10066821142) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1613957) (lf 3359079) (lf 122056797306916) (lf 1613957)) (node (lf 11611234467) (lf 9371783753541599313964) (lf 11611234467) (lf 11611234467)) (node (lf 102762089264516544363790356) (lf 119859250413626) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144046262788341934) (lf 1130525564072607792) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95667176464518) (lf 1026915282100977708) (lf 999920069864292412) (lf 95667176464518)) (node (lf 11879702673) (lf 1035923578652377134) (lf 11879702673) (lf 11879702673)) (node (lf 104576584825607806998102042) (lf 119861129461846) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147495) (lf 122055186694156) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825475609) (lf 138546787041285) (lf 3825475609) (lf 3825475609)) (node (lf 173731159187500) (lf 119858847760438) (lf 173731159187500) (lf 173731159187500)) (node (lf 811075) (lf 1144052852273938510) (lf 811075) (lf 811075)) (node (lf 9408965512754617893054) (lf 84672327663636) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1319057) (lf 1026938369496236039) (lf 1319057) (lf 1319057)) (node (lf 7047159881) (lf 1135039059573309552) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803273) (lf 9371981942711529554020) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277113) (lf 127553416003606) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335897) (lf 3408241) (lf 104464745218086) (lf 335897)) (node (lf 97318390292645) (lf 963864884029325356) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311441649815) (lf 963872580610719802) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587504) (lf 1022438074980466758) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14026940559) (lf 95666571952174) (lf 7969930296323065118788) (lf 14026940559)) (node (lf 12148170899) (lf 11677630510) (lf 12148170899) (lf 12148170899)) (node (lf 68725987057749) (lf 15435874400) (lf 68725987057749) (lf 68725987057749)) (node (lf 66528305946681) (lf 7010456380421731205134) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 120409073868947) (lf 1089620) (lf 120409073868947) (lf 120409073868947)) (node (lf 139650796044462) (lf 1474638) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074085041039229092) (lf 1035953265466703956) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260685) (lf 8191345242015231868948) (lf 3260685) (lf 3260685))) (node (node (lf 125906229502117) (lf 1135032459483644004) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698504331) (lf 15301640246) (lf 14698504331) (lf 14698504331)) (node (lf 811083) (lf 1022399588314824718) (lf 811083) (lf 811083)) (node (lf 3227973) (lf 8191210137324945391642) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286731) (lf 3408215) (lf 7674701306558673305632) (lf 286731)) (node (lf 1384489) (lf 98967589666860) (lf 1384489) (lf 1384489)) (node (lf 16107839688) (lf 138546787287094) (lf 16107839688) (lf 16107839688)) (node (lf 8389533805) (lf 16845553686) (lf 8389533805) (lf 8389533805))) (node (node (lf 1006739467) (lf 3219847) (lf 8191345257408394657840) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 1080958476085887020) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332287332425) (lf 1144016568389992506) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007219) (lf 6124958620587021942796) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 1474695) (lf 122060555403356) (lf 14161240211)) (node (lf 34638307581975) (lf 1116988373153251374) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364418639) (lf 117653516222542) (lf 69825364418639) (lf 69825364418639)) (node (lf 2072827) (lf 7305658328797149446158) (lf 2072827) (lf 2072827))) (node (node (lf 2214813711) (lf 16912523388) (lf 2214813711) (lf 2214813711)) (node (lf 11953940559313576148996) (lf 131953475846228) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243941) (lf 9150666042126304673878) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244321) (lf 87970996813846) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3318163) (lf 91270471270436) (lf 1597579)) (node (lf 1044931881915957412) (lf 94563637575724) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14430134419) (lf 1080989262411497526) (lf 14430134419) (lf 14430134419)) (node (lf 8523735143) (lf 15235022880) (lf 8523735143) (lf 8523735143))) (node (node (lf 1206988890263601156) (lf 783720902088310828) (lf 14764703800) (lf 1206988890263601156)) (node (lf 8781505959783715651726) (lf 1035926882019491886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1117012018962432152) (lf 16643981390) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389566565) (lf 7231871351402665394188) (lf 8389566565) (lf 8389566565))) (node (node (lf 963853893275631750) (lf 1089590) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178115550791936065562) (lf 8855464071760653877294) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332689952801) (lf 1117012562409111630) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093884496544902529118) (lf 107761669537806) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375530511) (lf 138546787237895) (lf 6375530511) (lf 6375530511)) (node (lf 8486466154191170060422) (lf 126455917625440) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404901) (lf 9298276025712291807322) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522863) (lf 104463671476246) (lf 3522863) (lf 3522863)))) (node (node (node (lf 319495) (lf 3506535) (lf 8191147093527231856678) (lf 319495)) (node (lf 11745452171) (lf 119858310889516) (lf 11745452171) (lf 11745452171)) (node (lf 48934106587207) (lf 131953878499386) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577312605488510992432) (lf 127558583386168) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731791) (lf 1144008872278605868) (lf 107764890763326) (lf 2214731791)) (node (lf 16174686381) (lf 102266258800686) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066955) (lf 131955757547606) (lf 122610245066955) (lf 122610245066955)) (node (lf 8523800663) (lf 5903633721598635327502) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780631) (lf 12483338298) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705591) (lf 138550545711158) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859747) (lf 1135024762163740756) (lf 1859747) (lf 1859747)) (node (lf 3482023) (lf 90169885884436) (lf 3482023) (lf 3482023))) (node (node (lf 11476967587) (lf 1117012562409111557) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 102259816349750) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 1022395190134030348) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440955) (lf 8117288053041151606810) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1106053) (lf 3506545) (lf 114360350015526) (lf 1106053)) (node (lf 130304007577765) (lf 1116987273641623596) (lf 130304007577765) (lf 130304007577765)) (node (lf 118211661586583) (lf 1116994970223018042) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085497268139327664) (lf 16845946950) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11879587985) (lf 95666572099630) (lf 8191345268403510935620) (lf 11879587985)) (node (lf 99517816152213) (lf 125356003328046) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034775) (lf 17046683744) (lf 53332690034775) (lf 53332690034775)) (node (lf 13872496543863466033208) (lf 8117261024846317568014) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805797005) (lf 14362386518) (lf 10805797005) (lf 10805797005)) (node (lf 1556640) (lf 1474656) (lf 1556640) (lf 1556640)) (node (lf 1892455) (lf 1117019159478976596) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 5903651740395191353366) (lf 3178773) (lf 3178773))) (node (node (lf 8412526040113556504708) (lf 1135039056553410672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535523106831) (lf 16912449590) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 1022425976594284558) (lf 1958125) (lf 1958125)) (node (lf 3211591) (lf 8191345245313766752282) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3539287) (lf 107762877497376) (lf 548899)) (node (lf 7046766631) (lf 98967589912620) (lf 7046766631) (lf 7046766631)) (node (lf 131955422724240) (lf 1135024762163740726) (lf 131955422724240) (lf 131955422724240)) (node (lf 8389500973) (lf 1044959918455324698) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403029131) (lf 3441021) (lf 120952453562424) (lf 10403029131)) (node (lf 105015240155303) (lf 8486529189186280128556) (lf 105015240155303) (lf 105015240155303)) (node (lf 66526963769417) (lf 9371972912422530613306) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023603) (lf 6051198665889813790732) (lf 2023603) (lf 2023603))) (node (node (lf 10182981044251920580612) (lf 125356405981189) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279136297) (lf 8855401021365870575662) (lf 66524279136297) (lf 66524279136297)) (node (lf 140202699612375) (lf 131948912214094) (lf 140202699612375) (lf 140202699612375)) (node (lf 2072701) (lf 96766553096206) (lf 2072701) (lf 2072701))) (node (node (lf 4228128791) (lf 17046741118) (lf 4228128791) (lf 4228128791)) (node (lf 1026930679425286276) (lf 117659824554070) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755017) (lf 1080983764853325914) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260709) (lf 8117315072439892623382) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 855774093315112996) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 1144008871808253996) (lf 3959791659) (lf 3959791659)) (node (lf 51133264076883) (lf 1135033558256894006) (lf 51133264076883) (lf 51133264076883)) (node (lf 8523735087) (lf 15235055652) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 11543085061) (lf 1044939574134423612) (lf 1171471)) (node (lf 62125695688749) (lf 837765192095285294) (lf 62125695688749) (lf 62125695688749)) (node (lf 51133398278219) (lf 14630469716) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712114405) (lf 990868890009927692) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 117656804573238) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 9298276001523035996206) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332287299617) (lf 131948912312398) (lf 53332287299617) (lf 53332287299617)) (node (lf 115457101795695841518534718) (lf 114358739402766) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613844508686) (lf 119852807913479) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 5436416071) (lf 1035953270701211748) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404873) (lf 1080989262411497568) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309873) (lf 8117504223624242528278) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3309929) (lf 990883183661088806) (lf 1368199)) (node (lf 1417261) (lf 136350985551916) (lf 1417261) (lf 1417261)) (node (lf 103367511405016791359471638) (lf 102260219166778) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192074449) (lf 1859644) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288473613) (lf 98967724548142) (lf 8117540274411494113342) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 8043618181331607306286) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9224371956933029675162) (lf 14630518874) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986667575) (lf 7305586271203111387150) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942553) (lf 1026922978548154426) (lf 14563942553) (lf 14563942553)) (node (lf 4228309039) (lf 102266661666874) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076773038304280612) (lf 1080983764853276756) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178761) (lf 96766955749396) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 125353386082400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 1116994970222805046) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 1022408384273760268) (lf 909421) (lf 909421)) (node (lf 3195197) (lf 90170288537626) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1646727) (lf 3424627) (lf 122056931524646) (lf 1646727)) (node (lf 1062946280693907620) (lf 963864884700430380) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804116066455) (lf 8855401027962940342330) (lf 135804116066455) (lf 135804116066455)) (node (lf 958515) (lf 1022438076188426328) (lf 958515) (lf 958515))) (node (node (lf 1543675923) (lf 1116988374160179246) (lf 120959567364166) (lf 1543675923)) (node (lf 134152566751380) (lf 139649654702126) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332690001999) (lf 138553766936676) (lf 53332690001999) (lf 53332690001999)) (node (lf 136905641238745) (lf 720654009731645454) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14832328845) (lf 1089632) (lf 14832328845) (lf 14832328845)) (node (lf 1597507) (lf 16644472952) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 1144052852273938516) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293461) (lf 7969687076654419230742) (lf 3293461) (lf 3293461))) (node (node (lf 56628540203047) (lf 1144050653250650119) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465358) (lf 119852807864374) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941675) (lf 16845488142) (lf 1941675) (lf 1941675)) (node (lf 3359055) (lf 127553684439066) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 118757993938976) (lf 1335429)) (node (lf 7046832169) (lf 1026919682630516780) (lf 7046832169) (lf 7046832169)) (node (lf 6107603027) (lf 1035947767908483126) (lf 6107603027) (lf 6107603027)) (node (lf 16980484325) (lf 1022408385615937568) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 3359103) (lf 12751192120) (lf 11476787339)) (node (lf 131404458762415) (lf 98967723884590) (lf 131404458762415) (lf 131404458762415)) (node (lf 103972048137830297584074776) (lf 9372080998813587701818) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859795) (lf 8117243009348296425484) (lf 1859795) (lf 1859795))) (node (node (lf 810731505810817156) (lf 126455917879398) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289750265880) (lf 8486484154289517969454) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17047478490) (lf 117654187327566) (lf 17047478490) (lf 17047478490)) (node (lf 14020088513050675216444) (lf 990869989521588238) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6375858209) (lf 119855827861582) (lf 6375858209) (lf 6375858209)) (node (lf 56630687948871) (lf 119858847809626) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227497) (lf 8486529214475047567450) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260711) (lf 936831191234314262) (lf 3260711) (lf 3260711)))) (node (node (node (lf 565253) (lf 3391845) (lf 108862657576996) (lf 565253)) (node (lf 3154468875) (lf 7896044227642150830124) (lf 3154468875) (lf 3154468875)) (node (lf 51133264076821) (lf 1144052852273938486) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175194287) (lf 972868785621631014) (lf 16175194287) (lf 16175194287))) (node (node (lf 81605370723237347941498886) (lf 94567060324396) (lf 13288128572) (lf 81605370723237347941498886)) (node (lf 11879702701) (lf 963865983540707374) (lf 11879702701) (lf 11879702701)) (node (lf 104576584825608357357961290) (lf 16107044948) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16443547829) (lf 104463000387596) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893719) (lf 126452897726518) (lf 5972893719) (lf 5972893719)) (node (lf 9224227823600260169882) (lf 1474614) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738332016672) (lf 1080990361923141710) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1148555360443678942) (lf 8560289127390813863950) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6509830169) (lf 126452897726548) (lf 6509830169) (lf 6509830169)) (node (lf 5973286981) (lf 1080990366486626406) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388489) (lf 1135033558256894048) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522871) (lf 8191345243114743496726) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598023) (lf 3457387) (lf 11140562982) (lf 598023)) (node (lf 33538393350157) (lf 963864884029276204) (lf 33538393350157) (lf 33538393350157)) (node (lf 119311441748119) (lf 1026922976333381690) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057856689) (lf 12751495230) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5436219409) (lf 837765192095219717) (lf 8191345265104976052286) (lf 5436219409)) (node (lf 3691405331) (lf 9150422825756193669166) (lf 3691405331) (lf 3691405331)) (node (lf 1810525) (lf 136354072559706) (lf 1810525) (lf 1810525)) (node (lf 17114783975) (lf 8191029986742780477454) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698111123) (lf 1135009369739460666) (lf 14698111123) (lf 14698111123)) (node (lf 12819325103) (lf 1026922981702271034) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644037) (lf 131948912312404) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293449) (lf 107762072190996) (lf 3293449) (lf 3293449))) (node (node (lf 10773348923201055662084) (lf 138547525812320) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 6107553867) (lf 688182) (lf 6107553867) (lf 6107553867)) (node (lf 909411) (lf 1022431474018287628) (lf 909411) (lf 909411)) (node (lf 3350935) (lf 999883785980313626) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253521) (lf 3252619) (lf 11811618864) (lf 1253521)) (node (lf 1062946280693858444) (lf 981879283209945132) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076770979996205891734) (lf 981886979791339578) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 811091) (lf 16846094424) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 12080685110) (lf 118761215164496) (lf 10134659219)) (node (lf 34638441930803) (lf 1035923578652573742) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510338127) (lf 138553901154406) (lf 6510338127) (lf 6510338127)) (node (lf 1121531563521933528) (lf 8117288046444081840142) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14832279693) (lf 15301927012) (lf 14832279693) (lf 14832279693)) (node (lf 13624713411) (lf 12080382030) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 9150566962934502342742) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227927) (lf 84672461881366) (lf 3227927) (lf 3227927))) (node (node (lf 88859811120685952419553286) (lf 6862972516317008347180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 53331750412361) (lf 131948912164918) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958059) (lf 16845537300) (lf 1958059) (lf 1958059)) (node (lf 3244369) (lf 8191102054232423186464) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 990879885126238240) (lf 155655)) (node (lf 1035920284480454790) (lf 8486285994806401679404) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12396644407632502259728) (lf 6443139126) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224444023323630321834) (lf 1130525562327777302) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1646761) (lf 3473785) (lf 108863462883376) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 9298140892434703007788) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 66526426882133) (lf 1035930175722487866) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056437) (lf 16846143582) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 1474565) (lf 120960775323736) (lf 12013723795)) (node (lf 31339772698647) (lf 981880382318870574) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364451407) (lf 138555109113976) (lf 69825364451407) (lf 69825364451407)) (node (lf 1040507) (lf 6493992582353198022670) (lf 1040507) (lf 1040507))) (node (node (lf 120956615032972) (lf 16643981319) (lf 120956615032972) (lf 120956615032972)) (node (lf 1613893) (lf 12080382036) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 1080981565830070358) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522847) (lf 8117288050842128351254) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597575) (lf 3473755) (lf 127554087092256) (lf 1597575)) (node (lf 11879653541) (lf 1144013272942362668) (lf 11879653541) (lf 11879653541)) (node (lf 6107586579) (lf 136347495694390) (lf 6107586579) (lf 6107586579)) (node (lf 8523751535) (lf 1130525562998865952) (lf 8523751535) (lf 8523751535))) (node (node (lf 1155085) (lf 3506559) (lf 13959299128) (lf 1155085)) (node (lf 7010555477762724118670) (lf 981883686490947630) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311374549144) (lf 15301640270) (lf 119311374549144) (lf 119311374549144)) (node (lf 8389599349) (lf 8191093036038052151308) (lf 8389599349) (lf 8389599349))) (node (node (lf 84023517546404981246148614) (lf 138550545801340) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665770) (lf 1080959575597514798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690051105) (lf 1026940568519524430) (lf 53332690051105) (lf 53332690051105)) (node (lf 139105000128732) (lf 8117423154432903200782) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 6375563279) (lf 131950455947342) (lf 6375563279) (lf 6375563279)) (node (lf 127008023044291) (lf 1135026964945403994) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807456308923179341512744) (lf 9150621008329054142554) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440943) (lf 7674701301061115166742) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1105927) (lf 3408231) (lf 127554355527716) (lf 1105927)) (node (lf 12550774955) (lf 11543363628) (lf 12550774955) (lf 12550774955)) (node (lf 102762974726248130400632852) (lf 12483035194) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 15235153968) (lf 1974385) (lf 1974385))) (node (node (lf 95667109314694) (lf 1035922481221517356) (lf 14764703804) (lf 95667109314694)) (node (lf 16174686383) (lf 1080959575597170734) (lf 16174686383) (lf 16174686383)) (node (lf 122610379350227) (lf 14362083414) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121147479) (lf 127552744914956) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959257) (lf 138546787041287) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 12080382006) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 117654187327572) (lf 1876195) (lf 1876195)) (node (lf 3162371) (lf 7969714097152671875092) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 1035945571099918422) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 1135043457619820664) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803241) (lf 9298276032309361573990) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309881) (lf 7010483408616565243930) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598041) (lf 3441009) (lf 108862791794726) (lf 598041)) (node (lf 97318390292621) (lf 981879282807242796) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804250415255) (lf 102261024522298) (lf 135804250415255) (lf 135804250415255)) (node (lf 8892402629997261095088) (lf 1044959921408114758) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805715085) (lf 95666572001326) (lf 8560226106682844512324) (lf 10805715085)) (node (lf 12550824099) (lf 117659421818926) (lf 12550824099) (lf 12550824099)) (node (lf 16980353243) (lf 16107044960) (lf 16980353243) (lf 16980353243)) (node (lf 66527500640313) (lf 7231817309306648477710) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 120409073868939) (lf 688135) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819243169) (lf 1474644) (lf 12819243169) (lf 12819243169)) (node (lf 8707908163813707907236) (lf 1080989262411497556) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293453) (lf 120956211920916) (lf 3293453) (lf 3293453))) (node (node (lf 6641602578041397330052) (lf 1080990363466727526) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 119860392116362) (lf 15435874358) (lf 119860392116362) (lf 119860392116362)) (node (lf 811051) (lf 1022401787338113038) (lf 811051) (lf 811051)) (node (lf 3260741) (lf 104463939911706) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 8191210140623480274976) (lf 548875)) (node (lf 2751782949) (lf 837768498280611884) (lf 2751782949) (lf 2751782949)) (node (lf 14027391120) (lf 117654187327542) (lf 14027391120) (lf 14027391120)) (node (lf 7584194605) (lf 1022405086678351898) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812045835) (lf 3375485) (lf 120958090969136) (lf 1812045835)) (node (lf 97318524510375) (lf 1116987273641721900) (lf 97318524510375) (lf 97318524510375)) (node (lf 66526963769429) (lf 8855464078357723643962) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056439) (lf 6493893502061884063756) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 12080685134) (lf 127558113624156) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 1135002771931168814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376054863) (lf 119852807913550) (lf 6376054863) (lf 6376054863)) (node (lf 2089211) (lf 7674593210272011567118) (lf 2089211) (lf 2089211))) (node (node (lf 4228128795) (lf 16912449543) (lf 4228128795) (lf 4228128795)) (node (lf 97926681115941660810297348) (lf 136351522422868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 9298276023513268551766) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277089) (lf 6125057705276382412822) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3375457) (lf 8191147092427720228900) (lf 1335443)) (node (lf 1400875) (lf 981879282806997036) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 1135032458745249846) (lf 14698569923) (lf 14698569923)) (node (lf 7449927759) (lf 16845635616) (lf 7449927759) (lf 7449927759))) (node (node (lf 11610988683) (lf 783720902222528556) (lf 14898937912) (lf 11610988683)) (node (lf 8781505959783715618958) (lf 1080962878293278766) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136354006106264) (lf 16912449614) (lf 136354006106264) (lf 136354006106264)) (node (lf 8389566549) (lf 91268860657676) (lf 8389566549) (lf 8389566549))) (node (node (lf 963853893275631750) (lf 1105974) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124557991190806554) (lf 8855473078959908634670) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555800657) (lf 1135026961187029070) (lf 53332555800657) (lf 53332555800657)) (node (lf 14093884496544902529086) (lf 108861181181966) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375858199) (lf 138547525812302) (lf 6375858199) (lf 6375858199)) (node (lf 1035945575462789254) (lf 131953475846240) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835916005) (lf 9372063002007264231514) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211569) (lf 107762206408726) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3539303) (lf 8560081975002093977638) (lf 581639)) (node (lf 12550758563) (lf 11543511084) (lf 12550758563) (lf 12550758563)) (node (lf 48934106488855) (lf 136351925076026) (lf 48934106488855) (lf 48934106488855)) (node (lf 111225344864161882050265136) (lf 1859640) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3288473615) (lf 98967723819013) (lf 108864402407486) (lf 3288473615)) (node (lf 132503030833297) (lf 837765193437495342) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066907) (lf 136353804124246) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800631) (lf 675618013457858574) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877015) (lf 12483354682) (lf 14563877015) (lf 14563877015)) (node (lf 4228341807) (lf 139650057355318) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 119853210615892) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 8117315071340380995604) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 1117012562409111559) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 102260219002934) (lf 14027399365) (lf 14027399365)) (node (lf 9150634525732254580904) (lf 1022399588180606988) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473723) (lf 8191075029336124031002) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187975) (lf 3539313) (lf 118758396592166) (lf 1187975)) (node (lf 130304007577741) (lf 1135001672419541036) (lf 130304007577741) (lf 130304007577741)) (node (lf 135804653068487) (lf 1135009369000935482) (lf 135804653068487) (lf 135804653068487)) (node (lf 974965) (lf 1022435876628267088) (lf 974965) (lf 974965))) (node (node (lf 14027071633) (lf 1026916381612605486) (lf 120959433146436) (lf 14027071633)) (node (lf 134702322458773) (lf 131953073193006) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332690034767) (lf 126459138850916) (lf 53332690034767) (lf 53332690034767)) (node (lf 113643491687329514818043960) (lf 8191048001141289992206) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14832378011) (lf 14362001415) (lf 14832378011) (lf 14832378011)) (node (lf 12752126112) (lf 15302295652) (lf 12752126112) (lf 12752126112)) (node (lf 57731273252903) (lf 1117024657037197396) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195157) (lf 7010456384819777716246) (lf 3195157) (lf 3195157))) (node (node (lf 8412526040113757855876) (lf 1144046255673950320) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 52232238784527) (lf 17046683702) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941731) (lf 1022438071222370318) (lf 1941731) (lf 1941731)) (node (lf 3227975) (lf 120956614574106) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 108862389141536) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 963869287847215148) (lf 3288670245) (lf 3288670245)) (node (lf 131955422724240) (lf 1144031961552699446) (lf 131955422724240) (lf 131955422724240)) (node (lf 16175177957) (lf 15234973722) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476770955) (lf 3473789) (lf 127550328635448) (lf 11476770955)) (node (lf 97318524477583) (lf 8855464070661142249516) (lf 97318524477583) (lf 97318524477583)) (node (lf 66526963769369) (lf 9298239979323086733370) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056419) (lf 81373255860236) (lf 2056419) (lf 2056419))) (node (node (lf 1243039678253408260) (lf 125356406251620) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 66524279136281) (lf 9298122879135705120814) (lf 66524279136281) (lf 66524279136281)) (node (lf 139652943790294) (lf 136347495596110) (lf 139652943790294) (lf 139652943790294)) (node (lf 68726792364093) (lf 936826793187803150) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6375612439) (lf 17046683655) (lf 6375612439) (lf 6375612439)) (node (lf 125357547602052) (lf 1026938374865059926) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500754985) (lf 1117012562409160794) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309861) (lf 91269531746326) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3490145) (lf 999889283538452516) (lf 106501)) (node (lf 3020251147) (lf 102266124582956) (lf 3020251147) (lf 3020251147)) (node (lf 48933972369477) (lf 1135039055815114806) (lf 48933972369477) (lf 48933972369477)) (node (lf 7449731119) (lf 16845668388) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 11543814188) (lf 12751192124) (lf 3154255887)) (node (lf 11215841098488869093392) (lf 11677384750) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133398212635) (lf 786516) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712114357) (lf 9395699724) (lf 16712114357) (lf 16712114357))) (node (node (lf 1677910037) (lf 119855827861558) (lf 1677910037) (lf 1677910037)) (node (lf 1126004372998078618) (lf 9372062977818008420398) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12986944728738600517712) (lf 136347495694414) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310388927) (lf 118756785979406) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10551960982613844475918) (lf 119855827861588) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 5973286983) (lf 1080989266974998628) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915977) (lf 1135032458745249888) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408183) (lf 8191291199919214952470) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1630343) (lf 3342697) (lf 1044926379994841126) (lf 1630343)) (node (lf 33538124898341) (lf 138550008840236) (lf 33538124898341) (lf 33538124898341)) (node (lf 103367511432038389123694614) (lf 963872580610670650) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192074417) (lf 2056252) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957261) (lf 95661135872005) (lf 8191327250706466537534) (lf 5435957261)) (node (lf 1466419) (lf 837765194645454894) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 125358956118106) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114800375) (lf 7674521152677973508110) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 1026922978682372154) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 963872586918969402) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076771388835266596) (lf 1117012562409111636) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211529) (lf 9932570644) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 126452897726560) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 1135009369000722486) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 1022413881831981068) (lf 893027) (lf 893027)) (node (lf 3244349) (lf 91269800181786) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1187973) (lf 3473779) (lf 127554489745446) (lf 1187973)) (node (lf 8707655931444491223180) (lf 8412679162496524402732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076798002144061571270) (lf 9150548933142830039098) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974947) (lf 1022439175700070488) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 1135002771930857479) (lf 122059079008326) (lf 1812111379)) (node (lf 1098977826827436180) (lf 95663149400110) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701911) (lf 139653278580836) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521933528) (lf 7010483402019495477262) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805747853) (lf 1106016) (lf 10805747853) (lf 10805747853)) (node (lf 4765294659) (lf 16912908412) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 981902372954128470) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326229) (lf 8117261029244364079126) (lf 3326229) (lf 3326229))) (node (node (lf 88858040197222780681601030) (lf 1144052852877934716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100949364644900102929432590) (lf 6443089974) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958115) (lf 124804502323220) (lf 1958115) (lf 1958115)) (node (lf 3457359) (lf 8191093047033168429088) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 8191345248612301635616) (lf 1597573)) (node (lf 7046897705) (lf 1035926881885274156) (lf 7046897705) (lf 7046897705)) (node (lf 5704933443) (lf 1117012562409111606) (lf 5704933443) (lf 5704933443)) (node (lf 15906676909) (lf 124805307662368) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624270987) (lf 3383707) (lf 13153894456) (lf 13624270987)) (node (lf 131403519221903) (lf 837768498414829614) (lf 131403519221903) (lf 131403519221903)) (node (lf 103972048137830297449857048) (lf 688206) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1859763) (lf 82472767504396) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 126455917895782) (lf 1237015) (lf 1237015)) (node (lf 1405189058262794264) (lf 8855419035764380090414) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 17047478486) (lf 1080981565829988430) (lf 17047478486) (lf 17047478486)) (node (lf 14020088513050138345532) (lf 999877188910546958) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1812127759) (lf 9060483150) (lf 1812127759) (lf 1812127759)) (node (lf 98530627489893313900199942) (lf 1026940573888315482) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 8855464095949909688410) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309863) (lf 10066788374) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155205) (lf 3424613) (lf 8191291207615796346916) (lf 1155205)) (node (lf 3959775267) (lf 837764095133827116) (lf 3959775267) (lf 3959775267)) (node (lf 48933972254741) (lf 12482887738) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718439) (lf 1130525563401519142) (lf 17114718439) (lf 17114718439))) (node (node (lf 96216999387275) (lf 94567060373548) (lf 13959299132) (lf 96216999387275)) (node (lf 97318524526737) (lf 981880382318624814) (lf 97318524526737) (lf 97318524526737)) (node (lf 104576584825608357357961242) (lf 16643981396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1135043461982748852) (lf 114358605185036) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 2214797333) (lf 131950455947318) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860077) (lf 12080234550) (lf 68723570860077) (lf 68723570860077)) (node (lf 12986944727638820388896) (lf 1135033558256894030) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 1148555360443678910) (lf 122055320911886) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6509830161) (lf 131950455947348) (lf 6509830161) (lf 6509830161)) (node (lf 7047028805) (lf 1117019163505655910) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388457) (lf 1135039055815114848) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178809) (lf 120956346138646) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335877) (lf 3539307) (lf 7231979452087373643814) (lf 335877)) (node (lf 33538124849165) (lf 981879282807193644) (lf 33538124849165) (lf 33538124849165)) (node (lf 122610110881991) (lf 1080966172667134010) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057660081) (lf 15235268670) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9731956877) (lf 837765197262700590) (lf 120959030493246) (lf 9731956877)) (node (lf 3959840787) (lf 9297996778346138517550) (lf 3959840787) (lf 3959840787)) (node (lf 53332555817045) (lf 138553095848026) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114783959) (lf 8559964868217642598414) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627467) (lf 638983) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 1080966177230815290) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644005) (lf 136347495694420) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326217) (lf 108861583835156) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499043) (lf 1035953267547095140) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107521091) (lf 14362001462) (lf 6107521091) (lf 6107521091)) (node (lf 1007727) (lf 1044959917515800588) (lf 1007727) (lf 1007727)) (node (lf 3547567) (lf 10335256602) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384593) (lf 3375481) (lf 999895880608219184) (lf 1384593)) (node (lf 1433647) (lf 8412697176895033917484) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 8855419042361449857082) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 811059) (lf 15235514460) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 12080701494) (lf 120960238452816) (lf 10403094675)) (node (lf 31339772796967) (lf 1080959575597367342) (lf 31339772796967) (lf 31339772796967)) (node (lf 8523620447) (lf 139653412798566) (lf 8523620447) (lf 8523620447)) (node (lf 136905708339416) (lf 8191075022739054264334) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 87971266199692) (lf 15435874309) (lf 87971266199692) (lf 87971266199692)) (node (lf 14161584323) (lf 131953475846222) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 9298140915524447191126) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277079) (lf 720658407778156566) (lf 3277079) (lf 3277079))) (node (node (lf 127005338443943) (lf 95669054717996) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192783) (lf 136347495546934) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859787) (lf 1022401787874983958) (lf 1859787) (lf 1859787)) (node (lf 3260753) (lf 91270202834976) (lf 3260753) (lf 3260753)))))))
set_option maxRecDepth 524288 in
private def p34476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x231607780888d37491c34786870df2171c2e28e570d3617e4389895712aa48fc50e80888d371a6c30185f90d0e246c17a8041118a27940449233143b19a40778372918b0cfc0208a1d118a022491981c506e5287630182cd06e605dc13c491b92362eec48b833f011248cc50e80b104f1491e34d868f0e261a1c92285bb1cae1bec0aa815305ea2eec5ae8373067e0b3450e52458d1e1a1c37c52439c32062c7065241870e110a91fc95712aa48ca91ec7910ead1d6e3ad811510c21dca8c3c06b230e207291dc75910fa1ff2167c2cf01111e4e43e8792a473107426f84bca46f0b1c1b852358a0e3482919c2d305a20222918c2c1245f18f4156522da23e1abc2ec8718a3bb1c3c32191dc8fa71c2416c8159227612fc3e987df105548ae38786dd0c7e1cfa909c70b069a47b28a3d147104147fe36a9212a36f47fc39f480f910a203a42cc5eb0c9646dc42c47f990721fe2914c0f10111489e3ef87d2a34721ac425489d8e160d348d147c98e160b641a583268e5f22743e487070e5e19ec1935225906214e2911d14d111d448e16c870b0be617c42f69123064e055c1a384db0d261d12910c42309da12f290fc70b02b213cc260521d912620c290dc163067148660b191288feb227c3fa52178d9618b439652158bfe1a7426c5213824a0c4a908c39d0ae1471e41b91c6a41f038c06147258c321c92906c3d30111482e0fa828ca4130fec2c5866286771c4c88a833b222e0b9c17491cea40f461c03551158e2618141278251222948163c687c390fa1f0a3e3c82d0f8d480e2118452a40315ec2e747538c4e1d4a8ffc695066947f6313872ca3f718f4334485d90ba17aa8fcc63b0e7947de36f873ca39b1c4c35082e705d2473426d4b8f8d5e2e3a3a5c74b11210ce6389824b06ba0ce28fac24b0c0d1d4e38488370ea6471a8f2d1e5101d1d4e410872d0ea619bc4478718a3e7227c41051c78e12130425f85e1238d1cce383873282cf1c4c1288167067547c63198732a3df18ec3a151ed8d9e1cc241bc705113a22843a9874b111e208c8f6474f8e9e20da8c4c06b23120c7a8f6c4c1097e17643398718a3d7041409951e98e260ce28efc48508a512a61598368894b18548ef872c88ff129404284a888f311fc3498478a3cf18d438386cf06ae1cba8f2c8851145478e38387190e9a478638386cb0c5a1cba2bac5430ae9477e3a6871ea3bb0d8c39f51db844a08842b251d98a92153410251d78ea621642f551d5844a1992414c74f1051474e389833aa27b141c38391d30e32223c3a98821113a44f28e9c50707ba18cc383866f0ce61cb420984bca3a3224c41151cf87ca47361f180348827104c41151cb8c4209d28e4c8491145471e33c872ca38b152c2a68034a3870ffc86951c18d9a143439651bf8c9a46f6448889310c946ee88c8862a3731e8c8dbc89f10c546d631387cb8e0e1cba3d6c1d304151d368cb889c87e3150c3e587cf0e961d343d2884710ba0a342ba83f10bd51d463a887aca36715cc8d8c7a71093221442451af84760a1a8d6c231056a0a1a8d5c5fd0bda09d28d4c5fd0bf20cd242dc85b0bd5469e39a91a5a3220a1a8d1c2d9064d46861ff828d0bd20fd28cfc23b05b20cba8cec14f02551cb6383872ca337039406251999042465e44f888ea32b21ac3d451938e0e08ec1a8828d0e6a46463d4886b114904b606380c5005201f4096518f84061904103518d81fa04728c5c31d00d646263e2918790c21d6a8c2c37b075515e602a85790532081217dc0430442072c0f542f185e21a3417d518380aa088c14a8202a30310a426a410182060404351405f80c2017c04780a8a2ff0b8419a517d8d2a1a8423b517b88b21184351446f8af60f342375179839607a28bbc05707020ea28bac713048e181a237c05508dd45ce10d831880030034000821903b145c62688606a2df22343d7446f840e00cc1d6446988de11a4351516d879210528b5c057079a02223c8c88d0f2145a611080550396081a8b3c29522cb015411182088fd7222c3f551638e1e1b5c8ae5161865e06e43e588930f05457e38287c90fa21d4c3a7888f105212fc26086730bb21c828aec64306c21cfa0dac34f017606d28adc24704f605d419d51598e1a187435c8724a2af1c1c36783590e6945561eb8088a2a7454c390888f0ea61f2443883270bce1a0a8a9c5d70bb61a0c193915190ea22143e6514f80fa129a8a6c89f0f91452e38382d90d9e0cbc89a872ea29344e429b5147913e20ba209c74b1141103620680810825444e88984daa2531c4c89451458c4209e28a1c2e105f145062428536a27f151c2b1513d8e0e18cc1ee872d0cf212f2393c6b30e1a139c393513b82b20cba89cd119105d44de35991318e1a1c9a195c70722621d4c447832b0f961d2c45087310e6619bc2ea871a86570ca433a832aa26b2284899c8930f9544c638387c9113a0ca433d8730a25f1c34392432b8656176c38d512d8e260cd2895c7071042208c3a9874b111e228438c85d50e5944a61238338a24f056411d84bf0d020cba892c7070c6a08c439785eb1142216e449885aa2470b64196512185ce081a88fc709083a138c25e511d86f60f1c35a8394a2371c240ac832aa233227c44e511789b21a8419d511589b2444e21784310069172e11d8235141117262e480870b95) (ReplayFast.packedGroup 6 0x2948e249178312060c04a80b2921f18b42b9490381ca233247ec24301ca03ac155916904ed23461c083aa919b027c06148c780a2015415548b18e121c2c64148ad8c6a144c05d915723220a32380c84b0e01224636d847b0d161bea425c4fb09e234ba380cd390a0e366237fc6ff0d0a1c0219ac42d06691cbe1e583d107091c6e0a786fa866b128c23e407b80e600940f540799df23e0c0cf8fc880db3f347c3819f1df900661b8807b008601b4020898d0032158c2d98079066a0bc438d43358082010c17883710032263402284a5066a245c03d85630b6601b403c9163120624a447e834d0e5d1ea688c883a8e5f18543568903046a24a448e862d00ed0cd600c8973116101e6163863d04960d74154912106690066020804305e2006200ec5430c621b4c397401986e2263400c8045094a1c6c00e916f11a2245c48189290c221ab411d835100f10fc690e8890803b26341b880190e361c1402284a500da007403d834711fa080c8a988d1122e240c48e861104760b6419381f50da618c41f8890e8e5f07d42b9471b807e010c5988957120501e631a80778e0a1cba00dc68b08ba1bea00cd14300da01ec00e820322a6010c01f9197008a129400c916f11fa006c45888d1125224741ab81f52056097c755401b80da01ec00e8203007e010c022801b12521b3c4688917123a18d411883570a8207d482f902b1d56154412d857323620a1a00dc8ad119a231c1ab81f520b50066036807b003a01e41019153008600fc8cb870500ee006c00c834706be0304095892911fa1b3c38d88b111a2247431a823103ea1ea47c78f051d4a06b412e91a68f5308c431a825904be469c74d81ad1d191c6e02284a5122e01ec00e806d008600fc8cb820322a60d7c49486cf068e1c1430886ad1162234448e863503ea40a43d4886b112e1c6a3d4c2310a8200fc02287a910960a1c2b9825b0aa23ab28d9c6ad0c22466e382871aa2a715248a95197859a091c13b516f8dae208288fc3dd223d450e02080430d6e450a38ec7050e39454e2d986d90e0545460f890b585660a1a859c5b30c721992397c71b232e1cba725ce4b21691fde43587f69c9715448594e49899605a2722c04100860bda6d8c70b04760d241934b31859a09f24c0c04100860bc24b9c03f00860b041218276929b17f4334492da32a1f3a43ac885083221d2470d1510d0522de31886d303ea46cc14547a3913e1e8a420cdb100d5208631d873e8e0718e42c145f99042227c41785368ac718f41638664894b151c35a85bb0ac50dc61b8803f0086491430185f90cc209dc2d987110e1e1c0c38984a48d3721ac42044a5932a26044a6898d116e25cc365862d067e25d427084a48bf30dc492285b30d3617e4334898d059a0b1c4708964894b13c425248e18d5a1c4438787030e2626544c0894d116e25cc47086cb067e138c20e835122a60b64496494b8c5a15c23acc87d0eb201aa48dd23b00d51a3e035923d03b1145e41f888511290dc634d83711662252c2fc866912361c44387868f0d0e48cc28b86fa8ef3222c3bc494b8c22252a439c89310e61a0a4a5c0530e221c3c4a58e0d1c8a0c1c7284e4580aa390a4a5c9371262252c49c84e1227938fe70683071c852cc61b8924512361a3c3438b310df51d6e3ad806a9c4f20643b7c88d0edd1d863b0916f0575384e03580a91b6348d43ab481b903621f459cc78d03812cc63888b3901de13a47098e871d0238bc5988db119a9384e388870f0a39381e2708db0967319842e38b389be30c1c46d4db189c632da59ccb390bf2014430180550556014c7288e491c1a37d472183070502236a59cc7110e1e022428bc4a30a2e3a1c3878b391a37346c27684ef09e2348a68dcd1b1a7614046c54d1b8a06141c68e4b398e221c3c59c8d9b177734942868d7696731c44387895d13cb360427a8d3092bb13dc27d8d1a86e349142d985c7123617e44f283710cd1208e66f8ceb09be33021b8c68f0d0e1bec2fc86030e1e1c444c8895d0d321c4c1b888230556081c019802b005e0eac0b4851d233a36c2411c27f0d1e1a1c37d87110e1e191c37180e50546022409a84a302aa053c28d8bbb1c9639147038e271c7e086c06c830705720c743e187b086e31a3c34386fb0e061c3c38883711322208c8cd8df09663149c740482396722c8c5948b3109e218b436587351142224c4118b0f09be107425e83dd160537c64c882091c8637d41408e489b6336c42408bba9b631c44387851d1be2381c0cf8e1292bb1a3c34386fb1cc20dc61a3895d1b6202240aa83709b630d1c077837092bb1c3c38989f712ba0d344a447b9910a1ee26c8c88510eb21d43414d4590fa206a3b5c88b0ed52eee388870f177636c46a285011b212796347868713ca1bea91cd1a30f9d27964f2870f1a1548d6446876097772eec2819234977735fc2868d2e93cb1c444f28d9913a22eec27d8d2e93cb49142d9891b13ca36f491c84a31b12140c365862d0e26322c1598703059a0b1c5488b29046a0d448d381f5185148e64ee923293cb49142d9871309e21c0c4f28bbb92363a1c388870f0a2e128c9194a1d82aa03b404449e589e225744f5862d0d9625244d7834d07ba1cd44508893104648e44e14957867e22c234dc68f0d0e1a6c4aac5bb0df1246e34785f90d0e171433183d50ded)) (q (ReplayFast.packedGroup 6 0x465a954c829097d4a9e12392a582c6474a94cc0bb1e55465e2c085870bda19048cb929904054a8e3a6919aa54319042c0529f839e079a94ec16306754a6e0b184d8a533072c2b2529786f60ea294ad23d11314a4e409885ea52318fc36e83cb251f0f642c0528d8c7e1b742c48581044a174a945c18b1f594a2680d901707da3c0a943c3e70c0d4a161128202a507226438c528187161f74035527f8c3a1ae4391527d910a1ba493dc83910fd49e62c586e8a4ef407480b844f1f1949d63a5880ca4e7026c06052718d6648841ec86faa4df1d2c440526d848e474a912c89f244921361ee8423108e21348e887f9102613141fc819f08ad49ae15682af0492081a3dac7b50ead49a604d80c6a4cf409c80e86e7200949963ab87b50571449e8939110a4c7092c896489fa3a21d2c44f5261824e1de43a451ad8db6020c25186ff235a1bea8f5c09b23d5497e04d80c2a4bb03bc208525b8c86496636b873ca4af0b141618088a4ab0d84929c6430e85493e35c861d249d49464048842a49f139c391524d8dbe4472925c0e5018949263fb8826a48f123c26f8536a48b063429d523f88be12b291ec74f0a6d45062729140a4773fcc0c58fc2a4633c0c0ca8ee0a45b089c0f752218d661be290ec22b0b99485620e921187ba12f2907c2cb059202228fcc443100e20928fbc031025547c6082812aa3db1aac24786e885771d5c3da82baa36f11e423b842d025546b635a85cca34f122c374519f84760cba8c9c22b0ba1458607180c4a2b7138c44f514b8462217289dd06f0ade43ca893d0af0dce442288bc37b0759444e0a2918aa053121c374494b8e0e469a487c71322b523f63859160916f0d3c89348ad846a40a204fc051013d0afe15f88fc8fa70d2c3e9489f8e0a48b2449c711222522361aa88ac9117150c45b48858da24842441c70f236d21f631a919290f71c4c88b48798e1644ea43bc34d22950cd62a1890e825304a419a401b8d26006a438c543129521ae384922090d318ac8d6412d80a604b2430c349233d214e38391ec908b0f5420745538a82154a089c039022515c62a1857083b700ec0ed41d9807607621c6c03d07190e2e01e838a871f00f41c740ad806e02b2054c037015102ae01b80aa824f012c09340bd809202f20fcc04d03f107ee02681fa83ef01340fb41178072045a1c8c03d0721077601d81dc83fb01340fe4115807204521d0c04f07410e7e027839e8e631c1c39845738a8615ca402c893100920f6449883c8ebb227c3ae4839913e2112405c89f10151f9e43087e68f3b21843ce479590c21e523b2c8610ec91ece43087b28fff21843ff47f190c21fc200bc87d002d1fbe43e88528fcb21f43f2479b90fa1e6a3bec87d0ef91dc643e87708fbf21f43f747bd8fbe1ef23d0c7df0f411e1e3ef8786902720e44094809907220223c2c8390f092176435885c90af21ac434483f910a220a403c885100d1fa6442883e8fbb1f743f448558fba215a40fc7dd103d20063ee88008fe71f743f9482d905a21523edc82d0fb51ed641687b48f3f20b43cf4797905a1e5a3f1c88d0fc51f5644687d48e8f222c3a3479991161e62341c87b0d05217e43c86828ebf21dc341475d90e21a0a2f5c85f0bd501ae3af806a8eaf1d7403547558eae01aa3a4c75500d5005e3a48016a3df1c1c8f843278e160c9a197c70b065d0ca63858328865b1c2c19647198e0a1c62390c7050e411c7e382871e8e6b1c1c39a44c18e121302262c709098912f638484bc897f1c2425f44c38e12130a2aac5410aa9155e2a0855691a3015c46848cd80a22332397c54b0e5d4676029919ca2df1c3c8b748218e1e20828f5c051241d1c0e2a4870286e31c341b851db848648c28ecc70f23dd1c963868724a3971c3c8fc51c18e1e47da3d6c0550f5915e61118578a31f01548c751978a8e476a8c6c0412319461602b9184a303091c8e5517f80a647aa8bcc633238145763889180a2871c4c8bf5121844245e2237c22508dd4476387915c84070154101420580aa0812103c055040d082e02a820a875b015c1d643ab80ae0eaa1d4c05707510ebe02b83ae8e831c3c3a0473f8e1e1cfa3a1c70f0e851cf6387873c8e8b1c3c3a2420980aa08220f4c04303d1135e38884d689ab1c4426a433d8e260cf226dc71109b5134e38884d289b31c4426c41d58a9a07521c2c54b0709031e02880c68b1315242c4412f80a604ba099c053026504c60298130818b014406240c180a20302061c051018502ce01f80b2823b010408e412b80a604aa2b2c5470ac915a62a385688b0f15242c345858a9216122c1c5490b0516062a4858083cf010c0f341ef808607ba0f5c04303d507b602181ec872701141c94397808a0e5a1cac04507290e660228398866f1c4c19b45678a8e159a2b5c5470ad51ca638687288e471c34391490380a2240a458c705116101ee021807a894b185c25249738c3625ca82fc7112429416e02a91d8a057011488e5029867e05648af911a9f93097412c8ea89f1f0e7487c4f8389163cda3a3c747002d027e060809d013e181a782c06b02261dbc3ab4ef99fae3ffc0c68f109d5b41dc324906c9d573d040c68ff49d4b122c7dd4e9ba126422c373907c9d1b1a8c087891c96631804128824f0d46255e215842d006924a680590bf0a6a430a48ec6010bfe) (ReplayFast.packedGroup 6 0x228aa11c5990aa520f641e8880a843192c29786e8a83f44643e5541d85ca046417a541b8236483aa0cc58d0aa5505e42b864ca82b1a4c37e5413a2721cb2a08d1bb0e594c8e30f9322a6af1c4c9ab540fa376192aa06c4e5150f1abc38c47bd803a07d442787bd06250426084919c94df50345438a6709c229ba543c4df09ca2a1a00cc5c700320222a06ca6914fa138c5484109820e0424a05c6f50de61a8aa04c12f280f042408386a2a67b173499e85d2a80b0b9c12791d2a807044ca00c31927ff1f1c3ba53fd87660ddc08a93eb0715196e2b781f88cab15dc1d540658cb61954303406180d20194030881b09314fee30b85cea7f31af42b553f786ee0e2a9fac63f0e894fce29a91088ed30e2c3ee8768a7e3174404184ac882f03c420b513ba276442a9f7c0eb08294fb69f5811494f70f341d74a6594f6123c2458a6494f729b42428a7aa7d71f743bb53e98c9244428dfc60d237d4f9e1dc8758a7cb04949ca8fbaa7c717cc3028274a7c318849efc6bb0e454f7610c803b009604ec90353db828603d422781268ab315641ca53b581be4ed29ecc5610729042e08586a2a7af03d408a53d5839e07aa9e9c55f03d54f462b085d28f2f019c031806903b21e5c3ba8767279f044c00580a8a79b119409753cb8f2e1d9a9e4c76301514f1e9c18114a78b03dc08a53c388e20ea29e0c76f02294efe3cb8774817b023405e53bd8126037c06153bb8f964ee689a8326a76f089c0f551bfa37e1c6298bc4e109e24c5a906c04524194ed604980b2a76710a423d53b1907e1baa9d7c5d50f954eb636486c718294eae3ae887ea75310f408a53a78c2a1abc8cd53a58d9647848e48870a74708ec1445117878e445a9d0c83f11454e460e481d8a6b309ac0f453378d5a478a53bc6110c2a29da234c46919cd1eb6367934c88d32dcc3d6851f2722132c17091d3049e18049d08be90672139c2638713266e22843a5939d08d21a9468184dd26b21c62234cbe9266e228c41f86cf0d4645ec23486e119f2082c6808cbd0d56123c89d86e8a73b1b6c9ce53a18f5a34129cfc1f511194e7638982e10d6e474c30086a2a7371a348e9539987360fda9cbc41b088d4e560a68130a7270384062477b82261dbc3bd53918f5a14729c7c19f1ded4e3635d82e1225e17d48e947ada5de1eb4265938b86be4e1a9c4c41b26614e1e19b91e90d2a17f439f5385890a14e29c1c7650ee54e069039380a5d71b0c398436386c64baa9c0c81d093536369c08d4b091e36329c0c48b090a35ba9bfc105025d4df61189300a6f71ccc39885d50cde1c629bcc12506214dde361934c8cf720ac4149227114e19ea9bac621225d252e31a894aa6e70d6442953718bd20cba33dc3530e661cc42f1867b065d4dbe1ad86350e654db62c58554a5df0d7c97692ef225d4dae3628d90a6d31aec8975367869e08ec43c5365869e08ec415922710f14d8e1218278a6c3090c156535f82b20cb254bc6110c2a2a5a9aec41d097d4d6e0f282f8a6b32dcc17086090c2218545298cf103ca243a9abc2e11662450a9aac1f523fd4d4e3de8682a6a31d442f5534f8f621f0c18f534d8e321d34398534b9662474a9a4c6e10d454aae35a92aaa68f179425e53458b1600728d4c35f0e871d043a1869523514d0e36b8740a5c3190c97053418c2a1c6299fc0bb11154cf636c8588a6771b64995530d86ba4c3299cc6db26554cde8ab93350c6a2bfa99ac63322ad4cce36b932aa6630494997c48708a54cb616c8b5ea6571adc37d53298bfa450a895d12b238d4c9e0a5812aa64b0b848e947ad8f5a1472991c1e50ac94c8630a8a52a63f472400e531d851a067c189531b8a861b4c6c8531985c20cda98bc8370e61452e31b914aa62b04942458452a62709448f453118b16160a987c34b05b2056419785e9243d4c361259142a61704947d45309846a0cfc3e45301817618dc14452ff8fae1dc40895299826645fc08383369a7b1d7444747ad8f5a336a53cc087010612ba3d6d2ff09ba2fa43d68d3d1a0605645f4834b09ba22b4577911d0dbe2fa47f3816f22fe0dbc7d682bd024a29e269ec7092602339a3d6c7ad189a4bac57747ad989a0d5413f922b0a321b7c39f85fd23d244b493487ad253234f4983c1f520c94bfe97f8cdaa60b4a4c2295303824a1b548efc41b23bd4bfe1af88b109ba339c1b08be925fe2bbc980c15910c21f44414921f07ba32aa97fc35f18994bf635b82f4a5f7181413c52f1a5e2345297cc1250daa121490152f7824a1b5490152f587ba02ec31b83f486530b6419452f3829e04c2978c3dd243d4bbe2f685f511054bb6342868d23521cfa975c6430496220a974c24f22594b9e03e8416a5cb0b8417a52e3829a04aa970c3610e894b7e3b78754a5bb079496dc61f0ad54b6603e84aea5af0d7c96252d58bb21c62969c6210e454b46123912ca59f0b8435152cd8786087c48dc91b08114b2e450874b0e314b2630886ad0e314b1e04e80c6a58b091c8a152b5883a4ad2955c6d925554b0e95d8538a5830dfc1c9473d8dba18fc39e52bf86ba498a95ed12b097a17642f087190e9a1cb295ac6af09c6227c89584bd11424ad28f2d1e508a54aee418882f0e96446495cc7190baa1cb295bd119097a4ad62f0872ca5670e6c22852b180560baa957c58b255b0e6c2c052ab8b5e))) (q (q (ReplayFast.packedGroup 6 0x134a917c2c7245d53b61ff80bb1e6949f6368848724f953ae11d8876a9d318e42c054e78c72199aa72c471025d2076903881d0939538e30b85648217043408554e1811a032c055426984d2181aa6fc03d0776481aa6ec3cb0111536e323840ca9a700c4a6954d9811e530aa6bc08f01ae210642094c2a9ab0f4c1c954d18eea1f1c18f427d87b25342139c2730bea09f2a69c465075153460aa8e06a99f00bc101446d88da126aa66c57d0931532e2bd82068abb079c2ae81eaa9930f341d454c786f60f1c1c954c587a2129aa61c0d70155530604780aaa97f0ed41cf54bd81c2030aa5dc04507a20222a5cc5bb0c2e1992a5bc78b038152d607e812ea96708a48b554b187aa12b29f3c04f27cd39de91a8e76a7ff4ffc08b54af87aa26a2a56c37d072952ae43988470ae9025e04b80990c0d52a623194a4a7b30f4c9ec5479844251e2a53c08302611d6e01c875aa94b053c9bf4e07807e039c04447ed87660ddc1cf838b0fc61fb2411ce07104633542728cb49c0f381c411429385260a7c30353fd81ee11049fe53cb81d6026405940ad815a4f2c9c854a381ee044aa50c07d010a103aa4fc083010a15ec2e853d187a64f42a4ec14f08c604baa4dc7570f8e0c623cfc04d077215bc3ab879f03f5526601981ea9c4f04547138498a29f04148ce47f18102453a0edc20f0392076a001c7f1240e000c1cf5297878e4a5a8aac0f122a9525e14b9495840a524e01580c0a92300f41de9206a91f026c8e2548d8c0252322fcc41d0bf1523613d8bc304f1522e344912e9acb164c6b254898282044aa43c857104d38962a3854917732ed45dc8593176d004600881d881bf037c7125485a40e1b9c3e2831ea76f023c0544bc38a8e15349db4bbf97862efa347c1c90d1d39c673887549bbb034c06d8ddca79f1d643aa87631cef1dbc9e74e718ede045a712c0930181388e7388e231c4a14a47104e719cee39bc2958e709cef14d42968e76a81f182ca0754839ad216346b64bc38b1a2f0aa40cbb70b1e2ef2a3fc0cb240d36eea3e8db30b3236eaa3ec58f0b2636d2a3dc0d9057551de2f484c2a79b398c21f8e7aa78313b4991c423097d480673d8e730a6a38b23dac7b5056d461e075840e9a3b1e643a44bbb8a2634724fac72b1a362eea4f1c2c10cc9274e2a38549010a020c2e649c587ae198420b49c182c2057401a49bb8c4e1b0c3e549198d7a4c8a02dc04b00b63b822bfd18709310bae0e982ea8abb187c89f446f829e4f32236d3c110310bbe1e584aa80b711b40278f2f08de119479b857f00b63cb481589230d7a157448c8f4080b70bbc765857f009e3cbc23784651e6e11c421f8f3f0896001c02d805d022a1ddc40f84990a5614a47818f35135303bc20742ef8afe013c797846f08ca3cdc236804d1e22463417786b70d7a3c2c78d89231e5a26a47a08225240126a6373855113c5248e1bd83948aff013c797846f08ca3cdc2388f3f089611b40268f11074a0f341e483c722d23d0479a8f2d1e1614a42a8857f087e3b2c8c686bd13a515fe004805b00ba12641c7857d8fce2072237c46f010a04c2237c57f1e6e013c797804d1e2211bc7a0857d025e052c7658f1b0dfe1b9c4e0843f252e3cb22bec46d009e3cbc018802f01fa0eb4765857d12321af41ca8f2d087e27d44e049199e361b9c491457d809e3cbc0268f110afa1a1435b902b0d6a51dc7968f0b087e15444dd457f809e3cbc0268f1108de3d04236814f079612ac35b902b0d6a3cb417d8f0b0aa22462236c04d1e22013c7978df51be611b40a78465079604bc01894070afe0eb223ad407025511b60268f11009e3cbc6fa8df3138a11b423a86a3280e074c4d48207010604aa4d4c04f1e5e11c479f8f37009a3c442bd947b0e7a3d044d489f58dce3c6a4d4c9f50a2626a24e2c04d1e22013c79789c50afe37cc6fa9117a80e04ca4e2cf37009a3c440278f2f222e3cb4a3e916908de3c2c2b48f410aa226ec4e2848713c551f623786fea8f715ec2bf86f6a31b052c8c654798396079a2c3c2230456161aa3bc1eb05f608a42c152e985ce4ba2a3ac589250a1602a11c56b045244fa83fc6a9284540de36b94569d733ae481b825b20fd504e24786c3282614e2a39c0e124e5473635091cca8e318141278251112551be21184c4a8db0d7c8ec546b859a1992a34c6cf0f954db633581d726d9519e270848f2449519630c9368a8c721fc37654618d9a108c336545fa5461cb2336c4e1257919ae33685ed0cd551762a18884a8b71acc39254598e324664908545786be1cfa2fcc5f92421451e8a39246a8ab1b1c270848b28a71c6493786e8a48b0ffc1ee86290c1a138438c8897111e22643fb91f30e9e0fd492284c0a8a314543a2527d8c52150c2c9927ca89f20e4447544d86be4d0a8e6c4db07ca4732a25c4cf06752ce63ac8b38a893187c13c54478b321ba289ec4e32279511691388a90f9520f641e85548f5f035415b80a9246a1ebaa21c83d0dd15106374927b0ae10be6172810105f150fe41f8866a87b1b842c0543b8b5a18e433154398c764702a1bc85d0ebd50d6960839306f611daa19c22903dd50c61e98398a85f0f4c1ca542da33212faa15c1cb0405503e31386c30b32503c3e55429914a1a6c2aa81d705e5509e34a82f2a82f505c452542583ca187c13a53b1a762) (ReplayFast.packedGroup 6 0x473a88fd50f0d450606357870508365732020c501223d00fe01f8041030157fe271935cab27138cac954158d165052afec3c30eb14de636a9378abf7162c1c3913eabf31b642c055f7833e3ce2afac63710b957ce24390d4886f1ba421b907eabe3015402b8588ab4f1894ad355ef89c6142490a55ed82c65592af5c1f510d157a60c8818d097a17a414455e783960812af2c6250b261b142b955e3954e246458d55e18b261b1437555df82b256a2aeec6290c9957362a195cc849309341248034abb70f941f1950f006a077c17955d98222111aaebc5430c5e2172aeac4290d45574e31791d6a0531aac81455978d56565aae1c6ab2b8540a63639028aba3182c2cc864aab9f1f3426185e51b2156162c195850b1157363688d90ab970a1c8d88572ab93047c24055c78f9e57168ca8857050e1934988c1f12621570e2a186c52b15559e1719566ab8318fc36e8582ab7f03fc08e55bd925a4c02addc70b104a20ac6c892270bce0cbaadcc3d1072521361ce884d28b94e8e43187a327453c068118f01035a3e2aab3c2452acd568e12185470c3e4b74ad195b6ab1b56340b454d5808600fc13953f9a7f253542b2532f8d8e4cbaadbd2dd29aa2462adac60b19e956ce0188168ab63042c0b4535b8d7a4d6aad7c2012b5b1b8438155ab81d202ca7bfc17104f53c7e8e887a49deb3bd47bf81ad20113bf677e8f87035a407a767cf1f1d9e3e8a78fc19703263c7aad4c41d0a120f7426255a78b261932a38d471239a474aad2c8570ca1568e1be8606ab430f441ca559f8c561932803c6d90b05245e0c480e9122d3c7678e900703263e82acec1e10069566e0358801080d4aae35a85af25565666a638568ab2f1b1c24386ecab2b0624947c15302390e9e02b83a700690bbe25582ef251d20e641c8862ab2710742615591a2fa4674240558f8ba21592a11d423010e0f4c0f38564ab1b00b4219558b8e12107443955898d5649f219ed471239a0cf2a55c6d50a860e74a55885f061a204c22b54238ad6508c0f35587a34615d2ac2c3cd0ba5560e16695818c3619a2187c23b05b207d418782872aff46543dd51518c72199c8a88702aafb40ec12f8ebca84f1a14a1354cda99a505aabdc69b10ae155412c864caaf349a4063809d813a474aabbc18d1e4155d6098814b05e955ce30886ad0aa9473e35082e5239e136aab8d56d1382135426b84312adf0f9401a556d885e0f8c269556b806a015caa0556980660e0caa0556783be0752ab2c2e124d9558eab186a109a54f8e17893e304e605c426c556389ae134c345842f05e6077c4e047c9a336488c3e4535187ba4d4498055618c36557e1238274a76316649d889baaabb501493681e8aab718644108685225d505e313860b13761664a0b55598dae1cfaaabc58f00395556121861b0c0d554e39491310bda1a1439f55518c1632f2aa7d3a113751e863d0889aa5474a8c3e5554d8b1a0072aa5c2bd059a2c2aa66c2b306d535962cc8d64a957150ca5540198b8a00629a5c71326954b2e30692caa8970ef4a66446d828611b2056c20f01591e7e10a879e8007013c001522589be4892a01c14128052136284884ca6631b549984b318e262cc245bc70b116d511636794448afb0edc2be53f187b24fc23dec6d30f79491627e9244898f131ca2553898daa4e228d6c0852359550e16c9542aa8318fcaa054698c4e51a2a91c22b2a45546e1e2951a918b014c46255498282528aa4bc0e3292d196e10a865a83b308640ec446989d611a2aa3c4ff26e5227e271889e910b18bc442552b829e54aa2acc3d70ab14f4e11493d2a9630554a5854b5829652d29e8c22927a1532e11294caa723083c9c8507f8c1641faa46c5ef291919561e68654a8bb18bca2e5545820e4672a1dc61728754f0e1e493c2817b032c05e5359844e4d62990c60d26412a5e3068a96a66b144c99a43358d960cd2094c6db025121c6365887090c31c2c430542b844250aa02dc04900b5248e1e38922a7eb1b749fa52dd8d7a4b722f8c3c911a10dc62f88370a30b0f1c8c2512180864482a22c34d288a2272aa1c235069a0c9aaa0c6dd28e94b2e9659468aa1f0b94a875191a3224c02713c1431c4d4d8e1609362a5eb142497a553f8dae472aa9ed4c70b01220e123835f110554ee26084130e694eee2ea85db277554e605d863706b6144c39a88a5232a1fdca9bc28d0bd20fe2a9ac3d9095d54ce34984d8aa630e5401680b2aa5f089c0f3552d8456174a2bec13d06ee113c1c7857d093554ae233812eaa53021c040826b26b200ac0595527809604f43ac55258d6a1592a91c65d04da0b52a90c0e524bd4ea607b81432751547e0a48758aa3b186c333551b82921b9c24f4009807a1f943ac80090715546607192728823191c208551782aa03bc906551581d602ca8aac22b22a9544e05180a10c0d3b3e0cd8eceaa2303c4115866105a9543e1718034aa1b00cc0f4550b81ca103a462c14d11895336a66838aaa131b7c41052cf8e264b3aa83c15f02b64712a82c2932a07038c04f5501a37a194223bc68b0d261bea00dc4790db6006c23b42af87920eaa153c2af0bfa0a9aa7fd1310d661aec5ba54fda2861aec2fa8722a9f7135c26c94f98852147aa7bc2e125f953d62d986fea9e7225c34d8556a833182ca0c54f181c2497aa77c4290a2a)) (q (ReplayFast.packedGroup 6 0x6026c2c861247200720c0c181188d217e118939e8303060442f44a98c2e5a220c0c18119d511460e2843587ae103a0c0c18122b61c2c3558be308a212a46768435110a339a21ace5d0d921aac6738b6d28d253344518ce3107e364448c843524f1221631392ca89534e9c5274451a74e303c5274181a2b61c2c355922b2c5e36140c08c291b7a36249d6841b10e6203442384511b7e164c4428d38830312a4371962f08fe436c9d38181090e29d4607c2cd06d512a6371962f181d0606355927d03024fd431f86dd09d61454254860d0e3222549578cc689531b8c23f870b2d4a361a0c0d3a724fa060438584a91b0a33946738593164b58746634a8b84865092254c4292caa514428a968b0bda17f42fd862309b6055c0b7817504f62db40f292d5112e223c42b914d065e21842ed8b2509522c9a0c0c6ab151a183438c8897112a468c0c08a8b27ea13ac28a96368303164c0c0801d14ea5954502527d8e161b8c26e968b08fe49f49fa84eb2d4a331ab1bc6e308fe1c2cb528a74a4fb1374b45927c981f11fcb3f8c0ea2b70b645f1485fac6e22c435596bd0d92217c6458c7d083a138c72d8c8d1cba5a9a72dc41d19161b24355922b190e4dac41296192a1231cc020c04118b511469158dbd0d9254248ec8d8909d6121c228839d1a713616371847f0a8639642438d8490bf5af436496370d56397442f8d992b16228472d8dc32c72484a72dc85f1cb63664b5e963711625424b5b4e5b8dc6362423f967e90bf3974b5e86c92c6e1aac42f8cd5083a138cb5c485fac6e3974b5e86c911621aac66a841d09c6217c6c88829112a456c27591d91cb55af6b5f8c18ac6f5af4b1296bd05b25b04a849636ad831b8c23f967f18e55af6b5e96bf9852138c27490dea8ef51dc19756bd98fa0b6460c56bba4264d1c45185dd1b215ae6b538cecac6f0b64b1b5619883a1aac6458c8909c6183438c8895111e36449b591f30bca321cb0c84bcad6f1b244118ceb1cb710743558ce70c1a1c6444a8e5b1b2110de3558599086d396e2748e5aad6b10e4a2153a7846a0cfc9d39223064d510e2cc944320fd589635582d9191631f464484e30c1a589438c5135a26a0cbab59d14f09015ac62f1832ead5f142cb5551b1a3620a32b56c1f52bc95aae1a582d90e1610740ac96a3098a5aa62f485e511c221e2b53c70510e636444508895275d5a9616c848708361b24355834b2662396494956a386960b640ac95baad43255c1d3847d2a6a1602b4fc6c323f94d1e384872d11464d1c450561d8d56106cb0e569d8a92172474455fb907e201c35584492bf61ba2b05c75d100621fcb05569b82ae13ac26b51fb858e47eab4cd27f2d1a36d2b4bc60f149d5a566c8882509795a4e2cc85410d861c1c35588a511461a6c41f84371b215a461a989baad1f18649b48b9cac371b1c355961aad1b1864394561b8a821664b0d568ba8a217eca7756898b5a1992b43c8272beb0f74afa47418a321d02b42c2c7054d5a0e2fe8278ad03185c89f53afa75e1c62b3fc48721b555beab6956f09a559f60b083e509b559ee31985130e5959e630d8278a6c30af413c93bd26c1574e2a195d28aeb18b42ba567781024a32957c6c7090e106c407883f08a24abc81444a98b2612a4326567599c6166467353a7867e4e9a8ccd1992bfd59ce08d82f0ace3182c42e566f81ee500a53ec33f14f9563e0c18189012a05a2a11c1e72846563aa4bc223292d589644791f32c4959b69de817e952f2a5c38c566b856a4c0293ec6ab198e339c652927d19c959a64518852a4a3331c6718ce7090e4942b33d4ef0bf658a2b32d0c321961b9c84c53e189ce4f82b31c5fb2cb5598628a9438acbf1b7c35153f9ac2a4fe2b2cd1310d161a34b2c565d89d64d32b2dc4290a2a136ab2cc16309ce474cb2bc60509b1595632194518dbe5142b29c6950e8954f631c953caca31b849a5564fa5aa36daa9ec5ad2a7a44fa33dc1590a1619ec25f50ef9ece441c21f90eeac9b141c90a53479b2247449a3564b8c6a1f2a124d05f04921362b24d01d1f76062c7f54bbb8a222eeab23c59920fe10ec374541fa83e223ab22c4132421590eac588a0ac835904289850b1a4959066cd85091a7558fe0ac867b2bbd58f6790819b201558ee86190bb087e3d62549ca930a1629f2b1cc7011b8558de63e8c8b191a1b0cb1ac50b2569555631e9554ac671a2c240442b88f611e421583aaa3eb1c3c32191f4ac63058c98c558998e6316cac48c86ac5f1b7c28a8740ac5b4074b15cf3703263eeab14c5152381589e8648f21035a3e92b12cc7d2bde316a124c42f08620924303530b890e4c2a78fcf1f2601588e35e86df2b3958861e78398a5ab4b2467144c3883a47443a584c325aa33aaa3ac3a728e9451e1ff84ef228e584626f9610ac3f18fc2c0561d8d8e586e9d59028a4a31aac2cc860b05e6494417a561989d64fd2b0bd17b08fd585602280430ad5494608881d7088e49442aa559d8a8e58529fcd59d27f1585696782e108564d2c9fc815f03c2255ab09c0e1013d58462779214a4831aac403883f0de21bb42c58679248244fab07c27302fa0bc2b06c16304964c92381c1f10e054dae2a1936aac1740a4b04d5fb0885581e2c58666ac0b4664964560389c63382b00c5ff0d45573636d86b705c22cc499251cf85c6) (q (ReplayFast.packedGroup 6 0x1ca4470868b0be613625d7cceb1757139cb334a898986322c27391310d762d42449c04106c2130c36486ab0dc6321c31d8c8b165258a438582d908fe362420d8487024a39e49f2901d11c221cc7f5880d03224e223a1c4c30e86311c38582d91512224c5d58dc31b16493c91c8db8975701041a389bb2d26228c4078bab249e0c246c14bab86123622449ca8905b21c2c36486ab1b7e37044498d8709ce10641849699101a15044394a8999da10a44498a89249e33aa544c2d900820d1c4dd96931b6e2a245d548939b7e37049278a89175d1d0e2618c8719d517ae1848511101e59a2261c4c300821b8c3a1925106c2311c16c85eb19ce224c5b6913592320794adb92dd07a600cc217837b2a82464c592d60f27c5224e67187050a82166459245eb88521b7c28a967d19ce17ac5b6801f88522464adb92dd07a6007c013803307c644d444945eb95d6338c315823b0c1a145421482d90e0a1b242a0843709ba53bc26a83db02ae17ac9138860886f183438286ab0e321c0444b88950d3620fc21b52518e86130c0208365057a33b40208c4706ca090c16c8b6d284a339c020834728d25a4c67150d98a2634d2548ce791b21238616c815722fe218470188e093ab1664abd44c389862db24b9c6bd1515130e26187050dc61d0c30d82cd12e611fc6768c47198e18ec16c84870cca39e42c5961c92e7598467648c7824a02ec7dd812d1e6d130e38880410e560d94163863d118e130cad192d5111e446499a8ca4918f010439583650c7a1c1438886c90d5613743a182432b46186c4b98275118e338c62381d703be150430882d92ae213ac9b988a511461a6c6c884390aad1d0e02084c3868e311c52782d9274d12c61d38588855b139c94e404197c6010426192c509624bbc5d884b100820ab43a149138c1a1c62156c04109864b1425892d10d2a275415692ef25d20ba4894815f12262a4410584e921be41cc18190ac9aef0f3c20a4a9780e20472548c4e31739244e31f8519122651d2156c041098644a40af89d509624b4434a882105d2091c97486e30c860af415482ad277a2a448b482729523190c15e82ad29aa14649b0925f074e187cb3b49d580824864261cb6d008212c497786ab261a0b848a19631263217d40ab8a911c8a4c2c2618823152e2bac4ea93210e32223c8f995ff12ee588c2828cc6952f010425892ef2c62208c274930d0dc6272c58c962308fe2a5a4eac04105c2391425892ef13ba436436f935689870104b1893192616056c02084b125de208c0ab8a91228617f4170930d0d56335420e84c324fa211c928804105c239148a182510bfa4c3497484b10dbe51d49ab8d7713a9436602084b125de0d5486c527da4fa13ac28287450dbe2c4a985c0412c6212c4a3695090a3135deaab8ce4952f35dc1aa95f2952301048a185fd261a12c497786ab0d0a1af4410874509d64c2c93e862b2d2e208c66a841d09862a4425f8865056a20a432688990b32593a548ca9114de2a5a93ecb2924fa2c62985cdbf1b2a49f62718a97a3322a5a258c4b119d9465e03e82d4a26b531cb5994349cb32aa4b358b7c9a7b1b245758ce7198e36d437088a519ca468cb5644b196da010425886c92c624c34a7e931909ba055c66a841d15d636d445091d10a1612fa258c4b119d91c062a08d3d259112c62588e5917621b24b1a44b19cb20104170833702ae12c436483592c6a1c0439888a123a256a469c416585d2059419b50d98dc611fc8bf930b1b11396672c8cd48e071b843814e59808258c45b64db586ae592a6d9c2cd2ac101060208be29517121c355960a86170af454540418082456418546efa27e531c8cb430b988e0b64364830b1cb21aac371913524fa11fc9978db91b6a360c91584870b9236cca3e95c321b2211c44086ef2bc94cbe93e9135188e0b64364830b1cb21aac2a0958b108e2204676922b0dc6172423f86c90d56339c2cc8cc719ca121caf286ef21b149f6185804119da1b7c39f85ed24f34da45b646ef86061bba89ad13519a948e620d961aa26b0c2c02084e72aa633b2185cbe3188e0c2c66a8c258d861aacb574c2384864d82185c041061630949278c229cbb10a49a44c259cb20c2c6128c4700825a442cc860b0d565a4c16b8b470d7650a2185c30b249e0102185cc47069a0b6472c830b17552a2635d834d05b21b0c27393e10e462a242f9823515192eae5d78e5b17550c2e623834d05b23964020830b27c22a22185c0410d76311c1a682d90d861c2c355823509ce1c8c2f98a8d083210a4185868310e6489c450832f2d36484a546c34d05b2134c26c84eb02ae44d43984a89951a2a2472dd69313753966020955b19da010430c9369168e311c72c86c300821aacb57968e9cb30104643c4e72d190c2e371847f0a8239642438d82861314449c441818d0a1c92020c18100820d2c5f142bf857e10d2020c18119162f4c3828e5d061231f420e8c8723b2396ca8484eb061631cc997880d23a20102643c181191639741848c7d17a61b2438296252c310c263878bd30d921c1435586e32c5e11fc639841b090e0c2464495890a924fd436e84eb024a4cc4406880b10fe565c81482fd0b322d6c4398c851c061af488b430988362f4c36486ab23b248ac2758c8718b618bc1ce94ab26620c248add587102139766468bd306b2) (ReplayFast.packedGroup 6 0x1a6caa58cbd12ca25a4572861b0c7a090c13c82750162075c0ef85552ae2162c2c7951d1976103c1e489750a3d25e63538611230e208c9a684fb194521f64ea823f0d4e16941a686c910fa137465c897b12f233c424782cd0c36380c2ed85d50f96229445188a7232a20fc3a78ca70dd21bb427d94ab0b160c5c18a853707f60ff4333947b0c7a4c045764e03a69a13ec653487d8576275435385a5069a1b2416c8cb9091e13943a1841919ae33c4166861b194e165627f9335269a4aec29b88a30bb60fec41f8a8d0dd217ecb0342bb869a1b2470185a48173484c45291a3232a0d3436481f5003a165443e828701720aea98ac6a70b4a1b245b78611069a2d9c272934d09f62d928c3c4f109c24d3271ec4ff2699380e0ac931693ab1a9c2d2834d0d92189c4dd860d110a229445184e510ae20fc4ea94211a93162c5b38c25923232e24eac9bb114620fca07852f288d230e026804b062522a611a8a56913b4dc426247b192ea0e948c3479b869a39743e544bb84761e6c1a2c3db151908fe19f889c83f30d3446189bb114244cc8e881f9068a08fc454927e847f07e41a2823f09e20d3446189bb114244cc451883f0d920b644ea8cb9281e511c201852f28fa1aa41a6940f282e03744dd88a50d3641fc305854111461b2416c870b2762364418b831500121ec425d879b056d27564ea8cb8868b45641a688c31376228c41f88a50d3607e436482d90e160d1465c85410d524ec483f94471b220c5c1bc842328952756354834d1376228489988a50c4e183c4ea49b589e2484c45089b3a3a244cc98749159232079496e83d305e2506c54848c383f2169411f8cbd03f213c490988a122664744b4688a989ba4c3a11fc6c90d5608fa3cdc70b0c6a08ec42e45a5a4fa32da210c6bb22610d1661281f983f20d14210834d1376229c3a785a524fe137465a848f27c6328a2d2c34d05b2335c72d89b3136a0902210c1f919b6107e30c936916d50d160fc927d1a9d09061a689bb114a1a6c45186c905b21c2c2a086a9282e4ec4a07907f1b22037418b831508060de4940423f85b21c2c26f84f1083a5aea0fccc87249e139c1a6953b0c4e26eca7e88a51146203c0fc8157047e09042f986090c42136426b8a49083210a427588a9299a1b2498a8d488483139c9ef8b66847f139c82f834d1376228c41f94fd0e1a1b2437182d90e161aac2478e5b0dda2dbc35d93e127be50742f984d909ae106435084291b22585c17981331c0644841838e3c83f30d344dd88a122660b64197823503f229249f08b6683f30b641a689bb114244cc1978235047e09042f3832910c2228c41f87b90e2a1b2438586ab091e396c6c886e90842107c2d28593068a1f5c3cd81f90626012c00b88c327c22452a9dcc87197a321c273954302ae54ec2f984d90d1644c2aa1c6ab09ce1b24a9d85f30c42550c11a8a52aa870d3416c870b065e21dc54687cd0bba21d2a9dc4e727be2dcaa7ec03f196d27564ea9542a88f1aa4a2354eb87fe329aa6ac4fb23dd22a611a9543288a489c31388a928da3572a66c6a913a9224e93e848f0d561b2437182d90e16112c27b841b08fe224c90954ab8c6613eca0953bba776141cb2244a9895245a2a3ec32f0bc617a4a9d54778c424da2a36c4ff2425512691388a90fa220a421185030e6a1784262489d8d921a9c44e53e389f60ffc29b53bb8c66141c39a4e5d8c6a4f8a44ec2d9069a4eec8cd889d1cb950f612182aaa86b17cc2fd8664a8531b843208582a83f09941368606a7c718cc58153ad86ca0daa9cfc37323060db29bec0ff251d161631c8584a6c321fc88c8db515d14d261638364a65f18d4a7545eb86b217aa985c2b526f94b561239448a547052c097527d807e2f8a93cd6632c51494635e93f89cbb4eec951489d911e178c8a6889c9a7b152472e49758c8250f2261c6e10ddd0c2631c86e10b5a1602020c2d9065d00fe02084c306be33b401f84c300820d74928927900820d1c5758ce71376228c407927d12ee25d467183090d7218746638d3d2b3a2db293ec541083a1c1c36486ab1b6a228c6c88b6d05ae1aec2a78ce72cea182ca145279807e186493c5251807e130c66a923989ce596201fc04109860d7c676803f0d9258d4675403f8082130c1af83470d5600fc91c8d991046366c4428d94a4730104261835f19da130c02083470d5633ac673923909ba221272cc6ab2c8d00fe66a804109860d7c6768041007e0d9c67584c300820d7436486ab1cb248e64bb8975253900fe261804106be33b467584c300820d7401f84dd0d921aac1b982cd2471396626e8aeb1b6a22843a592d516da4d045488a4e807f058c01f833b1cb20614010806f2aca02ca91ccaeb1b6a22843a59341149d39660b1803f03060cec54bc023152d370616c870902b25a8cae794769b7f041c0994db79b6e0c9a6dcc33f261236de9118720895318e425444c38986311c66a86c90d56107465296a32bbd360e28296aa975f4f94593c2cd06e52a460f2960e8e875a9c2eb85dd283e1c62261c4c30e8633ac544c4e711c3188439448939522228a3a1c4c300821d0c1b0889315122ebc4708ceb09ce44c4394868b0d7617cc26c8157149e0b640208347046a0cbc3e791951cb12386371847f0e1601041b086c90d5636fc5938d8709ce106c24381252262))))) (q (q (q (ReplayFast.packedGroup 6 0x2a024dac60d0e3222643a786df25c213ac29b83ff1a4e2dec48c8db914bd26ce44e8cda92f749bc8f648c3a592513caab48bb913a336c45d88c2906b18ac1ff84fd017625ec29b81f1106a16243fb939892f713f405d8537051a1e8c41749798d92164cb568907a4f647b2461c89d19bd22ee01f889d0d920b648ac8cd70696123c2cc860b288e328c45ac83f07fe22d245cc751051911d638786df0d4612048be814f08e922d643388330f9a14dc325853f0bc6064419748a98c3a1ae424786ab100e20fc3a1489389c6224a44ec89d09be49f2261c4c31152011467048a9808a22742718d0a913b107435586c911270d2c6e0487585b236c2425c7190c1a3412261c70309851e6e3ae888110061d0eb0491ec8e071864022936916f1130e0228ce1007e123c35580450d920b6438584df0e061ae430e84c30b1647b44d988808987137c20e913f070e110c401875d0a86130c67f47038d561c0c8f688812b16150467b470399ee15962cc8d04868b15049d59446849b08ec19342498c520ffcae84241a266474444e41f98916353208cc61b0c7a278a07dc40d21a501160fc85a50172011407d82d9069a22848998249046a011405c81f910f2337a022c0b903f21b24022879b0232092411a834d017207e4022870b05b2228c35486c90a82364445287b91186090441f91a30b4a32bc5798cc12aae47b467e858b049a106c668424d8e06223211fc58b23d9046612480b903f2011436488a3107e22942d28119047e2bcc67a8b771982185c35e91ed0b1644fc2b294c72856161442f8cfc847f02e40fc8cae8233397442b8caf15e6340c15a860f017f0ffc32840458b4a51b402280b903f222a445186c9107e02e42d281f9017e47b466040bf914a2284899823f0e160b6445185410d921aa46c882490c260d3419781570f72230c120863d0a9e011405c81f90dc6162c2c7898d1322330467e8b77083633444ba95af28521b8465783a503e244840ff863306260bc442e8345023e046408d817d07b65a84044824d017e0292124c045017207e452b4241817207e41208d02847f092436485a5114620fc8f6823e8977189c32542498b1622848998711008a02e40fc834d05b212ec31e82c70e86137452b8235065e055c67a898d13222ddc30b86bd0cce092489f83e30f630f3c1c9474389760b1c31e858b114e1d3c4509133114602e42d281f9069a1b2416c8743065e055c67a898d1322330430b848f16ee199c35e83fb2bf614dc08884eb239e0bd23a1c045017207e445444bb8b16228489988a3114a011405c85a503f20d3436482d90e1622a419781570976137468186270b26295c67e8cc10c1e1aac2478893068a36446688e7912ea117c8ae43458e16106433e834510b912ee0fc85a5114e1d3c05c8d031982123c9f18cae8577162c37388752a39090605c85a503f20d3416c8e5b13160902022c0450d5608fe05c81f91981011636481f90b4a02e411f82bb0f362294451883f05b20d3402284bb23461c2c5798cf50a82555c6c884191982123c72d841b0dd2162c67e8d0319a20b34ad6942b16490d162f48344808b0aec11f80b90b4a07e436488a3107e12ec48c92dd0d7a162c1e980450dd2123c58789c3283a08ec48a92c12bb62a3215dc5a5057651b42a082bd017216940fc834d0d920b6438588a3107e36441218cc1091e396c20d86e91a0633442c5858f0c3618f4a8e8cfd0f6209e215dc0b903f20aea25dc0b903f22dda15dc243057a33d4a128b76847f08fc05c81f919be26d42d2423f83f2208a07dc84b242502e605c823f0d4e16941a686c905b20aec26e87430b2a241c50888bb0d7a12ec2ed86090baa1f2c43b88b9116a292445188a701f6123c920874f2bf61ba418b831502261dbc52384fb295614dc0df83c30ea912ee35e84bb0be60f941f19615137d22ee48586a7269a13ec52342bb817208fc35386c9120e28444bd86bd12f20aec2f983e507c622eca0e93f8937f1c449a691e309f613dc45e8a612a1e34f452e497b817208fc48586a70b4a0d343648e3d12f3169411f80b909ca2922483c6c9069a1a9c11f80b90b4a241c4bc85db0baa21dc0ac8a4c92f3461c9a684fb14bd242e3088a50920f138452642bb869a0b6415d44bb8e8610649a6871909d6223c26d9119229a380a15dc74308322a3426985db2cb902e64ea86a70b4a0d3436484bb057613742ca80b90c3e246435e858b2c2a1ba448a848f15220b344df40b98d920d3435382bb09ba165425d861f13aa08fc2d28b6716e6241c485848f059a1ba4376858b062e0c544bc8aa10c6a08ec6da88a70e9e2d9427d853701720feca738b7092f318f4a8e83fb16ca13ec43ed2bb0a6d1656440887f0e9644649d742bb8976275436482bb0b2a4b7418595b706fe0f8c546822f047650941668aee8b2b0aec25d861f13aa1a9c2d2834d0d920b645b38b73091e13941668743083216545b242bb89761a9c2d286c9057632d45b5848f12320c2c2c593610dd121d61fd853689771b241a685a50d4e21f430884bb09ba38f225dc87d0c22150435385a503f20d3436482d90e1625e498a921312f62294451887509754c5627584fb193e1394a068743111e106488c914d09aa380e3e581572d6125ee364834d03f2169443e86a713aa25e430893150e56484c9a688a509ca) (ReplayFast.packedGroup 6 0x174a4b6c13f0eb5224e3a8881490971fe43e8475f883a224a3aec6dd2c3d0d1611d95bd10e900fe11482f0803f1c2c16c86c9003e10dc425848708360d1426e86ab0dc600fc23f84df09ca39e45b58b770ebe1d74643927f0d3621fc5b98e5916dd212e1a284dd003e1b2416c870b007e123c2728cd12d1a49fc66689b5199110de1a284dd003e1aac36486e305b21c2c01f847f091e139473c8421086e33422b2c2d506e510de20d897a868b0d1420d801f16d225e41a2841b0832159400f86ab0d921b8c4b684370c7600fc23f848f21860cfc4258895107e1bb453984eb1502186c5254a738e7a472c34286952aea3eec183942722d241ba425d2c91496380c664443792da25e41a2841b0aca007c36486e305b200fc23f848f220e430c425833f099610dc7f5832521b60d8489a8a4a940f0214973496d868a107420d801f19892456a159598909729cc35e8a0712f20d1420d8565003e1aac3648ccd12e225b43068719112a223c41f914d23da24542c585931496332c11a833f2246212a539c979068a106c00f86c905b210de66684371991281e4bc83450836107400f86ab0d920b646bd860d086e1c646bc8895107e47b42c589191b7229ca4eac1d1041525e61a2841b003e1b8c23f803f091e441c66884e70836107466248738c76560a425c6dd2c3e4a5c89f4703844e0dca1a2c5e7068a007c371847f1cf10d1635583450bce1b2438582d90aca007c439880d11021ba42c5803f12f21aac6c888950e3218343049341199a18ec33282cd14ee1c0c50b48358b16332448c8a4a868b0d142f3801f0d561b2437182d90e1600fc23f8e7910e620344bc8cd08e07185c4254345868a321c4ea43458bce1b8c00f847f068a39e4668803f0d561b2416c870b12f50d162b2801f0d561b2416c870b1cf24564439875d101a220440186ed0dd2111c2c581110e0620d44b983450dba1cf4b0f84eb256525ce2c9858f176d0d165da8345177920d65cc8345172d1c0e8ac86bb28ee0bc4a0e912120de0c1c0998fba8bcf123c93e4565808a007c41a85650c8e1aac36482d90e161c0c3808a0712e6179c2a185d70e3222544478807107e453422384430dda1ba41df83150b4e20b418b8775022603dc15d49738d92011400f87030d561c2c16c870119a6364444a871919ee37043048972940f007c022848719a51c0e53f87030ac925ee439880d12f313e49984565808a007c41a856491874744435484b8d7a1e6e24786ab10e61e6a2b2c6e3003e11fc01f86ab008a1b2416c870b118636442b288951095230e2478e788acb1c2c16c86c9008a007c669961d0aca342c67b86b90c3a2a2a45ac04f0096115241ac41b19a50aee1a5832e847f0b641a5818b065d007e11f82bb0a2a007c26e94ef0bf647022d1c4dd06c25a2a00fc23f0576598400f454592f64b2200fc2bb047e145439e86ab106a00fc24782bb047e1b2416c88b50c1a10dca068895107e47b437685a30b260c5c28a86df25c210a4b3e834b0c1a5034447914d112a201c28a86df05b21c2c9d3801f047618ac43081572cb60f6c8eb867d0a8a111c22180f702261dcc3f3838c803f281c556801f165522d61a58b7305b220d49d3823f0576145436f92e10dc62bbc45a8cf1226a294a45ac8c319f120d611f82bb0a2a50e411f82bb1756145436f92e1007e340c15d86df15e60d2c11d897919fa18fc2478d03195e25e441a8cfc85770aec6da8045163a00fa15dcdc1116a08fc21486ab057638f47018e5d20e718546dc4e5d808a296271ecdb514fd380e16681e516490aee01f848f1b6a22d435580450d9233dc6858611259236e444a889914b220fc3a782cd23da1bb4658858f09fa33fc31c82ba9b8301145bc4db5916a321c11f497b8b1e25ea6d8c08125b129762f98722916b0d2c45a803f008a297458ec4e51a15297601f88b514ba011436482d9163a36c468593a719ee26644ca8b79122a29626d8c40d21fe2dc61ff8cb0963b10dc68548b5869622d2548c60b151b1664a23943f136522d652e823f09ce493c01f848f008a1b2416c870b081a22d44da8cf6916b22d4a7590fe916b123c3058599288e22d46584a7f808a342a52ec0451a0926fe9118874936718a41ff864a91771894325489d86922aca261c61d26d108fe16c84c30dbe227445d863b007e123c52e871509ca20841a3836128724e9c57484e9220e39fc22f823f137e33640fa89b320e6185c104916723a926fe31d86df137e0c2430d8a7e847f139436492c91186225466c883f047e587a540c48f112a226441f874f23da482429b4a5d913a297466f4a6183ea46c4aab4a5d9176275644e841e937f1c3caa08589006600ac0e892869367335c364858f23da221c8d1955715d122ee45d89b309ca49f24d9c8bb09ba130c44e86df0d920b6438589b3007e123c4da89bf13aa2c8c1a4823b0c5625e46d48d2f07fe13f405d83f70b1647b444387f710ae0fd42ec864a87ef18fc2c1961f03e20e6c14683f713c71fe43d549d5a4fe335a4dfd24d098526d635596b5068926ce6d591310d762e8a45dc4c3113a1b7c35586c905b200fc24788bb1366183421b8719112e225444791950f7220fc8a691ed0b16164c4da89bf0c7e160c0f889d5069208ec315931d10c12756af18db9140526fe16c8b1d1b3a2e841a48919274e)) (q (ReplayFast.packedGroup 6 0x2ec14581f1060e160c0dc85fd15150a2e05d863306b254e4446828b009e08c4a3d4d1d952a26b448d4bcd82ca02e435d8bcd26e60114450874b1a3a357c6284d1d82ca2f34616c04518812f365e68bdc83fb34740fe4bcd979a22843a580b91abe1aec5f64bcd82ca1b0c398967b06a62f32547c4ff26dd05965479151185a02e43088165281a223c88c86b709fe4dcc5f54d978e9a1cca0b2c6b702ca34226afc611281934de2429396951f1adc65f4687859a4db46cb41658d6e33a435b8cbf0d6e2fac0b28685239613ac343863b2c522a3c05c85410d6e1a948cc8cce8d0f1a1c35b8cdc951f05943428dc90d6e313a343c6850d6e02e42a08165185a1c1430890350d0e2a3c3438c2d017218440b286a50d0a472c2759304984f08ecafa4a8f87ba357c6e4911d18da2c3411d9687243d1a1e35b8c2d206a059405c912d1a6e581468b81590d4a1a24343935d2b2613cc1ed8c272aaa41cc5474d37a06a345c69b8b01083a13cc11d87d317fd44b635b8c610d0a37240b2503589c632fa725d5bb098937261af88209b071b546c14d978c3646ac3344c319c9640d23bdc0f5026e1dea609c31307365722596d15b08ad059635b8cbf227a2cb428981649283172488841658d6e1aec0b28d0682cf12146c74165817230c430586b702ca50346744165965a30c431386b7111e446439686cf0d9a304c5968c310c4e223c88c872d0d9e1ccc6cb8347242e1adc346868506a637240b3930d02ca44b49748c33128217f4a3a4dc98d6e2f526cbcb2d1862189c05c860b1b921adc35d8dad1b2e503444791191b922cb435b872d0d9e307a89ec6b71959372635b8cbf1b9202e43088b2d0d6e44f46564dc9965a02e42a086b70d761a346e48d430c164fe464d930d166a18a4383835b283656a40ab956523a62a6411782b526a1506e41488a7266a30e29fcc5072c7d4f863138732a3af0fc48eb52f989e64be28ccc41b090a46629d8c58d11154c1620e84e328b14b0611a833f0f914ad6b4395eea5070ffca0683f12281466638582d9024a1b5498248fd824a23f2426c6d110992cb65968c2d8d761adc6834b2d8d6e32fc6188c2d165a02e435b915119ba139496488990e9e103465684fd07fe44048a08515199d454635b8ce898631adc6804c2d8172268435b95ef19592cb635b8d0896374664a0648bb8b1a22ea576c7050a82138cafa8897259126862719604817302e435e86b719e502e635e80b9197122de8f9914d116d2156342911c886f0d8441040b9a50630c4361927d0172183495a940c81732c6c35e8aed250630c493e8855281a175430484370d7a2c6c596863901721b0c24784e50d4a1cb495d853711460fec41f91ed0b164b0242ac85513412bee10f848f09ca14dc1e193309343223c88c8b1b15f521563528c310d864a0c93e848f112a20fc37691ed043e13944038a9511321d3c4479119086e1af42b680b924121cb429b81450c66036c1e185a710aa26840354b2d965a4c346164b1b98621b0c941927d091e139421b86bd0d4a1a1431a8b1b0b2a1f2c8f688a51142229c2c591950e961d3ca0685db0c12183427f853707f645446784b1b86b630c257dcc310d864a0c35e8afb068e4ec456c96312c6a2c6a57dc6c30f9618cc57d53b186a630c29d7c34722854eae1e682290ba54e66306940c83c750ac0f19584a70b19743034f1f9e3e57ba9b8c3fb2b054b661a39630952b00e401e8448886f4a0c61886c32c6a4a0c61892d90c6a1b0c54a83470f9622843a584370c2a503493e4437886e1af43468cd7254e2942973c0bb1e210b7616e80169b8b05ac1b94c31a5ce1af467b4c1ba81a13cc8cc4a95886e4b9c96c827f0d7a4ba454a820b183630c40fa835520c9306e96c827f086e4ba41058a9526e24a0c21b8a950d8a1af4b18963518352a5621b92e725b24a0c35e86a51b8a1b0c31a835b258a2a543e588a10e964d04b1884e31b394dc61ab9306a6c31b0c6dc53318a7214dc0a280db29354b9e97386bd24de312298ec35f2c611d161af91430bfa1d1298ac68d0d16058c8e9860509b54bb6321873ea5b34b6498684378d7a10da973c01f0d7a2f9296cc6bd15d94b0e31e92c1858e199a05cd2830d7a13ec9868c5d01722fe295ac88f223213fc8fe52b38d8a18342c99452985b323c00f8c2ca50f1834af2944f0e3149261ff961124924bd2941c6bd0d7633d293fc80b23bd49ee31985070e5949be1af92ec9adf007c61e4437989210dc5f24d6b8f2a1f626b3cd671ade163c6b54d659aca520a909c6b52425490616685bb0cd5484e36b8954a4131394357848f0d864b0a8f1c3cb0759475e27c93848dfb1b6c37e51d5859a59e28e3d5132b6146c641b91c7262e1ccc414866f0baa4a0a8bec1251f7d44d604d8168a2470fb47dc4e79a77a3c8272ecf3f03263f0a394c4e70e51396627b86cd23f938f61ff860d0a6e0fc438c4e038d861cb26e0c4e1259136e627892b49b6b13c4399889f114134f63398718976f088c0e8828f04050fe63fb83f88d1f083c3474bab8d661c8a5cbd08b1eaa10fc8424b2ba02a407421f8f4a963b18a48df4a8b82ae4c92280c4230a02484228bd5730a2e4b2253fc0f50eb529de2a3969c94e713c4a304a5d8e2234f22bac6cb0ae926d630695b492f7139c0b191d30d1a297443d497980fe) (q (ReplayFast.packedGroup 6 0xd1c31b823b0172059405d8a61096a32ea957c5a3002e1a1421b8cbc8b4723a40b28cb70172166430885a309c24b2444b88571366327a2d1c5a319691fb68de89b28b474abc65b80170fda190c47481650172166430885a3112e215c4d98d0d06c251422d1d2c90b4632ca957ccb702ca02e4363848b1522327a4b3c15926be1a0425f47ed91d2059405c86bb255e4adc68886a50d7602e40b288e9255e4adc2cc801710464b2444b88950d36468c41f907f234e2b9435e8cbb0fda259a95bc5990c2232dc4d988650e96208c96452af8172059447492ad193e16643088705002e32dc57286bd197626cc11d86c510ca218cae98a910e960f6c24592c9255e32ca95ac69b2ae54abe26e94eea55b34c4620529b8846056426249418e7a2502613c50910ab05641ee8c270f9e209c9569366836b13f41a7815907ba06d442a87cf104e4a6a956c681098921560de80bb0c6e0f741a7823b0e1615048ca87f7184e21b4980828d25ea182c10883fd87fa51ea3c1c855002d06d60ac83dd036a1e0c8e8913325371314340919e9a3b1b1c1ce862f1a394a360b1938a934304944d04d31a4de005e00b8d311985469e36391a6a4f70b343355263803e46ae19f8a3492cf1b14318857090db15044b348678c364d8a378c60b13660ffc433886d0fd220fc3a785530aaa1bc429e8389043206f40df949a9a6302e4698801702ca12d467f9151a4fa151636284e50a8944f617881cd04a544b63089304a1db05e417850d58c3651aa6b7d195235d34c600b86bb1a1532766b78c9c951713f469844b5802e059425a86bd1986314c4cac01f17dd1af60b286bd24fa32dc35ec995096a02e435d86bd18822a2c86a8823196a4b240ac888f23e644b286ac6b70d7a05944ca80b90c221a147828cb308fe1b1c2458c9f151a32f4463c821193e32cc1b08bdd118e2b92782c63f2c512a2e27e8c9e8d7b1af427e84b5227a059235ec6a5132a13940b2848f0172357c44a8807152a22643a788970d3618fc35e86b70d761a149578539037e06f486a84e9151619e42c5875d0a32117c883467989ca123c6af8895100e2a5444c874f107e225c34d861123da154cab986f10cf21b241c48219088e4cc40039402951744149488399095e43b40a7815307123ef48558f65009603d45458f04a1ab059425a90d50e7944f661f801f17b5435628a8aed98862a0600f8bde932b059435d8cc1096a314400f8bec896b005c35d84b51a1618fc3429456896b005c3458685132a12d431f9456934302ec77044b589ba330c25a9602932b005c576899519c22684ab28a59198602e430887050a824c3457a8231256a32c24cac01715da2684ab28a59132a2664661816501721a94346960d15ea44f4682863917de51c436484eb23a617d493e8a812591268657680171342435289ec5990c560ad48df49a182ae2bb400b8cc30172268400b8cc32b5232c286ac16319c12bb605c915115da0d7c9fa84eb2592223c8f9913d2bfd2bb61af91510c7e2bb40b280b90d7a1adc35d868527ea13ac9648895255e58c466285e709d24354948845f1b924a328a8d151263a32d28add5ed1491454605c835f27ea13ac964888f23e64542576c01701720d1c5768cc327ea4b2444791f309d658c465a9151a25a44f60ab9318a25b130457dc3dd193d2bb61a392d92456005c67093af002e02e4308822f04962bd45768cb0802f059400b8afb09fe49f281ac6c3206921c62c78870a22b138c9645035aa9e511a68ec58f2881301e35d8c6295f7005c57d801709d605942898bf1008a4c5462a4bcd98ce01146034afb8a16144c6874a8b8b4226b610c95728473162c11c498da3e64ada209c41324f5257e4af891a92cf184c8a549658d7632ba4b1c4dd096b058cb2b932487c305140e0920506310b760228bec85b701145f441b98f660ada00bc165002e06e493e428b808a28a200bc165002e08f60228bdc802f005c62042398c724ab200bc6bb19820a2c9868ae512ca1a3495380b902ca1b0c4b292c5068e1cc4450874b2366474445288a32aca055c190863504aa059405c86110d861c1c2a086a5196a0d043eb8bdd12c6259c00b885d096a0f7c1f08d9105b60b7200bc5e9047208f42628425084e005a4b2c1b914d24c340b280b90c2206e42a0868b12ca137458486c30e0e18d4118872d114a21741ed929a92cb4c3405c86110e0e150465a8ae526de08c445295f5193d23de3138635161506e65e681b911ee1aec26e882312ca25a494e48f7979a06e414588e98d763302145c1650d8602e4352861125924d34447835b223259ec9868af683730a2c0dc8bcd261a23a40b286c3091e02e435d86a5131a1cc445188a7100e20fc3a78a9523da1bb42cf85a12662013c02688f72a7226b24c6c6bb06b62b2a474c165091e1b0c05c86a50d1a18446af8db9269a4aec44a834706b6201c41f963124c62a548f686ed11d22bea446c6c32d3e4e84a23428b979a1aec26e84e510461a340b18991131a44548e941b9979a02e49b988a10e96357c0dc898109ba1aec4118991253906e60b286c326e6228c41f80b923da163c450874b1abe1aec67e86850d760594352848f0d8602e49b988a3107e511c450874b1abe47b42c588a70e9e14dc29c930d01b6201c54a86ed062e16842cf8785114a465468e8af306b2) (ReplayFast.packedGroup 6 0x1a4434486faa22b19841b942cf8a8e15340218227059e07a287bc4e519854366265851ca0531b9c8c54f29aa0e474a793c69f0d120bd2782c03b04322ce2755c22913b20f6499e4daf8a9a152c6d74e479c6a391c12d8de09c8b089482d4e03810201fc2e64daf9382417a6c3c22703d1350637d83d9243934c6082948e9a3f0f642e6441587aa105268ec3d710d134562fa85fd0cc9343600b8e4526ad32a61ea84ae993349f46744c55a04243fc296910c984f4084883853521fd305630f85af2a49304e299853121f9304636184f109be1aac2f3898d28c5301e2f386ec8b8f17142e3808898073cd41f990f097cf1a9c9594bafa20243dc1f68f3e960b1b7c21489f095ff18cc7014a638c7e1b74af84a439d56409a4f7c5b32bf1276602194b288df0f2ca69846e867b276419e89ee93e3014c02b848093df27bc27f90d893df13ac4f889ef14c5276e34a959093b30cf464c851318bd15d636581f523ce0d5c45288a323461ee4609857487131ad42d78388867b2c141af8aff067a058c521433d867a13f42878d86867b0cf427c8d1e867b13ac4ec89db06792bfe57f962f18e92c1662f84fd19112bfe2878c5e95fb13d462f43df87be1312576c0fd264d2b8e02b94dc952b0d641ad8ac8951b13cc27f8dae94c7058ca38433d82c60cf2530c21b28f5296e8ff957f0519290eb2d85fb28a123f616c88fc947749a479944b583be12d2143c631050d27960609273262525960c68f28928f140c211944904820cbc45085e30e690cd68f091c9066924b61b09236922b19d48cd45ff802e1c442ff83e5223d231e388960109b522d63658734916318549604545885e10c42f9854489831424260489f8a8259c2436c23b260224b488d48698a92151c2e74821a40a070203bc077104219d49dc48218f9619bc03b47ed869a51a23c1c60d23351c062c4858307025322143c34910ea07d449682868de308a40f446bd9f4a064c79046bb8846140c36692bc8d0f184499b46798e2257522d1cd1b13c912d60f084b48a8b0f9492844b5a2420e6e2c493ab0b050e2636e863f0eba24542c14165a446093205cc62b0c1a1c6444b9195056a21a498891be802f005c0b285a3017212d44b291511951005e05c81650b46005c1cd86a524fa13d41c4439b8d4a02e40b285a3002e121c68e86bb096a33f21c4c41b0d8e121c38286111abe13943808897112a226434d8807101e20fc3a78389152a22d422990292b2e16841809330802f059405c85a324fa1a1c6af8895107e1a942f387830d921ba42c59447003e225c3fb91950a8a1fb437880170d0a19e428a87452cc2312c31f875d0b060d541cd81f11042317a33cc67902ca02e42d1927d0d0e151400b86bd19b119e605c81650b4649f43438d5f111e47cc44a86a52c2213cc33c478382ca168c93e86870172151451d468782ca168c93e87ed0de2005c05c86bb0d4a1e0c00f8c01003e25144a381b50d0e3084b308c368f0705942d1927d002e02e435d86a50d0a1e0c5eb8947128a372444f8c368f0702e40b285a30de21fb400b86bb0d0a21b44588783118d241e364858f120e555a458c8b102ca168c93e87ed0de209fc00b86bb0d1a1a146e4874506be11a428a957906aa02ec6d584df1e4d22c600b86bb0d0a37246a0486d82ca1b242d185e724fa1bc400b80b90d76182c2cc862b151a511c44388570c9a0ad4603835f258a298a42acbe9003e3132410c637017613f4a9b47ed9a62059457685a28f933c6c7cf819320091e0e31d962924fa37243c1801f128e251461081b518011e0e4588c63190658441ee88270fee21b497a937114851bc62d1801702ca1a1437888210f061f2455e801f06be2b4a3e4c0170d0a472c31d85a302ca02e435d962924fa21546af87ed111e1b248f987c9157d1fb62f3927d0c7658a42758d5f0a8a139444a8899107e1d3c8f6853709d2162c1fd91070cd6117c8b0875d21ea3cec1f68afc8de31fb42d1801702ca1a143788b151822477400f8c748de3168c00b816501721a1493e911d10aa2bfc3788545163e3c145974a3b896a2f9a474c01f15a920c64188c14918f30dc00f8c968fdb1fb442a489f8d0e300242ac5a3002e059435d8685223a2b2c00f926f15bd20c600f8c788fdb02e40b285a30b32182c418927d0fda357a418c0170d0a447457147c9abde2ae2378c5a301721a94284912c8d1f013434746b78e16309a1c4c3890b3e154a343c4fd091e1664378467989be123c20e880708860e24223911528ce227c447813f106247cc923935d01b603dc08987730ffe10242cc86788a0331542808c648b471adc2d188e91a6202e43438d5d18d61384964888f23e64bc2343c6b7017223a430887051a62005c2a086a50d0a10dc8e584eb0f921a1c6338b0910aa3442343c4eb0c221c1427092c9112e223c8f9914d118e0f7426083dd0fee1a6c2a0815915a2452c97a8a3b07f61a1a463d30f18a91f2627586110e0a15045e78abb10aa2fc235bc7c9180a1f240b28cb7002e1adc3428a5b0c7658a423f88c71805296e3e485a318111f2695686a50172005c47485a3196e05949578cb50c221adc5308af71a2a08ec31d87c92c520cfc23f8d0d14b6122c5d74a618b4632f400b8cb702ca4abc65a86b70d0a18ecb14847f14c22c14463c48b118d298600b86851042)))) (q (q (ReplayFast.packedGroup 6 0x3aec12d9038a63b028c1f351178e1e597a34cc69d0d261a6434591169b2f176c2f18d970e3148a648483d5245148c691881ab03323e3247ec34b11f9466627c919892d3013c4b4531386aa4d5208cc119285548de30a92369cc7013c731479d84261e72686c2e11a1921b61a7886c93b71a844ed468f80761a3a896c6b122592f3693e8bcca60b1abc982475f8d5e1d7a698c0491a611c8630a87208e0317ec380484d8c5e213297bc50525ed4a1e3539286801f04dc0074deb876637aa972c2e105e54b3e071931c9bb714546ed43df884a0f7a940c01725c943d600b92cea0ff005ca0e42f5802e0bd235fc0170d7d2c1628a8b049f67005c9e943f78dba0fda798c18f2bd1274638493509387005caba49b788964f924ccc6a9288525ee30b953c85f3005c17c466d89e219b2089c90907b208ac50e400f81ea044a002c0090ec602ac002800f250125a606d931290f7058c43d494f9f7e3cec0c99020924f063476d47a98dc257c229ed69f0f5241fa289c51309c2137c4e14513936e13944e843db933225dc4b083db07fe260c493897d0a2614f4643892fa896264229ed0f511421d2c9648c8713210f6e03a8927004e0e544b083db12ee144c05d88e31e6213ec038805300ea25a4272899112f6253c1a991ef114e1d3c874843b0a7a064c7d99137095d0f6e4bb896109f618cc28990f5114a1fdc1fa85e907b653ec497815710ee058c4a750f5a66a24ba798c05121ea3cc2493c96112ee249c9ef944b89ca25a29efc0511e7643d602b90ff07da43d2493c92727be2642493c927249e144a9efc61d27bd51260a381450dd9144e4cc851d00ae01442898baf12c125569cc874d1cb104668b486d90b660464a3c9121002e25526e7c1c91b9d0bde00b82f6a86f118c979526f802e4632341c25d24dd12e620e86cf0c4e0d34ac58683286e2284913873509720cba1c7c37707660e3aa20c1c903b6163c0fd543f877600f406d81450ea950961bb844107150e7e01b80cb0e910dd601b87490fd60e7c1ba83929bab020403f85d08ca718a41ff85931baa50fc32954218d4e1abc6ab4b8f8d4e2e3a286c50d1119506e363848b288d0bce00b82f28893179c64c848518ed1116224867308894fe648491550df14f3600b82f105ea089c0e781e8a50300f41dd9280a77317b42fe827aa767137438f53af8b16193a9d5c5e70eb50a1e11d8286a72f18acae3538fa0623acc12f9080a6ff1acc9ba53718b1646fa4f7c63913dd01de19f8076a6df47f43a68912a597189c1ac92caa6db229442b84ba9303005c37c4909930224229b1c6270c994d7e305864ca46f0d3419f923694ff012c53f53578c2e159a930c04b24c14cde278969ea66313ec57f52b389f618cca2f529388464a4c97b502f84ba40ba941c60d0e3d259e90f85e912cd37ce0d3819f1f11377e77f81a31d9937767e3938f1f01375e3068dd692f7092c4bd4ddb8dbe4eca6ecc4df0fa5375e27a92829bab1b142c991ec9ba71a9ca2a4db78c2a36da4cec5e725650ac602a80510c0a17ec15845138a16144c4ce4dd1806e0124a3f4dcf83b24efcaa44dcd8c920f0c9324d3181a2537a5dfc04516a9277e1e583aa8087034c0668df31bba37340218dcf2a422efa021c0d31be6375c6ee86611bbe03346e6905b1baa4c9c6ed856f008601446988dd08087383c2a385490086277c2a88dd29ba3034c6f98dd11be6034c6eb80cd1b9a3774998818f1bb14cc614d924a9be703349de8df2928f1b3c16c8946a64f15242a582aea63b0a6c060466187ae19826f5c377073d375e6eb93bd1bd54c569c194c0a6270ed490353118772481a732c29b01bd38e608b876f296d196e071865a9c4b0edc59c4dd781b2034c6eb4bbf831637425c3c04f009a38e2509ca131cc9026e674927d170d024e049809b030d2ef62a48e25177e37a42cc8bbc977f15245df8e24a5e31a442fb83670e7d4b66108825d05021eba960c0f5257b0c1ca014e758eca02a253fc13714fd19862a385490cc1398e1db951e8cc3198490e4e0f9c1e398a509ce75089e3812390c33f0e4127d65a98b81067e284a49ac307126925764ae89f4a56f05349bf52af99be056462852ad8d221a74029805708f9447e2f786890e4536ee67485470a9236ea3cec13b060e447c18e879d0f89127624c85e70939416e111829720b549be04780d50151498e04680a88cb70a6c93940158cb615bc00a83a0a4a3003405452478d3e1a2417a8bc2a447097c9c8511f84260c1c0fb4deb819a03646f54e458bee17bc88f92231c8a1992911d2230bde158c8fd82251a39488e348868924461be26f4c58f0b1a34026f2cde9031606346f251bd86962d8a700c05100aa0ac23c1c64d237a1e0a00cc5f70bde19a407780189a831a442a385490d12350437c4de99c02067c6f4523785b236de11a8db6a44715242a68225040d35d62f7948a993b32746ba430f8da618c41a4830e9c8339047444f298c221ab4a7992c8903b113c40e4e419c8215bc7354a9b9d12398c2a88e3494e3180434f8f28913b22745b14a45953629149318a70a40b2fbc6618d09003e314a8f0c3d923bb08ac43451518a8e15346c3514b9792289c19f8b629c1f151c2a583969bff4f346fd4de79bfe379c0c98e0e840b0894102511f8a92153416882c7040913061ee84c0a237) (ReplayFast.packedGroup 6 0xa1a404c0e301111c9e80290a90a6a429a25cc82f0a71116e02a822501110aa639382a8886742ecb1090be8553116c219882116da202459e8b67086645643598b6f0a82516c5b98709225e18242f6913109ba107435882a916a208d416c84b916f2496427587d285530aa4359912f0bea52ac8e994e70d9e0b5cb21445b88662db4410815708660aa4359913109ba116c337841d16cd116e21994ab16f2116c21986b3225e17bc2f6870d0dae4964085851902d24ac48bd482188662daa020c23500812026219937f14211bc611a832e8d833ae4360825904be3ac2360d02f1d4d12c69f9910088b710cc35991592262516c9bf86e30df61bfc36b86db0db250cc0b9816f28620db41b991670cb6487474883cd07ae09fc8bf851b12ba40fc22d93f316d9116e77f8f491fee404c80180d11a4510ce359912f0bea17cc2f691592262516c83f843305e6509c17882e3265649c49108173023605e40be84a706e64e7c115921d267a12c48b580e3014910ce83f87270d6644c48ac945b26fe1b8c89086f105ea05cc08d817906e653240e3843324421bfc36b86db2a56129ca798e9104fe146c91d845a8a03208418f445b9f123ff43ce9002886745649bf86b322621bc417a8179299200cc1b98227224241fc393912f0bde17b4a2d870d0a02502c1ec843308b64cf2280c6b322624dfc8ac86f105ea05e41b9858b044e0db40b9811103ae1c9ca66907f055244bc30484dd28b64ccc99c933b26564a8c2e686c11d220a6c28d895d109a1404404883b1b4635e46ce91791a4d20ee20e94fd192a4eec62e48099aa253f4634450192ba146c404883b0a02354ca7e8c4a8a0322d445091d1196a53f4280483b9ab253f463848098d62344441d884323e644648a688091a6e1cc463d8d81261e305a426c95d0a3621346428d111076446467688b519c932166c994fd190934463588554909b356c6888d47109a353a378c69505c61bc491050ed86b2289a784c25f0aa22942748c081010e0b52745cc4d1a63311c1ff8c3e991b3f647f486491fe9096e7458f0904b63a42154c3470d6644bc2fa85ed22b244c49bf8c8d05520dac1b6822702f207a40e782f4991b1acc89785ed068e556464694ab18a60d2c5f74c8d8d6644c41a38d3106b22cf2615d0ed191a30aa2d1c4ff0b4532361a58c8ca9e712844ae53ad8a5a14ac87e503fa0d6429481f94f31f6d43b61ac8353179538062fa85ed1c013b561ac835b153934c6876836c95c334c41aa834f06b62f6255acae106b22ad2698ca9d06960d6457042a9aab207bc0f682a9044e4ba49d642a9a8f207bc16182a89a470eec10c8141063e1f14a6f8d3127ba013c76a4d1b89fa13e46914bbb89fe2eea4aecd1b12b9541e016803304a553f60ac8fcf1ef2064c7774d9b810e020c253495d92ba168c6cd54f383921e72150c2a11206181aa73c4ff27c10cae1a9832aa3630d4c27f81592361537617181e8a9a710a488b536b84362ce22ffc3e30bfd0fc629d83f10e3d15c60b79000889b1b1c424883f26d615c422686e8a99b0b8497e938d02e61082a64c70303d152aea558421271a52ce0b99280980f1aac60354aba5de2de23f4c6a90fd215540eb82f2a91f091c8a2548ba5de33daa41d5a5114951fe50c833f16b10dfe1e9837f0729040e26c81030239227644e834d06ae2a7aa3ec6190c76198aa3ac2f305c6080aa24c0f529114dee01b80d5240d4b4e36184f10e594b3627392d2a553036c37686e928924b322eec5e10bba5a523b4c769298537362a386b50d4519be33784f1255126b610f89ac9b6b08746e64c0982a653125fec36b14d7089c179466f89e2229c39884f1114e19bc39948f78db216bc43cc6b50df119be31986cf09e2229c9f088790cde2ff243cc8a7113213c4270937a8e6b0f24a85466f914e13c4399866f114e13c43198853180119beb46866f28ea36d427888a727c2516c43c8c6b18121b3c39a88f7261a2e3243cd47509e2229c9f0866f28b64dfc6da87d114d608d443c82d9181151d66da84f1114e4bac8f78d168cdf137427888a7113251d48f787310e6619bc2ea8719180151d627888a710a536d627888a725d622646da91ef10a64f84a3a4db59b6a1754a06547598022ff4a2d8bfe916b18b445a54718292526a3a1c48f0e854d6e11095e6812f025c0594f7faaca091c170935b0c3e07947bf546d856a567aa35c35f22dd4ca61af9329206d519e0e281c30b8d518e2dd8662a8bb411c81e856f2059506636b86faa3cb16ec48c51c98d6250628bcd45d239245e28abc511024a47948ab546181d20b52a2fc101251d455e2889156888b00f401c85e70889515e3b9800e94e3084495e4909921229c26d7c9091b5d171e48485c68bff24242ff4ae392122b8a258c909096151564849470855b2424156544f921255baa25c9092ca1510e48495cca83b2424aed43a792120e9a48bc909122d4f964849570a39f24248e753df921255aa9e9c9092ac5231648488c4a6ab2424a87529d92124a724e0c909138145564849154a39b24248e644c79212131a9a5c9092695255e4848956a4af242492b4b3192122cc2746c9091d192476484891ca41f24249074a1d92122872919c90924650cee484833aa38b24248e2516b921245aa01ac9090069022648480889d17097412c8e8aa6a3)) (q (ReplayFast.packedGroup 6 0x366c97980c50c8e0b5420a958705521c3cac28ddd0e7601e41ec84a702a605fc13380ae80f31fc48b180c50c8e366c16a86d70dc621e489f805b080253aca568a4300f216741e1803d0eba1f2410491131df20c1ca42559186e63f2e32387f1082a1b5c68883d925e63f2ca7986f9002e56427e5d1631a224bcc1ec87f10c8e1054062826f991a5614a8e86491f8a067c7a040af830605fc27480af04de13247e5487987a221e41cc55939a220aa41ec8ee789d23b9aac8d23f2b0b3cd47f4819f1f714a2e14d9160a0234a2c7e98f8d03424042763ceb31d8e192475f528ba5163f9c0ca8f7ca517063c945510f9eaa3dac3248f609dcf208c769d0ff211e1924887407980f23b9c0c6818b1da5408e8478f55088242127e5d0230c0d3e16a568f851de2064c7be4f85831a062c7704efb9f0a3bec0cf8fca924f3ee47b090f914fd047e9f790fe80db561408f892700d9562e2dc8088a6233fb40c58fbc94e303d4538500da01a3e140d08fca9dbf4c4476f5589812a02caa6ec4cb09d131768b48c5d05ed471617a94dd05e1408e34f869d23893f469aa82f49f173e2c81181a31fa1561e03a8071094d561608f8f76aaff55b479e475da5221d74ae083a90066080aabdd52d2b8155d61158808a31305148c4427b8bde180413d53a3a7461942ab8c26704de181aa75d4eb19c555be2f7860104f14bee2f992faaad717b4b4143af87960eba41ec60b0d5220f4a23556396ee2dac2708b6caac30ffc5ff555998520ffc6004bb597c60ffc5ed427192720ffc498426984e209a24b9c64712e616645da4fe18c1a183c52b4f0d809e01340248f0c9f4f0b241b44f739fc23dcc0c78fa69fc306540c58fe0a47f2db41ff8b64a0c314540b44ff19e7a0f9a74ac039007600dc74a4f3d805a56ca76fcf3d032e3b7a7e0c1951f793dee7bd818b03223f027bdcf7b032e3fc2829c3cb247d3e7622f85889f273e4c84d8fa7060e41827c9d0531f3a0c0c7c95053860a0c3482952dbab56413c96d4e8f9d1e094aaa7c19303363eda8e2c10f23893dc61ea93ee9dcf3b9c0c98f70aa97036c1e18b38aa7300f406d9538aa87062c0ca81971fc940667c290191df554f601983a8873f012404680370eb20e7c3b182b5015154eea898034aa730eec59c439f873e1dac05e55378ade2d22a95c05504460222a92c6471d9b3b34674551fa5fa1a54995551d9e2a3f640cf8f9aa75b0ffc4b05231a4623cac80881931f5912c69d684b0aa1f05040a190a8aa1b035c0658f349ce300e47385221843e4882a7ec02b1d1f00bc0b44ddd9bba48c474754f3a23a4582a19c0db28654c5606b93149013014440454d780aa0222a66c7730eca5382764c19f1d9143e687c9103077243c287cc3c3076a43e2a64c1c50829531611382f0880310142008ca4802b0ee400a54ad9fa63c0c0cf8f8ca90b3df40c68ee0a03306b480c54459e6a064c7dc543fa5c2037aa19c0cd1e694ac69588f4aa817453c0c147838c1a1a9c3c1540185c60b949aa93ff874e0e12523ca4f07fe291a9f9c30729354fae09d8f42856f086c0a082b6a7bf3e7c7ed819f1e354eee7f493bb203544c61b9815522614f5e387863f2a264f7a9a7c14127fe0c7a15bd34f056d4f3e1839178a777062c7dc538f83263dca9a8c02901654cee07a8126a63f3f140c98f40a623066c0c98fc0a5633d0c0c98ecaa547013c9884e39827e38e2938c2a3285548ee1d8949aa4430f14a4251ff8ede50fa8e3c4710265465e0a6917ba0fe04aa8bcc1412802045a89fc61f0d6a44fa8abc14f0959271e22789c6a2730554a625131838a022283dc4e117ad2a2e2798a8aa0af0eeca6b476987760ddc3b442ed802e0bb4351504f84d656aa824d04f209208741089056a093413c824821520f5413e109821f0436413a81fd059042241f2817c1cb2305404e30384d1238d400e9f5838e9ffb11ac34c4f05828a3c127fbc14f15c53f2610f95fc9e93086418f4f1384d654ba783c2971dbb088c1014ed188361b348ab4c11883a3042689c35b06b22ada337c41d0cdd2fc66898bf11a2e5ab457b4ecd9a020ffc65646eda7c25a7c54a4317862e0c4409e86ec9d1f3dbc7e381931dc937766ee81a5031e06847664ddd9bba06340c58ed098f7377c63d818b03223b7260bcc171fe5377e7478c7b1bbd3a3e7718f6d035a3f3a12dc25b1e263a3c12f8f069d7332ac65e8ce72c22336a758c1410eb53a9e0bc91309be73c541f6908687df2ebc1f783eb1e5d368e76583ed1ebd367610c821b206100161dd80049b274e3c6c0cfc926a135e67658f45033e3d0a6adc5dd268d0fe60fa850f073a0fe26acc61504621c141ee86371ab221744138897242219cc9a04d598cfa19c4a2c4915867e08d430a8915064d251e0ac894694b7090c2a3861f0c0d01de11a80768f7708d419f94448bd34c7c8f343f9817618dc8ff8a5b0f7617a41fc4d5182764f5a6a7c039279d351e2b0950d27b100563cc87eb0029348e07583cf081d15e60e5857907a6158489094ad283d34460aa84a6992b10743a1c6ab0e850896a15822528e932169f19139266131ee0c68df298e3020c8cb4c69942a0ad45524c5d83a6081a53aca31024a29d208fc11f00da062c0c98eec982f3fa42968fd2909b14d47f44843967a0b645a8483b86920d445f74821856a) (q (ReplayFast.packedGroup 6 0x567e1358f7aa7cf087c9f3559da77a21e27c4cfcf03423e22a9dc65f059a54eaaccd4b5151501fe03f840e8e9b1d349cc53e18d5e21f29b6d36d27c125e60408978ab2f2dc468255938db21c02ac6c74b281a563450a489d913a2d3a87bd0f71a1548860a4922097131abc3568b88ab233a4420b522f84960d74917487d8d86123c43e558d867e2d52485c6151215372e17994270d4217fc26c4c9d993a372a16ecc5105ba341a9bbc51f0a4d309e353937698271aa4375452b9826309a293c5272042441c295910caa1b147c26a4c1398264074297901a8a4f149ca86553b81d6025aa86d0250a624422293c5230a4e407252ec01708522972a80c5f30bf619a26ddcdbb14ed53ae361894aa96301145f0483b95ea20ec62954ad997e137c66e4d5b89e2137c20e8d5a9fdb3ef4afb8feca94b3ec47e2856f1f2d5216a7e8f3d020a54ea333c3d907aa199aa36cee105023e5aa22c15307a212baa20c3d52a1550fe1ec83d50cd5399e70783bf0766399aa12cc991ac12e463558b90a83b1454a9f4d2b89e613f469545f989be17e28fcc41d23f25842417c98d105d504626f8daaa7e313846aa4293919a0a4a14fc29f22c12dc65b88cec9dfb0c147ab4c55853a0a542c4452598aa149480d852722011496292853320491d4e306875295173bf45458fbd03263ce29f4c60d2a024a0a77bc1a71ded2ad61a5835715694d0e9a193e90342069477053e99de206ac7be53439e563eb40cf8fe694bb500452e511f8b4a33a278bc37707660e822fcc4ef0bf139fe88f93431cfd3c0678b8e5d9e0239729c7c1a11fdd4d8e86f8fbf03563cea9a1cdaf10453bd635391be800b035c0024ecf9d9e3bd2337c4df0cdd31ee0ab8c7a928f0d344a34f4982823d2268dc4ff1a3546c627091b0a677183ca36531f8c1a26ca988c3b328494b6e09b933a9a8f08a46a3437581960dd292dc62b2b89078e0f281e287ef18dc1fb49d18c6e2742929c21528812676355899c92cf13cc4b34db581ba36d2889c017283940ae7ff8f9703263c42584c35b06a62ad2545c19703363b6a4eec8231cfd272eb2089b989fe2a2a491d11316122c3c2708b068b871ad42e186f886ff1b6c81586f90b860dfc49145138a2626e44ee84e31395487634296329247248c240513f8b8650c2815c6db0d1640ac2405113a226137c2728b22a2272c642718b289f9b44049f490909f9746d48dd93629f17293415a8ae89f0f50ac10582e305e53dee1138ee89ee350443284ee9a38a07ba3aec75d262206440cb8f768ebb3f347c381a3203d07560ea8fd31f1a068c81245ed81ca49ca0eac1d5031606447e1407980f211fa137c17110f101e603c826f296a17b43ae817102ee3dc23aec0790bda09bca5a875d1dd205e40b988788ebb17b403c86d704de3dec3ae81849ef70d9c9a14ddf82e23e122f6c26f0bda2ebe0bc83728bdb0dcc137816b00f249642fd84d71bbd17366c993b684df4bcc2e685ed175e05d413780791ee33ba443c45ed8bda11fa780c19b032e3b822f6c07924b217b45d585fb0e7a173436b943f26862ebc13786471e0202541af957f1ee20f6437a921d2b724b6a7b8c07924b217b45d585fb0dae1be434584d31046253a780c06d09ae208a601c1751f092ebe1b9826f80f209bc1b3934308fd09be03c873d24aa2ebca5885cd01be191c0b693f104dd2ebe2e6807924b2191c7b8816d0bf605ec26b959287df0fbc6018bae8b9b173423f4edf9dbe3c0278bcf8d204a06b47814ee9a516494c8b04ee79ef63e2a493c0d501ae422235ed0b10c92429a2e6c0790d7a005c36b873d24b6191c17886f904520f642e681e5124e0dcc63884a6924f1b5c35e8017124d274e10c8213205909a613490668d7b01e49a189d3294a3b9c32d8647081a0d9c35e4ee786e63b9c1ec8d109dcf01e4a5782a913a649642fd86d70df21a2c0b784d31dcd274e4e9817e9bcf04fc0a28f5693a701e492c85fb13a61a2c26d934306ce377ea57959293a705fc36b89279bce344243ccddf18f607567be81971fe501e623f807903aa1b5c3aec0ff1dd11af691f8ed28acb1af480544cfa63e409a0eac1d508fd0ebe06680d31d2509a61838fb083ab536c32381d507b2366c3f88d1104d2458c2b2426983aa01e4387864707b2129c4e98d1104d20db439d851906e61344ab8426980f209a4265851884d307541ec8d1103110916267958c83ab249c39d87f11b36561c8b18f1700f2025415486d70e1e537443c95890a32133c268815d1b5e1d741d7826904120e1401a824503aa1a3437c4927a2c63c5c06f892700f252a49184f17924e01e428c84cb03110fe61aa83f89da7511480d492780f205540b686d729523c5c0b783671b361fc4253913915c64a448b1939304121be482480171d8e3b4c887950d247e43a422089269e2f01e436b874129e21cfc32184d1099e48ac0aa94a90c8e561c6cd84a70e5e05840ae803504120dac74895671e2d3e4e5fb80bb15813c5e91f8f931e6a2adc05d8bda9e1f40147c683071ffd3bee09b81411f3d3ba623f8153251e129c00b8de787b21be26f2cde51bcd3b5e09c81451f3d37767e28f9b0c923ee22cec30d060e4272200cfad1f2e0c0c7cf407980f211fa133cefb04ce06349c742679dd2062c76b40af9dae3c5c1838f0e80f31fc47e591632b22) (ReplayFast.packedGroup 6 0x3504167854b1cfd0b3e34f82f505e6054c167454b86e62f0c34886890df219842f7912f223615242a6854b1c2e128c0a984e923c627046f64e1786e61a4434486f922360f649198d409bf709ec6f0ce0f0a8e39547448de11e1238d26fbd2f31e0104fe09f81451bed37b65c38e0f1c5a39cc71a8dfb1c2e393c10c91ff2a9109de30085ef04ee383c1c385471c8d2e1e6f6905b170d387603a806f081d386e70d820f1c39394e70f81471ca537b602780491bd939be70783bb077a39baa82c2291a3d38ee11482f29c6338ec1078e30895b50fc256549f88fe0782a40c3c52a4d391e54d8e4714a1199e2fb85ef0ccd21a603a807310d14fee31d93faa8c73eec79b81ab21b54e1632b9384a82b100418290e6a36704ec0a28f8ca2e318ec8d945bd85a617f42fa92330b7a198c1e796808ccf118c333503f8e2245c27bccf79207d455e07682d4a1d72b2455e848b1581199e3339156974b2e948759260909b21347f5459da0ca16747d64d8da18e430c29790be9abb34046c68d5ca7f719ac9fd866885bb0b7468554118a32542428e53eb8c7614725c6c01f17194d2e689883a88f72b8c23d4dd59baa43f210ac215254543ee77d93ea9ebb00e401e8f5ca1d74274873c30d20b143965de8a76875f0ebc7b98ea29bab19248854ba582762e924a6c5f5129930cea808435286908162bd82048d1711ec34586a1269510b636186cf1865043e21682e9021d1a2e342868b08f530ce3658c329abb49f46ae4ba5860a49825accb5917490efe87590e721f60efc8724d719ae215ec6ea50eb878243aa511ca0f142a288c00f8a0c9e8f05040a28f46a1d70eec1e190ea8b6f16dc80350e7877a0f1487353f18946128404453e5944e286c2788a188b6f16dcac5538387fe28aa9bbc22903cd19162bb8644a63b2c3c565801f15bd2b1e56d8b0b003e2b1a6e9d23f16e5354ea408d00986f556461b4aff95fe593225cc98d09712d265c58c4b003e2d225accb8516b2007c5a248c39aa6007c60e4881a34e374c44085d911854b7e206852aa58714dc37483fb0b164b0a54cc2b527d1208664d8a991a022cd461c88211b8d4b661ec8d3aa533185ca3143ad80660eb28d9c6170cd144163538912a1bb544437f4d9f9b3e23dc6d250c58c8257e257fc829114e2bfa6a6c3dd187d2fd6696801f17e90a2e1458a54907b32b40228bda9063166441e45b99b1e20c46a641ff83fe16e48034a81950232ca860c6a70dd142e69078372978f2d340228bc6a12f34244cac9951985414e667804517bd30560f28c14a03f0d5c7e548399072569a1c0c38126391136af082ff089940363e7863f24b5402634a86fa9fcb46cc8cd861514a11e0e2c987829fc7162c2f44fdd82a6414a7e0c6d505b236427d5c63d058256027d4c5f30bf6198a7d1c01705ea3db634a86f89a771a2c34986f88a8b34ec2a2900e835f29a47e381af1ed93e2604692d89f0300e496f95489ef3084c10d90509eeb3dd48534f73875e032c78141cd839a3eca758c21b019e3ac26b8c3cd293e116a122cd7109ca50420fcc2510149059e0fc848f02cd0436086824483f307e46b94eef8436087484b4e8f928e3bba050c0a11d1d3196636848b18c93c967b9900c9ddf32cc2478cce9ae34fc46b84ed9a5023cf47e84e039c063b647d4819f1e493b660d081a51db129d653a8eee909b21347e94f759d7e42247b090bf1b123fa23d7c21b0f5d29d62588a749ddf12c480e4dc39b863faa775c2291dd116f62df85bd01113b0e0e68d868123023c0488e929b17362c7f94e039dd63f8c0d58f749b97240c32f86592a09362e6c590909b87422c86190a91d8236247b14d8b9d8a3da48648d89215d1a0e12e87610d053626aa493830d0534ee2a28f8898cf434c29790de92cb0f4c22d419985360d920c7c199031e25920cccfe503323bba2a2c5452a863de40ce8f6e94eb4094294901a94d3068c0d48f80928f122c2428cbe8ebb1964a9d4545831e062c7d543e581d255c404b41e1a6ee07841cbc2a9223d07860f08397253a25721cbc1e10a3e0e5c19c8183030a52d406f8878872f078428f9377072e441480f814707ca05c4a5a8ec31f7a034c0e0878b246a15141ae819521b9151680f8ec301a652d47de90c50a8a29d4acc825d2a3242322a2cec304aa02a404692691e7110c612391d487cb407c1f2835d21ba4a647e043e58312037c8bf8a8a872f078494e8822865749cc78041e1a6ee2eec28f832b201207847ee843103050cae0f081830a3e0e5c28f81e1030a0cac9bb8bb114d234ec1f28a6f18ce0cfc6e18d991b12251c61443e589ae13546e583e50a8a505405991212b26380a218d4b503163e8a195c51f03c20cac0c18823072f52d43ae432b830a060c26b84d50862444c8c6959c83c30e5c0f0851f065534eea8f86ff06e6046c2e292328657208c83f832b2b1d0e5e0f0851f12ba558c886432b81fe44d4acc41e1a6ee2eec69d93771b16147c0ab956d02c24f949aa82f303c255b41cb832b19d6293c19f8c469b17147c69d815d22264f4a69dd37716d90cae85c832b218a10ec8604bbb9776362c2878d3aa8630b5c17a4d638dfe1bec35a943098cf31f464584e318cd35860928ddc97632ec45ad833f14350cae6b08c670656358aa4cc399072e021ca4c4a6999325094633833f14d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35fe0c2818301be2bb40364d758d864bac6b4d3a123d921662a0859910b1204e414874f10264f0429c818b2405359e0928fbb136e45fc096901d1fd635960c68f369a83336c690c3ff19452ef61718bbc9a3b50aca3a4cf18c2a466a64ac0170db64cac37c84a30b8d31663539452855725341554c3186da196c1b9432b865607522a2d0b914cd06be3088cf0833b15140ce81ae985f30c45b74c2d848e49b40ba967895032a0462148018c3620025e1c1731f0919861ad866092133114a588cdc92073eac484890323b52ef60ef82f28ddf1ad42d7861f0ddd2ee66168bdc975f2fd462c48e9957e23a4590442b8a0a142469042afa36e0f2415791f708552eae314862b0d3d2a663158a988e471b543914ba1a1ba0dca145c28b146d2e4659e801f16e92e1e68a91d2965b1abc3568d68907b20f461f4b09a2fe3c02152d24b054a0a82580d1ad23e117b62f68f008033006481f40658032019257fc01927092bde00c961287cb00641f24ae18032372a176c01905d91d7600c875c95370064ab84a7780325212534c0192811284e00c93d693e3006480942a180320a824eec01929a515e600c8578812f006404b49c78032517a4e1c019283d24be00c91168cf3006433c4475803211d248ec0192a25243600c91f492130064aaa48fd8032540a463c01921e9042e00c810a90d30064a0342f980320be2084c0190211027e00c809e820300640804801803245d2303c0190c0d1a8e00c86a28f6b142498245078a0e2bfa209c50708264852391c54326a64c4a368c0bb047623f234fcacf16022ae400f8af68d3b13049ae8d188d2f0844a3d469183ea40aa344c5f50bfa198a061c133026200a403e80c28d070d64a3440a38d02028a333cd7f1a5e36a46108b2319060b641fc466186b22afa226c6a71226225441f87050c4a164c22692868c03163461745f7968a07d45d04293a2c20064071829284cf099c9458f248bdf1cac58445df971e244a2a5c21d0f6906c67c2928b202106be2a2854b035e550c7b7419d833a06ba0c7c5df031e06a40ce81b11dc5063e2ef818f1f9e069477f45df8bbe17bc77b8fc68bdf06440cd8ee48bbf063c80745dd8d1a40222a8c4df23f115366df89c28a9706445344549814e3dca15dc2d90575151e27c93028a2705247a3440b8d4e2e420ffc64103fd0dd61328ec2809301241ba431789be325217bc6d525250b3e364831681d703ac9a3427b8d42500213bc03920ad03ae2ef85dc81471b44596407781463fc2037c61500ed010e10c966e80330064037807500e212bc02185ef0d121c8c03780430a95026e06a868280ff15444f0406f9cfe010e00c804300de01c403a84ae80df010c956801910d2015c02a80530a9239ec7058e41138e39aa021cd750d3e1a2434e80430d2201bc0b9807e80df17bc344912f00de010c348869d0d3e1a240b7807e80df026c021806f01d6491c6fd40eb803247843308e23223d026e037804301361a2439280ea8137151c2a693590136151c2a693590ccd026e34f82f7003247843308e23013503ae34f86890d3a010c348817500ff231c274406f808617dc2f7807f04ee199433388012ade03ac20a806e84ef00642a38549222a172203fc5f70bde19a400c8dbb1d0a39cc2968e2c808701fc167804302f205ec923827b0cc23782021c07f059e010c0be81730cc237ec5e1915120fe0af4925891c808701fc9238f27059e198413b8661248e3c9c9938e67170e00642fb817500864ef45de90d50a2656aa167c07f003217dc34f85ef059e05e448482f525e20d9c205869f05ea00642a385490b920b1c5708e5e859f17bc344912f121201fc300817d02e60b3c5e1915120fe0b2c15e80c512390b3e03f89090c0205f41678dfa8c030b3c7938600827f00a4ad540439c5239347198df91c2a010c09f82191f010b3e00c85f70d3e151c2a491e10b92477490086472b0639141e69151170e0bcc5d882ce8ccf3a2400c8e0f070e1a7c2a3854915360bdc5dc42cf9c3e010c1674601803217dc2f7840a84ef52346f0407f975e01fc00c86910bee1a7434f86970bde1a241b9816f02f609dc3338e8d288219a213cc1411f0109de30085ef02f609e400c85470a92172413b88018d3e151c2a682f503d9144e0148de5294204aa03fc5f70bde144c2f780190bee151c2a485c90cd234741eb807e8a27199403742cf9cde394c167406f8032383c1c38dff00de29da205c66321c901be00c85470a92359403742cf859e386c0e0878f0ffe102c71842cf9c1e00f40358b391002102c710406f8032151c2a48d6680330064167806f108a446a167c90d0bde2eac167892f13ba05ac486905f00320144029851293bb243488d80190046008403a82cf0d2217dc34e81871a2227c41ed903720c124be486801900a2014c167816d20be208c4974977867e36da486c69f059e00640bc82f51219144e289892f9c2238140cf8dee8a974ab402b805312e225dc4978a1280330b3c2a586910d12446c0aa93f9059e446c0aa854b01de1a442f78689225e1be400c84148a97152c6d785ef175627724e0cd9314dd152e167911b0d221a242a581130df1152e16785f70bde19a40bc817b0d3e0bd40b78dd31ee90b3e1b985470a9a1a7c16782f326b218046a091d522a10b3e48683730d221a2437c911b07b2) (ReplayFast.packedGroup 6 0x2b625a82f115da14e4ae0822b22c251842b287c920560c1c7708f911d3e097c04680ac8aa315ac1bd8572896b14e4ae086dd0c7e16241e6952d045645840f284b50ab6518436e863f0e7a1c3c2a880170dba1c3c176810115da55a42b9ca131f09154600b817f123a44f44f84539844634720f1c8392d5902d61af81e30dbe1ce4342836106ce02d4169872516c2153419540b586be078c36e8c4b22ce1ce41b08367068e154405a91590b9215cc6f48539191d15ce7738c311dbd02d61598c9b15be325c3488593016a222a2a8c1e30dbe1a141b0835f026231c49ba8c508a1b2b746488d0118c202ec9d84313940e29d488f41e386ce0d7c1b0823f03c60c4c286813f28ee2d4229cc5930b1a324209fcaed18e247c409f812a8a1b0d7c628431395da0b34169831318a113d68bf818289db04cc09fc13f02fd0c4e31d870f0c32025c6438a7702fd078e1af8c4f06ce0d7c1b08313189613b40f191590c7e13d4b14850d29fa3a2c20682668a1b55049cf83a52af513d639e84f51d16103413384cb08fe14ac2d244f58a321cf20f1d16116c218fc27a82cb0592078ca3a82f10b12570408d916a89eb3a4464b8c631916105c1ff8ed289db0d9c1af83610626312c8b084ed09ea1434281c5031f091436b308c791342318a281c2cd0c7e1cf438794fd01424e7cae085ad0cba1afc4f844f5a8ca2d42276cadf09da456456c8add15b61664267822b12f22a7ca3b82d486270d841af83670ada0c4c56f8add22b22b642c784ed0b92458426744eda8ca2a7a25ec36122c10c4e2b6916706c20d9c8b08690861f062c7eb423f86c20d7c1b3805300a20154531823f1896237c348892a847f298c039836106ce0d1c25e823f061e1b5c1548949067e23fc459801726662c9c37c8483127e347c03c92dd12662c141c386af127224c42a88936861f298c11f893d00a2014c039807512860c3c4a491590b9e24ec2c784ce861f250c49e805100a601d419f88b3164e24fc8c98593099d08fe53182b3061e0c4c11f88f5003e239a189c9e9003e26f211fc23b05b21b4c0fa8631080e1e9c3d287b922660c4c8cf805500a208fa187c2d914c6015402882a9061e27ac47c86d303ea18c411d84070f4e1e943dc91330626467c11fc23f033e3bca187ca63067e0c3c47888d5115e1b4c9998b2711e601e44738b050ebe23aa187c33f0dae1b8c16c8051047613b4369830f03ea18c420387a70f4a1ee44249133062615cc8cf813b0b16087c18f86f90f82005c3b78a972946062c76444ed8dae298c0138073123e232400b9333164e1be4adb8d1e897b014c1b380510ac912eea3386f8890f1c6c5344455a8fe2e9a131c61519e21e84131440786da0dcc1a390b4871721a4099437980f24cca15fc63d0c36435415f8faa86031b6c33c421782b21074285824080130c5c004911f09ce32d42768cbf0d8e251c26e91591972511c409888880130c5c88f89470c8e139c0048cdd1d9a17e46564009a23e139c18b800909ea13b46514009862e447c4a384e709ba002410b801f060233849778c448603007c363841b0e12101c1bc86b90c3a22a441284bd0bca1e6c1c58c070e860c0493f8802880f1b1ca23838b90fe202c9c44379a916312210bc3170d8e447c4a384e709ba2f8448191471112506c65386c71206222420d86b90c3a22a43a188251066200c25f85391016062c8ef400985520c5c2438bdd197e0024091ccbd28ca2d9a004c0090916447a004c6cd0012447c27b91fd1146203c65c924f25ee32d2004c6270d9a14344cc860b0b3220c4446944709ee221c43f8857101612ec32683bb01ba085c20387fd0fca00241c5812306f20ddc22a448785520c5c36685eb17d6121c2818be1249e321c5f28be9288e4e844b545038bd6140c5f494651679140e18b8503055217ac5f586cd12d6229c481927c8bd70aa418b89670bd63404a328b74855b31344c182ad19b525ae72c927c92cf0c5c1548967128e447a4b3c3170c4e3b42481c48509be204a41ac1570cdd14f61ac919126690d6e5768f84862f0d6c1548ccf062e4bbc540431786b60aa46638cd309fe0c5c6668c870a3611fc7479108862f331c66984ff06b60aa4667969f114614f4664924f062e331229eccd3106a310c1a9835b0552333c0228cc709fe5a7c451883f0d8625bc4b585990a7a511c6099417281e0eec10d80dd28e120d6669835b0552333c66384ff2d3e228c4b882ad198a0c5c6648bdf199e0d647479034862f20fc40386c30d72187418b8cb28d0f13844b3435b96d225c400b835b19a61a1c36b916326664ca457386f900f2310c2c58ccd069e16cca338bdf19960dcc16c8d850f7a0acc0cf888a8d0f33441ad8cd30e1e1a1c6668bdf106a4c341b089031886292c1a5833f216d20d65ef8ccf15ce0d5441a8ae717be48ac6658f87260d1a1e667835b19a6331c7478687106b0d7c540468799a2331c65984e517ce332c35393f509d638f4650435b99a2331c3438ae7151e22843a5835b199e32cc27286af2732357c9a08ccd19924794525435b998e1a1c5738a8f11421d2c1ad84ff19661a9c2728d5f1aea4d0441a4687998e4c343438c428973107427884b88d0f2f7c82982a919a232cc272868705523342343c34d0d5e48dc4428a4b199a186c1668b692166479466586871991)) (q (ReplayFast.packedGroup 6 0x42450682cf05f32a7405d8b3e84670b341b0916103ca02b41198a311f260b3e19f8f2084670d8405681e522c20b341b3851504662ffc5f98a2b09160b3a119c2cd06c2458428a81e5015a0d9c11989fb21d60b3e19f90c325e61592119c0ad03ca0b34159834704764c043d291330e96245451441e583ca08cc6438bec84670d8405681e506be08cc392968d28ca1a1426e8be1239613ac17c882b244e0b3c55b42f982b24d745ee42cf90864d9a119c361047e02b40f28233159630e46108c0d185213cc0ac86ab0bce137c20e935d169a20944158807244e111c9b38111286108ce16882d3059a0aa40848b4c83cb02b41b082b3068e2fa40f282a9159608ec31586d7180202ec98087ab0ea21fe44378c29186e13f41fa85d90c9e162c37c83f70d6a180461a41e5a23e2fa4056836106ce0acc1a381e50bb617542ec860b04662b2c6008c3709fa02ec98089e307e908ce8ac8be483cb0acc0f28be9046645645fc8ac30c6e02ec1ff93a284672fa45658c01186e08ec3159301237219420f2cbe903ca2b2431582b3046655843284233959208ec15988630f464c045ff41e58a9e2fa42cc81e511ae23641198abd21d601e4363910b203a42a4418952d028a06fc10c923a846716642a78ab909fa250428a8abf228e2aea0f2c599056618ac32688630f460acc11d930117b502b61af80ad1795042690986d7046502d637d86ff0d4a4dc2056c36106be0d9c1a380ad055202d408482cf05f23a441599161082e2d7c0f283e713fa28fca768a3887cf2d7c1f38ad7176232dc62d82311e3e31f4b14851524f218fc5808ece87cf18341f389f52b1a2a7c3d2930a87cf24a485f900b0a5a4324a1b856483cb1b5c15981e485f302b4154835f06c202d41678c9715be322c7489161082e53b463142cf821202d4056823f06c20d7c1b382c905960aa436b82f927e21bec37f86a516be162c4e282b3059e311c53a852b0a2a13741f38adf163a2b3a1f3c62b237e318c9248c8285f30aa436b82b316be079603c86fb0dfe1a9435a858b03ca0b3e2c582b318de2b4465b862b237e13744e2852a83cb07945698c7918e618ac1f341e596b6151c408880d10ae1d2c9cc8adf192618ac9af4109816a02b415486d7047e0d7c1b3801726661be41ec858b0456042416590b927e2054c03c82f1192e322463a8c6b03ae07942a38c8f256a2042084c0ad0dae005c37c933307b202d41b08c712aea08ac16a95110b161c3c084853906be0d9c1598347059e4f3447b8c4b05520be400e8adf15ae2b6c56886af0c4a0f9e27291be85f3211c427874b0ea20be456f8ad715b64e6456842f983ea0be2167d33305521fc45e182ce861f1cf431f8f9c85f318c44458407046202ec51c42cfacce3a2c41190a320d20c1c7da40b5815a1b5c11f82cd05a60b4490980b50467005c99991c50df2054c2e340b5859a08fc056835f06ce0d8405a8c4b05a20b4c11980ad0dfe162c1af836706c208fc05a8c4b068e0acc54f933f16a508de8bf84ec84674fc454f8b5b16ae283c5aa81f50c6208c42a38893080d02d616882d30c7616cc80389ef29ea4e7c1e593f12a7902b61b0835f06ce02d405682cd0466312c16782370dba18ec2c4873d22c21c54b3084710a050b3e36e873d22c21c3c9cf8bb70a7200cc015802f059e59848308f8508e253a41f38afe859f00bc39e86dd0c760b34099851916b606c400c84cb0cba197c29589171fba53a211bc6dd0c761c3cae085890e0216d41d4950715fd08ce05682cd06c20d7c1b3823305f208cc2b69167015a0b341b0835f06ce2b340fa86311ffe416411b8231080e1e9c424801d0dce41bc979902b1f2e196c1874237947a283c092854d1f2d08ce2a180ad059a18ec05a8705047e0d841af83670e1e0acc1a396612872458428684eb00b61134353856b11ba27f45678ad50c2a0f7427093050e32516444b8895111e1a0421384252bae1ee441f91f3046e08cc16784c10e8e055c3b68f85022a2bb42388da31ec21d740bf456b8ada459c166836703ea3be4788902b01762bb453b8b530c2e4f32226cadd148231842268c808a1b2b5c51f8c5b18fa1136118861513a10be656e8ce9148231dc0fa86310462101c3d3880f0a8e31b2056c0b506c20d7c0568c4b05f2113225acfff20ea06440cd8fd718623c42226c2b3089a458425a84fd1e7e02ec56e8adb0ca62b42226cc8919d2113456b44b5959e318462f844d8c1a078a17cc35f015a312c8b3836706c21cec25a8e9118e2464c226962922c21434a1b847123e20be2286c1b1099e1f248158f3d0ade0c1c1d58fb0889b0d7c05a836706c202b48b384b51d2231c4625813122c2105c22644b586ce0d7c1b0823f016a0d1c05691670e761ce420684b522c214322a8c1f51fad1436625844d286e04c48bf8133010a00c48c983a905f30be489d444da0563c3c76981f515ba2b5c56d8ad30a66113225acc4b0e1e58a48b084b5205607d456e8ad715b62b3c56a86a7248912d68b08c4b056650dc23884b50b92464c30f808514ee04ac77c886903ea1a9456b8adb159e491456a44b5a2760be453b861f1d16143488186e7214d0be677c8a430ade07d485086e715b902b61b3835f06c22d4436e863f22c21c3c00b85392b8216241e6952d096a0bc417c82f315da0b8c056861f0aa1) (ReplayFast.packedGroup 6 0x2c541878b2e83c72a94500844d16150606279815905b208ec9b387cf0fa24654414930103e61f4c33982330d39028615482d905660b3416982d12a7e042427580a1030208ec9b387cf232a4c040f181f389c2137c68c41e385b24d9c3e888290f9e46540ac921f26ba17848d781f103ea454c5c54181924627e409fc235115a1f4c20e8b0e81430b3416982d10212484c15480a11646248c5018b8920e5028615482cd05a60b4408484552a7e0acc14383450a3234a49f894f480ef02b40f282d906be0d9c159834703e606040f1842500ee447c05091c109d604fcb46946509ba0abc5ac413f83020d9c0f981e300ee0d7c1b080ad223e02848e084eb084a079416c82b3068e103429584dd055e35045ac9477062204fc0b98266855f08ec0ac93670f9e1f448ca88292602114a050c6df0e7618fc31d82ae80ef07cc0c081e3015a109411d91590dbe07941b0835f06ce1c3c15983471b6229e4422842b02ae53f403b8861273e1f3c3e8830f232a20a4050930128fa0b54a3b88e103d613740ba93b9238213ac2298bf51a1d114e9ae8c9e88570d9c2158aed036110ae0f981e31b620d9c1af80ad108a447c188842b286e06c2215cc1702b22d62212c361015a0794572801f15e10abe1578a748143172416680a115fd078e1b081e3068e0d7c05681e503e6109498e8b34884b0acc66f823b05b24d9c3e79195260232ba188d15928ee4f32126c3110dca114a0c0c36706be0d8405681e503c607cc88f85190e7a458416c81810cce09346fb842b14ea2714893418188fe29d42068181239507ce1b381f30a2a447c212847f190e139c96f442586c207940f181f30a2a447c1af847f0b72059c6b34407a5e6453c93c41f3897a07cc0f18367081a101cb33927909ce50942128a74880f3c0497984f514ea139ca1241f386c20b4c1b381f30655093659a8d431b8e0fe46c741f3acc20b341b38aed046d078e0f981e3049a599c286854d06ce0d848b086471e02101c88f424d86c20d9c0f1850d22c207cc323824d0a9a3c0426581b0849b005c214851508ea3c04237824c89db58f42768515219114360f981e306c20d7c1b3850d09ba183432382b30bbe225c42b8dd317561942286c64709ea140e8b0840d0653374c76941f383c60d9c19484f506be02b40f281f3068e137416c8b8f12ee288c1668b8d1a0113d6576966709e90ca61b0836706524584780432983e6078c0f280ad06c20d7c1b3851522c20ca45cc8aaf13422dfa194c4eb059a3e140ab856506271c5419f83e713ea1b4450b41f386c20d9c8b080170e1e07cc39d863b0e6e3c04167824da0fe0c4c09541f386c20d9c0f191610a72079405696290a9a07cc166911f08fe13b419f8a651f7640ac18387c883e7340400f96291aba352c23f8d6683c70794056836106be0d9c1a3824d06520cfc2b5850d067e14b430691610a0608ec1598b590a7241fcab381e3003e2ebc4e789cd01764c043d287510e9621bc9cc862b1e363c0c78895dd0ca205140f9954a83c718346ab8d0f0176078c78d8f1111860c1c39e9541238e3b822b5c1e5015a0b34296ca85003e299a286cd01003e3552281c8e9160d0ca60f280ad047e0d841af836722c21c3c1a3900b1e4258f42b2818d21922bb41948fdf0e76489c0828a771136563c30493b289db402cabb84ec849b093488f44ed9fbe45fc2b243e7867e27e2126c0ad02b207941b0835f068e13cc126826307ce1a9c56392450d3d1306557924515450f9e680860d053f2c6c586426389e6138416c823b04c5093616680ad068e13cc27088ad03ca0b641b0824d0b962824131c7d30ce608ca126c2cd015a079416c834709e613844568361003e1a9c500823389e613840ac88b7233e223c3e887191052176490f41e5815a0d84159834703ca08cc14f83e709820b3412684e109e622b4514424d957e307c517823b0d4e0cfc6788263168a223c0eb914d05e60b5c12644c185662fa42608abf183e18ac5a2853909da3bd42728c0489db162c2c995c11839130630684e109e6056458d84c115921a9c9228ab8898322dc44789130d4e302a1f3c29f223d0b3e434919c853f08cc0f280ad047e0d8414f82cf17d20acc60c8ac107ce0cfc5a38a31089b4ccc16582c927e201e21f3c86d17ed0b3e16682d305a204245a3429f8dae08cc0f2836106ce0a7c1678be90a32472a167c6d700f20f9a14fc6d704660794056823f06c20d9c8b082cf17d218341f3829f09461284907844d067e28bc5158a2d09e64c12226cf2120160be60c68fde859f0b3416982d1192a4fc45d082ce853f0d848b086d703ca02b411f83670c8e0f9c25184a1229e483c20b85651da60cfc9c1423383ca0d841b382330e7a0be436b953f24b22fa414f83e700f249e4213cb011e010be688f82330e7a0d841b3916105f2109c53a844d0dbe5984157ca07055d11361b3854d1e01109e23f836122c208cc1b3842685f30d848b0823306ce0be423f8427a4f210968a78f0085f3458453a94db17d2598417c423383ca0d841b387390a2a45841198be900f20f9c88f840705f32d2c5a182f91f05101e1b091610a2a0d9c2a6851500f23e1426592de87cf0acc99986fb0dfe1a942c589c5168e14ac26e91bf0c562a72167cb47141a0cfc494423386c245840f280ad047e0b3416982d10466))) (q (q (ReplayFast.packedGroup 6 0x3acc1578f9b1eaa04dc0f9908721120ed4a788f151be6012410694d71ef108de1d4908b03c640040e281c302da3acc1578f9b02d63d5409b823703e6421c08a87730eca1f9c1d69089124e0ed4a7093f714fe3c54842820d00a252ea1d6c1e320020ea4a57908a8753078c800816d1d660abc7cd816b1eaa04dc1a2908f046e07cc84383b7089e10f4713846d022a14bc3b6877321121de4a9093db1e2a374418a907c846f078c11b900083e7078c8008345046e07ca1a2c1e30ae107ce0f1900103e6423c0f1900129e23c540b58f55068a10f4845845f06510d160f19001055e3e6c09b82328653078c800913920450c4ea68944885d715dc53d4205879a08142bd83ac846f0abc7cd80f901ea08dc7ec42af829a47c483e8aed1eaa3f6407b82af21120bac1d883d507ae0f3c8458b971d3611b4225939485d73f64175876d0fd60abc84480ef029a014c0448313210a0ca4a53844b08ca118c84390911bd60fcca858f1486530c4c842814d00a60abc84480ef01123f645768f5501ee422c5cb83bd02564e54014844b08da3a6c114845b206241446e782550166364a189c14d23ee0e4a175caed2a923d52157caed1eaa41f41338fd92a924e54157846321161ddc40f8471210e0edc2258141093a14bc84787730eca05eca6c8eb2855f05341338fd9025600a484881a7297a3c52133c14d23e1091610f92a2846f05ac7aa4233a78e53820f9c16d1d6502ae49380aa83cb0f041da83bb2116421c842845f252d078e0dd8372836339c4247918883030f3ca85415d842639c209fd14f096104d60dd8ed30a6a58aa086c2e902b649b2084c50b036502d621e8498815f45a40e5918f2bf102b621f8004807f0f6401f8088814318c40fa95ca81073edc852830720d501de78883071dc101b60368077014212f415481e5015a0d841b382b3068e02bc041873d24b217ec31180b5080e31ec558810d10c234fc3e781f51add02d637f84770b16271426d8a7502ae2ca46c28dbc810701dc36b80a106ce1c3c39d8515016a2bb42438407026604c435a86ff006200bc042808307524e7c99e82cd046d02d6050851509d602bc03680770552079405683610212055c05a410d847656f4430410986ce06c205acb8115621b445cd40af814212f403b86d7047e0d841b3870f002e4ccc16780af24f221e439d8109099a17fa057c70f00ee1b5c9998017059e0d8405084bd047e0d9c780873b0a2a1344084406d80ee1b5c05084bd06ce1c3c03680af002e4ccc167813f00ee02bc99980a100da02d41b3823f097a0d8493c810d0e760422057c07701420d9c25e8135015d04fe2658f00826b5074b1492790a2a18fc21340af80ee01b41b380a1016a1c3c057873b099606c45768237153605fa057c36700ee12f40f2873d2a7e459c206810d22fe374c057954f2031043643c869909b502d62fd84c924b101b61b3823f00ee028436b84bd016a01b426884cd0bfe04345b684e516cd04361b383611afd01b61b38077014212f405a873b09d6599c1af823f03ca02b41b0870f021a04d4203806d1e3a055c084831302ba2a6caca41098fe2366c36b870f002e1be41ec84a702a60bc44e1810918e104d605a84eb2cce4ccc37f8477138a1364295815715522df43688b94821b0d9c03b80a1097a0d7c0f280ad06c213b4b33810d03621a6426c410d816a13acb33815722fe043499986ff062627141668328821b02d4b33810d22fe055c27586d70e1e04d400b8313059a140a09ac7c90dc61be408586a307b227142538ed3026a04fc8158f0f042650cc2998500827f14e417540b5acce49642fd8b0909ad028603b82a9015a079416c823f06c20d7c1b382b3068e028405a813f04764d9c3e787d1232a20a49808d3902b232dc3af95ff0da613ac39e8d32827f02b41a3836706be0d8411f81e500ee02841548b29015a02d41a3836706be0d8411f81e500ee028415482d9196e248c3578d8312ee2c4c50282cb05924fc49998aa8816b0d1c1b3835f06c208fc05681e500ee028458c80ad068e0d9c1af8361047e079403b80a1055236641a3836706be0d8411f80ad03ca01dc05080b5027e01e428c953f1b2904fe1a38367047e02b40f2807706be0d84050813f00ed02d605a813fa6662e7205ac2b30942128c692920f14fa0d12050c2a90dae1c3c050813f0302078c05a84e5048a2e1400b853926661be416780790942128c78784172aea14cc76941e3855236ac0f1807926662e9a0f1c62b04760aa436b82b31a5e0d1405d930109fa0ffc3d587510ff221bc1fa85d90c9e162c37c86ff002e1284251920f08a902d6050813f03021b5c38782b303c635543158b85016a005c03c84a109461be416795750a8a0cfc2b241e38dae0acc35781e303e618ac03c80b483e70b643858d7b0836466439185411b3d078e16c86af12ee08ec36b81e315060b2c16493f126662e8a0f1c2b30c564e6405a88970942128c8ca920f2602297a0c0c2a90dae0b641598b2312462c1c58f86af273225dc44a8a03101e0b2c164854716224fc457c8629016904fe15482b302b213cc0c08923027e078c587869d1666282c20e8827104a0b2c16487d310ae203c2ed85e325f22c5c9f88b030dfe0ffc9d741e3855213cc09f81590dae078c3af86af2bfe1b5436988290982226429c93332732) (ReplayFast.packedGroup 6 0xd3c0fec8df06aa24aa03dc3ff220501c61a38a6300ae01cc03a8e0125da1a1436f86d70ba244bc03889ed13d626bc4e481fd13e501c60398a6300ea0d1c97686d70ba20ac4321870f1c02181c12186df00ae014402a82a7056601c403d89591896256c4a981fd8b263e3a03dc34700a2015415382b10c861c3c700860704864bb436b86df0566298c03d834b128501ee0fe820f0c5e01ea107c5430e0a0c8c19f88cb1182164cb0e88be83fb24f403f830d008d01ee3c1834b127d01c64d389a51356254445e8625067e1e0a012c02500e201ec276893106aa239203dc071004a191c02b805100a60abc7d690d3219e0ed40fe807b1eb507f601290d300ae433c1da8051055e03440298fad00e2191c00787730ffe102203dc0d108121fec91a819f29c23f9c0b88ebc808f0144157805700a6011a038c02500ae014402982af004e06ac023d1231f61009e86983ed219d009601284eb00ae01441f74025804a011c0138a6300e601d403d807082cb01b4334407b808e13d2013c9f71362516c0134047804a011c03d834702ca01fc02882af099608fc055828111c5059631d92990dae268c30886ad09963724ac1893111ca254445e82d902c901fe02882af00ae015483383ed20d901ee012807b008f26c402882af00aa02ec02388fb06ce18f4155407b80e601d4531807180da4fea023c05100ae4a2415780531da6064c1f68fb0804b13bc0128961004f18649b4915900f601d40138395004601c408e8051055e015c02a804700a601fc06883ed1b463ec483390e3207a04dc07a83bb041e1d6c21f84af21e501fe0fe802700ea0e5403d90e900fe41020fec051055e01c402b80750c721ea4255850307d243f203fc05721e20144157805500e601d42e791030a9201fa012c4ef00a20abc1a3805500a625848f788a51146228441f8335099a14b401281fd07da3ee48368307129107f602b805500a609a44a440258d861d2c34d86330e0e0144157834700ae0154029807300ea0094141858b0b9e430431c87a907d20fb41e08e6920ce09a4109893b115618440fe43e980ae015402990f11f7241b42278934850718cc383805700aa014c87c858512fe27842a08611135a07f47dc906d060e24f20fec051055e015c02a804700a603441f683e91f62419c134885b02760a0c0fe40258d4e468c3838051055e015c02a807300ea15b42e785450a5e152487883e90ad600947f2456b80a20abc7d580bb11dd009602b8055004a01cc48581e914a2575c12b945c8a930fb42b7906c8a5f14bc9d245458b1e21c4297c3ed220514b62778988899b014415780570a050cd602882af0c2e0cd48fd80bb11f10cd630b943b00a20abc19a91fb017623c219ac61709de0144157833523f602ec47a4335868e47bc450874b066a1334028850d81760aba266c6a70c2e1cac8fd88af099a4d0219ac34723de228c41f83350b1649ea281d0a707da428219acfab0d4e1b2c02882af00a61bac9d2833507da3ee418380bb11b50fbe1f7896089df13bc27ad45b132113be02b89ef068e13bc450874b0e561334964802700ea0e4c252897c89df485c8f789a489db0154028968489af008c0108e4889a35a7c3618d68899b13741ed44cb8c76298c0288073058e0d8493544c1a52a1c7a05fc629017d12f62779210831306149be8188896358f4864444988923192251c9bf0e39059619f81648933005c9aa86a28583186c160943d039609d2243c6592ad511be27c914088a713cc45b444d817618dc9808697051910ae506833f1699109e0a280d926d510968028fdb032242ba20bc21b043e1932167c2cf08ce4bca0b2c1652335101e2c584830df90fd6ac190d5086a0fce0e28b26875b4a040b593188753400c08a434582e63cea157cf1b00aa014c770807707520d141578eca868b014c770834502ee05c41d68f02868b3a4c01b80571e5e009c1f9854907ea0ee41d98f411e5a4f64a178f0b0a9e0d121fac05500a601dc78882131dc204ec02d949a87e70ea402a805300ee3b8409d816b1de203e409387810f8e45cc0d080ab06ce3caa1d6c18b1de10ea60298ee100ae3cbc2278f370896561a1a2c0551e22083c0298ee1027601dc0ed87910f820c62157c77b25b508de109830724c107ce17a86950a724a8462e41e5a4de05fa055c1e320020abc7cd804b03e63f64a8e81a1034603848419091119a41f409d823702ee05e475980370652422449380ab03ca1d8c3ac8fc91ef2367484982a303964a12194d24b06c253ec28e40ab83e63f640f19001046e05dc759808f015508de0f19001055e07cca8e8f9b1fb20684841907d01f23d5411b8eb301be0a8c8288f79257908de7aa81e320020abc0f98f9b1fb241f407c94490ee60ca40e1823728050ca60f19001055e07cca8e8f9b1fb20684841907d0346424418390510546492ca159089124e40c40f293dc846f3d540f19001055e07cca8e8f9b1fb20684841907d28921dcc3b280e100a208347bc8d9d043e017c04482a321260954a4a85b11dd507ce0f19001055e3e6c0f99091035a53c478a41f383c640040b68eb3055e3e6c0b58f55026e00e41a281f3210e08dc81183292a423c5404680cb20fa51243b98765048a02a484982551a8e364a194c1e32002070c1d4908b068a05ac11b902307a20ca422581c502da)) (q (ReplayFast.packedGroup 6 0xaa4660811903fe162c2d78cb92592225c42b931f193d07fe1548cc102322f740ff8cb90d5a4b2a0ffc22f15ca190436c8583040257e4a638bdd03fe0aa466081190c4e1ad495586ef0aba292498687bb188108be5b3822f057e32fc36c823d0b16260215fc119047a162c2cc8cb916ce24645248bdd06ae479c45291952616327a11ecbdd057e310411d835116ce08bc08c86270e0e1b3c02291e7265e32fc45288a10552215c3a58cc12676183411e8a491f96075c60a82b305e632e4350889f25922c9425b8cb4857f2d9c11781190c8e0b845ee91e7114a228c42b933b14923dfc65c95510fd232fc15492e51982075c11ec1190c1a1b64367835723ce3f2c45282b50d362924ab986ef197108be65d822f16ce32ec08c858d197208f462086271efe292411882b517ba07d41ab91a523cd08f608c823d198232ec313835100de2d9c52482bf0b16163461242bf845e32ea11eccbb02320aa465f8593045f17a45ee41238932438208cc123047a0afc1178cbb197a2f741d6835d15ca07d41f98a490c360b34aaf8431193e04649de92e687e732f45ee946b198608bc65d885f193d0eb65b383ad06d90afe65b8cc118820afc65a84e9104646c40ac8cc31fde13dc8bf8bdd22fa32ca15fcb6718820fcc6598cbd047a33041178bdd0a9a04941a58fad1f4a0cfc52482bf0ad60d921f9ccbd047a3304a0e8cc3045e32ec3168cbd06a62d9c037853707e6292211eccb7198232fc11e84f719862ee465b822f1976330465f823d09ee330c27f921711421d2c45291a30d4e1b142b98cb5104619b4895934108321a040ab8a4924da0ce434a8bdd15ca14742ba45738d4e08bc65d8cbd085215cc524843117ba4ef49178ae50bd2555c6a44573a682258c5b344f7997a18eca849629249a2f741a3835f196a2b941318c40847b32dc65f8cbd196611fc747823d19862f74262c125136e3eec80e8133026245fc014807d125a3fac0608d64847b13e4353822f197613dc53992170b1e32d44508cb90e9608f462084c514924d04288c4dd055513167bf8b66845f08bc5b342e589ba0aac4114239951232d2117ccbd045e5194660422f8ae632fc11c8c41045e08f4661422f8472310400b822f0dc225ec65c8715098a1a8417282e317ba144426e88230a2a0f6a288ccb70c724b2444791f3229a4c3cb148cb4898b32dc38a892f0cf2106465a882302b23704279942c847308bc3708573197e08e46e48cc284731b8400b82e10cf232d44638419041e1b0c28593252286055c1a387311142474457d84c4845f15dc661822f196615cc65f82390d262f740228c410a2218548ad4511808a31041ac85110d8e1a9c4b1934c84732f7400b897b197218446598577198614442b98cbf0d8e011409293731882228c17088c7101e1fa420c823908ad15de65985730dba32dc23f8e8f086e359c5ee422f993e32d41ee8cb30a0a15cc65f86c70d4e1c142bb8cc30a4259ec35d86331d06229445091d128de055c0ac8c41264a4324117871710b915de36e83dd0a0a108c2b98cbf0d8e1a9c5ee8dc918820564b51946e8ae72d9c36c85b3130115c627d8c9e8ad7005c36b84bb164d13de27b91a72742485a2a8c5fd0bea039404f454985a60fc2193c2d9064d151627086a7110112668ac85c88043008424c403f804200fa25dc021097514de0108c948a5f00842de452d8042527a286c0210b6d13d601093f089df008434544ed80423b6226bc02114b9078601081e0899b00847e8427b804209ea265c0212261131e01094668957008491441138042044a204c02127f10fc601085c687df00842ff43e9804251521edc021289d0e7e010944a872b0084a21433b8042444a19ac021239d0c8e01093d285630084a8b42af8042381a13ec02104f90aae010929c854f00848aa428380424732138c021098d09a6010920c847f00844ab42378042495a107c021166107f6010920e8113008450e407f804248ca03dc021067500d6010803480eb0084044407380423432038c3ff07e1015e3138f7080ab182c45d4053905e14da028c6af09ca21f2023d1490e59009e1a48262804b01b4a844023827608da010ce1d004a260c010805100a60f6c0118f0121b23e12011c02100460f6c02882af00aa014c0b7817902f64d0cac283671ef235e40558efb004e014415780d100aa267c472840305020e7c757402781760ffc476402387b60144157805700a6008c0b7958504e2009c03f8047060e140a013d3ad133d008e02880531e0248c47c2835d09ad0086012805500a2298c0388027004249544d2807511ca24c415781f5035a41d2010c07300e2298c02a8023004201444d282af00ea067c498812513364934830855111c901d64988a63134a01540298fad1f2e0d840fa88e4804f0094038805700a20abc03f8047004e02ec1b08df10a0501ce1af81fd00e201d403988ed23862392039c07506be01c4531805100e6275c4d280bb07fe3c8a039c35f00e601c402a930680eb0d7c0fe807300e2298c02a89e7260e23ca039c35f127e01c40fe88db00a224c405d82711e4501c6038805106aa14344984071868e01c40fe807311ea1b5c39f85fd22862352039c34700e207f447988e514c623c403980750dc6164c2e8807b11d907f61588e01121901c603881fd041e0d2c46d420f80e2) (q (ReplayFast.packedGroup 6 0x34c0668e791d750e3e1e08391014f4f0c85f407d9e42402c84c80ab031a15942588fdf014e41741408105293a430c01b805b0436402c0a280d923e2471c042807d217a0edc2099265082224a2053c105293a430c80580ab011a029c01b821b01b247c48e390bd1cc6104c3b18929015209546c98a0709524482158c13d089e42ec86583b9006e012c158908109360e3c2be87e10fba1fac78b856d0ade165c82e855d00d5126e02590cb2176113c09e84830772158c3f588172cca126a2b1c2b121020ee401b8f170ada15bc2c7859120ba4e042aed49701963c82158c3b9006e035410e87550e924e043f187eb071e163c78b4245a1321e5475d803701de02ac06a821b048a481c86583b3076e42ec861815505622594114905d2072364c9c84559860e49c482e4557a132395c109821b043e4174840857921950eb694b90bc81f304ec02582190076075c0b581771fbe3aec07c855500461d5482e9235075a17322aac0d7019642fc29bd50b1e41143eaba85648a0f3d6484c93dd28ad13de86484d782d6068c7ef44d18796117c68844cd82de3f7a1f6c3ed097353c47904391876e0ef485e837b217507ae1c881eb21310e4611380fd01fe533c14b8295268507ae08990c302920ef407980290062072c1c382271eb21334b1d81eb0a9e4fb41c8449981b60ed4acd93bd07da3c82221d315278910c638182f2883f054403a4413809e0edc2134089844e02221fcc3d51a210fd625386db095d07461bd86550ab2532c2bd81d10be2181a05ac81b01690fce115826887bb0f5425343ad844602221cfc1370072012c1db881c873b2b8420640a387f20494287839d0145003e0988f84801b012c10c8d4f001e1e5c3b9800d1ce90d4674f8e9303263a8a17ec34f07ba14240ac86b70cfa19c433b867f1c950b96282929a80a7048c1548c9905fa52ac1a89159073e014c17292bf05ae2d145cf83591cb50b968ac82fd05ca2e7a029c5e70d561b0c3138707083a137c28592d31ab6014c25c84d1111a229445082d70c9246548e892bf26ba3cc4555439f86a20aa45ba4351855252ac9868351152a10841cf866f02ae4e321cfc2a906a245646d082fd261a52ac9778a8d0dda22948d18b21183e55346d388a3101e151c6be801705c252cc1cf4351a2b24c34a5582fd0d86179c1d688a3107e511c1a884df19ad0d462f386c3190a0d421d6c6c3236a4cdc33043518bce1aac403883f288e4a040888447083a349a17ec123072e0bf420f968d09ba5194a5582a90a162dd420e87250d4a1b0c2478c11131a104c02984b9100621fc06d8145088a110c8f683bb043e257a17ec397024652ac38382a91a020bf436186ab091e336c20e8d5b1822137c28384b9131a014c16b8145100621fc06d84450886111c8f683bb0222087c17a892112350c8e15a901e85cb52ac33082e485fb142c27f8d9485cb26ec452869b0c161aa42cc94170aaa0acc0eb91811f150b6e57e8c74858310a4b3e8020857f13f471e423da73213948eb413f85520022075d477047a4bbc07588e1047a1884487868d26e903ae470823d22b203ac968912927aa05bc7d340eb847a23840758397048e4dd41ae92390a3a191c34691d3081a272cabc816f204a04fc72e42ad92e62dd213ad35d024508f611e8275055a08f413a8c5304ea08f44ca42ad8552342213ac8e102464dfc075827509ce447c1508c45228e30fa150c01f17c2007c8a38bda84eb139c9bf911f01d633740048985130e313c926915915e232b40da8cf284875844a4380be847b0aa411e8c4f047a090c66e911f06a605643378122848708f496686b316e908f611e8243259a1ae46248045259a1ae45f24243824603ac2cc839709fe134211ec12316d62d4420e839709be19ea075c0eb072d08e626f8b6a845f43541eb958281d703ac310870d04721cac16693752d1a303c3468c2d045d08e607582390c760fd211cc6210e1a0b349ba8c0f295608be1b2863d0486158c8fd82751f660a8416040eb81d608e41548d0101d608bc9778a8903fe31fa117c2a91a0203ac68282db055903ae1548d01024603ac42a41ff803e2fa2075c12309be107415494ab1a021b0c60884f117d21aac07582d705fa20d4936410182020472091c1190c8e048c5728c9f017607fc6608cb7081a0ffc79a80df22c24b1c8a29089056a29220ffc12315ca07fc661822f062e327c08c82bf06be31045ee8cb7057e0d1c32383ff09fa1034131823d22010afe38a86472c5e32dc206882309d20ffc87f423d8a2a32d2117c119196e112c0918ae5193e191c05d83ff081a04b679a9393025a49a49dd4123845e048c659422f83fe4934661412383fe330c8b18cbf06c20464323822f295631049158cbb17ba164c1a58122845f327c2878cb70232327c0ff8cc322c632fc66086a7089601e41b0864707fe3a3c20690d11c7a0b94620834b17b907fe1178ae503fe32fc5b3930d177107fe5b382a9198207fc83f82e51882208c65b84dd023218341178ae50c4e1cac27f835300de1ccc52488a5057a0c2c19d869b19720c8c35694f90646046459284d903ae05842aa85570b1a0e1c65d84d70a3d07fe1548cc103fe32ec36582bf0d5a2d9c11e8cb8857f32dc66081190ae24dba11ec2a9198208bc57281190c4e4c341858c4114920d4c03741ff996e) (ReplayFast.packedGroup 6 0x2334194403180fa01647d283911fbe00c4070819f1e4100c603583911fbe00c403e817718123aec85d808f01ae0eeca618317246a01f40bb8ebb006e054402c8fa5009604840d08755216e08341b3807501560f64777406b80fa05e40a490c307823aec06b90c707f636341c88fdf29821d8c6a280591f4a430c09e8cb7093a10ec04090ba807b4a2c1518181015500c603e816b00b23e947ef806b1fbe00f4018807d02f20914097403d806242ec01e83cb217a0ddc1ec90cb07aa42fc25083b100fa05ac7ef844b00b23e940bb8ebb011e530c3b1819f0fbe1f9479083a1071a37a49c982c7287d00f603e816b1fbe00c485d803d089601647d2804b02ee3aec0d190c90286155484c80f9298204ec81c87630eb2022410d80aa80d7068c86440319cae01f403583d102f2431c0b5815100b23e94a2283f5226e13dc0bb84592b7200c41be928f09b2005c17686f9022609cc4e0406b80b201ac864807d09ae3e921c8c16b00f90e3e0b58fde848b01f402c8fa502ae067c0d08f21216e05e407088cd06523632035c0591f4a01f40b58fdf00d609141e782f9833e14da122c07d02f23632035c07d02d63f7c0a48ebb00b23e94861844b033e068479090b700fa07ac0708179119a00dc02c8fa5027a012c24e8367103e0ca449380b500d507ae1d883c12a1642fa0c8c16d1fbd05260bb807c82870ef41d990c308be42f209cd521029103fe94b90ba81b301642b2407d80b23e94805807d0291020686180591f4a112c22783ac80fb01f486180591f4a402c0258173218e14c40b88ebb006e06542b290b72a42196c85f80ab0782109c84c407d80b23e9480581912132402c06c90bf00fa32dc64c815300b23e9409c804b01fe0fd4379808107a20f2c86590bb217a087c01e84990aca497c0c240ff81b242fc03e8cb71932054c02c8fa5201604e402580ff094e30241e583d9217642f486586f9007a087c00b8499031103fe80580d9217e036c03e8cb71932054c0a180591f4a04e4025845f0942062c85e8fdf076a05c475d8189006e005c9b586f90a1e420206cc07d196e326493e8153028601647d2900b0272395c1ea84a707ea116484c80ff02a6005c17684090156367406c850080fb054c80581eb218e14cc85f83d507ea12bc1228ebb030a0624a908017081201f2122c0591f4a402c0b8814881ff4a3c07f814883d7402c02c8fa5032305cc0a4c18b1fbd050e02c8fa52016065c864412fa18e430c85d843b196d029e1c8900a80b3029c8058059219258f40c88c311fbd029e576814921863d640a180a7217e0f0402c90c90a5204bc225849d103248d40f58fdf02da53c475d94e11e4107ae8618f590286112c85f83c1219214a424e88190ede528a053c1eb048a3f7c097844b0292430c0a6817902f63d6475d814301ee4b8c01881070f6242ecb1d93c5077a11b43b980a705ea5994153891126f602aa0f5c245025e052402c8aed1eb23f7c86190c903d6431a122c14921860164864816b1eb205bc8638523087a32da0f5c15722ba12cc21e8cb48303084482e4149829a395c097846508ce117485e82671fbe05241ea80ef118a08349718031020e03f40c08f5921763d7484c814103520d9caa480ab0766013c3b99207048a033c73c41a9a16e0dac85e8113298a54ac2c3909921964174181953682930164864812f08ca42f485f83eb076a099c027845d08ce112c0a68e57233a2bb401881071eb200e40a48367015603740c090bb1bd61fcc84c80a7028201aa0c0c3d12b4237342574149a19242dc0d48fde825f053409792b71fbe01648648029297a069c7904059a86e0162053d0990426086c10f8219016a417484090cb207207ac85d409384ee44e485d40599cae0be402c8ebb0196035c06a8f2100c342fc1ce908080b30be4030805921790186030814d277a5394790803101a2029a02cc0592176018484c818102f605dc7ef8f592186431c0a493fc80b3018484c818105f205ec0bb8fdf1eb203dc86190c7087a016484093a90eee207c064814d1cae024c85f8d8d01a2546c79090cb07a655d2049c75d1aed01667ac805900c63ac4790809329790be6861806105f23aec0bb806102f6431c7ac843d03023f7c7ac80f7213205241c790bd009e0edc3ad821b043202d484090392176567c2a783a8871f06047ef80f700c2039c84c8149029a4ef41c7805b0eb6083410f916b21950be684c90c3029206047ef8061029a0be485e847129ca52d40188f59278642fc2218411a52e58ea17cc1811fbe00dc84c90c30292013c1db82f9240e1dcc57694a31eb10be60c08fdf011e4264030814d0436087c57680b52102432c0a382a7217d06061338060828f42ecb1d876880c301848bf8061296a402c7ef818d2cda3c8205ad09904320be2030d00b0722112c231847108e6430c85e8147009e0edc5768f59007202d475d8181082601842bf42f98aae40e20c0d0c3076e013c805814712520be480590c3125242647ac8147015601f410d937b030254843b9963b278a3f7a17cd0991eb200e486189c501e2432cb32821f0eae4e04416963b2c4235dc2a786470b5502d65768463218611c485e900b08e60e4405a8531277a431c790817505f102d67ac90c3076e402c0a3844b016a431c2088413ac76358c88f44119c4e03dc0ba8fde8723))))) (q (q (q (ReplayFast.packedGroup 6 0x2d8407f8b63245645949838c4a81ff06ec367954709fe2284453874b0f0a03fc8328307036e02ec5a940ff856607c4a158edd129640ec01781c70bb608c4971940d03b23eb49df8d5081b3024c0a08011016a03b41b380d901fe0454a158edd207600bc0e3821925c63eb4a2487730eea1e543e381d9063e0954022914a822b0504832806b0426099c9718fe70052552406087751e561f1c18f8045020f02ec5c140ffa4564594832806b03ea4e545e08bad2c5e098c2fb40d9816a0d9c07d4011816a024c1b38acd01b203fc018801101f714e48cb806a80230504566836715622aa446983e703860b340fe8aaf0762004418a8045003e2acc738922b080a2ab48698593054e4382008c3e7067e03ec81d82191e921f043b787910022522207dc3b1155e234c5548141285609ac8328ebd0426353c20280fa81ff03ac8ac82a91ef60bc45ba801f1549036605a8367213902d60768367016a036407f8031022a099c9718029020e030419b90591fb63c6c1928285159904561b380b501b203fc08a40db8dae036ca0c4115a1ce3e7a07fcedd22ca4ba49158ab51075036605a80d881f30af48b1914b257e1774346869501b7044c37c40d981b23e7c1869059052e06ac78d40b586ce0c1405a82bd0062036406d928125d20ce41b1952f02da43b4070cf9104be3a7a06dc0b501b20b1c18280db249a458c88e869505ea2dd41a58b5b16be2d5c03c8ea481b702d406c82bd05860c1461580d705ea0bc48e281cf0696036c34a82c306ce100414c820711ee070c17784491f75036e05a82bd01ae0b0c8e282f105ea073c06c830506ce100410381c3046e0e942d881f281b3099c9ca91970672493406bc359237902d6181830506ce02d494092e91daa3b741aa8ab3270e099c7cb40b586960d545664093812602d41818f5681273d441b38f5b0092024c1338f45064a0d9c5db91e906aa069456682971d9502d61b38f5a814f50ac15e947881270d9c7ad8efd1e8501ae0358fac8113427486d86e721c1020619b82e925c501f6350869508f6276a035c30720c901862e086fe80b30f6422d40318062029c024c03100b23e940248f210196067c0c88eba80934ef40188e571d76035c06a8060806300f402480311b1a24a40358f2100b23e940cf84cc806301ac02c8565006242f41e489a8806301ac790803d218601647d280311eb203d409b804b076e06b4864807d0eb6036407780b5217600f486180591f4a113c1db80311eb203d409b846d0752168421a90ca80fb0fec01e90c300623d64b1d843d087e0f3c69190c7081e10cc077915929ba05fa035c03d218607ac024803d00d642f403e90bf125200f486180591f4a113c01894bd27264ef4016808b1d76051c1c9827f00b23e940188f5901ea04dc01c804b07a6432c6da908105360a5c05a8ba5216d01f601e90c300b23e9401893bd2a163aec1e783d72c760ac2035c049007a01647d2806b201604e4494406ba77a53c475d8fdf0e6a42fca63803d00b23e940188f59026e58ec221404980fa42f401e90c300623d64024806b2c7601647d285e7016a0e7a03ec03d0062012403594c72c7501ae01e90c300b23e940188f5901ea04dc72b8e27022a0f041de83c5076e1db485f90bb219642f43bc92db03a241741839098809300f486180591f4a00c47ac80f5026e012c225844f217a012408a877300d6524407f406b80b23e940188f5901ea04dc02481150eee207c01e90c3089e42f42258e5700d2127c37190992cca086c10983cd210241748bb82051ae20a3c57f4049807a430c02c8fa5089e42f42258031082100f601e80591f4a00c47ac80f5026e0124035807d28e605b479082331d7501f6035804900b20202035c0591f4a3f7c035818b201501ae7ef804900b23e940cf93931e41012601e80591f4a00c47ac804900d63f7c0cf81a11e4242dc1b382a3213241747bc93ce80d701240b68ebb00b23e940188f5901ea04dc01e82330971012601e806b217e01642b280591f4a00c47ac900b01b609fc07a8137009604543b9876f032a1ecc3c590b703820a6c15180ab20ba08444b68403057100f603580591f4a01248058565032e065486490b700fa1fc422f90bd007a01647d2900b03163f7c040d2690ac900f680590bf00b23e940188f59026e00e401e896928ad01f602c8fa5201615940c5925f1fbd01260aa806b217e00c47ac807d218e110485d83d11a2212bc040804901ae03740688ebb21023c8411b80de81030f440aa80592c4e03841bf8074809300c47ac807d218e110485d83d11a22112c03590bf00b23e9407a81370072134485e83b5009202d4930404980d642fc26890bd076a00c47ac807d218e110485d83d11a22112c0aa83f500b23e9404083ed02da3aec0248507207101261da80591f4a012485b8305213101261e880591f4a00c47ac8137213202d42ac80491e41020603590bf217a0ed40aa803100b23e947ef8187033e039c15781a91e4242642838559207101f603590bf00b23e940188f59026e00e4025816f02f63f7c75d81a3033e068406b90c91e4242dc2688367217a02ac84c83b50436141c903809320721dfc225855925b501ae1ea806b1fbe016417c8fa480d752bca9080d8806301f41c7807d006242fc07780591f4a055c0d1819f0342432479090b702f2) (ReplayFast.packedGroup 6 0x54bc9ab4139a5fe0d02097d0ef024504a62a0854319dd037606e80d51d7d048611a833f09e605648af8687065a20a433a88990e4104568af888f23e61a1a089c6a7114620fc9544103a66246ec12440ff940e14aa07ec0f9098e03f200ec2d9047618c40fa801d1b0a1ef4427819f117103f607c801b0cd652bc37f40fb885e0e1207cc3730037006c036916e81db03d4a0140438d1a3db200dc04300360aa427480112692058c07640f3868e0042076c51f07d1036e3858fc081b31c4416040b586a6085a057c221015d02b636f830e813f180c2a840978c764352044c60d035d0046008836a80ef1c2417b406b8e12356a024c0771e35010e00282d30036010c024818900d6060c163851f22fe0caa040c15b06c901ae16982cd26a24a3a024c00506da0b44021801b058e0b341548017009252d40a98c0900fe152404084a50df21a247d494272a52061461883650a3e21ec4118a8a809347142dd8fa28087001400d81e0805b057c01a401b800a0db416982d109ea1bfca7a82c70b8a197432b86db0df60b341b88005005a224400d836500860ccc04b81e48087234457f402da69200b4019c1630a3900b616982d109ea1bfc1f88477005a4d2409485dd0db6474ca02860504a200d46b18384805b0b4416984f50dfe19741b88657058e027ca7a85c5059a001423883ab11a200b40198aff04a60ccc7c2401186da00160448017000a3a9c1884005802200145f640118112070c0358011009200140568043012713940914043816a02248cb907f038601ac02180ed06ce024c9b194f323d62334a9940b58112465c021836702f205bc17a93430d2a53ca056cbd3067e28c2049d0df26c63efc89a938e8023070c021800506ce0af40568093038607f4021836725d24e1c946801102b6057c9688883006a1a5435085fb0e5e1d041d1847c812748ac8b28b3b153a0d3c84e809320ca04ac576821301e6500c7ad40ad800a0b345f48367008648ac15e916501d6070c00b806b232e024c06d911f015a03641a78c4b17aa02d45e740d995922aec56280b589ca2672056cbd7069e2b2a021c04301120c440bc842080a748e40294089800a2cf202fc4df17c1010e044836700be03b402182bd2252279490c816f10464d8a021c08901b20d9c9748049000a02b4a9780b5141a55f40bb816d008502d605a80d980d6054494040b5800a2d1c5a784ff1daa0b1c19c921b17d2055c5a284e10ea502b60448005038601ac5a6408980be012400280ed06ce06ec1598089002e02b416182c7057a2fa40e18237076202d484e8fad009604ec07c80d9128a30a461e8a330c4e539c30788a510ae194420b84052935036619f8a31146a036451640f997a62f645eb8bcf01b31d34a7340b5985602d45ec8bd7179e189c27f823d09ca1abc9048bd1237e2f542c584f50df902d61a991ab187902b629c934b012703b484e8fad20ca04ec10983190f821dbca248f5b02d603149a1408980be012400280ed06ce2d3c0e1808902f205ac04982bd22c24d0a049cbb101264d0c86f8fe7119a040c22a815920f50226002804900be0d9c1598089057a02862158b3a81132d3c2f7909d1f5a3d6c87d80f528922d1c59d8a9d28061dd427f823b04261f1ca75831a80d7005c1b392e9261a4b148a182e117fa0bcc8ab852f1b0d017e8cb805f04ce01240358011000a0d9c8a5808901270d4c59d4089a31a010e7f3909d1eb6010c07b940328f2084c832405f84ce00440028367057a2bb48cb805f169e13740c3826b1a26010a02fc25500be22742f7805fa13a437c7f3817902f63d6c75e95492cde1dcc3b2805e80230d9c008406b800a01ac188915901d648b4044816f09ce272c28e809280873d6c84e903b00863f9a049cff31ed242bc0219044811303b4075826725c64d440c3406b829a03f40bc8421023900160028aed02d603b41b3806b26860a5ca498f0681030a9c25586fe80d750542ce400581260d9c05a800525024ba40088049213a3bec7d6859d176e3b7414b80a723d23cac81d816d1d7a55f4065800c8023099c0404005800a00440e18237058602d404980ed06ce42740a0808901422dd48cb8fad00d6512462e87750b621f1c870821f063d028684e8e610b821ad403082cf07a22b8c03580af0ad1022605a8367213a012400882c3057a0014044809303763dec8e280a1207603e45d88f4909fe551c3e088a70ede1e14aa49449036502268ac82a90141001600881c3046e0b0c05a809301da0d9c056808907a22b8c255909d21a643348678141062a013c002844121be05bc0bd8fe704ee3af2002c117000a0362056c1c300220b0c05a809301da0d9c08982a707e645ac84e950f21b6434c86690cf062a179c056811701b33af43b9817b0fce4c4486f40a1a38a2dd2008c0d90552456400880b506ce0acc0e180eb072e3dec1788b7514461b24118811500fe03ec2c585b501422d2207dc0d906ce02d48ac82a901d60e5c7bd82f114460454b46817b038601fc6438b7501f604841e880fe824350444e59126822b3dec07691571d2256441158a790732045406f816d016605ec0148c6725c6380a08ac2f101ff55f461740fb855245641b3922b2ab6554c2e480eb02f6455c7488f7b07325314617957d1445036605a8367213a00c400880b501260d9c06c80fb16b6)) (q (ReplayFast.packedGroup 6 0x7cc0fe86110c2a2d74511966116b217e41fd82cd22e107f6004810316ea102c88f81230bce2d84272820116be035c0f9930503f908060048b61057e2d4a0fed66116b1040e5c8812281af2dd406b8bbf1681035e0048b7502062d84482890116761b0c395840b01ae447c2f384e52a8e13fc442934d2576365c2ca88a527c248246ba8b5f0c1218548ca83c3037a044c961844d1599040e3958b7503e6040c5ba41f396c62d3c00f8b9283e305e40b584d883d7002427441e9809604ec9f941e58806166c325404f809e012c22b41e19a362eea06dc41b0d62036a0efc2ab254e058c264828281df03bc88a41d187b200440368d9b0995073e270815909e6114c44789130ce619d49b284be835f0ffc9b641958e1206520d5d0a9215a10f47ab41a9a85225d410083a6834b09aca3041a1806a08fc9ff419787ae03bc03a419585b20d2c21196a905ca108cb5141918346069c76d418582a607f209fc7c1063d04be13582270eba5182005c00b279101ae0b7957e80a700543a4400980d6014c004818516a2040e0228b3c80d7014c0048185179a51940048185025e313409185e70206311426f806a820700241548185249e3124081883c825f0024a3282a9030a1b0c0228be9024604bc484924f17ca040c5ed406b8d561b0c278806b083a0b5c4c682f510065762004d4ab001204fc8ac8b6e827f06142618be5189203ae00f8122801352ac0048c5316a2108407584e7188903ae5a89465189a0614a3b8a3726d2182438480eb249a30fc6a68e8b159a18a4118885881d72d44a328c4d027e108202fc0bb18bd0026a5581950322002409182a928ca2e42004c1850246007c0758009249a017c5298cdb19562bbc30982fc80bf048c0c282a90542447a004c123030a179c154911f08fe2fa402f8009220d06560c282a9190e139c0ca9667072e048c18b8e8f003e1b1c5ed8a9117d10656a558191855248120c2c2a901d606440c28a5483230aa40c88cdc830b061411a82a9032233a4a56815909e609d4415922705762faa0c2c0530309064627394fe830b0aa4627415ba066410c3739046829b30cc26d4149867e00c207cc15b01f2027c0a6809f02b605244a682e123a603e4a32911f29ba29d20c0ce3b00e9056e0a480f905c2027c33582f502a654d20a4d28102364a0417082f305a603e4986809f002e05248e99273004205cc0a6c52b223d05262978374813f060404f413d823601d204fd30d2496027c07285210a9a0b8409e91d310f203bc0028d1525020bcc1eb8229083d04f604f80e502924a040b5813c81cb0d7c008409f813e1b7c6e4409f813e0b848e9815b01de03940a691f103021474780418185c2027c952415b85c2027c8e9818102b610c20c0c14d05c2027c8e991f1029201d41e4803308f1027e0a682e1002e091c127809f14d614bc0f482f2813f0b842fe85f5029a061404f80ef00ea38ec68a409f848e06041258333013e0944a8a818986b605fa0c2c3d70cc9060698c82e106d2056e0b582f4829b046c940414985c20bd41708153029a0524654414d94d612aa0a4c14d05c21bcc68a814923a505360a68149264905361708153002e083c1ee414982d603e20a3c3f10cd504be20e84f109be263443f88030d56179c00f8c1123da01ac223821f05be500a073c89511464ae203eceed035a3dda016c02d048e01f4073816d0bba474a073c07d005a091c029810d02da05ec97191e923a60fa41af8695223e208c27785a3221901fe7968f3700923b2c21f8b4080fb00b403f815501ce091c086816d233a474c53c807d08fd01fe016824700fe05b48e940839f7a41c418390aa80ff1a8417482e700fe0f6c016944d055205b419c80df2a8a272c4118fec80ff05ec016c373048e09cc96a812f02aa047417d96792ad600b40e28eaa805b00441a3956b04e64b5408e82fb025e05540168143038a14341239679082a0434095807f13963f3467c8be90106565c45a88a123a23ae20a1c16307d104be1b9802d048e523c96a82730bba474c0b1816b02de4a04a4c8823025d04f60b981e0823b0dcc01694f702d65592052c21b04264132016c0a52502091c01686951b8a474a052c247005a1a548e98dc5048e00b434a92bf04e64b5417d91d300fe0dcc1339473015604740b189cb1ed202947e1411d80623adc82c8f891e35042e7b48fc3215e02965389074805b091cb3c92d504e655ac05282fb07361724016811d15da042c8888fc503463fd2085cdc50239029608e807f027a09ca016c2472cf255ac96a82730e26162c052839b0b020bec0e580172aca231c08583830059029608e807f048e59e496a8273014a04f6ab281df118e05cc0b5815f047e14b208ec2472cf24b54139956b25020bec1cd85c906e6043408e92e31f8a02ac858907714e23daa08ec27325aa55ac123967925020bec1cd80a480ff55ac1af807e814b0ab46a9407faca64b42012cfbf2042253c0ca865b21bd00860a982d10956029400d847f00fe0f640028fa9004a11fc88f852502a6118422c851d0e5e1c44a7d8161004256fa052c15300fe0f6416884ab05a62b8c00d847f014a186457686630e524fac90e8724814b054c03f801b08fe0f641e882d109560b4c57182cd02fa13a4214871102e6054c3448fa9014a03ec26d8461004204744e3802f0d7e) (q (ReplayFast.packedGroup 6 0x5c00d943f06e605541fa84ba835f13ec0d742b98a2a49e439e8b00855f17741ec804285470a548c1940506c90a1e05d8b6484eb2db4091939916e5090e27091d10e9634f425e42319e6e14d479a421784260f820c8c2f9008a002203ecfed032201f20fec4dd03d1036e2a080da83d34f8c20389b2836745849de827282cf1f443c288290f9a203c97b93c10a62040a08ec41d09e63762049cb7517d60acc049811d258a0d1c96b84eb1a1251a44508ce90e964744ab281571efe57b4a568275055e32d46af8da0823b559408e8171250105263fa87a30c5602ec27e91a08207049427c81b2812729540498149056a2cdc1518ac90c4e1eec5668b0d02ce1abc08141678126052415a8b3715921b3c15196351619052605580112516191c12a80ab000a31c40a48f8522f62dd20a4c64704aa024c055801106ca001463891f100663c0205cc21303d1024e67481fd0572024c0a483750172059c35784e50946558454c4167856a2fac1438d6c817308c415a860f0c7e059c605863f0d5e13941a780b882cf0d249cb83268293024c15c81fd04620ad40a48ce90c1e0cfc1548349042e059c31f925b1022090c156c547062d090ea2882c104860aba0b3c1fd05720cfc154834916ea18ac15a814919d209543078647055a3e1c0fa95eb20961d447488c71000a21bc2578ffb0ca214d48314093857207f40a48ce90dbe1b7403c8093067e2dd415482ad1f0e0d240fa816720c5024e36e82b9064207f415a8ce904aa191c1928093050e0d2416c93a71ad9024e5ff862b07fe024c9f4437585720c840fe8231056a183c12a864705520c941a4900d064d0ae60a482b9066e0ddc1ba42b9857231821bac14906f90ae60fe82b5029233a430780bf10ca1d2c15c837506fb2dd419b87452c62146215cc60f0572503463643758dbe0dda0fecac906ea2b3419b814903fa0c5c1bbc07316e907f615181fd16190dd6564834b15920b6415193a716190526036835f01560ad41518149159901c6680860d00e107562f681d486e349b48e9818704a202ca19bc6df0d2a0d7c19b81630a3246a211ec23d179502c605891d4857f006ca5c423d857e314c11e8c3f06e2312c1bb8c49188e13ec90b88a10e96048ca068615146e0dd45a84377847a18441b88c4b187e0afc6298c4709f60ddc90b4375861624647f18acc86e30dc415f8c530d9e0dd46268b51188e08f461f837d146e185415f8c530c6613ec1bb872c86fb0b1c30d830b216631246278c47057e314c11e861126620dde450874b281a048a1bac2bf18a608f461f86cf0246311c35784fb09ca4dba1b8c2bf18a608f4566835706e23134a3488a10e96048c9cc8c4686e30afc6298acd06ae30fc31986cf047a311c3e588a10e96048c35784e51abe4d046248a370b5a24645a842bf857e311a051c1f50c62028a15fc371189e0afc18b848b047a30fc091847f1bae31342628bca857f0afc627837186ea03f462642bf847a30fc15f8615146e18241b88c4d2a12059404b80ef08690afe15f8c45188e08f427086a70e32225c3fb82bf188a0dc46268c4709e608f427086df086e2b346ac92f5146e0fec4394371847a1a9c15f8c45188e491461f42bf847a5984626837129de137462381230d5e0ddc62785e7057e30fa1bbd661189a0dd611e8375188a183409187b5187d0dd66238c3f0c8e0ffc2069163159a02ec79a812d24d249e21b8cc4702460dc411e8647081a3a2c2729101099243fa1b8c5fb09fa13e4b148c5686db162c0d4436b8db226021b3cd2b1b2a142469a43119fe63f0c0cf8f3e83df0c44676408f802205e40b5808f00f64e2c0bbc95d0a360da20a8c005098e010c5c3408f800a0d1c0a8808f06c205dc0f780fd095907be03c81ef17d10486270812083df01e466d825319ce2bbc1318c4c82ef023c0b5817906ce1ce423f817902d605dc03c80fd000a34446cd83d91a761be44c084d90d6a4bec0f783588253048c18b8ce7189a04a48cc408f82d605e4047851f06cd023e1b2827f02d605dc002895d0a3602ac01890af1fe63b1412e808f0f5d0da6177910c86cf135423f92d91a210d8e0a384ac86b309cc6c98a5286733df40d68ef080d301a49a784951c71059631d81648667054c25540a185023cea004c00901410cb60048bc4865300245c042dd80120b72192c00910410c6e0048bc682cf00240b3431580123272188c00921ed0c3e0048bb0861b002420543058012248a181c0091fc10bee004956285f300248a542f780124aba17ac00913690bbe004882285db002453742e780122492172c009131d0b7e0048ab085a3002468342c18012350a15cc00919350ac60048b60855f00246d642ad8012371a154c00918710a8e0048b348543002467542998012342a14bc00916990a3e0048bc8850b00245d342838012289213bc009195d094e0048d02849f0024579424b8012337a124c00917d909160048b76847b00246284235801233f2119c009131508a60048a568443002467a4217801235ca103c0090d7d081606a8e1284033fbc88681a71e75032e04680cb0ec202a20fed11f03e74e6493a854682074b2c2888b2081af00240918b7501ae07cc20586df223e179c0818b6109ca08045af81fd09d6472a0fec10316a600240818b750816447c09185e716c213941008b5f01ae) (ReplayFast.packedGroup 6 0x1414a8edd05460d940e3865b02e20c841a8825f068235ac0ec405785e60b84036967306ca0bc40cc80f9014e00c4002829b013208dc57681710762016c10c803b028a1d5400083508083016c10c80310076051417c80090d9e01047828759231213fc3eb819106820ac45af8261184e14cc02b404180b6055c02084b5205650dc082906f238e0edc83340418062002417c86cf028a0bfc06081c12a8e13fc4509133031201041978a210bb603820c4c03103ba2d7c13080e18806015a060c2f904321e2c3c687910f86076c18f941703222d7a045c199014e00c407c80ff00da0d1c002808b058e0d7414d805b01323be47c28aed02fe060c26e80c1076208dc0a7830f27de06ac42640c185f2086401d81451e0a1d648c4868f09fe1f5c0c88261184e0d0a04cc29b000a0d6c178408b80da0d9497280c1000a062404580ff2b55022e07c806d06ca0c840cc8005011603840d980e9013106ce00280f9033201b41b283210116038412891d30d2a1a3401480c11f0a1c4c0cc80ff000a2bb40ae812b233a3d1438d8feb109a38e42f38b748133029c07c8005033201b41b283210116038404c825123a61a3401480c100b61c4c07f8f8502ba04ac8ce808518e22bfca719531077e3c140d5c18d02ed0386018817f043a2bb412f8214818301b41b28321033200c407c800501c63994060808b043a097c750817f03162bb40704199a51600141d780ff286603346fa806d023e05761ae81338eba3a449f7411fa692545401480951f0a045e503812a80031e4491a825f000202a207cc0a7000a047c816804d01f20b1c14d81171e16064c0cc8f91010a052c0a78f4d0266410c01c810522fe066c9109045208e11cc8e38c55235a464a07cc0ff00da0d940d591611e160c7400280f90036045c08f902d009a029c0a28aed1e9a2dd4099914f2086179c034815c826704cc78541ab98e2066478580e30cb603047ea8029031604ac7c8419983263e448f88133831a3f5208fc0ff052a3b74017811f280a196c785813318e204ac18e4133852a3b7408f94050cb63c2c0e9802f0446082400d8e370326066c7c8904502663ff423991c70d460c24103411f852a02f208bc0cd0462399478540ff814e00c4036800504aa0b2415e82cd03320c8497281b300b609f41578145019a077407f8edd054600bc1928f4d02720d0407a87d70fb21f540b18f910ee21d943c5919d0256045c0d581c12086021411c81750a6a047a192caed063b064c7c840ffa05a274c06681450642095401883410fae1f643ea87c30eca1e2c18c81ab031a07041838fd51f2247c48a7817501fd0776018803b04320d043eb87c30f261d6418f81d903ba4e441d886e30b3e071c2a785d3273e41da157c0311e160d043eb879303b24e440e3939f1e2109f60188ff906821f5c3c981d92722071c9cf8ffe83670af40d942319ff2034c754421d86821f5c3ec87930eca4e440548eae842b3a7c0c58ea083573c2c9318ea883330af405ec06d06c9029e0538eb7000a401405e81991cca3c6c0c68fdb295242a40029005014e3adc32d8f1b02ea0334856853102e23d5c0d58e38814f3944002900500da029c05e8199286e1c9c8548531215a0e7478d818d21b23f6a0ccd005215e10940cd821c814f001405380bd9f3e40143e4818b0cb63f6a053c031000a4014069827d03821e2c91a823104be40cc11382550f121dac3c7803700da2bb477480bd2502029ca97929f20b200ac01792cf1e3606640cd90ae833304cc72891c708d611cc85086a3042a157c85840bd86ca06649a4827f1e3602f40c6819b1fb642bc08291f1238e281c281427d9bce2bb476b4231a76e02a47ed808d043b196c78d41a5844e06920dcc6050bfa17d41f2412d817604b20bbc2311e0504de63f8c5f18d644b4647409d813a0302094c031213e42c475b8f092065035636386d517d502965768f4a81370ffc13b408fa00a40749109026807b0044052847f000e1c3c03c80fd0dae34441ec82af252234ec37c8dcd0d4a00f201fcacd162a2c2c6c18b1e807b04a45f4400788fe00fc003817b1b3609f469d950d02ed001e01e8005015611fc371803f011e0fe468883b107b20f447ae8007214e42c47ed8eb7043a192404d40078156037410d805902820c7c3e087c50ede481c003948880b302ac7a2910f01363a5a01fc47f0dc6016495b815502da071404780051ef202ac01e8325064e035412e803f2ad6143409b8f431f3e3bec73b813e826f55ac97d80ab007a0c9c01b8f79009606e47288f5720b204dc7c48f1b24e609fc4338a5b2a0a10548588db5214d06e612e80d521f60c4c7a88f89060e3b2c18e92730f8a09fc0dc43279d5e3a5c74f8a711d6d00fe04781c5007e00f4052830f000a01647bc86e3256e05bc50b8283015e04945144325807a001402c8f79011e071401f86e3256e05bc0b680a504e6364c1878a170012049414180af9e863efc7cf84e5269d016695b815502da02940e2808f000a016423f803f1b360fe45718363015e09cc01e83590012358418b40a586ba0d7c19280a5069250140b78163064e0da21a4cd9b040502961af8325272a023c002832702160292193c35f0a3d029683c8f531f32413405292c0864b13ac0a1895c807f055401f8fa2813f027c07c8005129a4c940b592808583)))) (q (q (ReplayFast.packedGroup 6 0x9400280a723660004113805718e23a4416a8809019203c402e80ed03260d447c28ed3256200dc03181c100cb14cc1a24063a3661e343c78fc929be133c2b08f2c80bb0c1ca15902a80af002400280a700020b4c01083072856031481540218082012c0048025000a029c8d980ed00ae0ebc1f0819306a24ac401b802129363cdc0bb83c52a22133a02bc2d3018901060048025000a029c8d98001003645840028001014e0104109942b1ffd01060028ea3006e0ebc020901b1e060234025800100ae409c02e83b50776405c80a837b27b1017601b884080af001480d8ea31e060ebc01b80a71f920302020c04b0002089c053800501e2544416a9027043e03b47a58021203a499c1e2918a80130b1c2068005004a0a6c1d7805b052a0b1405391b30002089c0048ee11d3e3e5c7dc8037042600ac01dc755246a5382015c3b107820f0c1dd80751f76133c7d781530ac23baa004c005004a0a6c1d7805b052a0d7416382c5014e46cc0008227006200ac00d8ea31ffe3c0c0048037299a084ca24949b1e960ec409e402b80b6064c74980491e223cd401b8be90426526c20183e0804b010401d8001014e069406f802b004a50ac02480571c7e04ba02bc0cd0326016c00291b31f2e3ee410980570a66300c7df40579f7250ec2a78647038254e43c68faf0fde15847e283c30b4e4614a52402581be00040d2803b014e00ac02b8175012a5454002943328764d6c0128ed3205614cc10b4057800a3e12015cd870056413a01dc00500023e3400d804101be377c00081a5014e001401d404181d2001414d95891f0900ee7a5959f01ea500c10f8213204e3ffc2d6935a803740bc7874001814e01b400280ff00823fe410c801b00c6019c0008ea300ae3d2c01d80811f1a03d4a018f0f052a3b7401595aa80770014020806d014e03fc00d806300ce000475180e900ba3fe401d8e2f203a023c1e083b72036405c9e581b900ca45b2040c0a7000a010403680ff0036018c03380011d4603a41d88e2f029e08dc03a81330456406c1e1902680af015c002804100da029c07f801b00c6019c0008ea302e239947c24057800a010403680a701fe006c031806700023a8c074805d07623fe401d94b5029601d41159027011e0ee4232901680033fe410c803104be00043e08319063e1b8c13e8321008a291418a401b800a010400d82f305e20b8c9cf805715da3c3a02bc0050082006c17982e3273e3ffc02682f1014e3fe410c8031007603fc514811b04be3a8c074805704560a9c03a901b276a0f64781901d01a251c202bc041000a03fc17982e105e23fe451482e3273e3ffca1380a7043201b41a390271302015c18c8aed2365015e0e487bf0f821e643c881fb03ee494c3188bd5055201bc61d401b814e00c4002804101fe01b41a382b300ae0a0c5138a0d04fa1b3c190819116ea006c510860d1f96162c37f806d000a0d9416282c3052a13d49798f0e80af029c00280411ff20864018803b00da097c13082571d46015c1738e651e060204190835d06860b7c3eb80b70eb2050404c4081851e0a5c367834705664d241b282b1065a0a5418d86271f963c3c43b858b034e1bfca1b902480af015c018833f000a01047fc825f1d46098471780ff00da399478180d12036057415982f900124d245af862729061a0a02bc031067e00140208ff904be3a8c13080a7043200ec07f806d068e0acc04082f900122414367805726920d945af82951f963c3c2c58aed2816023a040c00500823fe4018825f1d46029c10c806d068e0acc1ae8e6500b63c0c02b82ab0102041c559408180623fe412b821904be3a8c02b902104c200ec04084e30116526c8bc8099814a46ca045d0211ff200ec7158aa10a16214c45387850d9e252c89280b9096e0422040c0e11689015e0ba817d1fa609e47a5404181fe029c018806d068e051407c803b0432066402b80990116055c32d804102c60c84057805b04be09840408f050eb21f5c1a1812b175213cc2708b1b1ce23a5c0ba8f668257029c01880f901fe066402b808b00820c840a282190cb6016c01d834700da055c0b180af01021d643eb834323123c14130809909fe309c2728e710a3a3da2057c283144e28341a08a190d9e1f5498b94b6810303fc07c819900ae022c020835d0642029c01881630432051403683470566095c0408343052e0b7c14782850fae1f548f386cf0a161f0c3c9878b1146252c18f81c1107e076c24a86a90b3e1ba2020c65b014e01b41a3800505664d241b282c3052a0102040c0f90062098412f808b0132029c02b8199043203fc036834706ba058c04080af0d92060c5d48bb30d4e125427084f30e32316444c83c3247902be3538b4f168a0f843619186810301b4040865b014e05140028b75063e006c3e087c318e21dbc3c6812b03824ac41a8944902ea02ba0c1c08b02c6060c0c4408b80da0a8c04541838d4e1b241ae871301f200c4130825f0132029c0cc814501fe01b41a380050a1658d48c38c2710a638e40e084dd11423a5c7b487890306474473287eb02ae02041ef92b102ba45fc8e38f610896368ca5f8f5e83130d7401880f904ae015c15980e1954e14f45bd4099806203e402b80ff000a2bb404c808b0cb605c4815835104be488c5068793009203063b194e081332bb4053803100da) (ReplayFast.packedGroup 6 0x4ec006400380060462009c50b106e2a3a001c01304a6339c5f4954711421d2c13a8ce704a62fa400184ff0d5e13941a987ad003e34040108023182a0c2c48c8cf915de162c00e4023a642094a010c08904a5000e5f480030042004e0098d04802b1b6c35a80110df6170c00080148043094c67386cf1b72336a001c0030479004e67380131a02458c008834700020d7c5f48021004a008c5668c7505b6017c2a38125102a1e1c0f181b6804b00441af80010dae0ae4214851524f2376c39e848113be01ac1b9402384a6339c01186d7173226040e89332804713943578547233220342eb874b150d00860098d0100222fa41af916304a6339c3578021007e008c11d811d1af62e8c8cc81250a9a3822011c25319ce13943578c7505b631fc2428547101a4744402886b1a6e1794088807705ae4bf49964021802634040088be906be458c6738d2b00422b3402f825300220d7c63f8c5f2bde209c8ca9163159a18dc1a381370f6a0e242ed920b19f10086008834722c600845d18ce704a6098c5574021802200041a386d722c6339c129898126660dcc2c58225090606ec0569225163e00746d2401383fe08f42f386e30642004c5f4802108fe008c23482ab0a31008e19b835f25c21d1486b8355155d00861af833700e62dca00dc16b003300241b940158942132a009c33d06cd002e0df9188801300040084005a5020d92001c2ab02c611a41f44001a5160004004902f014e01b4002805b0026005400d800306ca0064167914f04ca4e6a001c0050012000400a806d00062bb41b2928100165014789817e8017002c002806d06ca058c4e59024800700140538001205e016c0098015028a03340c6819b0006008401182131df2002c25a40219fd64424005c06d00660d92001c0090016000c5768f628017029c0048001205e084c5768f508007004c0cd818d019a029c0a2800900b60054036800b1e8a3da408280bd250245fc8e3844b1ebe0edc01081c116721e3c00180bb119d008629890d91ecd006e38987111c5e390c0a280cd031a066c1098e191d0e04140b494a9012a39f46f18023006e37f4a5a817308e23a0473685311c490056009805b0002002481780a7000a0af457680190a2600547178e431bfa39f40668213004500660a7919d22f6006a00ac001044e0af40048aed1dd2153c163827f002640bc053800500323d2c7a88f63031a066c1098f451ed247c48bf847108e602142258f5f18aa0edc8d685d11ed615bc373801510a216a200cc00500122bb4053851300260b1c15e829d0522006400082271dd20d7413f805b205e00e4010901d20de06340cd82131fd644248f8917f08e211cc042844b21e631548d685d122160ee4029402180722bb4289805b2442008401182131df212d483b917f08e6156c2af89f08047008c0348493091a1402011c03903622ce2010c0390a263ffc04782130ac2405459583bd1ce1006606680d1075e406ca8a8029022d004e0008009205e089c053806d000a3c0c6fa80131e220514109802106ba2bb47748ecb00463cdc00c83af023e50ca011c14f059e4bcc8bd86b501ad00860538001001240bc7888213000a3c0c0a280131bea089c036802115da0d947748ecb250254bc00c802f233a3cda010c3af025e50ca00dc02f2a5d006601c805b24423d042b08f2d077a10fc7384013814e0014781814500b60024000822704aa0af4165826b075e3a4ca158f110426004c7978ff71e6e2bb47658d4f00d239dc249813e8027029c00082bd28563c44109826b1d2600141d782cd04aa3c0c0a2800b1d9639dc3e0805b1a9e0c7c1dc83b30dc63d049e88f2c80172bb4004c001044e029c002800904aa0af4165826b04da0084009819300320a4c00583af06a2133ca15821f006e012c8d9902b009203b4958801b1e5e008c79b83c52051008e0a98ae2803700dc9f3879f0ec6494200ccdf50cb6490a005c0210026064c002800905960af4195800104da09ac1668255014e46cc0368293075e3e141a8942b2056012410980ed256200ac00c8f371e5e084c01b804b076e113c01187590015004e002800905960af41958021000209b413582cd04aa029c8d9822700da38bc00d8ea3052600dc1d78f851e06023405487630fbe1dc43be94491e960094813802b203a00ec09380130032405c1db8e630742084c2b6935b1ffd0066322826504da270c00c8380807738bc2259277079a0bac8bb89c280570f640c240258096087c7e4948120360ccc80e4021800a3e34000800904d63a7c069825504da383415e82931dc2023405487670fb600c4036836506420d02004c00922c2029c01080411f2e084c02680051f1a009474f80d3006e46cc770803b001201b41b280051e0200847c680251d3e034c00480a7236600041138065246a1e2c0e0806300ae3b4c015853308060b4c02e405781e2015a031cfbb00c604d2032c0211dc20094a708e9e80c754441e28fc480bb11a47df4057844e00ac4228fb880830004004942a80430024000942b014e008410980052056029c01082130012087c83b8e430002089c07182d52a46195c47e402180820014053800100ae44840108307031640ac32d8fd68043029c00080571ef6010400482270326017401082d480bb001406480e301e20f847c280651da5015e020804b0012)) (q (ReplayFast.packedGroup 6 0x8349c9851d00f6132413881f102f6103c015910f01563234a8780f700b6370c01d80dd092a4eaa010c03500224b940e181c5005a5014000835d0e26080c03a802123a61a3435082e902024b8c23e83c9078e00ac6ee9393191a067c03f4021802600440e181c500ea0ec4000835d280a080c8248035223e00b400d87130bea17f4128805f00422bdc11f83c7079e3c34055847d191a375401d80b315da024424b8e951d8e3604102403580260044972911f005a501400d800106ba1a1434a86e123a6082c2fa805f045a019c01880ab0076056c12c8a2914a227e450f890718d100b6009943708c229e40aa801125ca5014009801b00020d7438984cb040601dc1e883d51bba02ac756802123a61a342b48101221e29c49ef80df025100862fa8331041e159c1034013802200041ae80e50e26004ca0280210dfe010c69d80070942474c36d939d0bfa091c6e681ed005a13442c089d5045a132a016c0110026008402191d301ca000402f83e91396015a010c013038a070c01082e11c764b941ca81812aba00f40304021806a004c01081c50386004405c8001005a0fa41ae80e500e22bb4040803d00aa177402040818e261b6c27786f5020101c60c380ab01be018c100405583c24e541884035802600841f481ea80430044009806500f601b40bc8081021e01c40e2835d27261324a028001038605ec0fc94db00aa00d401089d9015609ccac28d81148d0206008801300ca01ec036817900e21b6c000943725c605ec2ee86fb021a02ac01891d3039a536c6c08a471fd23afc7b08d89214d01c600980b880db039428f406581ca1472031c305056a0bb2009c267002200041ae80e50026058c0b781c5038605ac0b6800500c614744e5802d00ae4ddc94286c114520bb404140578dfe01b47e6401382d6015c008835d01ca00140ab800102c605b413982ef1b2628645bc89f90452004c50d405780220d740e3947304ce1b8c00081cb02de05b402b816305dd015e055805700ca3ad478c90551f12425202bce9d00ae3e82032c21b027601941898f4e80cb02843ce406380d602a442286fe80af3b6c7c48f9480ab44fc1344051a5ea212c9b340498a0a056421186c705b20654092834b04821edc406824c808f441444b91a317e2007c4ce8bfa8073536c868403799d20b4407280371902318430687b518d900de168860d0e1e0124279803702b22c6c5ba80390c86568c68b80472489012669694ad009213f41ff89cf139a0b44306833f16ea2a1465a9421017e4e6471e88971132123424888570e9e26cc29d858b037e24642a58da1069e08ec05d805507ee369a024c4fd07fe18a4168860d0e3e01c49f484c1112e223c0de81bf10ae45344d983c500922a149848c1e8093273c4e682550a9621d460f40398c1a05640e7829e806f056430684e11636030419f8a6c805f05640b382ba801f00c4017800f00ae0d8493480a5223e14548bf80511d1e58b400480a51d1e05b40558f371d8242a412e821b019500be052911f00ae003c28a917f001201441b794f11d1e518a007c00900ae1454028803f0022018c01b8023007200bca508049032e003a031c0a5040e447c387873906c20e2c74796491f763fac9c9819f1e6d015e01f9629007e018c032808100ae21e434c813109b652842f980b680af00fc03180650102015c88f805106c2492c53a4081a8a20674061818e80cb018c04080090d2607140564063811a014402b911f00c601941b0816f03aa29d2032c057223e014404080090d26149c269808908a20192031d17f007e58a2028c03f2c52029423f404d881e00aa023c6a7165901061ae809c80770d7404940398e1e0a9405b40299f9a32340d18ddc803700a4ab295ed02be006c276402981ca034401c8b7904aa447c27f802924320aac0ef834709ba0254311803b0e6622948ca80411542011c1688b8f1b2e0a3467d81f517d5011e2168aa100820914186911f09fe1ccc4518807114a46546cb8289051a048c0268211088a504c0288047037a0ff2023ccad1146201c88f8c9f088a504c2f3804702260ca2020c287154100a65bc911f09fe034403180392856091c05880c5010a002412a81eb05de147401680c920e2423479c8f650502033c8558029056d00e601c804106ba308a068c24516ea039407980d10c1a2dd4072816305560fa426e84eb184e2de2068c2fb220a223c88c89bb16f1033612c825d0d82096c0d68e9881932bb413740c189e6045494140bf8c1a02fc432874b04864e6465a404b80962462001c00326710096323802480070b04001409f813e000a038c64700e102f63238274816302c400140b982a2000a05bc165000502be0778002815b053400140a9828e000a053c8730005029607e8002813308bc0014097812e000a04ac8010005023e24380028047008c001408da3b2000a045c2bf00050226a808002810b47540014081a396000a03bd43f000501ce323925c80db191ca64406b898e000a034d2410005019e323942280cb50d400140639b66000a02fcd150005017621b800280af54fc0014053894a000a025c5ad000501262df8002808318f4001403f8c76000a01dc639000500e630d8002806f185c001402f8cca000a015c66b000500a616f8ab3154a4d845534023801245c2010c3e301f500760a28a60801b) (q (ReplayFast.packedGroup 6 0xa64001800f049609240028009062d001600380010532039411e800304920b64007824b05420b94119924d04ee093c02881b507f6008c1104003800e000414c80e5047a09241a58003062e01e4004824b000a002c127827729b604b2005c00700020a6400282a122c60d84168848b0071002600380010532039411e834b054200bc024823b05a2458c1274003800e000414c80e5047a092416c800700020a64072823d0542493412782770042536c05d84fd00a2092c93c851514750006000823d0012003411e80070006296409181ef0d5e41cc5f74003847a000c008800700162fbc5bc82bd000e33b400b830b177a41fc09181ef19ee0cec0f9831708521b6c59281d70a2e3ca42c5858d070e1bdc67f90c500560682008c00719da0044670400b800e33b4001823d15ea0d3c5bc8123273222643a7888f229a225c42b81ef002e073c670862b04761b8c3068993132e2fbc1b281f305760c5c0ab801506020cd467b84eb19622dc4a6d81e5029214ec84d82130015000e11e8003001b001c84b4003800e000c5bc4009800208f4006815900260c5c28284230032029406a801b024213849918825101e013c0048beb145215142c5809680131414000823d02b21384991882b0f0e209440787b90242002416c834b0092040c97b937901562614244801c803733a40248be28033004488f837916d900460ac8010802708f4006815900260064008c01102450066306924d15d60bf465240138dbe029402e911f007e08f4006801b024228a401389fe801b003411e8013003200fc0528cdd17c21a9c4588a4d0037029c04b8099015e103a00cc6df19aa2f845b5812305de4e6400f8899006e1d3c9958019090606ec690853e8027003418b8ca30a321cf492a8cd915d2028c5f0400d8246004c88f800d16d9004e3578005001e13949cc88990e9e11bc18b86df0852009428a92e12cfa004c27e8e3d29b6031c2f38f3301762bc2009c005001e4e6444c874f08de0c5c272823d16ca10a428a967d0dbe4b840078025002e03641f789dd08ea0dec13d8047195900463068c1a800f0004008823d000e004c0228b7516ca18cc3dd8a11069a2db4a6a88a10e962db40038123017a357c5b780690116014c691808e80272cf4008c00700222f8c00b872b0026000c3068123281a13944aa889711320c5c42b874f03d22f6a009c00700222f8c11e8beb0d861a9c009828b067e18549598bda802700445f58be3002621fc88c801a802700445f586c317c6004c2c591ed0245004e0088beb000e2f8c48c8be50026006e9988bda802722843a58d5f0245004611e834d05b21b3c003872b0e0e048c357801109ca447c0018627236a01bc4518a4f00264c6c6c88ce50a8230546714013847a001c091801109ca447c83f82ef069a1cac001862700de293c19d86cf236a229434d860d09ba1abc20c841b0872136418b801502ae0584671932f2392154c575836d19c9004600386af047a01141a686cf0e5648dc442800319322954008934d01ce18444248cf30616012c48c8af1268a33ea008c4fb1959001e124872b000e0b7400d8013049e18d48f388a510ae004404f824480230c0c1148031049d001e3958029048a000e00483730022000c03580070dfd00a612282490052162c313802d049e479c452885700662464110858d06d608d2019c229060600c615a80210ca100b61508123261a08f416c834d0fda229445188a1114e215c40791330e9e00b411483030de20ab40ab930d0542005c36d82f708520fbc13b81fd09b100b6986823d0fda228445182d90d9e00a42c5907f0246005c383891904421504358858d01b602d46c88235062e092c20c86d925421bf40d4802b88be59f2014c2a1005600a417a8249006209241278357005900ae1508249060608a4015824f00634c3411e834d005b06bc13b402b8d9e0c8a014c30b182a092412785e90469008604d82a080270d740084005801e2ed400780052a4a03940758d30800b003c002923e801b003c002c02506f1000600c801100020d740108005015600c4009826728e605b40b580cd00523cfc8578ec51f863da482280cf001900a6009816301ca272a009c0110062000405580050042004c00d835d01ca0fa4014802b01be00b412c90451faa069c785402d805200840188321005a3fcc8578f69028203dc09c402d804203941f489ca805700040558d811b1626e45494029804207141f4801106ba039457680c513960c42002c0210286001457680210026006c008800106ba07140b5817900520b8404f804100fa018c0554029802200140b5940515da0084009801b00024ddc0f38087005601cc014402b802200140b594050026006c0f3808726ee0714000804c800b00840a1801101ca0084000800502de05ec4e58d8a800b004400080ab06ba0394002942b0042004c00d81c5006200ac0c3837101be0ba410092e3060a042ca3681a3067100ae133816d02160c9c12e93e48043039401981c500220d74010942b280a004c00d800101ca00c47bc806500f605e40bd800526ee079c043840f005602ac0398c8d1d8e01646c486bc8043004c00892e50386008400d800101ca54d488f803502f205ec0558dc31b0200b45ba403580f61472016c48f142900860368011002600041ae80e5005a071488f8021010e) (ReplayFast.packedGroup 0 0x1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34476 : (runProg 6 (evenMask 217) (s34476,get4 s34476 0) p34476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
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
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h38 h64 h78 h91 h92 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34476 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R (R Z7433 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z956,(R Z5063 u106 106),Z956,Z956⟩,⟨Z2040,(R (R Z5462 u91 91) u103 103),Z2040,Z2040⟩,⟨(R u117 Z2748 117),Z6174,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3859,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u68 Z170 68)⟩,⟨Z1135,Z5167,Z1135,Z1135⟩,⟨Z2241,Z5563,Z2241,Z2241⟩,⟨(R u57 Z2928 57),(R (R Z6700 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4257 u26 26),(R (R Z7841 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1344,(R Z5265 u103 103),Z1344,Z1344⟩,⟨Z2412,(R (R Z5702 u38 38) u102 102),Z2412,Z2412⟩,⟨(R (R Z3104 u92 92) u128 128),Z6944,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4494 u38 38) u102 102),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1698 65),(R (R Z5371 u26 26) u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,Z5795,Z2660,Z2660⟩,⟨Z3428,Z7193,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3733,(R (R Z7485 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z5084 u26 26),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2093 57),(R Z5486 u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2788 117),Z6326,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3882,(R (R (R Z7717 u64 64) u92 92) u128 128),(R u65 Z218 65)⟩,⟨Z1169,(R (R (R Z5196 u26 26) u38 38) u102 102),Z1169,Z1169⟩,⟨Z2276,(R (R (R Z5654 u38 38) u102 102) u103 103),Z2276,Z2276⟩,⟨(R u121 Z2944 121),(R (R Z6778 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4299 u26 26),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1447,Z5289,Z1447,Z1447⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z5723 u103 103),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3183,(R (R (R Z7000 u64 64) u94 94) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z717 15),(R Z4531 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1789,(R Z5392 u26 26),Z1789,Z1789⟩,⟨Z2681,Z5825,Z2681,Z2681⟩,⟨Z3534,(R Z7253 u94 94),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3780,(R (R Z7556 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),Z5112,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2154,(R (R (R Z5522 u38 38) u102 102) u106 106),Z2154,Z2154⟩,⟨(R u117 Z2845 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4156,(R Z7760 u94 94),(R Z328 u79 79)⟩,⟨Z1212,(R (R Z5215 u91 91) u112 112),Z1212,Z1212⟩,⟨Z2319,(R (R (R Z5670 u38 38) u102 102) u106 106),Z2319,Z2319⟩,⟨Z2999,(R (R Z6877 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z560 4),(R Z4358 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z5317 u26 26) u91 91) u106 106),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5748 u103 103),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3260 u128 128),(R (R Z7036 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4579 u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1836 4),(R Z5410 u26 26),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2706,(R Z5849 u112 112),Z2706,Z2706⟩,⟨Z3582,Z7290,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3823,Z7599,(R u4 Z153 4)⟩,⟨Z1094,(R Z5143 u103 103),Z1094,Z1094⟩,⟨Z2221,(R Z5539 u103 103),Z2221,Z2221⟩,⟨Z2904,(R (R Z6600 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4206 u38 38) u102 102),(R (R Z7796 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),Z5234,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2351,(R (R Z5686 u38 38) u102 102),Z2351,Z2351⟩,⟨(R u121 Z3039 121),(R (R Z6916 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4472 u38 38) u102 102) u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1588 96),(R Z5338 u26 26),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2602,(R (R Z5772 u106 106) u112 112),Z2602,Z2602⟩,⟨Z3373,(R (R Z7162 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z899,Z4676,Z899,Z899⟩,⟨(R u53 Z1891 53),(R (R (R Z5446 u38 38) u91 91) u102 102),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2728 53),(R (R Z6026 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3632,Z7364,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3713,(R Z7450 u94 94),(R u1 Z11 1)⟩,⟨(R Z968 u91 91),Z5070,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2053 u38 38),(R (R Z5469 u91 91) u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2753,(R (R Z6229 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z174 68),Z3863,(R (R Z7677 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1153,(R Z5172 u112 112),Z1153,Z1153⟩,⟨Z2247,(R Z5568 u112 112),Z2247,Z2247⟩,⟨(R u121 Z2932 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4266 u26 26) u38 38) u102 102),(R (R Z7847 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1352,(R (R Z5270 u106 106) u112 112),Z1352,Z1352⟩,⟨(R u15 Z2416 15),(R (R Z5706 u38 38) u102 102),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6949 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4504 u38 38) u102 102),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1726,(R (R Z5376 u26 26) u106 106),Z1726,Z1726⟩,⟨Z2665,(R Z5800 u112 112),Z2665,Z2665⟩,⟨Z3469,Z7199,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R Z7491 u94 94),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5090 u38 38) u91 91) u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2121 121),(R (R Z5492 u91 91) u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2809 53),Z6342,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3886,(R (R (R Z7726 u64 64) u92 92) u128 128),(R Z249 u14 14)⟩,⟨Z1177,(R (R Z5201 u26 26) u112 112),Z1177,Z1177⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R (R Z5658 u38 38) u102 102) u103 103),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u57 Z2948 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z523,(R Z4310 u26 26),Z523,Z523⟩,⟨Z1470,(R Z5296 u112 112),Z1470,Z1470⟩,⟨Z2459,(R Z5727 u103 103),Z2459,Z2459⟩,⟨(R (R Z3208 u94 94) u128 128),Z7006,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4543 u103 103),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1813 u103 103),(R Z5396 u26 26),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2690,Z5830,Z2690,Z2690⟩,⟨Z3540,Z7260,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3787,(R Z7567 u92 92),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5128 u38 38) u102 102) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2162,(R (R Z5526 u38 38) u102 102),Z2162,Z2162⟩,⟨Z2878,(R (R Z6492 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z334,Z4172,(R (R (R Z7767 u64 64) u94 94) u128 128),Z334⟩,⟨(R u96 Z1219 96),(R Z5219 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2323,(R (R Z5674 u38 38) u102 102),Z2323,Z2323⟩,⟨(R u57 Z3003 57),Z6886,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4364 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1564,(R (R Z5322 u26 26) u91 91),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5755 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3321,Z7079,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z814 1),Z4616,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),(R Z5417 u26 26),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2713,Z5869,Z2713,Z2713⟩,⟨Z3589,Z7299,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3829,Z7619,(R u4 Z157 4)⟩,⟨Z1108,(R (R Z5150 u106 106) u112 112),Z1108,Z1108⟩,⟨Z2226,(R Z5545 u106 106),Z2226,Z2226⟩,⟨(R Z2909 u128 128),(R (R Z6649 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z372 68),Z4223,(R (R Z7807 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R (R Z5250 u38 38) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z5690 u38 38) u102 102) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R Z3073 u64 64),Z6926,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4476 u38 38) u102 102) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R (R Z5354 u26 26) u38 38) u102 102),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2610,(R Z5776 u106 106),Z2610,Z2610⟩,⟨Z3380,(R (R Z7171 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z913,Z4700,Z913,Z913⟩,⟨Z1981,(R (R (R Z5450 u38 38) u91 91) u102 102),Z1981,Z1981⟩,⟨(R u53 Z2735 53),Z6042,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3641,(R (R Z7387 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3721,(R (R Z7460 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R (R (R Z5076 u26 26) u38 38) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z5477 u91 91),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u53 Z2758 53),Z6278,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3874,(R (R Z7686 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1157,(R Z5176 u112 112),Z1157,Z1157⟩,⟨Z2255,Z5574,Z2255,Z2255⟩,⟨(R u121 Z2936 121),(R Z6721 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z440,(R (R Z4275 u26 26) u106 106),(R (R Z7852 u64 64) u128 128),Z440⟩,⟨Z1364,Z5277,Z1364,Z1364⟩,⟨(R u15 Z2420 15),(R (R (R Z5710 u103 103) u106 106) u112 112),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6970 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4508 u38 38) u102 102),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1738 u38 38),(R (R Z5380 u26 26) u106 106),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2670,Z5816,Z2670,Z2670⟩,⟨Z3489,(R (R Z7214 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R (R Z7511 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R (R Z5095 u91 91) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2128 121),(R Z5498 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2819 53),Z6378,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4126 u26 26),(R (R (R Z7732 u64 64) u92 92) u128 128),(R u78 Z268 78)⟩,⟨Z1181,(R Z5206 u26 26),Z1181,Z1181⟩,⟨Z2295,(R (R (R Z5662 u38 38) u102 102) u103 103),Z2295,Z2295⟩,⟨(R u57 Z2954 57),Z6826,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4328 u91 91) u103 103),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1484,Z5305,Z1484,Z1484⟩,⟨Z2467,(R Z5731 u103 103),Z2467,Z2467⟩,⟨(R Z3234 u64 64),Z7023,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4552 u103 103),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1818,(R (R Z5401 u26 26) u112 112),Z1818,Z1818⟩,⟨Z2695,Z5837,Z2695,Z2695⟩,⟨Z3547,(R (R Z7277 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3793,(R (R Z7577 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5132 u38 38) u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2210,(R (R Z5530 u38 38) u102 102),Z2210,Z2210⟩,⟨(R Z2883 u64 64),(R (R (R Z6532 u64 64) u92 92) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4190 u26 26),Z7782,(R u4 Z341 4)⟩,⟨(R u96 Z1226 96),(R Z5225 u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2336,(R (R Z5678 u38 38) u102 102),Z2336,Z2336⟩,⟨(R u57 Z3013 57),Z6908,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4380 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1568,(R (R (R Z5328 u26 26) u38 38) u102 102),Z1568,Z1568⟩,⟨Z2576,(R Z5762 u106 106),Z2576,Z2576⟩,⟨Z3339,(R (R Z7106 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z849 65),Z4644,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),(R Z5422 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2717,Z5966,Z2717,Z2717⟩,⟨Z3595,Z7305,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,Z7627,(R u68 Z161 68)⟩,⟨Z1121,(R Z5156 u106 106),Z1121,Z1121⟩,⟨Z2233,(R Z5550 u106 106),Z2233,Z2233⟩,⟨(R u57 Z2916 57),Z6662,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4236,(R (R Z7822 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R (R Z1335 u92 92) u94 94),(R (R Z5255 u38 38) u102 102),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2404,(R (R Z5694 u38 38) u102 102),Z2404,Z2404⟩,⟨(R Z3078 u64 64),(R (R Z6931 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4480 u38 38) u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R (R Z5358 u26 26) u38 38) u102 102),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2634,(R Z5784 u106 106),Z2634,Z2634⟩,⟨Z3415,Z7180,Z3415,Z3415⟩⟩,⟨⟨Z917,Z4720,Z917,Z917⟩,⟨Z1990,(R (R (R Z5454 u91 91) u103 103) u106 106),Z1990,Z1990⟩,⟨(R u117 Z2739 117),Z6092,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3647,Z7395,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,Z7476,(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z5080 u26 26),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2083,(R (R Z5481 u91 91) u112 112),Z2083,Z2083⟩,⟨(R u117 Z2781 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3878,(R (R (R (R Z7696 u64 64) u92 92) u94 94) u128 128),(R u65 Z208 65)⟩,⟨Z1162,Z5190,Z1162,Z1162⟩,⟨Z2264,Z5583,Z2264,Z2264⟩,⟨(R u121 Z2940 121),Z6750,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4291 u26 26),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5285 u112 112),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R Z5715 u103 103) u106 106),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨(R Z3179 u64 64),(R Z6988 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4512 u38 38) u102 102),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5386 u26 26),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2677,(R Z5821 u112 112),Z2677,Z2677⟩,⟨Z3498,Z7235,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3763,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5104 u103 103),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2141,(R Z5506 u91 91),Z2141,Z2141⟩,⟨(R u117 Z2833 117),Z6422,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z291,(R (R Z4143 u38 38) u102 102),(R Z7745 u94 94),Z291⟩,⟨(R Z1207 u32 32),(R (R Z5211 u91 91) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2310,(R (R (R Z5666 u38 38) u102 102) u106 106),Z2310,Z2310⟩,⟨(R u121 Z2977 121),(R Z6845 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4344 u91 91) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1497 u94 94),Z5312,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2477 u64 64),(R (R Z5736 u103 103) u112 112),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3256,Z7031,Z3256,Z3256⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4564 u106 106) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u4 Z1828 4),(R Z5405 u26 26),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2701,(R Z5842 u112 112),Z2701,Z2701⟩,⟨Z3575,(R (R Z7282 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3801,(R (R (R Z7587 u64 64) u92 92) u128 128),(R u4 Z144 4)⟩,⟨Z1087,(R (R Z5137 u38 38) u102 102),Z1087,Z1087⟩,⟨Z2216,(R Z5534 u103 103),Z2216,Z2216⟩,⟨Z2895,Z6581,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z351 4),(R Z4195 u91 91),Z7789,(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),Z5229,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,(R (R Z5682 u38 38) u102 102),Z2346,Z2346⟩,⟨(R u121 Z3027 121),Z6912,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4408,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u15 Z1572 15),(R Z5332 u26 26),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2598,(R Z5767 u106 106),Z2598,Z2598⟩,⟨Z3353,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R Z885 u26 26),(R Z4658 u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1864 68),(R Z5430 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z5994,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3602,(R (R Z7342 u64 64) u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3840,(R Z7640 u92 92),(R u68 Z165 68)⟩,⟨(R Z1126 u94 94),Z5161,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2237,Z5557,Z2237,Z2237⟩,⟨(R u57 Z2921 57),(R (R Z6685 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4248,(R (R Z7832 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R Z1339 u94 94),(R Z5260 u103 103),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u15 Z2408 15),(R (R Z5698 u38 38) u102 102),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6938,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4489 u38 38) u102 102),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u1 Z1668 1),(R (R (R Z5362 u26 26) u38 38) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2646,Z5790,Z2646,Z2646⟩,⟨Z3422,Z7185,Z3422,Z3422⟩⟩,⟨⟨Z940,(R Z5057 u26 26),Z940,Z940⟩,⟨Z2003,(R (R Z5458 u91 91) u103 103),Z2003,Z2003⟩,⟨(R u117 Z2743 117),Z6162,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3686,(R (R Z7410 u64 64) u128 128),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R Z7441 u92 92),(R u1 Z7 1)⟩,⟨(R Z964 u91 91),Z5065,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2047,(R (R Z5464 u91 91) u106 106),Z2047,Z2047⟩,⟨(R u117 Z2750 117),Z6213,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3860,(R (R Z7659 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1141,Z5168,Z1141,Z1141⟩,⟨Z2242,Z5564,Z2242,Z2242⟩,⟨(R u57 Z2929 57),(R (R Z6705 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4258 u26 26),(R (R Z7842 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1346,(R Z5266 u103 103),Z1346,Z1346⟩,⟨Z2413,(R (R Z5703 u38 38) u102 102),Z2413,Z2413⟩,⟨Z3105,(R (R Z6945 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4500 u38 38) u102 102),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1700 65),(R (R Z5372 u26 26) u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,(R Z5796 u112 112),Z2661,Z2661⟩,⟨Z3462,Z7194,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,Z7486,(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R Z5085 u26 26),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2095 57),(R (R Z5488 u91 91) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2806,Z6330,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z219 65),Z3883,(R Z7719 u92 92),(R u65 Z219 65)⟩,⟨Z1172,(R (R Z5197 u26 26) u103 103),Z1172,Z1172⟩,⟨Z2278,(R (R (R Z5655 u38 38) u102 102) u103 103),Z2278,Z2278⟩,⟨(R u121 Z2945 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z503,(R Z4303 u26 26),Z503,Z503⟩,⟨Z1448,Z5290,Z1448,Z1448⟩,⟨Z2455,(R Z5724 u103 103),Z2455,Z2455⟩,⟨(R Z3205 u128 128),Z7003,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4532 u103 103),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1793,(R Z5393 u26 26),Z1793,Z1793⟩,⟨Z2683,Z5827,Z2683,Z2683⟩,⟨Z3536,(R Z7254 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3782,(R (R Z7560 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),Z5113,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2157,(R (R Z5523 u38 38) u102 102),Z2157,Z2157⟩,⟨(R u117 Z2847 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4165,(R (R (R Z7762 u64 64) u94 94) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1213 96),(R Z5216 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2320,(R (R (R Z5671 u38 38) u102 102) u106 106),Z2320,Z2320⟩,⟨(R u57 Z3000 57),Z6878,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4360 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1523 u14 14) u26 26) u32 32),(R (R Z5318 u26 26) u91 91),(R (R (R Z1523 u14 14) u26 26) u32 32),(R (R (R Z1523 u14 14) u26 26) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5750 u103 103),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3261 u128 128),(R (R Z7052 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4584 u106 106),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1837 4),(R Z5412 u26 26),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2707,(R Z5852 u112 112),Z2707,Z2707⟩,⟨Z3583,(R (R Z7291 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3826,Z7600,(R u4 Z154 4)⟩,⟨Z1098,(R Z5146 u103 103),Z1098,Z1098⟩,⟨Z2222,(R Z5540 u103 103),Z2222,Z2222⟩,⟨(R Z2906 u128 128),(R (R Z6626 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4208 u38 38) u102 102),(R (R Z7802 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5247 u38 38) u102 102) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2354,(R (R (R Z5687 u38 38) u102 102) u112 112),Z2354,Z2354⟩,⟨Z3052,Z6917,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4473 u38 38) u102 102) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1594,(R Z5339 u26 26),Z1594,Z1594⟩,⟨Z2607,(R (R Z5773 u106 106) u112 112),Z2607,Z2607⟩,⟨Z3375,(R (R Z7166 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z901,Z4683,Z901,Z901⟩,⟨(R u117 Z1914 117),(R (R (R (R Z5447 u38 38) u91 91) u102 102) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2729 53),(R (R Z6028 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3633,Z7365,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R (R (R Z7452 u64 64) u94 94) u128 128),(R u1 Z12 1)⟩,⟨(R Z969 u91 91),Z5071,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2056 u38 38),(R (R Z5470 u91 91) u106 106),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 Z2754 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z175,Z3866,(R (R Z7681 u64 64) u128 128),Z175⟩,⟨Z1154,(R Z5173 u112 112),Z1154,Z1154⟩,⟨Z2248,(R Z5570 u112 112),Z2248,Z2248⟩,⟨(R u121 Z2933 121),Z6717,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4267 u26 26) u38 38) u102 102),(R (R Z7848 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1353,(R Z5273 u106 106),Z1353,Z1353⟩,⟨(R u15 Z2417 15),(R (R Z5707 u38 38) u102 102),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6958 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4505 u38 38) u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1734 u38 38),(R (R Z5377 u26 26) u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2666,(R Z5801 u112 112),Z2666,Z2666⟩,⟨Z3470,Z7200,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,Z7492,(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R (R Z5091 u91 91) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2123 121),(R (R Z5493 u91 91) u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2810 53),(R (R Z6345 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z3914 u91 91),(R Z7727 u92 92),(R (R Z250 u14 14) u38 38)⟩,⟨Z1178,(R Z5202 u26 26),Z1178,Z1178⟩,⟨(R Z2292 u106 106),(R (R (R Z5659 u38 38) u102 102) u103 103),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2949 57),Z6809,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4316 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1471,Z5298,Z1471,Z1471⟩,⟨Z2461,(R Z5728 u103 103),Z2461,Z2461⟩,⟨Z3211,(R (R Z7008 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z722 15),(R Z4544 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1814 u103 103),(R (R Z5397 u26 26) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2692,Z5833,Z2692,Z2692⟩,⟨Z3542,Z7262,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3789,Z7569,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5129 u38 38) u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2189,(R (R Z5527 u38 38) u102 102),Z2189,Z2189⟩,⟨(R Z2880 u64 64),(R Z6524 u92 92),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4176,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u4 Z335 4)⟩,⟨(R u96 Z1222 96),(R Z5220 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2325,(R (R Z5675 u38 38) u102 102),Z2325,Z2325⟩,⟨(R u57 Z3010 57),(R (R Z6900 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4368 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1565 15),(R (R Z5324 u26 26) u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5757 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3331,(R (R Z7081 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),(R Z4624 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R (R (R Z5419 u38 38) u91 91) u102 102),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2714,Z5872,Z2714,Z2714⟩,⟨Z3591,Z7301,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3830,Z7620,(R u4 Z158 4)⟩,⟨Z1114,(R Z5153 u106 106),Z1114,Z1114⟩,⟨Z2228,(R Z5547 u106 106),Z2228,Z2228⟩,⟨(R Z2910 u128 128),(R (R Z6650 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),Z4224,Z7810,(R u68 Z373 68)⟩,⟨(R Z1282 u91 91),(R (R (R Z5251 u38 38) u102 102) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2401,(R (R (R Z5691 u38 38) u102 102) u112 112),Z2401,Z2401⟩,⟨(R Z3074 u64 64),Z6927,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4477 u38 38) u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R (R Z5355 u26 26) u38 38) u102 102),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨Z2611,(R Z5779 u106 106),Z2611,Z2611⟩,⟨Z3382,(R (R Z7172 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z914,Z4704,Z914,Z914⟩,⟨Z1982,(R (R (R Z5451 u38 38) u91 91) u102 102),Z1982,Z1982⟩,⟨(R u53 Z2736 53),Z6054,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3642,(R (R Z7391 u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,Z7465,(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R (R Z5077 u26 26) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R Z5478 u91 91),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u53 Z2760 53),Z6284,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3875,(R (R Z7687 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1158,(R Z5177 u112 112),Z1158,Z1158⟩,⟨Z2256,Z5575,Z2256,Z2256⟩,⟨(R u121 Z2937 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z4286 u26 26) u112 112),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1367,(R Z5278 u112 112),Z1367,Z1367⟩,⟨(R u15 Z2421 15),(R (R Z5712 u103 103) u106 106),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6972 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4509 u38 38) u102 102),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5381 u26 26) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2671,(R Z5817 u112 112),Z2671,Z2671⟩,⟨Z3491,Z7221,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R (R (R Z7521 u64 64) u92 92) u128 128),(R u65 Z33 65)⟩,⟨(R u53 Z1030 53),(R Z5100 u91 91),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2131 u106 106),(R Z5500 u91 91),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2820 53),Z6394,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4132 u91 91),(R Z7733 u94 94),(R Z277 u102 102)⟩,⟨Z1182,(R Z5207 u26 26),Z1182,Z1182⟩,⟨Z2299,(R (R (R Z5663 u38 38) u102 102) u106 106),Z2299,Z2299⟩,⟨(R u121 Z2973 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4332 u91 91) u106 106),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1487,Z5308,Z1487,Z1487⟩,⟨Z2469,(R (R Z5733 u103 103) u112 112),Z2469,Z2469⟩,⟨(R Z3235 u64 64),Z7024,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4557 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u4 Z1822 4),(R (R Z5402 u26 26) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2697,(R Z5838 u112 112),Z2697,Z2697⟩,⟨Z3548,Z7278,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3795,(R Z7582 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1070,(R (R Z5134 u38 38) u102 102),Z1070,Z1070⟩,⟨Z2212,(R (R Z5531 u38 38) u102 102),Z2212,Z2212⟩,⟨(R Z2884 u64 64),(R Z6550 u94 94),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4191 u26 26),(R (R Z7786 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u96 Z1228 96),Z5226,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2342,(R (R Z5679 u38 38) u102 102),Z2342,Z2342⟩,⟨(R u57 Z3014 57),Z6909,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4388,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u15 Z1569 15),(R (R Z5329 u26 26) u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2581,(R Z5763 u106 106),Z2581,Z2581⟩,⟨Z3341,Z7115,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),(R Z4651 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R (R Z5424 u91 91) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2718,Z5974,Z2718,Z2718⟩,⟨Z3596,(R (R Z7306 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,(R (R Z7629 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R Z1123 u94 94),Z5157,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2234,(R Z5552 u112 112),Z2234,Z2234⟩,⟨(R u57 Z2917 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z387,Z4240,(R (R Z7826 u64 64) u128 128),Z387⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5256 u38 38) u102 102),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u15 Z2405 15),(R (R Z5695 u38 38) u102 102),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3086,Z6933,Z3086,Z3086⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4482 u38 38) u102 102),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R (R Z5359 u26 26) u38 38) u102 102),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2635,(R Z5786 u106 106),Z2635,Z2635⟩,⟨Z3417,Z7182,Z3417,Z3417⟩⟩,⟨⟨Z922,Z4724,Z922,Z922⟩,⟨Z1995,(R (R Z5455 u91 91) u103 103),Z1995,Z1995⟩,⟨(R u117 Z2740 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3651,(R (R Z7396 u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,(R (R Z7478 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R (R Z5081 u26 26) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2086 57),(R Z5482 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2783 117),Z6294,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3879,(R Z7699 u92 92),(R u65 Z212 65)⟩,⟨Z1163,Z5191,Z1163,Z1163⟩,⟨Z2266,Z5584,Z2266,Z2266⟩,⟨(R u121 Z2941 121),Z6751,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4292 u26 26),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1417 u26 26) u32 32),Z5286,(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z5717 u103 103),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨(R Z3180 u64 64),(R (R (R Z6991 u64 64) u92 92) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4520 u103 103),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1765,(R Z5388 u26 26),Z1765,Z1765⟩,⟨Z2678,(R Z5822 u112 112),Z2678,Z2678⟩,⟨Z3501,(R (R Z7237 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3775,(R (R Z7538 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5105 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2147,(R Z5507 u91 91),Z2147,Z2147⟩,⟨(R u117 Z2834 117),Z6426,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4144 u38 38) u102 102),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u15 Z301 15)⟩,⟨(R Z1208 u32 32),(R (R Z5212 u91 91) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2313,(R (R (R Z5667 u38 38) u102 102) u106 106),Z2313,Z2313⟩,⟨(R u121 Z2979 121),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4348 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1498 u94 94),(R (R Z5313 u26 26) u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2478 u64 64),(R (R Z5737 u103 103) u112 112),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3257,(R (R Z7033 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨Z758,(R Z4567 u106 106),Z758,Z758⟩,⟨(R u4 Z1831 4),(R Z5406 u26 26),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2703,(R Z5843 u112 112),Z2703,Z2703⟩,⟨Z3577,(R (R Z7286 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3803,(R Z7588 u94 94),(R u4 Z145 4)⟩,⟨Z1088,(R (R Z5138 u103 103) u106 106),Z1088,Z1088⟩,⟨Z2217,(R (R Z5535 u103 103) u112 112),Z2217,Z2217⟩,⟨Z2897,Z6585,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z352 4),(R Z4196 u91 91),(R (R Z7790 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u57 Z1250 57),Z5231,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2347,(R (R Z5683 u38 38) u102 102),Z2347,Z2347⟩,⟨(R u121 Z3028 121),Z6913,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4412,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u15 Z1573 15),(R (R Z5333 u26 26) u112 112),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2599,(R (R Z5769 u106 106) u112 112),Z2599,Z2599⟩,⟨Z3355,(R (R Z7144 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R Z888 u26 26),(R Z4660 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1871,(R (R (R (R Z5443 u38 38) u91 91) u102 102) u103 103),Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z6002,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3603,(R (R (R Z7352 u64 64) u92 92) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3841,(R Z7641 u92 92),(R u68 Z166 68)⟩,⟨(R Z1127 u94 94),Z5162,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2238,Z5558,Z2238,Z2238⟩,⟨(R u57 Z2922 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4252,Z7835,(R u1 Z405 1)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5262 u103 103),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2409,(R (R Z5699 u38 38) u102 102),Z2409,Z2409⟩,⟨(R (R Z3101 u92 92) u128 128),Z6940,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4491 u38 38) u102 102),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1689 65),(R (R Z5365 u26 26) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z5792,Z2649,Z2649⟩,⟨Z3424,Z7186,Z3424,Z3424⟩⟩,⟨⟨Z941,(R Z5058 u91 91),Z941,Z941⟩,⟨Z2030,(R (R Z5459 u91 91) u103 103),Z2030,Z2030⟩,⟨(R u117 Z2744 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3690,Z7414,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R (R (R Z7443 u64 64) u92 92) u128 128),(R u1 Z8 1)⟩,⟨Z966,(R Z5066 u112 112),Z966,Z966⟩,⟨Z2050,(R (R Z5465 u91 91) u106 106),Z2050,Z2050⟩,⟨(R u117 Z2751 117),Z6218,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3861,(R (R Z7666 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1146,Z5169,Z1146,Z1146⟩,⟨Z2243,(R Z5566 u112 112),Z2243,Z2243⟩,⟨(R u121 Z2930 121),(R (R Z6706 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4259 u26 26),Z7843,(R u65 Z424 65)⟩,⟨Z1347,(R Z5268 u106 106),Z1347,Z1347⟩,⟨(R u15 Z2414 15),(R (R Z5704 u38 38) u102 102),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6946,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4501 u38 38) u102 102),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1706,(R (R Z5374 u26 26) u106 106),Z1706,Z1706⟩,⟨Z2662,(R Z5797 u112 112),Z2662,Z2662⟩,⟨Z3465,Z7196,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,(R (R Z7487 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R Z5086 u26 26),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2100 57),(R (R Z5490 u91 91) u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2807 53),Z6338,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z225,Z3884,(R Z7720 u92 92),Z225⟩,⟨Z1175,(R (R Z5198 u26 26) u106 106),Z1175,Z1175⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R (R (R Z5656 u38 38) u102 102) u103 103) u112 112),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z2946,Z6793,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z512 15),(R Z4307 u26 26),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1450,(R Z5293 u112 112),Z1450,Z1450⟩,⟨Z2456,(R (R Z5725 u103 103) u112 112),Z2456,Z2456⟩,⟨(R (R Z3206 u94 94) u128 128),Z7004,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4536 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1799,(R Z5394 u26 26),Z1799,Z1799⟩,⟨Z2684,Z5828,Z2684,Z2684⟩,⟨Z3538,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3784,(R (R Z7565 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),Z5114,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2158,(R (R Z5524 u38 38) u102 102),Z2158,Z2158⟩,⟨(R Z2857 u103 103),Z6484,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4168,(R Z7763 u94 94),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1216 96),(R Z5217 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2321,(R (R Z5672 u38 38) u102 102),Z2321,Z2321⟩,⟨(R u57 Z3001 57),(R (R Z6882 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4361 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R Z5319 u26 26) u91 91),(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5752 u103 103),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3263,(R (R Z7067 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4599,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1838 4),(R Z5413 u26 26),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2709,Z5856,Z2709,Z2709⟩,⟨Z3585,(R (R Z7292 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3827,(R (R Z7604 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1103,(R Z5148 u106 106),Z1103,Z1103⟩,⟨Z2224,(R Z5542 u106 106),Z2224,Z2224⟩,⟨(R Z2907 u128 128),Z6638,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4212 u103 103),Z7803,(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z5248 u38 38) u102 102) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2360,(R (R (R Z5688 u38 38) u102 102) u112 112),Z2360,Z2360⟩,⟨Z3068,Z6923,Z3068,Z3068⟩⟩,⟨⟨Z644,(R (R (R Z4474 u38 38) u102 102) u106 106),Z644,Z644⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R (R Z5352 u26 26) u38 38) u102 102) u103 103),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2608,(R Z5774 u106 106),Z2608,Z2608⟩,⟨Z3376,Z7167,Z3376,Z3376⟩⟩,⟨⟨Z908,Z4688,Z908,Z908⟩,⟨(R u117 Z1917 117),(R (R (R Z5448 u38 38) u91 91) u102 102),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2731 53),Z6034,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3635,Z7367,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3718,Z7455,(R u1 Z13 1)⟩,⟨Z970,(R (R Z5073 u26 26) u91 91),Z970,Z970⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R Z5471 u91 91) u106 106),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u53 Z2755 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3868,Z7682,(R u1 Z176 1)⟩,⟨Z1155,(R Z5174 u112 112),Z1155,Z1155⟩,⟨Z2253,(R Z5571 u112 112),Z2253,Z2253⟩,⟨(R u121 Z2934 121),Z6718,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4268 u26 26) u38 38) u102 102),(R (R Z7850 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1358,(R Z5274 u106 106),Z1358,Z1358⟩,⟨Z2418,(R (R Z5708 u103 103) u106 106),Z2418,Z2418⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6964,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4506 u38 38) u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1735 u38 38),(R (R Z5378 u26 26) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2667,Z5811,Z2667,Z2667⟩,⟨Z3471,(R (R Z7201 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R (R Z7500 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z1018 u92 92),(R (R Z5092 u91 91) u106 106),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u121 Z2125 121),(R Z5495 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2817 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z4122,(R (R (R Z7729 u64 64) u92 92) u128 128),(R (R Z253 u14 14) u38 38)⟩,⟨Z1179,(R Z5203 u26 26),Z1179,Z1179⟩,⟨(R Z2293 u112 112),(R (R (R Z5660 u38 38) u102 102) u103 103),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u57 Z2951 57),Z6810,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4322 u38 38) u91 91) u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1472,Z5299,Z1472,Z1472⟩,⟨Z2463,(R Z5729 u103 103),Z2463,Z2463⟩,⟨(R Z3232 u64 64),(R (R Z7015 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4547 u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1815,(R (R Z5398 u26 26) u112 112),Z1815,Z1815⟩,⟨Z2693,Z5835,Z2693,Z2693⟩,⟨Z3543,(R (R Z7264 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3791,Z7575,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5130 u38 38) u102 102),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2191,(R (R Z5528 u38 38) u102 102),Z2191,Z2191⟩,⟨(R Z2881 u64 64),(R Z6526 u92 92),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4186,(R (R Z7775 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u96 Z1223 96),(R (R Z5223 u38 38) u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2332,(R (R Z5676 u38 38) u102 102),Z2332,Z2332⟩,⟨(R u57 Z3011 57),Z6902,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4374 u38 38) u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1566,(R (R Z5325 u26 26) u91 91),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5759 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3335,(R (R Z7094 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z843 65),Z4637,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),(R (R Z5420 u91 91) u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2715,Z5954,Z2715,Z2715⟩,⟨Z3593,Z7303,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3831,(R (R Z7622 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1115,(R Z5154 u106 106),Z1115,Z1115⟩,⟨Z2230,(R Z5548 u106 106),Z2230,Z2230⟩,⟨(R Z2911 u128 128),(R (R Z6652 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4228 u112 112),Z7812,(R u68 Z377 68)⟩,⟨Z1322,(R (R Z5252 u38 38) u102 102),Z1322,Z1322⟩,⟨Z2402,(R (R (R Z5692 u38 38) u102 102) u112 112),Z2402,Z2402⟩,⟨(R Z3075 u64 64),Z6928,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4478 u38 38) u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R (R (R Z5356 u26 26) u38 38) u102 102) u112 112),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨Z2613,(R Z5780 u106 106),Z2613,Z2613⟩,⟨Z3412,Z7173,Z3412,Z3412⟩⟩,⟨⟨Z915,Z4716,Z915,Z915⟩,⟨Z1984,(R (R (R Z5452 u38 38) u91 91) u102 102),Z1984,Z1984⟩,⟨(R u117 Z2737 117),Z6074,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3644,Z7392,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3724,(R (R Z7467 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),(R (R Z5078 u26 26) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5479 u91 91),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u53 Z2762 53),Z6286,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3876,(R (R Z7693 u92 92) u94 94),(R u65 Z206 65)⟩,⟨Z1160,Z5178,Z1160,Z1160⟩,⟨Z2259,Z5576,Z2259,Z2259⟩,⟨(R u121 Z2938 121),Z6734,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4289 u26 26),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1403,Z5281,Z1403,Z1403⟩,⟨Z2439,(R (R Z5713 u103 103) u106 106),Z2439,Z2439⟩,⟨Z3158,(R (R Z6981 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4510 u38 38) u102 102),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1762 u106 106),(R (R Z5383 u26 26) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2674,(R Z5819 u112 112),Z2674,Z2674⟩,⟨Z3493,Z7223,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R Z7522 u94 94),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R Z5101 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2137,(R Z5501 u91 91),Z2137,Z2137⟩,⟨(R u53 Z2821 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z281,(R (R Z4141 u38 38) u102 102),(R Z7739 u94 94),Z281⟩,⟨Z1186,(R Z5208 u91 91),Z1186,Z1186⟩,⟨Z2300,(R (R (R Z5664 u38 38) u102 102) u106 106),Z2300,Z2300⟩,⟨(R u121 Z2974 121),(R Z6835 u92 92),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z546,(R Z4336 u91 91),Z546,Z546⟩,⟨(R Z1495 u94 94),Z5310,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2472,(R (R Z5734 u103 103) u112 112),Z2472,Z2472⟩,⟨Z3237,(R (R Z7026 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u15 Z729 15),(R Z4559 u106 106),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u4 Z1825 4),(R Z5403 u26 26),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2698,(R Z5839 u112 112),Z2698,Z2698⟩,⟨Z3550,Z7279,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3799,(R Z7584 u92 92),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,(R (R Z5135 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2213,(R (R Z5532 u103 103) u106 106),Z2213,Z2213⟩,⟨Z2891,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z346 4),(R Z4192 u26 26),Z7787,(R u4 Z346 4)⟩,⟨Z1231,Z5227,Z1231,Z1231⟩,⟨Z2344,(R (R (R Z5680 u38 38) u102 102) u112 112),Z2344,Z2344⟩,⟨(R u57 Z3015 57),Z6910,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4398,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1570 15),(R (R Z5330 u26 26) u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2582,(R Z5764 u106 106),Z2582,Z2582⟩,⟨Z3351,(R (R Z7117 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z859,(R Z4652 u112 112),Z859,Z859⟩,⟨(R u68 Z1862 68),(R Z5428 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z5978,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3599,(R (R Z7319 u64 64) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,(R (R Z7631 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R Z1124 u94 94),(R Z5158 u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2235,Z5555,Z2235,Z2235⟩,⟨(R u57 Z2918 57),Z6674,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4244,(R (R Z7829 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5257 u38 38) u102 102),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2406,(R (R Z5696 u38 38) u102 102),Z2406,Z2406⟩,⟨Z3092,(R Z6936 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z4486 u38 38) u102 102) u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1659,(R (R (R Z5360 u26 26) u38 38) u102 102),Z1659,Z1659⟩,⟨Z2639,(R Z5788 u106 106),Z2639,Z2639⟩,⟨Z3418,Z7183,Z3418,Z3418⟩⟩,⟨⟨Z935,Z4727,Z935,Z935⟩,⟨Z2001,(R (R Z5456 u91 91) u103 103),Z2001,Z2001⟩,⟨(R u117 Z2741 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3680,(R (R Z7397 u64 64) u128 128),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R (R Z7482 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z5082 u26 26),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2089 57),(R Z5483 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2784 117),Z6298,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3880,(R (R (R Z7704 u64 64) u92 92) u128 128),(R u65 Z213 65)⟩,⟨Z1164,(R (R Z5193 u26 26) u91 91),Z1164,Z1164⟩,⟨Z2267,Z5586,Z2267,Z2267⟩,⟨(R u121 Z2942 121),Z6760,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4294 u26 26),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1419 u32 32),Z5287,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R Z5718 u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨(R Z3181 u64 64),(R Z6997 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4524 u103 103),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1782,(R (R Z5390 u26 26) u112 112),Z1782,Z1782⟩,⟨Z2679,Z5823,Z2679,Z2679⟩,⟨Z3503,(R Z7242 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3776,(R (R Z7551 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1039 53),Z5106,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2149,(R Z5508 u91 91),Z2149,Z2149⟩,⟨(R u117 Z2836 117),Z6429,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z304,(R Z4148 u103 103),(R (R (R Z7753 u64 64) u94 94) u128 128),Z304⟩,⟨(R u96 Z1210 96),(R Z5213 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2316,(R (R (R Z5668 u38 38) u102 102) u106 106),Z2316,Z2316⟩,⟨(R u121 Z2981 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4352 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1499,(R (R (R (R Z5315 u26 26) u38 38) u91 91) u102 102),Z1499,Z1499⟩,⟨(R Z2479 u64 64),(R Z5743 u103 103),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R Z3258 u128 128),Z7034,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4572 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1833 4),(R Z5408 u26 26),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2704,(R Z5845 u112 112),Z2704,Z2704⟩,⟨Z3579,Z7287,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3806,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u4 Z147 4)⟩,⟨Z1090,(R Z5139 u103 103),Z1090,Z1090⟩,⟨Z2219,(R Z5536 u103 103),Z2219,Z2219⟩,⟨Z2898,(R (R Z6597 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z353 4),Z4197,Z7791,(R u4 Z353 4)⟩,⟨(R u57 Z1251 57),Z5232,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2348,(R (R Z5684 u38 38) u102 102),Z2348,Z2348⟩,⟨(R u121 Z3036 121),Z6914,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4416,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1581 96),(R Z5334 u26 26),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2600,(R (R Z5770 u106 106) u112 112),Z2600,Z2600⟩,⟨Z3357,(R (R Z7151 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z890 u26 26),(R Z4668 u112 112),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u53 Z1885 53),(R (R (R (R Z5444 u38 38) u91 91) u102 102) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2726 53),Z6006,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3613,(R Z7359 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3854,(R (R (R Z7642 u64 64) u92 92) u128 128),(R u68 Z168 68)⟩,⟨(R Z1128 u94 94),(R Z5165 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2239,(R Z5559 u112 112),Z2239,Z2239⟩,⟨(R u57 Z2926 57),(R (R Z6688 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4254 u26 26) u91 91),(R (R Z7836 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1342,(R Z5263 u103 103),Z1342,Z1342⟩,⟨(R u15 Z2410 15),(R (R Z5700 u38 38) u102 102),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3102 u92 92),Z6942,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4492 u38 38) u102 102),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1692 65),(R (R (R Z5366 u26 26) u103 103) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z5793,Z2658,Z2658⟩,⟨Z3425,(R (R Z7187 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z942,Z5059,Z942,Z942⟩,⟨Z2035,(R (R Z5460 u91 91) u103 103),Z2035,Z2035⟩,⟨(R u117 Z2745 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3691,Z7420,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R Z7449 u94 94),(R u1 Z9 1)⟩,⟨(R Z967 u91 91),Z5068,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2052 u38 38),(R (R (R Z5466 u91 91) u106 106) u112 112),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2752 117),Z6224,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3862,(R (R Z7672 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1151,Z5170,Z1151,Z1151⟩,⟨Z2245,(R Z5567 u112 112),Z2245,Z2245⟩,⟨(R u121 Z2931 121),(R (R Z6708 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4265 u26 26) u38 38) u102 102),(R (R Z7845 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1349,(R Z5269 u106 106),Z1349,Z1349⟩,⟨Z2415,(R (R Z5705 u38 38) u102 102),Z2415,Z2415⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6947,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4503 u38 38) u102 102),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1712,(R (R (R Z5375 u26 26) u106 106) u112 112),Z1712,Z1712⟩,⟨Z2663,(R Z5798 u112 112),Z2663,Z2663⟩,⟨Z3467,Z7198,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,(R (R Z7488 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R Z5087 u26 26),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2102 57),(R (R Z5491 u91 91) u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2808 53),Z6340,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z228,Z3885,(R (R (R Z7722 u64 64) u92 92) u128 128),Z228⟩,⟨Z1176,(R Z5200 u26 26),Z1176,Z1176⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R (R Z5657 u38 38) u102 102) u103 103),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u57 Z2947 57),Z6803,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z517,(R Z4308 u26 26),Z517,Z517⟩,⟨Z1469,(R Z5294 u112 112),Z1469,Z1469⟩,⟨Z2458,(R Z5726 u103 103),Z2458,Z2458⟩,⟨(R (R Z3207 u94 94) u128 128),Z7005,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4540 u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1805,(R Z5395 u26 26),Z1805,Z1805⟩,⟨Z2689,Z5829,Z2689,Z2689⟩,⟨Z3539,Z7259,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z88,Z3786,(R (R Z7566 u64 64) u128 128),Z88⟩,⟨(R u117 Z1058 117),(R (R (R Z5127 u38 38) u102 102) u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2159,(R (R (R Z5525 u38 38) u102 102) u112 112),Z2159,Z2159⟩,⟨Z2859,(R (R Z6490 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4170,(R (R (R Z7765 u64 64) u94 94) u128 128),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1217 96),(R Z5218 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2322,(R (R (R Z5673 u38 38) u102 102) u112 112),Z2322,Z2322⟩,⟨(R u57 Z3002 57),(R (R Z6883 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4363 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1553,(R (R (R Z5320 u26 26) u91 91) u112 112),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5754 u106 106) u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3317,Z7077,Z3317,Z3317⟩⟩,⟨⟨Z811,Z4604,Z811,Z811⟩,⟨(R u68 Z1848 68),(R Z5415 u26 26),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2710,Z5866,Z2710,Z2710⟩,⟨Z3586,Z7298,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3828,(R (R Z7617 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1105,(R Z5149 u106 106),Z1105,Z1105⟩,⟨Z2225,(R (R Z5544 u106 106) u112 112),Z2225,Z2225⟩,⟨Z2908,Z6646,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z371 68),(R Z4216 u106 106),Z7806,(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R (R Z5249 u38 38) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u78 Z2384 78),(R (R (R Z5689 u38 38) u102 102) u112 112),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3072,Z6924,Z3072,Z3072⟩⟩,⟨⟨Z645,(R (R (R Z4475 u38 38) u102 102) u106 106),Z645,Z645⟩,⟨(R u96 Z1640 96),(R (R (R (R Z5353 u26 26) u38 38) u102 102) u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2609,(R Z5775 u106 106),Z2609,Z2609⟩,⟨Z3378,(R (R Z7169 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z911,Z4696,Z911,Z911⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R (R Z5449 u38 38) u91 91) u102 102),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2732 53),Z6038,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3637,(R (R Z7369 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,Z7458,(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z5074 u26 26),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R Z5474 u91 91) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u53 Z2757 53),Z6234,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3873,(R (R Z7684 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1156,(R Z5175 u112 112),Z1156,Z1156⟩,⟨Z2254,Z5573,Z2254,Z2254⟩,⟨(R u121 Z2935 121),Z6719,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z436,(R (R Z4270 u26 26) u103 103),(R (R Z7851 u64 64) u128 128),Z436⟩,⟨Z1363,(R Z5275 u106 106),Z1363,Z1363⟩,⟨(R u15 Z2419 15),(R (R Z5709 u103 103) u106 106),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6965,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4507 u38 38) u102 102),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1736,(R (R Z5379 u26 26) u106 106),Z1736,Z1736⟩,⟨Z2668,Z5814,Z2668,Z2668⟩,⟨Z3472,Z7202,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7509,(R u65 Z31 65)⟩,⟨Z1023,(R Z5094 u91 91),Z1023,Z1023⟩,⟨(R u121 Z2126 121),(R Z5497 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2818 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4124,(R (R (R Z7731 u64 64) u92 92) u128 128),(R u78 Z262 78)⟩,⟨Z1180,(R Z5204 u26 26),Z1180,Z1180⟩,⟨(R (R Z2294 u106 106) u112 112),(R (R (R Z5661 u38 38) u102 102) u103 103),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u57 Z2952 57),(R (R Z6817 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4324 u38 38) u91 91) u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1473,Z5303,Z1473,Z1473⟩,⟨Z2465,(R Z5730 u103 103),Z2465,Z2465⟩,⟨(R Z3233 u64 64),(R (R Z7021 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4548 u103 103),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1816 u103 103),(R (R Z5399 u26 26) u112 112),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2694,Z5836,Z2694,Z2694⟩,⟨Z3546,(R (R Z7271 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3792,Z7576,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5131 u38 38) u102 102) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2198,(R (R Z5529 u38 38) u102 102),Z2198,Z2198⟩,⟨Z2882,(R (R (R Z6530 u64 64) u92 92) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z340 4),(R Z4189 u26 26),(R (R Z7781 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1224,(R Z5224 u103 103),Z1224,Z1224⟩,⟨Z2334,(R (R Z5677 u38 38) u102 102),Z2334,Z2334⟩,⟨(R u57 Z3012 57),(R Z6907 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4376 u38 38) u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1567 15),(R (R Z5326 u26 26) u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2560,(R (R Z5761 u106 106) u112 112),Z2560,Z2560⟩,⟨Z3337,Z7103,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z845 65),Z4639,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),(R (R Z5421 u91 91) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2716,Z5962,Z2716,Z2716⟩,⟨Z3594,Z7304,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3832,(R (R Z7626 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1118,(R Z5155 u106 106),Z1118,Z1118⟩,⟨Z2232,(R Z5549 u106 106),Z2232,Z2232⟩,⟨(R u57 Z2914 57),Z6654,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4232,(R (R Z7814 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1334,(R (R Z5254 u38 38) u102 102),Z1334,Z1334⟩,⟨Z2403,(R (R Z5693 u38 38) u102 102),Z2403,Z2403⟩,⟨Z3076,Z6929,Z3076,Z3076⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4479 u38 38) u102 102),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R (R Z5357 u26 26) u38 38) u102 102),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2623,(R Z5783 u106 106),Z2623,Z2623⟩,⟨Z3413,Z7179,Z3413,Z3413⟩⟩,⟨⟨Z916,Z4718,Z916,Z916⟩,⟨Z1986,(R (R (R Z5453 u38 38) u91 91) u102 102),Z1986,Z1986⟩,⟨(R u117 Z2738 117),Z6086,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3645,(R (R Z7394 u64 64) u128 128),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R (R Z7473 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z5079 u26 26),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5480 u91 91),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u117 Z2780 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3877,(R (R Z7695 u92 92) u94 94),(R u65 Z207 65)⟩,⟨Z1161,Z5179,Z1161,Z1161⟩,⟨Z2261,Z5582,Z2261,Z2261⟩,⟨(R u121 Z2939 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R Z4290 u26 26),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1404,Z5283,Z1404,Z1404⟩,⟨(R (R Z2448 u103 103) u112 112),(R (R Z5714 u103 103) u106 106),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3178,(R Z6986 u92 92),Z3178,Z3178⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4511 u38 38) u102 102),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5384 u26 26),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2675,(R Z5820 u112 112),Z2675,Z2675⟩,⟨Z3495,(R (R Z7226 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3762,(R Z7528 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1033 53),(R (R Z5103 u38 38) u102 102),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2138,(R Z5504 u91 91),Z2138,Z2138⟩,⟨(R u53 Z2822 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4142 u38 38) u102 102),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u15 Z289 15)⟩,⟨(R Z1203 u32 32),(R (R (R Z5210 u38 38) u91 91) u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2304,(R (R (R (R Z5665 u38 38) u102 102) u106 106) u112 112),Z2304,Z2304⟩,⟨(R u121 Z2976 121),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4340 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1496 u94 94),Z5311,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2475 u64 64),(R (R Z5735 u103 103) u112 112),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3255,(R (R Z7030 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R u15 Z730 15),(R Z4560 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u4 Z1827 4),(R Z5404 u26 26),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2700,(R Z5841 u112 112),Z2700,Z2700⟩,⟨Z3574,Z7280,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3800,(R Z7586 u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1081,(R (R Z5136 u38 38) u102 102),Z1081,Z1081⟩,⟨Z2215,(R Z5533 u103 103),Z2215,Z2215⟩,⟨Z2892,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z347 4),(R Z4193 u91 91),Z7788,(R u4 Z347 4)⟩,⟨Z1235,(R Z5228 u112 112),Z1235,Z1235⟩,⟨Z2345,(R (R Z5681 u38 38) u102 102),Z2345,Z2345⟩,⟨(R u121 Z3026 121),Z6911,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z599,Z4400,Z599,Z599⟩,⟨Z1571,(R Z5331 u26 26),Z1571,Z1571⟩,⟨Z2585,(R Z5765 u106 106),Z2585,Z2585⟩,⟨Z3352,(R (R (R Z7127 u64 64) u92 92) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z864,(R Z4656 u112 112),Z864,Z864⟩,⟨(R u68 Z1863 68),(R Z5429 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),Z5982,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3601,(R (R Z7331 u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3839,(R (R Z7632 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1125,Z5159,Z1125,Z1125⟩,⟨Z2236,Z5556,Z2236,Z2236⟩,⟨(R u57 Z2920 57),Z6678,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4247,(R (R Z7831 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R Z1338 u92 92),(R (R Z5258 u103 103) u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2407,(R (R Z5697 u38 38) u102 102),Z2407,Z2407⟩,⟨(R Z3099 u128 128),Z6937,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4488 u38 38) u102 102) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u1 Z1663 1),(R (R (R Z5361 u26 26) u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,(R Z5789 u112 112),Z2645,Z2645⟩,⟨Z3420,Z7184,Z3420,Z3420⟩⟩,⟨⟨Z938,Z4732,Z938,Z938⟩,⟨Z2002,(R (R (R Z5457 u91 91) u103 103) u112 112),Z2002,Z2002⟩,⟨(R u117 Z2742 117),(R Z6126 u92 92),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3684,Z7408,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,Z7483,(R u65 Z23 65)⟩,⟨(R u4 Z990 4),(R Z5083 u26 26),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2091 57),(R Z5485 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2786 117),(R Z6310 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3881,(R (R (R Z7711 u64 64) u92 92) u128 128),(R u65 Z214 65)⟩,⟨Z1165,(R Z5194 u26 26),Z1165,Z1165⟩,⟨Z2268,(R (R (R (R Z5653 u38 38) u102 102) u103 103) u106 106),Z2268,Z2268⟩,⟨(R u121 Z2943 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z493,(R Z4296 u26 26),Z493,Z493⟩,⟨(R (R Z1420 u26 26) u32 32),Z5288,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z5721 u103 103),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨(R Z3182 u64 64),(R Z6998 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4528 u103 103) u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1787,(R Z5391 u26 26),Z1787,Z1787⟩,⟨Z2680,Z5824,Z2680,Z2680⟩,⟨Z3505,(R (R (R Z7247 u64 64) u92 92) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3778,Z7554,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5108 u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2151,(R (R (R Z5521 u38 38) u102 102) u103 103),Z2151,Z2151⟩,⟨(R u117 Z2843 117),Z6440,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z310,(R Z4152 u106 106),(R (R (R Z7758 u64 64) u94 94) u128 128),Z310⟩,⟨Z1211,(R Z5214 u91 91),Z1211,Z1211⟩,⟨Z2318,(R (R (R Z5669 u38 38) u102 102) u106 106),Z2318,Z2318⟩,⟨(R Z2998 u106 106),(R (R Z6873 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4356 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1509,(R (R (R Z5316 u26 26) u91 91) u103 103),Z1509,Z1509⟩,⟨(R Z2480 u64 64),(R Z5745 u103 103),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R Z3259 u128 128),(R (R Z7035 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4576 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1834 4),(R Z5409 u26 26),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2705,(R Z5848 u112 112),Z2705,Z2705⟩,⟨Z3581,(R (R Z7289 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3809,Z7597,(R u4 Z150 4)⟩,⟨Z1093,(R Z5140 u103 103),Z1093,Z1093⟩,⟨Z2220,(R Z5538 u103 103),Z2220,Z2220⟩,⟨Z2901,(R (R Z6598 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z361 68),Z4200,(R (R Z7793 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u57 Z1254 57),Z5233,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2349,(R (R Z5685 u38 38) u102 102),Z2349,Z2349⟩,⟨(R u121 Z3037 121),Z6915,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4471 u38 38) u102 102) u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1583 96),(R Z5336 u26 26),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2601,(R (R Z5771 u106 106) u112 112),Z2601,Z2601⟩,⟨Z3359,(R (R Z7157 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z895,Z4674,Z895,Z895⟩,⟨(R u53 Z1888 53),(R (R (R Z5445 u38 38) u91 91) u102 102),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2727 53),Z6022,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3620,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3858,(R Z7649 u94 94),(R u68 Z169 68)⟩,⟨Z1129,Z5166,Z1129,Z1129⟩,⟨Z2240,Z5562,Z2240,Z2240⟩,⟨(R u57 Z2927 57),(R (R Z6698 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4256 u26 26) u91 91),(R (R Z7839 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1343,(R Z5264 u103 103),Z1343,Z1343⟩,⟨(R u15 Z2411 15),(R (R Z5701 u38 38) u102 102),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6943,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4493 u38 38) u102 102),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1694 65),(R (R Z5369 u26 26) u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z5794,Z2659,Z2659⟩,⟨Z3427,(R Z7192 u94 94),Z3427,Z3427⟩⟩,⟨⟨Z950,(R (R Z5061 u38 38) u102 102),Z950,Z950⟩,⟨Z2038,(R (R Z5461 u91 91) u103 103),Z2038,Z2038⟩,⟨(R u117 Z2747 117),Z6170,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3692,(R (R Z7422 u64 64) u128 128),Z3692,Z3692⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34476 ok34476)
