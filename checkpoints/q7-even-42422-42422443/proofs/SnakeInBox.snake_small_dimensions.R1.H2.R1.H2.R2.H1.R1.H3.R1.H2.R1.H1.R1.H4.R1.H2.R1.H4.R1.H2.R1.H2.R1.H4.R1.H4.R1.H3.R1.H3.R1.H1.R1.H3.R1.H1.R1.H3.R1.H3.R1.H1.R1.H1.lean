import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s36188 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457359) (lf 7674728330355460833316) (lf 90117)) (node (lf 15637749927) (lf 981886979388424220) (lf 15637749927) (lf 15637749927)) (node (lf 14698520779) (lf 139654083887216) (lf 14698520779) (lf 14698520779)) (node (lf 7449927759) (lf 1044959921408114758) (lf 7449927759) (lf 7449927759))) (node (node (lf 1006739467) (lf 3187075) (lf 990910678565584966) (lf 1006739467)) (node (lf 105015240155279) (lf 102266124582956) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178595529) (lf 9150621006130030886998) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007157) (lf 882786900355088398) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 8926265396) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 12482723892) (lf 1515577) (lf 1515577)) (node (lf 136354006220952) (lf 124806382125104) (lf 136354006220952) (lf 136354006220952)) (node (lf 1711436586065756268) (lf 936839991890935846) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1319055) (lf 6443139077) (lf 1319055) (lf 1319055)) (node (lf 13624729795) (lf 1144016568389992506) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 1022435873675477028) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244315) (lf 6936768489915630878746) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1138823) (lf 3227993) (lf 1153022671488221232) (lf 1138823)) (node (lf 11745452195) (lf 981896874993221660) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531337228) (lf 9150621000632472748108) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1974385) (lf 140753059471464) (lf 1974385) (lf 1974385))) (node (node (lf 42333143965709) (lf 8925904903) (lf 42333143965709) (lf 42333143965709)) (node (lf 11215841098488869093392) (lf 981879283209945132) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698602707) (lf 1135033558256894048) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 6936714440123032567822) (lf 8523800679) (lf 8523800679))) (node (node (lf 1252047977019793414) (lf 13691297868) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 94905178124558541550600218) (lf 112156629106740) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14698569883) (lf 1022408384944848918) (lf 14698569883) (lf 14698569883)) (node (lf 1720444884832141422) (lf 882808890990297148) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1297089471455625232) (lf 1135026961791287386) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 112163609419908) (lf 13825212494) (lf 112163609419908) (lf 112163609419908)) (node (lf 108807751488355205487591464) (lf 846773493613166640) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227943) (lf 6493992592248802672672) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1351813) (lf 3391845) (lf 1153049059767681072) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 6711574556) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 117654455763028) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153054011731804368) (lf 120956212314124) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9961448974183116652550) (lf 6711115783) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1080961228892078224) (lf 119858445107246) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12618104419557713788950) (lf 1022418279878557708) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872496543863466164312) (lf 792716007721795606) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393367) (lf 1089632) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504349) (lf 139646433230900) (lf 33539064504349) (lf 33539064504349)) (node (lf 1761487) (lf 1022420479841370138) (lf 1761487) (lf 1761487)) (node (lf 141304291885296) (lf 120960775782488) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 774711505958748292) (lf 126452897726564) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486466157489772093574) (lf 119861129461846) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909411) (lf 124809335210040) (lf 909411) (lf 909411)) (node (lf 3522869) (lf 8560136014899087638560) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1187975) (lf 3375473) (lf 7969930291925018607676) (lf 1187975)) (node (lf 1433647) (lf 126450683117596) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1080990361923141716) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 990888684440387596) (lf 2023669) (lf 2023669))) (node (node (lf 3288604689) (lf 1144008872278605868) (lf 3288604689) (lf 3288604689)) (node (lf 11363716799950764785700) (lf 1116988373153251374) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 48934106603593) (lf 1022408384407977998) (lf 48934106603593) (lf 48934106603593)) (node (lf 136904835801273) (lf 828750302298964000) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550627467) (lf 16912449541) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 131953878499386) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 1022424878290599968) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178765) (lf 1153018271696814102) (lf 3178765) (lf 3178765))) (node (node (lf 15503581351) (lf 11677319196) (lf 15503581351) (lf 15503581351)) (node (lf 15638012103) (lf 15435874400) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 140752723607612) (lf 7584194661) (lf 7584194661)) (node (lf 3293509) (lf 1044956070567280672) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548871) (lf 3342673) (lf 6789194543922755797030) (lf 548871)) (node (lf 12416589993) (lf 13825064988) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 927853680135880780) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 1044959922079203408) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 3416479) (lf 1044956073788506192) (lf 9597722763)) (node (lf 105015105872015) (lf 113261241024556) (lf 105015105872015) (lf 105015105872015)) (node (lf 1080978823360118984) (lf 1035947767908532314) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8121131061) (lf 5903633721598635327502) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403111059) (lf 6711312391) (lf 10403111059) (lf 10403111059)) (node (lf 1405189058262794264) (lf 13825065012) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1794139) (lf 124807724302404) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347516) (lf 882802293920530480) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12819062927) (lf 8926298196) (lf 12819062927) (lf 12819062927)) (node (lf 1613893) (lf 117661435084876) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 1022413883576811558) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490077) (lf 990893083426488346) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3391835) (lf 1153024870511509552) (lf 1335435)) (node (lf 12550758539) (lf 1117004865827602460) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 9150548944137946316878) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992432) (lf 6936615359831718608908) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81000834017446539126980612) (lf 9060122652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914660876304) (lf 11677368366) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569875) (lf 1144050653250650208) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 7674638246268285353998) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237139) (lf 1089620) (lf 1237139) (lf 1237139)) (node (lf 105016045559979) (lf 6711574580) (lf 105016045559979) (lf 105016045559979)) (node (lf 138553297944780) (lf 1022424877619511318) (lf 138553297944780) (lf 138553297944780)) (node (lf 14093884496544902529086) (lf 1044938477575929916) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11208532131) (lf 9060515936) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 136353267253326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 1022431476434206768) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440941) (lf 6494001599448057430048) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3359079) (lf 990910677626060856) (lf 319495)) (node (lf 97318390292621) (lf 139646433132572) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920480632667160590) (lf 1144031961552699476) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1153054011328954544) (lf 990876589812301836) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 11745222795) (lf 131950455947292) (lf 11745222795) (lf 11745222795)) (node (lf 3959840803) (lf 131953073193006) (lf 3959840803) (lf 3959840803)) (node (lf 16577667287) (lf 1022424876948422668) (lf 16577667287) (lf 16577667287)) (node (lf 141303956299993) (lf 120956346597398) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14563877013) (lf 1089636) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860061) (lf 1135033558256894004) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332287299617) (lf 1022431474957811738) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195139) (lf 17181671572) (lf 3195139) (lf 3195139))) (node (node (lf 94569275629700) (lf 1135039056419192944) (lf 94569275629700) (lf 94569275629700)) (node (lf 5436416071) (lf 131955757547606) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 1022424880169648188) (lf 811051) (lf 811051)) (node (lf 3359035) (lf 7305793446681575456800) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187973) (lf 3482023) (lf 1153040264479834172) (lf 1187973)) (node (lf 26941189316623) (lf 139646433263644) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412305) (lf 1144050653250650196) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007219) (lf 7969840193544191967244) (lf 2007219) (lf 2007219))) (node (node (lf 10805715087) (lf 95666437881902) (lf 10805715087) (lf 10805715087)) (node (lf 12819308711) (lf 9298122879135705120814) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769431) (lf 1022424877082640398) (lf 66526963769431) (lf 66526963769431)) (node (lf 9187586568371679461560) (lf 936836693356052512) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 18143888236557) (lf 17046741118) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325179) (lf 918836585008037946) (lf 17114325179) (lf 17114325179)) (node (lf 107598382910851810972958756) (lf 124809335013408) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211535) (lf 7674692293861860409366) (lf 3211535) (lf 3211535))) (node (node (lf 3288670247) (lf 113254932578332) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 17046683744) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 124809335259198) (lf 8389501029) (lf 8389501029)) (node (lf 3227975) (lf 8560036937906308562980) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3473749) (lf 8560118003799113007142) (lf 286739)) (node (lf 3154485291) (lf 786460) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 963882476886474828) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 1044959922616074328) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403045515) (lf 3539325) (lf 140752254074968) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 11543511084) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1080978823360086160) (lf 1035947767908565082) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7852564565) (lf 7674521152677973508110) (lf 7852564565) (lf 7852564565))) (node (node (lf 7748434236364146507923) (lf 12482723845) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858360472) (lf 786484) (lf 136351858360472) (lf 136351858360472)) (node (lf 12765696388194831515674) (lf 124809066479704) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304224522429) (lf 140749300727856) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564823) (lf 117656804687958) (lf 1564823) (lf 1564823)) (node (lf 97926090784102505085681668) (lf 126457528238156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642343) (lf 1022421580158320678) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277089) (lf 1153024869035114522) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3539291) (lf 1153029268558086192) (lf 1597603)) (node (lf 33538393350181) (lf 963883575726948380) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301325) (lf 1080977167783559246) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192074417) (lf 720657313635237900) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 112711552868493) (lf 1105948) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849681) (lf 7896044228741662457902) (lf 132503030849681) (lf 132503030849681)) (node (lf 1531272257522516036) (lf 1022395190134030348) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2089207) (lf 1153024868229808142) (lf 2089207) (lf 2089207))) (node (node (lf 2214797335) (lf 14362386518) (lf 2214797335) (lf 2214797335)) (node (lf 102816351084699) (lf 1135024762163740724) (lf 102816351084699) (lf 102816351084699)) (node (lf 16913244364) (lf 124809334931478) (lf 16913244364) (lf 16913244364)) (node (lf 9445881521099734106302) (lf 972885281584382020) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8338730055520019054755) (lf 131948912312325) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393167559) (lf 14630469716) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621465768) (lf 140752723509296) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3178801) (lf 7674638256163890004000) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3228009) (lf 8560145037491505184828) (lf 1368199)) (node (lf 97318390243469) (lf 1117010363385823260) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 6711672916) (lf 14027448519) (lf 14027448519)) (node (lf 958515) (lf 7674566187574735667212) (lf 958515) (lf 958515))) (node (node (lf 1187857) (lf 139646903238684) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 9150503890549486485550) (lf 1466515) (lf 1466515)) (node (lf 14430134423) (lf 124809334849548) (lf 14430134423) (lf 14430134423)) (node (lf 141303956283625) (lf 846761402273595418) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7969822190145161576596) (lf 15435874311) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570745373) (lf 112162668904506) (lf 68723570745373) (lf 68723570745373)) (node (lf 1859683) (lf 140752723329050) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 6936696430122569564182) (lf 3514795) (lf 3514795))) (node (node (lf 88859811084653856798556166) (lf 918828887084204060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 14630518874) (lf 5973286981) (lf 5973286981)) (node (lf 2056431) (lf 1022431477239513148) (lf 2056431) (lf 2056431)) (node (lf 3506491) (lf 1153029267484344352) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253521) (lf 3506547) (lf 1153035866567475262) (lf 1253521)) (node (lf 34637770711055) (lf 1117024657037197340) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192777) (lf 1080981565830070358) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 1153029266142167052) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 1089588) (lf 11879456909) (lf 11879456909)) (node (lf 12819259559) (lf 1135002771931267118) (lf 12819259559) (lf 12819259559)) (node (lf 66526963769369) (lf 124809334865934) (lf 66526963769369) (lf 66526963769369)) (node (lf 1040507) (lf 140748226986016) (lf 1040507) (lf 1040507))) (node (node (lf 1279055281669775386) (lf 112159246516300) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 1564847) (lf 102261024522298) (lf 1564847) (lf 1564847)) (node (lf 108203214782563847118798918) (lf 1022413883442593828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326223) (lf 1153024868766679062) (lf 3326223) (lf 3326223))) (node (node (lf 3825541157) (lf 6711312412) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 16912449636) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 1022431477776384068) (lf 8389500973) (lf 8389500973)) (node (lf 3375437) (lf 8560081973902582349860) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 7674728331454972461094) (lf 1138821)) (node (lf 11745468587) (lf 16643981340) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386436) (lf 1135019264605683788) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718415) (lf 127558584336488) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624369291) (lf 3441023) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 138550008840236) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 136347495727200) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 7674566188674247294990) (lf 2023543) (lf 2023543))) (node (node (lf 10201768068) (lf 102263507550266) (lf 10201768068) (lf 10201768068)) (node (lf 34638710399003) (lf 16643981364) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832853147) (lf 17181728916) (lf 14832853147) (lf 14832853147)) (node (lf 9445872513900345000124) (lf 120958628298808) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 53328528777241) (lf 119855693725786) (lf 53328528777241) (lf 53328528777241)) (node (lf 112713432342723) (lf 139651667968076) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454227529) (lf 124809335062566) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309861) (lf 1153035864151556122) (lf 3309861) (lf 3309861)))) (node (node (node (lf 303109) (lf 3440993) (lf 990910677089189936) (lf 303109)) (node (lf 90671650296583557193433100) (lf 1080977167783411740) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 990906280989769868) (lf 9150621001731984375886) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 141303419314385) (lf 855765302456598540) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 918828891447050372) (lf 119855693643804) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080961229026328744) (lf 112161863598126) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761367) (lf 1022405085738827788) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 990906276760911886) (lf 2039929) (lf 2039929))) (node (node (lf 5972959257) (lf 14630821978) (lf 5972959257) (lf 5972959257)) (node (lf 9224218816401005428890) (lf 6711672884) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114554575) (lf 1022408385213284378) (lf 17114554575) (lf 17114554575)) (node (lf 141304224751857) (lf 120959567822918) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 55528894341157) (lf 138546787385351) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 16107044948) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621220008) (lf 1022424879901212728) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3309873) (lf 990893083829141536) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335889) (lf 3391851) (lf 1153029269363392572) (lf 335889)) (node (lf 792728653582860428) (lf 126450683084828) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131405666967695) (lf 139646433230932) (lf 131405666967695) (lf 131405666967695)) (node (lf 811091) (lf 7231862344203410636812) (lf 811091) (lf 811091))) (node (node (lf 5435957263) (lf 94566926286892) (lf 5435957263) (lf 5435957263)) (node (lf 31339638579237) (lf 9150512897748741242926) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 1022399588314824718) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641107641) (lf 120956615032858) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10404368996933625331722) (lf 16643981317) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 16912982202) (lf 119859250413626) (lf 16912982202) (lf 16912982202)) (node (lf 811043) (lf 1022418281220735008) (lf 811043) (lf 811043)) (node (lf 3227913) (lf 6125057705276382412822) (lf 3227913) (lf 3227913))) (node (node (lf 15503532199) (lf 1080958476085461020) (lf 15503532199) (lf 15503532199)) (node (lf 7047159881) (lf 136354072559706) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 124809335242812) (lf 1859755) (lf 1859755)) (node (lf 3547567) (lf 7969930276531855818784) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646745) (lf 3408249) (lf 7969930296323065118788) (lf 1646745)) (node (lf 97318524510351) (lf 11543150636) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461298454544) (lf 1080981565830103126) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859795) (lf 1044956069225103372) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 113258623778868) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974287270038) (lf 9150620984139798331438) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136903762043081) (lf 124804905730074) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089211) (lf 936838892379308068) (lf 2089211) (lf 2089211))) (node (node (lf 10805764239) (lf 1035941172919189582) (lf 10805764239) (lf 10805764239)) (node (lf 4765294659) (lf 9298122885732774887482) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 1022421580024102948) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277079) (lf 1153040261929697302) (lf 3277079) (lf 3277079))) (node (node (lf 7046897705) (lf 138546787024924) (lf 7046897705) (lf 7046897705)) (node (lf 5167996939) (lf 138553901154406) (lf 5167996939) (lf 5167996939)) (node (lf 8523751535) (lf 140752723673156) (lf 8523751535) (lf 8523751535)) (node (lf 3490125) (lf 7010609514903689986084) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 990899681167441956) (lf 155653)) (node (lf 11879653541) (lf 102261024309276) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 138555109113976) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 140752723689542) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812045835) (lf 3219847) (lf 140752253927494) (lf 1812045835)) (node (lf 131404458762415) (lf 837764095133827116) (lf 131404458762415) (lf 131404458762415)) (node (lf 132505178595473) (lf 9298239994716249522262) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389599349) (lf 936830095883632654) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403094675) (lf 6442876935) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119897) (lf 102261024309300) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117012018962432152) (lf 124806918996024) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050675347516) (lf 140748629639206) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1564833) (lf 8926265428) (lf 1564833) (lf 1564833)) (node (lf 14161600707) (lf 1116994970223149114) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 124809335046180) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277083) (lf 7969786158045244817434) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204359) (lf 3277145) (lf 7010609521500759752752) (lf 1204359)) (node (lf 12550791339) (lf 112156629106716) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301387) (lf 1080977167783460942) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129722695761) (lf 5903597691702104670220) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 42334217805837) (lf 1089543) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494582086001678942224) (lf 1080958476085887020) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 1144040757645852768) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 7674593210272011567118) (lf 8523800663) (lf 8523800663))) (node (node (lf 1252047976952643590) (lf 13825064965) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 94905178115550791936065562) (lf 113256140750900) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14698504347) (lf 1022418280549646358) (lf 14698504347) (lf 14698504347)) (node (lf 14093884496544902529086) (lf 936852086518841404) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625756950164750401552) (lf 1144034161046044762) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1630279) (lf 13825245262) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 1022420481317765168) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260711) (lf 6789140497428692369440) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1613957) (lf 3424613) (lf 990895284463042616) (lf 1613957)) (node (lf 90673421238059478307602444) (lf 126450682986524) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920481182758551622) (lf 1035945568885194836) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1153054011731804336) (lf 1044916486806503436) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 9961593089371192508422) (lf 9060515868) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466419) (lf 11677728814) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 846753702403866636) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466164280) (lf 828744804740825110) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563877015) (lf 786439) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860085) (lf 136347495727156) (lf 68723570860085) (lf 68723570860085)) (node (lf 2089175) (lf 1022421579353014298) (lf 2089175) (lf 2089175)) (node (lf 141304291852528) (lf 1044953870738718808) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 774711505958748292) (lf 136348368306276) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486466157489704943750) (lf 14362083414) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 1044959920468590648) (lf 909387) (lf 909387)) (node (lf 3227961) (lf 1153024869437767712) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253511) (lf 3408241) (lf 990906279847919676) (lf 1253511)) (node (lf 34637904994347) (lf 131948912345116) (lf 34637904994347) (lf 34637904994347)) (node (lf 53331750412365) (lf 1117019159478976596) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056437) (lf 1153018271025725452) (lf 2056437) (lf 2056437))) (node (node (lf 5436088337) (lf 11677319173) (lf 5436088337) (lf 5436088337)) (node (lf 11363716799950966136868) (lf 963865984212058158) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 66526426882133) (lf 1022413881966198798) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360920) (lf 846764700808478752) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698111115) (lf 16912523388) (lf 14698111115) (lf 14698111115)) (node (lf 174826577149998) (lf 136351925076026) (lf 174826577149998) (lf 174826577149998)) (node (lf 64328208785445) (lf 1022425977802244128) (lf 64328208785445) (lf 64328208785445)) (node (lf 3195149) (lf 990893083158052886) (lf 3195149) (lf 3195149))) (node (node (lf 8486285992611741450374) (lf 1116988373152940060) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 16107044960) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 140754334220348) (lf 8389533805) (lf 8389533805)) (node (lf 3342661) (lf 140752253616160) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3375445) (lf 990888686185218086) (lf 155659)) (node (lf 15637815465) (lf 688156) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 963882476215369804) (lf 14698504387) (lf 14698504387)) (node (lf 16175194343) (lf 140752723771472) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403029131) (lf 3441021) (lf 140752254009424) (lf 10403029131)) (node (lf 131403384938639) (lf 11543412780) (lf 131403384938639) (lf 131403384938639)) (node (lf 941365585509941392) (lf 1080983764853325914) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566565) (lf 6124994650483552600078) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 126452763508788) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289616048152) (lf 688180) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1558312547387064394) (lf 124807858520134) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1711436585663037500) (lf 936845489449074736) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1269903) (lf 126452763508820) (lf 1269903) (lf 1269903)) (node (lf 55530505183301) (lf 119860458373196) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755045) (lf 1022418281623388198) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178785) (lf 7969840201240773361690) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3440987) (lf 990896383437815856) (lf 1597579)) (node (lf 6862972516324592599178) (lf 1135019264605519900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 981897974907617358) (lf 121509793849485) (lf 121509793849485)) (node (lf 111225344864161882050265136) (lf 7674485122781442850828) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 81000834017453136398098436) (lf 229381) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318524526761) (lf 95663954493486) (lf 97318524526761) (lf 97318524526761)) (node (lf 981902380672499858) (lf 1144052852273938528) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 990888684574605326) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 688135) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 139646433132596) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832845004) (lf 1022425977131155478) (lf 14832845004) (lf 14832845004)) (node (lf 17249067255) (lf 140750106034236) (lf 17249067255) (lf 17249067255))) (node (node (lf 11476967587) (lf 126452763508832) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 138552290541646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803273) (lf 1022435874480783408) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457325) (lf 6936723457217891975200) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3424615) (lf 1044956072177893432) (lf 581639)) (node (lf 95119232770189) (lf 117654187327516) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300615) (lf 119853210615892) (lf 114912858300615) (lf 114912858300615)) (node (lf 974965) (lf 1153006176397639692) (lf 974965) (lf 974965))) (node (node (lf 13892706443) (lf 136348368306204) (lf 13892706443) (lf 13892706443)) (node (lf 3959840787) (lf 136351119769646) (lf 3959840787) (lf 3959840787)) (node (lf 14564384919) (lf 1022425976460066828) (lf 14564384919) (lf 14564384919)) (node (lf 141303956299961) (lf 140747555897366) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12416458905) (lf 819207) (lf 12416458905) (lf 12416458905)) (node (lf 33538661785629) (lf 1144040757645852724) (lf 33538661785629) (lf 33538661785629)) (node (lf 193520556769360) (lf 1022435873004388378) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326211) (lf 140753058824296) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 1135043454465704056) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 136353804124246) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 891816086956720188) (lf 614443) (lf 614443)) (node (lf 3391803) (lf 7674728328156437577760) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253509) (lf 3359091) (lf 1044956072446328892) (lf 1253509)) (node (lf 34637904994319) (lf 1080990361923141660) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434513) (lf 981902372954128470) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056439) (lf 990895281510252556) (lf 2056439) (lf 2056439))) (node (node (lf 11879456911) (lf 95666572099630) (lf 11879456911) (lf 11879456911)) (node (lf 12819308695) (lf 981880382721572910) (lf 12819308695) (lf 12819308695)) (node (lf 53332287348761) (lf 1022425976594284558) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445854497302006923448) (lf 972865490375082016) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 33537319477275) (lf 17046683655) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325103) (lf 8855364999165921312826) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 1044959918857977888) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 7969840199041750106134) (lf 3244303) (lf 3244303))) (node (node (lf 3825541159) (lf 5637570588) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 15435874404) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 1044959920871243838) (lf 7315693645) (lf 7315693645)) (node (lf 3260743) (lf 6789194542823244169252) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 7231970444888118886438) (lf 548883)) (node (lf 3959791659) (lf 819228) (lf 3959791659) (lf 3959791659)) (node (lf 44535388921925) (lf 9150548943038434689100) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718439) (lf 140751984681048) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476787339) (lf 3359103) (lf 1153049062452035672) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 11543543852) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1080978823225868432) (lf 1117012562409193562) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7852564533) (lf 1153003977508569102) (lf 7852564533) (lf 7852564533))) (node (node (lf 83572884127876) (lf 12483338298) (lf 83572884127876) (lf 83572884127876)) (node (lf 1531963) (lf 819252) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 14765162595) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 139104664395965) (lf 846777894948012088) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564815) (lf 1117010363385823237) (lf 1564815) (lf 1564815)) (node (lf 97926681079912863791333380) (lf 131955086458956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243913) (lf 1022424878693253158) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178789) (lf 1153025968546758682) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 1153030368069730352) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 113256140750876) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1135020364117311566) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419363537) (lf 738671712144752652) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 774698310208405636) (lf 113258757996572) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833321) (lf 8855274920576303972398) (lf 132503030833321) (lf 132503030833321)) (node (lf 1531287650886656082) (lf 124804503011340) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 16577781975) (lf 990896381156114446) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410071) (lf 14362001415) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029098) (lf 119853210615860) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14698602703) (lf 1044959918186889238) (lf 14698602703) (lf 14698602703)) (node (lf 141304359002361) (lf 120959433605188) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1351717) (lf 131948912312327) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 786516) (lf 118211393151171) (lf 118211393151171)) (node (lf 1080992019110232232) (lf 140754334122032) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3211569) (lf 990888685782564896) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3309929) (lf 1153025970828460092) (lf 1630343)) (node (lf 103915728511117) (lf 119853479051292) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858267791) (lf 126450683084884) (lf 114912858267791) (lf 114912858267791)) (node (lf 974947) (lf 990879888347234316) (lf 974947) (lf 974947))) (node (node (lf 1140973581) (lf 11543085061) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 927837187193028654) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 1044959917515800588) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283609) (lf 855768601528352794) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1269787) (lf 16107044869) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 113262180548666) (lf 139100906021037) (lf 139100906021037)) (node (lf 827491) (lf 1022407286104293408) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 7305631311597431685142) (lf 3383707) (lf 3383707))) (node (node (lf 10847144904496058220550) (lf 94563637493788) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047028805) (lf 14630551642) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 972880880249536572) (lf 1958091) (lf 1958091)) (node (lf 3522875) (lf 7674737335355692335136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384593) (lf 3539315) (lf 1153040264614051902) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 1135039055815114780) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192721) (lf 1135024762163822678) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056419) (lf 990906276626694156) (lf 2056419) (lf 2056419))) (node (node (lf 14026940557) (lf 425991) (lf 14026940557) (lf 14026940557)) (node (lf 12819161239) (lf 1144009971320225838) (lf 12819161239) (lf 12819161239)) (node (lf 103971162662587912732344344) (lf 1044959917650018318) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007707) (lf 792723704303190052) (lf 1007707) (lf 1007707))) (node (node (lf 1279055281468424204) (lf 1035940073407561804) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 17114325167) (lf 963872581281824826) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798886) (lf 1022418281489170468) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162391) (lf 990899680227917846) (lf 3162391) (lf 3162391))) (node (node (lf 7046766629) (lf 126450682724380) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 17046683748) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 1022435875822960708) (lf 7315497005) (lf 7315497005)) (node (lf 3391821) (lf 1153018272636338212) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 7969876236634862157862) (lf 1204357)) (node (lf 11611234467) (lf 16912449564) (lf 11611234467) (lf 11611234467)) (node (lf 12248998395249496195084) (lf 1144026463994642508) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718383) (lf 17181671523) (lf 17114718383) (lf 17114718383))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189365801) (lf 139649520484396) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704933443) (lf 138546787418208) (lf 5704933443) (lf 5704933443)) (node (lf 8523817079) (lf 990879888481452046) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 102263641866298) (lf 1237015) (lf 1237015)) (node (lf 33539064487963) (lf 16912449588) (lf 33539064487963) (lf 33539064487963)) (node (lf 121510733439131) (lf 1022401787874983958) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606779068) (lf 1044936278552674360) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 53328528777233) (lf 1035947769988956250) (lf 53328528777233) (lf 53328528777233)) (node (lf 918844288368394372) (lf 13825114190) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454227497) (lf 1044959919260631078) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326245) (lf 990910675612794906) (lf 3326245) (lf 3326245)))) (node (node (node (lf 565253) (lf 3490145) (lf 1153040263674527792) (lf 565253)) (node (lf 90673421238059478307651620) (lf 1117005965339246620) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 990904631520952460) (lf 9298239990318203011150) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141303419314353) (lf 882786900220870668) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 918828891648401540) (lf 8926265372) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8855234388183685070992) (lf 113261375242286) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 65426915254343) (lf 1022407284762116108) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440295481) (lf 990910674807488526) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5973155865) (lf 14630469639) (lf 5973155865) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 126450683084852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794255) (lf 1022413882771505178) (lf 1794255) (lf 1794255)) (node (lf 1157564759124410608) (lf 140750777122886) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 88253503491431971867082756) (lf 138547525812320) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7896134315035445444742) (lf 16643981396) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909421) (lf 1022425979412856888) (lf 909421) (lf 909421)) (node (lf 3375413) (lf 7231970441589584003104) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598033) (lf 3457387) (lf 7969885255928744820796) (lf 598033)) (node (lf 846773498580123788) (lf 131948912312348) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13893198023) (lf 126450683117652) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 1153011673955860492) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 1035922481221517356) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 9298086850338686091310) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076770979996205891734) (lf 1022401787338113038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956185305) (lf 1044919785878257690) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10404369013426299748362) (lf 16644087928) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 138551150198956) (lf 12483035194) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892579) (lf 846764697520144416) (lf 1892579) (lf 1892579)) (node (lf 3260681) (lf 7231862349700968775702) (lf 3260681) (lf 3260681))) (node (node (lf 11745419427) (lf 1116987273641295900) (lf 11745419427) (lf 11745419427)) (node (lf 13490512069) (lf 138553095848026) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 138003474776124) (lf 2056395) (lf 2056395)) (node (lf 3178821) (lf 990906277968871456) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646761) (lf 3424633) (lf 8560226106682844512324) (lf 1646761)) (node (lf 105015240155303) (lf 963864884029063212) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461164236816) (lf 1117010363385938006) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859763) (lf 140752253452300) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252850316) (lf 8926167092) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107986675349635222) (lf 9298194936729743179822) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136903762043033) (lf 124805308383264) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056411) (lf 120957286121508) (lf 2056411) (lf 2056411))) (node (node (lf 12819112087) (lf 1080977169192976462) (lf 12819112087) (lf 12819112087)) (node (lf 13356277955) (lf 102261293056058) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 1022424878559035428) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293463) (lf 140752253534230) (lf 3293463) (lf 3293463))) (node (node (lf 11342766245) (lf 12482723868) (lf 11342766245) (lf 11342766245)) (node (lf 6107553867) (lf 139653412798566) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 1022431477910601798) (lf 7584211023) (lf 7584211023)) (node (lf 3539277) (lf 990895283120865316) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 1153029267752779812) (lf 548869)) (node (lf 12416524453) (lf 102261292744732) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 139654620758136) (lf 13893198019) (lf 13893198019)) (node (lf 8523735119) (lf 1022435876628267088) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812062219) (lf 3375485) (lf 8560262142076933308496) (lf 1812062219)) (node (lf 131403519221903) (lf 8855274919476792344620) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178579145) (lf 9298276023513268551766) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121131109) (lf 120956212330510) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013707411) (lf 9060483124) (lf 12013707411) (lf 12013707411)) (node (lf 1405154423310975000) (lf 1080966172666970164) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1117012018962432152) (lf 103364025933884) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1711436586065756220) (lf 828759098391986224) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10403111055) (lf 6443139079) (lf 10403111055) (lf 10403111055)) (node (lf 14161633475) (lf 113263388508236) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 1044959919126413348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375389) (lf 990888685379911706) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3342681) (lf 990895283926171696) (lf 1335431)) (node (lf 11745452171) (lf 112156897542172) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 1117005965339295822) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 6051171644292049518604) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 80999653353768227677749252) (lf 8925904924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795126800) (lf 1135001672419639340) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 1135039055815114848) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 7969741115451901263886) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253527) (lf 13825515598) (lf 1253527) (lf 1253527)) (node (lf 94905178124557991190806554) (lf 1135020364117164084) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224362949183415074970) (lf 846759199962005526) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1720444884832141374) (lf 972880883537870908) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10805772432) (lf 8926298208) (lf 10805772432) (lf 10805772432)) (node (lf 56630687948871) (lf 126457662455886) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803303) (lf 1022424879364341808) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309863) (lf 6936714450018637217824) (lf 3309863) (lf 3309863)))) (node (node (node (lf 122887) (lf 3457381) (lf 8560136028093227171896) (lf 122887)) (node (lf 97318390292645) (lf 131948912214044) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920481182758551566) (lf 1080981565829988436) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1085498367650955440) (lf 140747421614092) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 9961593105863934074886) (lf 126452763508764) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3959857203) (lf 11677761582) (lf 3959857203) (lf 3959857203)) (node (lf 14564384979) (lf 1022420478901846028) (lf 14564384979) (lf 14564384979)) (node (lf 13872496543863466033208) (lf 846759203250339862) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805780629) (lf 1106016) (lf 10805780629) (lf 10805780629)) (node (lf 33539064438813) (lf 139646433263668) (lf 33539064438813) (lf 33539064438813)) (node (lf 2089167) (lf 1022424877887946778) (lf 2089167) (lf 2089167)) (node (lf 141304157634800) (lf 140751985082456) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 92370051022980) (lf 1080990363332509798) (lf 92370051022980) (lf 92370051022980)) (node (lf 1646665) (lf 14362116182) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 140752723574840) (lf 909355) (lf 909355)) (node (lf 3277113) (lf 990896382364074016) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384583) (lf 3441009) (lf 1153035866433257532) (lf 1384583)) (node (lf 26941189349391) (lf 136347495727132) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434573) (lf 1135033558256894036) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007267) (lf 1153022669072302092) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 11678031918) (lf 5436219409) (lf 5436219409)) (node (lf 12819308723) (lf 8855401021365870575662) (lf 12819308723) (lf 12819308723)) (node (lf 48934106603545) (lf 1022418280012775438) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445854497302812360888) (lf 855771900063236128) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698373275) (lf 16912449543) (lf 14698373275) (lf 14698373275)) (node (lf 12819325103) (lf 138550948364346) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280644) (lf 1022431475360464928) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244301) (lf 7231970436092025864214) (lf 3244301) (lf 3244301))) (node (node (lf 1384489) (lf 426012) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 16643981408) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 1022424880303865918) (lf 7584194637) (lf 7584194637)) (node (lf 3162439) (lf 1153049058693939232) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286731) (lf 3391829) (lf 8560081975002093977638) (lf 286731)) (node (lf 15637881001) (lf 14362001436) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 112156629172300) (lf 14698504331) (lf 14698504331)) (node (lf 17114734831) (lf 120960775381080) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476770955) (lf 3473789) (lf 1153049061915164752) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 117659287601196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8855378520966094717072) (lf 1135026961187078234) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389566549) (lf 6936651389728249266190) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013756563) (lf 136348368306228) (lf 12013756563) (lf 12013756563)) (node (lf 16711622825) (lf 14362001460) (lf 16711622825) (lf 16711622825)) (node (lf 1558312547387064346) (lf 124808529608784) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 141304224719069) (lf 972874286468104240) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564827) (lf 138547391594580) (lf 1564827) (lf 1564827)) (node (lf 55531042054213) (lf 13690994764) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498697) (lf 846767996055027750) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211553) (lf 990895282449776666) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3473755) (lf 1153025970023153712) (lf 1335443)) (node (lf 1417261) (lf 1144026463994478620) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 113256409333838) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510795824) (lf 990869992742436876) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 95117487743115) (lf 1089564) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524526737) (lf 102266258800686) (lf 97318524526737) (lf 97318524526737)) (node (lf 48933972369477) (lf 1117019159478976612) (lf 48933972369477) (lf 48933972369477)) (node (lf 2040055) (lf 1153018271159943182) (lf 2040055) (lf 2040055))) (node (node (lf 1761431) (lf 1106004) (lf 1761431) (lf 1761431)) (node (lf 103916399648923) (lf 117654187327540) (lf 103916399648923) (lf 103916399648923)) (node (lf 16913244378) (lf 1022431474689376278) (lf 16913244378) (lf 16913244378)) (node (lf 17249067247) (lf 120959030951998) (lf 17249067247) (lf 17249067247))) (node (node (lf 12013838499) (lf 126450683084807) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 139651802185806) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905372803241) (lf 124809335144496) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522861) (lf 6789194540624220913696) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1171591) (lf 3457383) (lf 7231979464182001549372) (lf 1171591)) (node (lf 103915460059277) (lf 117654455762972) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448523) (lf 1135026961187029076) (lf 14027448523) (lf 14027448523)) (node (lf 958563) (lf 6493974566855176880140) (lf 958563) (lf 958563))) (node (node (lf 13892968591) (lf 136348502523932) (lf 13892968591) (lf 13892968591)) (node (lf 1532083) (lf 138550143057966) (lf 1532083) (lf 1532083)) (node (lf 119311441649815) (lf 1022431474018287628) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456473) (lf 720660612706992154) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563942553) (lf 15435874309) (lf 14563942553) (lf 14563942553)) (node (lf 68723570810925) (lf 1117024657037197364) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520556769312) (lf 124809334964250) (lf 193520556769312) (lf 193520556769312)) (node (lf 3416479) (lf 990876590483390486) (lf 3416479) (lf 3416479))) (node (node (lf 56628003282983) (lf 94561490010140) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028807) (lf 138552827412566) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 1022425979681292348) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440955) (lf 7969876233336327274528) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384581) (lf 3391859) (lf 140752253845564) (lf 1384581)) (node (lf 25841409253391) (lf 1117019159478976540) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 117654455844950) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 1153024868095590412) (lf 2023651) (lf 2023651))) (node (node (lf 14026940559) (lf 102263507337268) (lf 14026940559) (lf 14026940559)) (node (lf 16577454265) (lf 1035923578652721198) (lf 16577454265) (lf 16577454265)) (node (lf 53332287332425) (lf 1022431474152505358) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445854496202495295672) (lf 120957017686048) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 33537051025421) (lf 17046757502) (lf 33537051025421) (lf 33537051025421)) (node (lf 140200551866543) (lf 9150512904345811009594) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892455) (lf 140752723378208) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 990895282181341206) (lf 3260687) (lf 3260687))) (node (node (lf 7046766631) (lf 119852807651356) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 16107044964) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 140752723623998) (lf 7315693613) (lf 7315693613)) (node (lf 3293511) (lf 6936768495413189017636) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3539285) (lf 1153024869840420902) (lf 548899)) (node (lf 3959808043) (lf 15435874332) (lf 3959808043) (lf 3959808043)) (node (lf 42336231399437) (lf 112156897706060) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 140752723837016) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 3383707) (lf 140753059414120) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 126455380754476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 126450683117664) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 6493974567954688507918) (lf 7852433461) (lf 7852433461))) (node (node (lf 83572884127876) (lf 12483354682) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638710399027) (lf 15435874356) (lf 34638710399027) (lf 34638710399027)) (node (lf 14832853203) (lf 15235514516) (lf 14832853203) (lf 14832853203)) (node (lf 1153060609606975708) (lf 936849887495585848) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 855771900466610318) (lf 119855693693018) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 97926681115941660810297348) (lf 136353133035596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243881) (lf 1022425978204897318) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195173) (lf 7969876230037792391194) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3375457) (lf 990906279042613296) (lf 1089541)) (node (lf 33538393350157) (lf 113256409186332) (lf 33538393350157) (lf 33538393350157)) (node (lf 990906280989769924) (lf 1144027563506270286) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 141303419363505) (lf 792714907673296908) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 918813498284261508) (lf 8926167068) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030833297) (lf 9150422825756193669166) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531287650685304900) (lf 1022399588180606988) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2023655) (lf 7969876223440722624526) (lf 2023655) (lf 2023655))) (node (node (lf 5972893719) (lf 14362402902) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029082) (lf 1080983764853276724) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114554583) (lf 1022405086678351898) (lf 17114554583) (lf 17114554583)) (node (lf 141304359002353) (lf 1044942875622441028) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 55528894275619) (lf 131950455947360) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007486173379) (lf 819284) (lf 127007486173379) (lf 127007486173379)) (node (lf 1117020816129196200) (lf 846777891659677752) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3244337) (lf 1153018272367902752) (lf 3244337) (lf 3244337)))) (node (node (node (lf 139271) (lf 3342697) (lf 990899682778054716) (lf 139271)) (node (lf 103915460010125) (lf 1080983764853276700) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 131948912312404) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 1153009474932572172) (lf 974931) (lf 974931))) (node (node (lf 2214731791) (lf 11543814188) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 8486430111093989425198) (lf 12550824083) (lf 12550824083)) (node (lf 16577650887) (lf 140752723214348) (lf 16577650887) (lf 16577650887)) (node (lf 141303956283577) (lf 882790199292624922) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 50031738724379) (lf 16107217008) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685099180) (lf 12482936890) (lf 12685099180) (lf 12685099180)) (node (lf 843875) (lf 1022408385615937568) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 990879889018322966) (lf 3178761) (lf 3178761))) (node (node (lf 10847144907794660253702) (lf 94564442800156) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973352521) (lf 126458467762266) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 1022435875286089788) (lf 1958059) (lf 1958059)) (node (lf 3309887) (lf 990900780410650656) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1646737) (lf 3252619) (lf 140752253861950) (lf 1646737)) (node (lf 97318524510375) (lf 1144052852273938460) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553310987325458780586000) (lf 1144031961552781398) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056403) (lf 1153035863212032012) (lf 2056403) (lf 2056403))) (node (node (lf 11879587985) (lf 1105972) (lf 11879587985) (lf 11879587985)) (node (lf 855785096216887446) (lf 1116988373153382446) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103972048106303450790821912) (lf 140752723230734) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007675) (lf 846766899831734308) (lf 1007675) (lf 1007675))) (node (node (lf 12819112091) (lf 1144026464464650316) (lf 12819112091) (lf 12819112091)) (node (lf 2089151) (lf 8855401027962940342330) (lf 2089151) (lf 2089151)) (node (lf 108203214782563297027211302) (lf 846766896543399972) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211543) (lf 1153030366324899862) (lf 3211543) (lf 3211543))) (node (node (lf 3825606697) (lf 131948911951900) (lf 3825606697) (lf 3825606697)) (node (lf 5167996995) (lf 131956831289446) (lf 5167996995) (lf 5167996995)) (node (lf 1957999) (lf 124809335308356) (lf 1957999) (lf 1957999)) (node (lf 3440973) (lf 990893084097576996) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 7969930279830390702118) (lf 1335429)) (node (lf 12550774955) (lf 17046683676) (lf 12550774955) (lf 12550774955)) (node (lf 12249124497688531386380) (lf 1035940071327170636) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040714415) (lf 17181728988) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 963864884700430380) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704933395) (lf 139646433263712) (lf 5704933395) (lf 5704933395)) (node (lf 8121147495) (lf 1153009475066789902) (lf 8121147495) (lf 8121147495))) (node (node (lf 1252013892092182534) (lf 102263507681338) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 94905178124558541550665770) (lf 17046683700) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733373595) (lf 1022405086409916438) (lf 121510733373595) (lf 121510733373595)) (node (lf 1139548161054572732) (lf 140749837598776) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1297054836503805968) (lf 1080983766262743130) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 109964384813188) (lf 117661569302606) (lf 109964384813188) (lf 109964384813188)) (node (lf 66527500738601) (lf 140752723427366) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162407) (lf 140752253567002) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155205) (lf 3514795) (lf 1044956071641022512) (lf 1155205)) (node (lf 90673421184014633310388236) (lf 117653516222492) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 990906280989720716) (lf 9298276019115222040654) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132506789224625) (lf 936830095749414924) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1171471) (lf 9060483100) (lf 1171471) (lf 1171471)) (node (lf 1080961229026328720) (lf 11677630510) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106488855) (lf 1022408384273760268) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440164409) (lf 140752253468686) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10268893333) (lf 14630838362) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 131948912312372) (lf 1548349) (lf 1548349)) (node (lf 2089179) (lf 1022418280818081818) (lf 2089179) (lf 2089179)) (node (lf 1157564759124410608) (lf 120960238911568) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 88255274378863047984037892) (lf 139646903238752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 16912449620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893003) (lf 1022431476971077688) (lf 893003) (lf 893003)) (node (lf 3424565) (lf 7969840204539308245024) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598057) (lf 3506539) (lf 990900782289698876) (lf 598057)) (node (lf 846771849111306380) (lf 138546787385372) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893165199) (lf 131948912345172) (lf 13893165199) (lf 13893165199)) (node (lf 679987) (lf 6936768482219049484300) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 1116987274514333740) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 95664223191086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 1022405085873045518) (lf 1777753) (lf 1777753)) (node (lf 141303956185273) (lf 140747824332826) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 16643981319) (lf 12550627475) (lf 12550627475)) (node (lf 16912982188) (lf 12483067962) (lf 16912982188) (lf 16912982188)) (node (lf 1859779) (lf 1022420480244023328) (lf 1859779) (lf 1859779)) (node (lf 3293449) (lf 990882088041611286) (lf 3293449) (lf 3293449))) (node (node (lf 127005338427555) (lf 1135001672419213340) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 139652607492186) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 1044938474623098940) (lf 1663147) (lf 1663147)) (node (lf 3195205) (lf 1153035864554209312) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7379454317793767374980) (lf 3449251) (lf 8560262135479863541828) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 94564442865708) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595533) (lf 1144031961552814166) (lf 132505178595533) (lf 132505178595533)) (node (lf 1728691) (lf 1153049057351761932) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 117656670355508) (lf 1204243) (lf 1204243)) (node (lf 1107989974287171734) (lf 9298239972726016966702) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 136354006221000) (lf 124805576818724) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056379) (lf 140748495421476) (lf 2056379) (lf 2056379))) (node (node (lf 1319063) (lf 1080977169327194190) (lf 1319063) (lf 1319063)) (node (lf 13624713411) (lf 1080966172667281466) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 1022425978070679588) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326231) (lf 990879889286758426) (lf 3326231) (lf 3326231))) (node (node (lf 11879653543) (lf 927843783054671900) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 136355548954736) (lf 13893214411) (lf 13893214411)) (node (lf 7584210991) (lf 1022435875957178438) (lf 7584210991) (lf 7584210991)) (node (lf 3359055) (lf 8560136017098110894116) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90119) (lf 3260753) (lf 1044956070835716132) (lf 90119)) (node (lf 15637749925) (lf 13690830876) (lf 15637749925) (lf 15637749925)) (node (lf 14698537163) (lf 139654889193596) (lf 14698537163) (lf 14698537163)) (node (lf 8523735087) (lf 124809335406672) (lf 8523735087) (lf 8523735087))) (node (node (lf 2885804043) (lf 3391869) (lf 1153040265822011472) (lf 2885804043)) (node (lf 96218744414351) (lf 112161729380396) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178579089) (lf 9372062999808240975958) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121131093) (lf 140747421630478) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161191059) (lf 8926298164) (lf 14161191059) (lf 14161191059)) (node (lf 1405189058262892568) (lf 13690830900) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 136354006106264) (lf 124807187431484) (lf 136354006106264) (lf 136354006106264)) (node (lf 1711436586065690684) (lf 846773496901500976) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1269911) (lf 9060483156) (lf 1269911) (lf 1269911)) (node (lf 8338874188302428700867) (lf 13690896460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 140752723410980) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 1153018271965249562) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3359067) (lf 8560136023695180660784) (lf 1204363)) (node (lf 12550758563) (lf 1035940071326973980) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849541) (lf 8855401038958056620110) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577312605488510992464) (lf 6493893502061884063756) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81000833945388945089052676) (lf 3489890311) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795094032) (lf 1144008871808598060) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 1144046255204073568) (lf 14698569923) (lf 14698569923)) (node (lf 17114800375) (lf 990883187016384526) (lf 17114800375) (lf 17114800375))) (node (node (lf 14429659287) (lf 688133) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559987) (lf 6443139124) (lf 105016045559987) (lf 105016045559987)) (node (lf 139103053766861) (lf 1022420479572934678) (lf 139103053766861) (lf 139103053766861)) (node (lf 1720444884832075838) (lf 120958896734268) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 2617548835) (lf 6711672839) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 131955220676686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404873) (lf 1022425978875985968) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375405) (lf 7231862355198526914592) (lf 3375405) (lf 3375405)))) (node (node (node (lf 188423) (lf 3506533) (lf 1153024871048380472) (lf 188423)) (node (lf 103915728511147) (lf 136347495596060) (lf 103915728511147) (lf 103915728511147)) (node (lf 12322920481182758518798) (lf 1117010363385823316) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1153054011731607728) (lf 990874390789013516) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 11745239183) (lf 126452897726492) (lf 11745239183) (lf 11745239183)) (node (lf 3557187603) (lf 126455514972206) (lf 3557187603) (lf 3557187603)) (node (lf 14564384967) (lf 1022421578413490188) (lf 14564384967) (lf 14564384967)) (node (lf 141303956300009) (lf 972859992816943126) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416393365) (lf 819205) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860077) (lf 1117019159478976564) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652608213198) (lf 1022425977399590938) (lf 139652608213198) (lf 139652608213198)) (node (lf 3162371) (lf 127558113984616) (lf 3162371) (lf 3162371))) (node (node (lf 94569074278532) (lf 1135033558861054054) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899528773) (lf 126458199326806) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 882808887701962812) (lf 811083) (lf 811083)) (node (lf 3309881) (lf 1153025968949411872) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646727) (lf 3457393) (lf 990910677894496316) (lf 1646727)) (node (lf 34637904994343) (lf 138546787418140) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192783) (lf 1117024657037197396) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007251) (lf 7010609501709550452748) (lf 2007251) (lf 2007251))) (node (node (lf 9731956877) (lf 95666437783598) (lf 9731956877) (lf 9731956877)) (node (lf 12416606375) (lf 9150548926545760272430) (lf 12416606375) (lf 12416606375)) (node (lf 53332287348809) (lf 846754801915494414) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854497302812229816) (lf 882793497827508256) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 981886983751221386) (lf 17046683653) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564859) (lf 139650460008506) (lf 1564859) (lf 1564859)) (node (lf 107598678076773038304280612) (lf 1022435873407041568) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 7305757412386998288406) (lf 3162383) (lf 3162383))) (node (node (lf 2751782949) (lf 112155286732828) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 16912449632) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 1022431477373730878) (lf 7584194605) (lf 7584194605)) (node (lf 3211591) (lf 7674593222366639472676) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3424597) (lf 1153018272770555942) (lf 548875)) (node (lf 1400875) (lf 14630469660) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 1117004865827668044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 124809335472216) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624254603) (lf 3506557) (lf 1044956074325377112) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 119858310889516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080978823360118928) (lf 1144034160576036954) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8389566517) (lf 7305586271203111387150) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 139646903238708) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 14630469684) (lf 16711622809) (lf 16711622809)) (node (lf 1558312547386998810) (lf 118757188722776) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 141304224719037) (lf 120958091427888) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237135) (lf 117656670470230) (lf 1237135) (lf 1237135)) (node (lf 55531042086981) (lf 13691027532) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498665) (lf 1022420480646676518) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244321) (lf 8560136011600552755226) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3490139) (lf 7969876242132420296752) (lf 1597587)) (node (lf 26941055131661) (lf 113255335444508) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1035941170838765646) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419363561) (lf 693635715870965772) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 112711552835723) (lf 229383) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030849709) (lf 7600896323561772761134) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308436063486623812) (lf 9298276032309361573990) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114783975) (lf 990895281644470286) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 14362001413) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 117654455762996) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553297944780) (lf 1022435872735952918) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249067199) (lf 891820488291565636) (lf 17249067199) (lf 17249067199))) (node (node (lf 11476983971) (lf 126452897726560) (lf 11476983971) (lf 11476983971)) (node (lf 118210990497987) (lf 14362001492) (lf 118210990497987) (lf 118210990497987)) (node (lf 1117024664621465800) (lf 1044959919931719728) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3457327) (lf 6936768493214165762080) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1237127) (lf 3211625) (lf 990896384243122236) (lf 1237127)) (node (lf 103915728511141) (lf 1035945568885194780) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300559) (lf 1144034160575987796) (lf 114912858300559) (lf 114912858300559)) (node (lf 958547) (lf 6936696424625011425292) (lf 958547) (lf 958547))) (node (node (lf 7600842263877932630150) (lf 138547391594524) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466531) (lf 139649654702126) (lf 1466531) (lf 1466531)) (node (lf 14430134471) (lf 1022435872064864268) (lf 14430134471) (lf 14430134471)) (node (lf 136905775325369) (lf 792718206745051162) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14564139161) (lf 15436128358) (lf 14564139161) (lf 14564139161)) (node (lf 68723570810909) (lf 1144050653250650164) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520556703776) (lf 1044959918455324698) (lf 193520556703776) (lf 193520556703776)) (node (lf 3449251) (lf 1153006177068728342) (lf 3449251) (lf 3449251))) (node (node (lf 10846892702916925472774) (lf 11543085084) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416069) (lf 139652339056726) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 936852083230507068) (lf 1958115) (lf 1958115)) (node (lf 3473723) (lf 990899680899006496) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646725) (lf 3424627) (lf 1153049060572987452) (lf 1646725)) (node (lf 34637770743823) (lf 1135033558256893980) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750395921) (lf 1035945568885276758) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023635) (lf 990896381021896716) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 425989) (lf 10805715085) (lf 10805715085)) (node (lf 12416508055) (lf 1080959575597514798) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769429) (lf 1022435872199081998) (lf 66526963769429) (lf 66526963769429)) (node (lf 1024123) (lf 1044923084413141024) (lf 1024123) (lf 1024123))) (node (node (lf 33537319477261) (lf 112159112298572) (lf 33537319477261) (lf 33537319477261)) (node (lf 17114325179) (lf 9298086856935755857978) (lf 17114325179) (lf 17114325179)) (node (lf 57731273252903) (lf 1022408385884373028) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293455) (lf 8560136009401529499670) (lf 3293455) (lf 3293455))) (node (node (lf 3288670245) (lf 6442876956) (lf 3288670245) (lf 3288670245)) (node (lf 8560262142083443769540) (lf 16643981412) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501005) (lf 1022425980218163268) (lf 8389501005) (lf 8389501005)) (node (lf 3342663) (lf 7231916400593078714404) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 990896382766727206) (lf 77978150488493595035746308)) (node (lf 3959775243) (lf 16107044892) (lf 3959775243) (lf 3959775243)) (node (lf 44535388872717) (lf 1035940071327137868) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 140751984877656) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 3408255) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 131952938975276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 131948912345184) (lf 5839167571) (lf 5839167571)) (node (lf 16980582645) (lf 6936696425724523053070) (lf 16980582645) (lf 16980582645))) (node (node (lf 10000416900) (lf 918836587491065914) (lf 10000416900) (lf 10000416900)) (node (lf 34638710399019) (lf 16107044916) (lf 34638710399019) (lf 34638710399019)) (node (lf 14832853195) (lf 127558583746664) (lf 14832853195) (lf 14832853195)) (node (lf 1153060609606975676) (lf 972878684514615352) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1318945) (lf 119855827910746) (lf 1318945) (lf 1318945)) (node (lf 97926681115943860034904068) (lf 138552156323916) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642341) (lf 1022435873809694758) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 990906277566218266) (lf 3227941) (lf 3227941)))) (node (node (node (lf 106501) (lf 3408225) (lf 1153035865627951152) (lf 106501)) (node (lf 33538124849165) (lf 1035941170838618140) (lf 33538124849165) (lf 33538124849165)) (node (lf 936861435992506508) (lf 1117005965339426894) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507191877809) (lf 846758103201841164) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7527046280383705464964) (lf 117656804573212) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 797232803100295312) (lf 9297996778346138517550) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1531287650886656068) (lf 1022401787203895308) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 2023639) (lf 990900779202691086) (lf 2023639) (lf 2023639))) (node (node (lf 3825475609) (lf 14630469637) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150619963546) (lf 1135026961187029044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794263) (lf 1022407285701640218) (lf 1794263) (lf 1794263)) (node (lf 141304358969585) (lf 140750642905156) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 55528894308389) (lf 138546787385349) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 15435874388) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052579047833768) (lf 1022420481854636088) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260721) (lf 7969822190140798730272) (lf 3260721) (lf 3260721)))) (node (node (node (lf 204817) (lf 3359083) (lf 8560172059089269456956) (lf 204817)) (node (lf 846773498580123812) (lf 6711672860) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448463) (lf 138546787385428) (lf 14027448463) (lf 14027448463)) (node (lf 974899) (lf 6493992581253686394892) (lf 974899) (lf 974899))) (node (node (lf 3288473615) (lf 981879285692973100) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286643) (lf 8855364992568851546158) (lf 33538930286643) (lf 33538930286643)) (node (lf 14430036119) (lf 124804503027726) (lf 14430036119) (lf 14430036119)) (node (lf 136905641238745) (lf 936833394821169178) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50031738707979) (lf 16107044871) (lf 50031738707979) (lf 50031738707979)) (node (lf 138551150198956) (lf 117660227125306) (lf 138551150198956) (lf 138551150198956)) (node (lf 811075) (lf 1022413883174158368) (lf 811075) (lf 811075)) (node (lf 3211529) (lf 1153009475603660822) (lf 3211529) (lf 3211529))) (node (node (lf 11745435815) (lf 1035922479140667420) (lf 11745435815) (lf 11745435815)) (node (lf 7047094345) (lf 131956025983066) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 120958896332860) (lf 1859787) (lf 1859787)) (node (lf 3350935) (lf 1153030366995988512) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384601) (lf 3375481) (lf 1153049060707205182) (lf 1384601)) (node (lf 105015240155307) (lf 95669054717996) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553901283135817486237712) (lf 1035945568885309526) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056371) (lf 990910674673270796) (lf 2056371) (lf 2056371))) (node (node (lf 14027071633) (lf 112159112134708) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974287270054) (lf 8855473078959908634670) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103972048137830297584074776) (lf 124804637294614) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072827) (lf 882795696850763812) (lf 2072827) (lf 2072827))) (node (node (lf 1319067) (lf 113258623959118) (lf 1319067) (lf 1319067)) (node (lf 17114325167) (lf 9150548933142830039098) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777063) (lf 1022420480512458788) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227927) (lf 1153035863883120662) (lf 3227927) (lf 3227927))) (node (node (lf 7046832169) (lf 136347495333916) (lf 7046832169) (lf 7046832169)) (node (lf 6107537483) (lf 136354877866086) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 1044959921273897028) (lf 7584211047) (lf 7584211047)) (node (lf 3457357) (lf 8560118002699601379364) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3178841) (lf 8560118009296671146032) (lf 1597573)) (node (lf 11611234443) (lf 927853678659469340) (lf 11611234443) (lf 11611234443)) (node (lf 12249124496039062568972) (lf 1117004865827799116) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9372026984762097385646) (lf 17181925596) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 42333143932939) (lf 3539327) (lf 42333143932939) (lf 42333143932939)) (node (lf 62125695672337) (lf 9298122878036193493036) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107619411) (lf 1080990361923141728) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 6125057700878335901710) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777027746147745798) (lf 13690830853) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550665754) (lf 927853678659469364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569931) (lf 1022407285433204758) (lf 14698569931) (lf 14698569931)) (node (lf 2089087) (lf 855787293226025020) (lf 2089087) (lf 2089087))) (node (node (lf 10625756950164750401552) (lf 1117012563281772634) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 112163408068740) (lf 119860592590926) (lf 112163408068740) (lf 112163408068740)) (node (lf 108807751456828358694338600) (lf 1022418282294476848) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211559) (lf 1153049058291286042) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1220741) (lf 3375461) (lf 140752253747248) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 6443139100) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 117654187327572) (lf 1695823) (lf 1695823)) (node (lf 141303419117745) (lf 972858892768444428) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 43433863553039) (lf 8926298140) (lf 43433863553039) (lf 43433863553039)) (node (lf 1080961229026295952) (lf 117659421818926) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12618104419557713788998) (lf 1022413881831981068) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66527500640313) (lf 720658413683736598) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805780631) (lf 786437) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504365) (lf 138546787385396) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114521807) (lf 846761398985261082) (lf 17114521807) (lf 17114521807)) (node (lf 141304291885304) (lf 140751448211536) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 88255274414894044227608580) (lf 126452763508836) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466154191170060422) (lf 17046683732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 1022435875017654328) (lf 892971) (lf 892971)) (node (lf 3473717) (lf 990895282852429856) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605869320014184452) (lf 3285391) (lf 1153030368875036732) (lf 79791760605869320014184452)) (node (lf 846773498580074636) (lf 139646433230876) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8781587041621250719886) (lf 136347495727188) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111830139851395718072385586) (lf 7674638245168773726220) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957261) (lf 1135001673023848492) (lf 5435957261) (lf 5435957261)) (node (lf 11363716799950966136882) (lf 1080959575597416494) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332287348821) (lf 1022407284896333838) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956054201) (lf 792721505279934496) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698111123) (lf 16644104312) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 126456320278586) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 1022421579755667488) (lf 1859747) (lf 1859747)) (node (lf 3326217) (lf 7305658333195195957270) (lf 3326217) (lf 3326217))) (node (node (lf 15503515811) (lf 95661001654300) (lf 15503515811) (lf 15503515811)) (node (lf 14564270279) (lf 819296) (lf 14564270279) (lf 14564270279)) (node (lf 1126030763894587562) (lf 1044959920737026108) (lf 1126030763894587562) (lf 1126030763894587562)) (node (lf 3227973) (lf 990910676015448096) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1138699) (lf 3473785) (lf 1153049061109858372) (lf 1138699)) (node (lf 131403519221927) (lf 1080958476085526572) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858316945) (lf 8855473100950141190230) (lf 114912858316945) (lf 114912858316945)) (node (lf 9224480056518695862450) (lf 792714907807514638) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 119855693643828) (lf 1812127763) (lf 1812127763)) (node (lf 1107989973884518550) (lf 9298276001523035996206) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 119311374549144) (lf 124805711036454) (lf 119311374549144) (lf 119311374549144)) (node (lf 2072701) (lf 792724803814817830) (lf 2072701) (lf 2072701))) (node (node (lf 12819112079) (lf 1144027563976278094) (lf 12819112079) (lf 12819112079)) (node (lf 14161584323) (lf 1135009369001033786) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 1022431475628900388) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195163) (lf 1153009475872096282) (lf 3195163) (lf 3195163))) (node (node (lf 12416524455) (lf 102260219002908) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 138554572243056) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 124809335324742) (lf 8523735143) (lf 8523735143)) (node (lf 3440975) (lf 1153024869706203172) (lf 3440975) (lf 3440975)))))))
set_option maxRecDepth 524288 in
private def p36188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22043b351fb833e208641091f990ea1e3a40dc6a5097e206c2b8476391061d8a8fbc19105f547d609682faa3e703d403e51f1809e014417d51ef87d21b8a8f6c0f700f947ae37d852c9353202c25949a5934a26a403e51e980be06f43ca8756a3cf1bf41ac475b80be1d6c41151e58eb221d440251e3856a01f28f0c417171d477e02682968f2f21d43cb51dd81da01f2417c14f00f91ca6351849f0a1a20bc41e87d1113a0c842e28728a3b7084c1a38320a3b30abc8ebc61105254756852868d0b7a1c02289c321239e144a8e9d1b50a4a177c25484a7043e086c01951d185aa0b4c8b051778df2186c8bb51cf8fa61f6441851cd8df21abc3098730a1ab4354413481990fa20628e5c0f900f947263ec87d2909b21a442651c7877215fa449c8930f921c8e37887230cae0c728e2d0d91109470e3148299051d470624f850aa37f01ec16051bd874a380a8ddc6fd0e2e19a419947f38fe646e644488368ffb22543fe51358aaa44d28dbc6a10bfe1c828dac5d70cf214928d9c3a50ae1454641d9150a36317cc05190d2a35f082418851ad89ae0bfa8b1c47d08bd427e37e909d0672427c16982d522c546ae3c891a98eb6017a84ec6fd0bba089c114909c8f8721d43e147c790661f1a8d3c49f098146962bd85b48ea71d4c39051a38bf21c828d0c85b0b99467e20384088e9b1d34443519d88ca18b2895c2cd22711d4e3798893112e1d4c3a68885105244ac2de8706a337054c85351418de60fdc2f79140a333088c2ef5197a2c2177a8cac83b111e45b48a851918de620ec8c89150a32708748975191904e1c843a9864b110a1c028c7c895104d4546379850f0a1a170c8a847278de21c9a8c6c3b92135462e3028726a313183c880483b8dde224c44b87530e9a221441491888ea31d4441d50af8dfa42ba88ec05f223a0c2a8c4c50f0a1a16f43278700a30f08a40b0914d86ce4532897c6fd059a44ba8bdc4df0981429e37e82cd06ce0cd2280c6fd214d13f62f8917b0e410af627e80790a010ae615e80730571461635b812d05fd460e35b82fe8813183c2ef44058812101401951818de21c0489b917f8de21a842ff87228aeb15542ba517d87fa4402385c68d0e1545ee89b8706a2f31cd4398517786da1cc28bac3730e6145ce2ad855f03c5215e3a988570b991c2638491718b9a221444a8856a2df441c12b82af03c545b63a8882ea2d71bc48b3870122d322143a98827112643128b3c3fb0c0a1bc4325864f0e42123c2855165911220a28b1c40d081600ca8b0c40307fe00ca8afc46508394576390848f891e20a28adc099070a043c019515986a6095a8abc27b057d45562c48572a2a7212c44c51518caa1c828a7c55d0abe00ca8a6c6fd059a0cea8a5c6a30e41452644687f790d21fda8a3c629228b221c444886290c34284430514387ee1bc48a0c8970e9a20a44498753110a1c04327850aa27f17e489ec6f10e4544ee066822306d60a4a89cc6b7025a0be289bd1211125212e43e884a90b321642e65135874a15d240dc84d10d2206a899c0f1057d44c62e6882d10d2216a897c3670665433e8678728a25b0554868512b8de6142c327870484cb16fc2e5862d04ca1112390c6f10e4144a6285841d224f209c44a87f0a24b053c1885123904e448644a88848f5f21a43d7511f8612017c88ec7c50eb7217c3ad410b85a219fc08582f8a2370dec1de5119808207ec0d481c4a22f03d40d240b3807a094c059511581b60672889c107020a19fa888c6110166023c11285de822700fc1688112823300fc08c509b8d6a426a887c4c5099219fa886c10f0a4212aa7e9c3cb07aa3f4a885c03f028e01f2884c55b0afa177a0e1c1a90385441e0fe81fb04ad3f267e483c9078e3f2a7e4cfd3079e3f2222dc45b07020eea882c1af0455426684c910307820efc228837b0869440e1ed83dd0869426622d9098a2031bf410e85dea1ff185487ec3fd0bbd43ee02881ff00f943e60818112a1ef07d418250f58206051c08950f3843243c620085de89ab1354267867ea1df0f742288490a1db18e424950eb80a60f8403e4fe59fca18947ee50e984a60b02873c25721cb00f4059479591061e523f2c8810fc9438e3a988850e111d3e0dc834b0e9d43861f5807c8f9b21bc43e87cc8feb040408b474f871e1a4405185530ad6210c3a787a90fea42cc2e5841ea1bf01c427f50dd892e137c25f50db82be058c01950d9912a1f220c2c18505fd435e85e854aa1ab225441a448f8e9a225a244c48900ea123a869c46307e610723e5c6f10f961f443a68751112e20bc39085c30a1d42ce2f990b2a1a31bc41b08607042a1c9c867d0b7064142b62a986930bda42b2866c4df0a95432e3bb88750ed5432635b867ea18f1bec2008524a18b1bc430283fb0e42195428550c38dee100438e86670a4943061f286e2a17f0b3433f50bda14220d285dc68f0be20d3438150b98dfa0b3419950b7912e42d644487caa167028c12050b1858a0c72857c2cd04460cca856c1b90ad542ae231854aa1531bc441388290ea61d3444288970e0216ec39050a7859a0cd242cc88910b1429637984990a15428e1bd83db0739428644a8892a13f149433e8338a13b149425384a90065426e2ad861703c2161284cc3810785425e1f983a5088516c60388077058116be2d7807b0b61) (ReplayFast.packedGroup 6 0x490e257921b901e20aa909c68709de1b028f9c7570f720aa28edc0e900f947561c78564a3a713a436051c1842a0c928d9c20b0b6d468624b87ff8ffe206425f5179842221728bac37b077d45be3a3874aa287138c360512987ee4292644c0371911444637d91d28a271bd428942658c120992886c6f32251206e2aa881a89fb1bbc27e47298dea1ca2874c6ef23a9438e028916ea16300f488841c38082070a84cc6a52365425e2f19142912b014c84c48898c02425a441c55524b1220637c917490fb1bf490d487b8dea42c243ac555242509ee028827a90e708248f948718de2438a435c6ab248521a637a91da90cf1bcc8e0485f8df245e2428c4c52219212607890e886431bd419045658aa615922b8c5550ae106f601c81bc837700e40dd439380760e4a1c8c03b07210e5601d8394815300dc05440a5806e0292053c037014d02ae01b80aa823f011c08f4123808e048a090c04702410476023811c8183011406040c3808a030a062c0450189074602481d083a701240e941cf8092073a1cbc03b072d06fe01c81be83ab01240ea43a980960ea21d5c04b07550e9e02583a6875b012c1d647258de21c922b9c5550ae52036444880c90832224420475d912a1d7241ec89510911e8e42f87a28f6f217c3db476d90be1db23f5c85f0fd51fa643a88508fbf21d43ef47a190ea1e823bbc8750eed1f6643a87e88f831f643e047ad8fb21eb240ec83d1039204e41e88128ff320f43fc4789907a1e2242ec869234121564348866908721f443d47bd90fa1ef2407c87d101d1f8e43e88428faf1f5c3f148538fae2152412c7d7104920263eb88088fdf1f5c3f748339066214a3eac8330fa91ee641987b88f4b20cc3d2479990661e623a4c8830e911f7644187dc8eff220c3bf474791021d1a3cec8810f39197e439865e8ebf21c432f475d90d6197a2e6c85d0b99017e3af805e8eaf1d7402f47558eae017a3a5c75500bd005e3a580168e931d2400b50cf86c2181c3788155042a433a3e9c7d30fb2227c89e51558bee15548aa4829911220a4288518b8de2462a18ec6f506390c9637a8324863f1bd418f43238dea0c8a380c6ef0e011c1e37787068a1f1bcc287450b8de6142a286c6f30a19144637985108acf154c2b345698aa615a22b5c5530ad51d3e2f9874ea4af014c92b52478aba491a91ac6f92469485e37c9216a42b156c90a51d984324762059c0f10165446e029911aa2b308748ac513b8c3a44ea933c6052295116e029845aa1eb00fc87a50f9807e43e20f1c05103c50efe02983be8787014c1e143bd80a60ef21ddc05307750f0602983c08e631be4398433b8dfa0cea292c6fb0a49430e29390c28e331bdc38c40b9807a02e205ac03d016906c62af81b0870f15741c34117807e045a067c04d019d16162ad85848feb00fc3fa40b7807a02da05dc03d0175045601f81148b07156c2c145818ab616022bfc55b0afd070602081c0839301040e441c5808207120e3c041038d0e6e021839a873f010c1cf439d80860e721d0c04307410cce37e8332866b1bf419a43378dfa0cda19cc6fd067142ee37790ba8e3b1bdc38e471b8dee1c6a38bc6f70e2d1c5637b8714804b010401251b58df646d28b9c05122e5428e02190a29cb708d41188e5a8e8f1d1c00b4095812a177a932c3bf0aba0e0c33f52638cfe044492d52618bb208a4113867f24bf128c2528032a4bb3f0c832854920d1496e2ec85d70136453a8fbd1f705ed49662ff8572a4af0e041de52558cca19b43715253809a014414852318ab6078491852518bda06e411d524f859a0d9c8c251c78d56183c2ad85a5238d49362af85d9038a0962925c3f308c61112241c2b509054906187924095f73e1c0b48e628ddb181c2ff8afa8dd71bac33086eca49305340d2524787be0f941c3524582860504373524389f6136a920c30d00f948fe35685ad061a1b92012c065004a071291ec60f08fa191a241c60f0906191a91dc6ad061e049417c52298c1e16ac2408640a3731f4c3ec92288f931bbc3e44887a372221a828c6ef20a148e634585e90e071bbc38152378ab648c291ac6a7242d1efe3df87ab90d21eaa919c3fb21491c163778704a163085485852318b4a1aa490a522f848e177a916c06b245701a40d251218b4a182c32150e3893e1432828c70311274484449504da09a4142400c869100141362b0904c90b710ec49047c9a1c61f22209c5eb0d26154c37a8215058a0c743e487cf112a21a441f885b0aca173420a8413199948a644f917ea44f00f402082af04320962912c23b2447210c43e87a88f9b1f3432f5221837235da90fc5611c4148760f38d9aa43709e4140833a9913017c64480aaa43301a403682b6a42f183439852158c161602413c827112a20d42a55127a24e1062422c8691089484e2ff8570900f0684403885f0f211d6643a875900bd11e623c91e5a3ca017a908c1f1223d483e88c82faa41b210c43e888aa417050403e427b84f6078a410c1a1104213da40fc81f0ee722043b95209909a20b28f9c14b23e521b6444886d0cbd481e9038a81068629e2903c347069a2c020cfc19f23f347e43bb4c898ec61d5a0d1c78f034531ae09b911e9857322461583a518d5481660383611599480e027805105fd4806349886f90fa21bc32f51ff89b6151a8fec78b0ecf)) (q (ReplayFast.packedGroup 6 0x11dc8f2880503de1ddc08e8f589d0700ec01c8ef69cff03947528e8b1d3e39fc1ea804703de4792740c04903d209a474180e51cfe47941ea83cf1d6939fe01d8e80818b39fc062939b03d21e743d287b10ef60a8c08e80d701ca3a42062cf0101ca031423b880387aa0f3c80d40c5900a200c3bb8767023a03147454e7f9dfe01247848f0d1e1639fc9cb8ef283cf03640f3539b83d207529c3c6b50b094df61fe847d0c1e156c9be86dd041a16d41f08a52a6fb064c307847d076219142ad820907fa117c9be8079270e1ae4188538788fa0ff4307845f0ab64df488193870e722fda9ccc3d51c114e5e06c803b07a2079e0f391e4a717069c0e943b188fa0ff430783b114a7064c22f43b188fa0ec4529873927154e562b08a56a7271e643ab538b87fa15b425c9175086a4e1e29d852c94bf1d5c41985a294a74e1c23e83fd0ada0ec425c9175086e10d435283a30c1e0d7c397873f0dee149c38885df0abe06340c1937d00f60f84322938914be4e2c8bf88991032294c9c88be50b16138c628539189be13a45dd4a539baa359c6a58df31b0212fc0b58561093e294a9c5cc050b162fca52fce111ad64e447048ddf1a9e15240b58a5ea70f11f41fe856d076212e48ba84370c1e4e4c9c3938b0dba09dc322539380e601c407883110dba19129c5c47d07fa15b41d884b922ea10dc30793870dba1914104938aa70f11f41fe856d076212e48ba84350c1e1cbc9c685d90e7e2cbc9c383e10c894e3638686d50e7d313e24f8497189d0ec62b6847d0c1e0ec49c68645041a0f842da5039a072152481a4b2b96562d3c34a8c6896571a1c3448b2aa5931a3c96453918d4245fc8a98874965f1bdc17682e509aa2cba9c6c72f271945d61ed9174a71f210c44c538d87624e1a9c5c249056d4e2612881c0a70f0b94176873f0dee15b4104847d07fa0c4403c8b2f076646049be84d4a70b0d144f25383a7060cfc1a089cea7072a041a589faa3031c3463ec39d08692cbe37b805324ca45d438684348763014c2b6847d07fa4dfc30787390e6e1b743228b2f18fa49041d88bcc98fb0ff423e807501e210dc2a09174965f15041af8b2f0bd22f12597cb2f0d164e0c3804b2f98fa2cbc3479180a707221485091b7179d4e061a789cea6ff010c01e8436a6fb15742a083bea6f71c9c85e854ea6f3045c3569112a6ef17c43835375843a4db49a453738dfa0b348645371829204629b7c21d066d4db63348338a6d744dc3835369859a4d4a9b3c2d506714d9626f84970965476e8ed8292a6c703bc05d536181ce02ea9afc60722794c3616682f89113118c8d888890ffa1fc28bdc4df092e45ec34a930ca6bb07cc8d4535ba6721c449ab53598d061c12948c3510d1a4a4299cc2cd06d24ce499d5357859a0da419a531d8bd64c729aac071057d4d4e1b28223067513d68d484f4a6a31a6c39244f5904613d29a7c8390a994d3634b86e2a6974984199534986a61c5a9a3c6a30e494d160f082fea68717bc38353418caa170c285533f913a223c39387250b764cf63258700a6771ac41b48730a673175419d52d389ba4b4a99bc1b90d26159a192c7250b8a195c1925335868621ea999c6070e4d4cc68c58b6aa65f1a34382532d86020be2995c6b11103186c4405329859e078a993c21904b54c9610c8292a64708642ef532183720b7298fc4990a194c761c7856aa6370fec3048448a6330cb433f5317891e143a98ac4050bbd4c4e38091370e494c464068896a61f171c285530d89664c2e4068816a613022401953078be21c0257bc60715ed4af634792bca60b181c56b52938bde4a4a854c68f215245428bcc60922f14c0e1a7868f0e094c063ae8884a35746ac0ce52ff80f64bf603b8506a2f7125c8bd52fb893e126462252f981de10da95bc497256d4bde0388506a5eb0b1419152f38c3a177a978c497095d4bbe10e8332a5db203c25952eb87ae07e48f2d1e508ed4ba634d868325b94b9e3a68700a5cb17a43458700a5c703cc970c08d21c94b5624c92d4a5bf054c19d52dda152142c2de85c30e0244dc39052d58d1a43a4854850b112e4b5296dc837106a1d3485087010b761c8296cd0a125af142c96ac5c30e414b4e2c386e2a5a3161c1d1857ea59f45b428652cda26e1c0a965c1ad03814b261a784b50e06204c44752c786f60eea939d28308c649cc44752c58bd6137c3488497071e12bc20c92c38fee2042960c6130d5e0f7c1f6857e8fcf1f9c3ee8392a57f459428552bd869e1c0a95dc68d25054ae61c887d700bd4ade27184bea56b0f7c1f086e2a5674264360883d907a21da436c86d112d4ac68b6875ea4870e3c92152af8d2e49ac1f686e6a55b1d3443c470987e61c22955c14f0a0d4aa610685b2a54f1a142c586c2a54b12fc40c882aa5471ee43ab52a183da1d6294fc14702294a761118332a537444c08a529981c24a5e3ab87b9054d4a562c591d58bd64752921d24322514a4e8918702a52317c4381528f83f207ac44150e9a2ca1d34874528d8e921da2945c11f25131dcc3a55287895e4a164098846a50717bc38052818a4e1c5293fd1230e0949f62318888a4f717bc9389279a2461c0293bc801105949d6277854aa4e71d442a55271893e49be1fb850a8e131bbc10a83490e1149b60fa911ea4d71a5c3725269841616ca92cc3fb0a15) (q (ReplayFast.packedGroup 6 0x151c1b88193031a149c9318c17013a1a842ff913d1136225c3fb90b518a646f46084a538b9e175c5294f0b80f619b495782eb23de4ad403a94650cca1c542e785d70cf2161c2d586e109b6294c2af81c506be1c7c19e85d90aa2151c1b88527057e096404e8c170d4217fc89e889b112e1fdc42690b518a64264608cc1118da31c42f583f322bd314e591887b15a5305e2ad8c95185e31bc64f8aed182e314c30286a30bc208541f98497071e3c2aa38c5ab0c8147be336866507d647ba95ac66d0cca4ad2a37c16302be453aa36c55f05d20c340e2946d055a2504920546d8b9e176412c8291007a039c920546b840a0712a34c0f32481519e03b81191a3151961a98b5aa8c7515c9dc5461855e190a860c1fd03c5354616382de98370d4c5ad8a1117ca175c33c8d5102a6055460d87110e6614946474c1b8cda173c3328715183630ae1ba8730983730ac336855b0aba199464e8c8f0a6e14ec29383c31836430462c838f1bdd30ae2ad8c2b1946323c29b853b18ea0e9461a4c2b8ab614f42a28543185535465f2866d0b9e2fa43998731031a3542a2fc10328bb022c8a7545b8ab6516603c80770b65515e03980f501de4932a2ac0730349514e41891c9063d51461fd850ea89f0fac31e944b81f2124226cc3e109b14696023944b1d251d6e3ad84f289b308048d244d389a6136433f544d8f1e0682a25c7f51d0d512607890e48af3127c2bc5447859a1ad417c544585a6089c1995443829243e29fac68527e9510607880f9086d4be607b92f8a7d713bc34d93eb0a9918de31b85dea87f03d4924540d871e50329e4c20d02964f229f7d3ef10ed504e91b9121287607f4a09543d8d2e4d22a1dc60b0b4a1902a1cc8770d8950de35682f8a5bb1a8c24f92dca86b45b444e9266a5274a4c93854338be24b369668720a863127ca14542f8aaa4262a16c7352675427633e85150a42427419d542ba2461442a14c7012246496286ad0d524e9509e34f84e90e024ab436051e983e647a2a12c6970e664a02959c5fb0aaa16449595423911a215431341a38eb2068aa10c6ad2831507e2cb86c0a83b022c19b50ff8ab643faa0dc5370a59506637e90bea82f42848db541583c60bda41ec165214d1ece06e82a1014a1d8c3d945718d8220f42b8541381f20adaa08d13d0b8a0c72a07c8451059107ea05841ea81b159420c940b8ff2211a860c3a107ce4302a04c2070391501e1f383a0a80b0e94933889b1002110aa01d259280345b44478706a7ff0c0426e86e6a7fb17e42f2846d0c4d4fee2c382990c514fe635a867ea7ef4c0c55448419082218a9fac5970ac94fce4208878a323054c8c853f18cde1ba29f7d0a10e414fb634783430e054fae85e8720a7d3052427f486190c2189a9f3c68d0e011b3636b86cd0cfd4f9613881cea7c70ff430e9322a7c31fbc3b853df8c2e0a3a9eed3cf0e954f6e2e98436a7b310ac2ef53d785a6089c19c53d5828a04529e9c28b26454f462b781d0a79f1dcc08e53cd806e037c3a553cb8bba10e29e4c6dd06214f1e3f7877c85471d5c3dc82a2a3d3012401c81a723d207443ce87930e9616640de53c580ee14129e1c0f909254f062188492a77f03cc24853bd80f601dc27f535580ee4d529ddc11d0022073a9dcc14b03494ede1f083c0a76b01d40d253b38ba610e29d8c14d0a0947a601c85930b1247a29d7c0f5057e4eb603b81a4a75703bc9244eff8bc63bfa9d4c3cd0eb14e9e07c849100f60afa9d2c6b50c2e07842c053a38bba095a9d0c4250bbd0bf60f88039008e04cc8d442f585fa19c417a539f897a047a9cec453019d4e6e086808b065a059a9cbc10d0cfd4e360d681c4a6fb12e427f5265811602d28f5c37b0739451e04080c3014e1d8c3b4502f85a200ca73fce7f0ed5407607f8159023e1ddc3c04723a1424364391501b8cf619b417d50198dea3f9c42e87cf11361c8a7f3c6530cb63ea689e8f59a16e0c72785c6f1227a226c44c885d101e193425a4f09811a03cc05a4f018406071277fd1470e013b0610281c09d6b1ab417b4ea58262079c07f876b1d471ddc08f4e9fa352017c3bc87ef023e004c1d34e9187aa152407184789d032c6c54c833f16c9326664c84df18bd31363038aea965f127c24b8c4c8af31a7c27484be87731d7443b43b38cae0c72062c19308fa183c062864526fa0ff422f83b30e721b54365857907720ff422f854123d622521dcc05304120ff42ef827707720b9426a9264876711f430780c50c8a4df41d9857985da0ba490a43b384121cbc1fe873f0dee177c13b83b3077301d41ed82b7049210da1d9c3fd0e5e1cfc1d9938d165d0ece1fe8895086a0ecc1ce40c587fa11f430786dd041a064c22f83e10b6a11f41fe860f0326117c39783b9076a15e42bd81830a760312402c0ff0239200e06b80d51f610ec60a3831083cf0214061410781c6036474a40c587fa183c9be86dd0e7e1bdc2ef847d08be0f848c0820d05d618ec1d8937f082210fc310839d086e02341b382e506e219fc2558107005a03f4115822d0162092c875812f018a3a0c4018f0b1d02079c4028fa09d030f541e7902e83cf20140f34e7f8eee04720f3ce951f5201140f3480581c611dc4028777023a3b02401ce831d02200c80e90191d463f9c1e8804501ae07bc8f948039d06039473f80451006) (ReplayFast.packedGroup 6 0x1b8a8afc2b50c8d42660db85930e2236ac034945718563c2e9b88d189bdb15741ce4dab80d201cc07980f92499357e8f783ed1855314e6298d549a8720cc3ab4cc78ab6157426383be98a715bc6b148bda45a22f2454c7630149229645288a900f90a461488a188c07180c2094c2b9c2a382c2a48d6c92bf10b44aec3e307350a462c987110ab60a442d78bf717de2ff42c48e208523164c388835305211f0e159820d0c850a4619e866d0b9e2d8c3e1829118563012148cb190ab62fdc19e86a10bfe25741af913d112e42d443d8acb055e156c5fb86a10b9e1764321864707d616d40398201040e096421880b50916022429d829112bd25762ad866d0b9e19ec4ae8c530c86191c1f585b5041a080417b4c5384a60abc56583611abe350c0b48cc692bb256c336867b1096515c0d2813f05f11f0e4ae87c31809257e5ec90cf1595257633685cf031a1cc23e1cb630ab62fdc350895b12be51bc5ec90cf159606340c591d88b2706dc332822d0e2a164c310873918a628646d582b303ca156c6b48dad0332066c1548bf712ba25645f787b523e61f0c2c683091c3208346e04deb8cda19ec8f84de7807e517a6d5c55f038a156c6d585b500f2305a6d5c5cf0bae15746d5839d073e0f8c21c82530c8936ae70c8df51b0615845f74c53909648b4a2b8a71834a01dc09f88618cda19ec2ad855f05f20bec1b881e28b27164c4304a6d8ab626565328a710b1229b2430c55b0b5e2fdc5f7899517f9164e3328715036e156c3998593007a01a403581a512aa22b44b48949129e269c2f0858910c1164e33287150e6606dc1a985929837051c08c49578ab6291452185891481252e2ad89f513e616244f8459587c603cc21784928b27156c2c98bf317f637ac60045939356156c2c98a15142e252c50945939356156c2c98bf512ae254c5f68c1b1c3216342c7822d1ad206640cd91f31b5a094c2ca8daa9837254c4ab89ab045a161c36d8de704aa094c6b48e0f1b0636b40cc819b0a9207bc8f98e07078a0f440798493085e37d22c9c9ab0ab6164c5ae8b5f129717842c48e190db621862fc8d691c1e152443091b68b2726ac62985928b33156c03380650b65164e33686651c32164c4d386e90b2b35a466881691a2a43d46a64593867a156c11682530b32251c4a58b1317d6164c2ca8d691b5a06640cd87590f6a0a844a8c361237221ea2ccc5890b32166c6b48c1b02a6156c4a8894d0332066c3ac87b521a20a846d64c1b8bae19e42ad852517aa05546a641b78ab62f9460d81b70e221ce45ef8be117c637ae2c48c531c31379e70c86dd1b5526ae42589aa9b5719b433289a70dd2314ea2d8c17823234524d5c66d0cca515c4d581a51823516c3744a5382f20be24d9c55d135f0f941ce49ad9ae615846dc49aba8ae49224d3cd6919a205a468a94431a9926562c48e189097518c0a5922a8e3f156c4d389ad0b1226ca0dbc84b04a61c7ca3286650e2a19b42ad81b724d64abc4d589950b6526ae4a289410cda173c33d86650b5a191c079807d248a0be20dbcb11128a094c12a89410b9e08b4a3181b70c86191c2d59468836f156c5f08bdf128624fc5f18589036e47bc4b7c0f3278106de2ad8e210dc24aa41e2896f1aae35c46d48dab01c606dc09c89a58eb251324b7c9a51aca35fc6f38e0501c225ba4d2c0e51ada37b46c38e1512df0d840db813911774a8c150484b8e3e25042e7855b117601d403c807b256a47bc9269471057e2f7c5f08be30b12212c08c8d1690972f7c2ad8be10b1217842ff86a10532173c2eb85d907ce10dc5c6896f052e117c0e58ba11106119442588650c5525be336867b04fa063c17f48bb8e3e5194336867b11762694901896e934b25042ad8073249a0ad49348bdf17c22f8c561858906c237aa4b7c8bb0e3e25042ec867b0ab6157c4b788e9132a078c75a49958cda49ac38f867b04023ad2474c14f00fa0824474496f928219b433292410dcd22f6336866528c6492437348bb8e3e19b433d88bd2406250445d48bd8b9e176412c9119051d22ee336855b055a0abc920926924d51c7e33685d90ab6157c3328a5312de1c7ca3381c504b20abc93486e5128a51b238fc96f0e3e294ca32833d0b9e175c2ad855d18a6064c29d8541061a22ec1df924d08be03e445e924092df1c7c52986650e2a173c2eb855b0aba00f41b88c53032615041df845f01e610c405a80212481240609582fa8e3f0dc438f48e9840a096238fc55b14a615741de835f28ca199438a871f067a19b42e786790dee06440c9818d18a60c344ca830f24aa136c95485470a4e046447482530c8e23ae079848a91d3161c2af81c50cda19e42ec867b0ab6199412c944f056a26944759263135624044748c1112dd23ae2ad89af120a23ac4b88c118bfe104a4cac18d0326064452994650cca1c5419e86790cf6156c785811909fe305c08885370a5610c445d88bd24b522ee4d588bb11d230444ca4c53832219b433d855b0abe519c6294f0b8cda19ec2ad855f00ee053c629c1e305f5305e0c6819114a651943328715067a175c33c867b0ab6157408c811109fe14dc295839d086e4dfc057914f117b26bc45e88eb132e304635090ce94a70d7ca3286650e2a1c7c19e866d0b9e19e433d86f700ce01bc03c92af256a47bc1758f0b0dc6190427c811914a6)))) (q (q (ReplayFast.packedGroup 6 0x1cc03b81a519f503162ad884b018911be6e885491ba903162ec81b70cca1c74a5085cf0ab6157c63f94bb018a438c8839389295a19140768089072f10c405a40c58bb206dc33287172942031463f8d55297e17640db86650e3a52840628d6b03da0124a5d803d18fe18842e7822d0c8a35941048251056a0f5c6a994c7034e35842b081bd0f261e6c3ca879d10a61f5c0e985a30ade358c0298d61007252f403e83df1ace2f7c27884ef0eaa11bc1cb54bd828e33ea062d4bb0cca06dc38b85d90e3a528463f85cf0ab6157ca5e94c30c8a082412882b521c60314a5a54758ab651d44fb54c78aba33da9c9c1f303da35ba0dfd393037d531601d80391af547fe1eb83d31be103161d887350cda19e433d855b0aba5304a4a831124ca053c0a0852705fe03141de91fea9871764a5f54c19a0e05ac67c54bd8bb206dc3328717294231fca5e94bf8c7e180c12b54bd836e377c2ec94a118fe173c3228209297a05ac68b90f51a9d52f65089125295152ee0db85d90c060972a5cc417191152de06d80e3199952d65098a190ab6162c50a4a27944e162c51254a18296069407a80ef04b531fe33281b70e2e1c7433685d90cf65284301825704ba082407882bf18fe051c3a1811506e6040c08082ff04fa065267bc433073d31fe2ae94950622053c0a08c7908660e6a63cc66d0cf2136c6858d1719ee34246888cfd097a158463f8c7b0b2231e2620cc41188d52ce01d8d08a963527c68354af8332518aa56c5cf0ab6157c0f182e9264952ae0108061016952a670485491c21529e2b08bde9887014c2ec855b0aba0f741df896f04ba096c020820501f223a4621807ca94319940db87170ab61574a5083c3294b150c3a154a38112033aa50c665036e1c5c2a28742a93f05bc6594d9b9a1a0f5c1ea8e10936326c46d781e91b3526c60fb81ed1b111c7e0718d111a2e3404a4f81390e3e18943da89b10eb1331e1ef8cc6a93f038c68b8d010c4a0aa2a4ecd110a923432a4dc7f7083952665368e20a92f01cc0388310a92b01e403d8310a927136ca48c7f51a2931fe2ad8c771902165c63f49a581c22692a47c59117d5515e0349456a91b051408c548b98be16246315489823e207c27954878b122fda5a6c55b17762ed42c58bb6968f2d1c5a18589169952160818116a8bf43e40318de694db517c53654838ac22d0aa40ca0714160e3c509547f8ece03029e7d3cf0f1551dea3b8be0a8f30f8c6f654778b162f7a64fc55b109708342da80790621180e2af946a8827104c64a8597193d104e2c58591192d06de209884b036e156c5ef8be10b1651da209c84b036e1ae41a9833d0cda173c2eb855b0b0e16bca3c85b507d60f9ca3d87110c8e094c157843708261cc41af8bdf16222f845ad8b8d0c062b0aa3ecdbd1b72105c66044138ab62f7c5888be116b62fa45c68ac30bfe0d84209547b8bae10d45ef8b8d17660e3c6fa5479840208343368add8cf647da45ec0270169212e0db86b90ab622f456e83e910964bf42da547593e6162c4f854738ac23582a2fc55b28be51b62c88a14a8cb446480d544d8262047a425cadd26e2212c678c7111a31212e2af88bd15ba0fa40db86b90a0e01dc0e282bd0972053c0a1812f26e2212c33287151c3237042ae839d1d06175c2ad822d03f233c421d82531ad25134a32847d077a51b41e9947128c636b2a38c04b008e34aaa36c1f91bde369402583cd28c703848f94cf19b561764249848b0c7e10fc12c80b5011602246b48dad1a9a34c467880e11d492b7645e81b70d722b7403c807b07d60c44a314de9804e045256ec8bd036e1ae42ad8add09de37a4a3985b49bd313bc70894651bd218fc70a4de98b9e51c256ec8bd1b5606dca36947309d251d4a3b8c4128ce51dc35f807700da15741ce85cf0bb2519415986430e2237046fa8dad21f608141758d991b0637a4147856104ce2b72a3bce190e223882a3ac077023222f40db86b90ab616bc31c8d18a8e701dc08c8d10a8e3190c3888e0e9483290c2c58a40a8db15741ce86b90ab6157c0e285b528da37cc6c08e110ac22ed2a36c55b0d7216d4274946d0e22269c188814128ce3104710546d89d2156c35c85b51c321afc6e08c410622310e0a094669883156c621858b1881212e45e8dab036e1ae42ad884b2492069403c8077027e05142da89a70e22519c70784e909de310c62094698b16345aa33c66d0cf2156c2ae84db08a20ef245ec1b70d72156c45e884b245a515c92481a500f201dc2da9463a8c61c444d354639c32383c35f8dc0934f388470a86bf1b8922f60db86b9117a269ca3186b90ab616bca328e20a8c7173c2ad86410c8e0acc1f685b4934f22f40db86b90b9e156c38891b91c3251943228253134e518c50a5465a89a156c5fa858b17d9518e2c58a12a8bf156c535858b14c551362ad85910b2e2faa8f8c66d0cf6156c2af81e306e60be28dcc55b07da16d403b820d0402141484cc4cb2035357e3978742917b30ac38885939ad20a4670385491c1d06de0db85930e220a4484c88bd2372357c8f853c18646172c28849018cda19ec48051f18b261c4484c8291237247c4332866d1e161b9a95ac55f040e0712951d21b096548ae236838f1be147c68f8802300c6045468c51f1841a442c68c51bd893e14328dcc2910cda164c38886651e16) (ReplayFast.packedGroup 6 0x199460d86e892af516c08c48a5a90605ac2374025836e199438e8717018a1ce423989570a4e22942ec8db718f20094057914e914b17646db85cf04ae09740788433015e453c033806500a2018c9c982bf022a22941b58166914b03c4a608b4d1149255e2ae839f08e619940db8717018a1ce43368ea51b2e255c08b86030dd2331c68549578bb236dc12e945d022e530468b89571a12284c1c78a069d4b17646db855b0dba516c08a92b518f2095c5ca945d24d253041f589e713ea27bc4f5922b13e1365e336855f0cca365c30181c522321ba403d8077213213fa6cbc5d90ab6157c12b825d01e202d493280891b2e441c13d8ea5032e045c5ca82ef0329365e07880b5011249942e785d9293e045ca608b950dbe082415f829705d6345c6cb84891a1233f4a4e93949b2f156c21f8d970ade2852a4fc0f124ca3a9608b94c113c9365e69c8d2119c2365c25e80d51d49520e6a585491a9151d66ef816b1a9d5176a55945ca79f11045d05393809a018414b82be988715246df4b4d84a217646db86790cf62e5436e8c4300a20bbc5a64b95972a340a621c9ab04a22e54a59822d1096345c6848cff1a0633f42b08049034e082436f81bd057e06fc3c9879504c21e743aa93d101c6342c6218d0c9707035467649ab878a25bc5a144738cca06dc38b80c50e7211cc2ec8db7135511ce33281b70bb21c742ae8b8304ba11cc67b8d6088e72e0c0db86650e2e17646db80c50e72095c12e80f108e64e4c60d8cfaa72735ac6a985611aba356416d8b1288e7354c01c8d5d0d72156c36e92690db6516c10590eb1ab20f141f58d671ac60b6c0f88d650276012c185c30b162e2c443e2847323514bf695a8d6a97072e0c67d521d8c4a35928ffc7f51a39316e2c88c5a9b3719b433d82ff24063506094925a9a4f19b433d817f02f20bfa64cc55b17de523c5f64c218b1230825a6c111229d2d0e8ff8df7079e3822425d393243a361238fc63b0b5d06fe09c8d10818b031442592fd037e1c7c6cd8b43169a5324a5a8daf1a9e038464c8d330fea345a64cc13701fe324e9e7819c969b06dc2ae86650e3a0e7411694c129a61fd464c816b1bbe37246938c9307a6011c4b78621169932666a78d451a3634ec1e98047169a1884312896f1a91324e6ef8da31a4e37448ff8625008e2d325c1c55f29052d0e6cd867b0bb206dc38f83390aba199438e81bf073a4bf442580c504a251d4a6094d316864dc46ef8d411aee37246ea85610d7e2e0c0aa8c930a6e326463d5475836e03146cd825125fa5324a6782b314da53346ef4d9b836e31e62ec825d2986096a5a3cd4102d2331238fc1b70bb22d1c38f825d0406096a38fc5d9036e2d1c0f2807700e601942ae86650e3a06fc1ce92fd109636dc38b85cf045a022c9328de7229e10c4084850718f2080c3228d0d1b36527438f4c798bb2156c2ae825705661d0c63c83bf0a7e0ef25a3c665036e1c742ec867b168e0084011806128ea49942938167031a0cca5a3c1b70bb2157ca65949f01e22d1aa4fc1b7018a532c332871d25fa212ca3a8de71a0e49942188de71212345c1eb8d0ca8eb06dc2ec855f168d36de020803d04b906fe97e884b018a19940db871d0bb2157c033806f00ea01e403d83c529a2532c0df8b4704a2379c4848ddf1b6e2e54a3a41bfa99608b4a4f8ddf1b6e07e409b94d704a2022c9328de71aee453c219843129662e540848dc91ba2349c2b080e3008e06faa6bd0f92961527ea65890921f2527a484c22d04a249946f38cfd086610c4a598d171a06343468481f105b6158409b80e3121206faa65c5d92995535603c8de8a9a306dc42594d1298201e408c4b43a9a653042ae816f02d632dc6a7825119ee34dc6a2937105b615846a586bf1685534e6db816b1a79534603d92fd018a5324a67c1b725fa52d42af8ddf038a53366c282db13c9532e2af93b4a99352d46e152fd8cca06dc38b85d90ab616bc31d92b504ad2d365a681f51b4605ac69d4b4d826e4bf40b58da3169a372297ec1371a7635145a6c03b28c5212e0db884b25fa17645a694bf29860974078924919f5530e2af8f00a5fb06dc4258b4d0bb2157c12b92fd038952fe0a48506a76b071412b4b4d969a33ec9d6c07927692d369b8884b8aba212c1cf855d0cca06dc38e884b073a01ec2ec855f08662d1e0e2825c9097031433281b70e2e212c5a693ad168e359aa5ec0f5297705140d24b478abe2d1c9d68d591aba0b6c67d8d53290731fc0e253ad8b9e1764a2b93af034a1d0c1558377027e47c4871c181052d2d1e5a390e328ae4eb2871cb470e8652342ec855f038a097407881a5027e47c48714b478ab616bc6ac8b471ad5438e2ad85af1a062d1c8718d6a968f156c35f8b46969b212c0628665036e1c5c2ad855f0c760acc15a82af03c62d34871c1a5027e406a5cacd0705b633f25a6c55f1ab2359c6b08d6b0d7e07146ae8d591aa60b6ca41484b818a19940db87170e3a173c2ec855b045a096c4258c7f295a35646b38d611aae04ec01d8b9507a207d43108b4d0c8a35942da80e507c247cc0258d62969b18e42188d6b0d7e2d325cacd591ace156c2d78d6b21c61afc2188b4d969a2e541c78beea95b0514a50c0ef0349438e2ad85af1ab2359c6ab8d6b1aca189435f8bfc98ff01dc08c484b8bb206dc12b855f038a)) (q (ReplayFast.packedGroup 6 0xb029a2c6b52689502630b81dd036250242c0558d8132022c21c558b84b65384992558980e2033aac3c0f905810e161c284aaab0b19f41968524ab07480c01955818bce08faabfc43d0872010c8b0557d81d60b02abdc2af22754afe8a5849f257e225aabcd16d0a1d55de04580b8aaeb078435a93a505ee161c18086c2a7f7185c14793fb0b0155ce11081db036155c62f4868b0acd55be0ef81b0aadb08342dc556b84224942ab4c5eb0aa606e4108834b10ae1e9c85951c38c2e4e940f085872385559e3088219055e0a3c88c8256a173087485c5565a1364e94a0ec3e10775462620391889e030974780825a811b02e4046941ca37708748dd5563869a084414e90bb24a21eb44485561a7da471499a4c5b8b2e316aa68c13129a14d2e37e934a800b0f2c00254cf878e533a9c9c1ed27253a4609c8e90a4c31bf4930510d87ee4432aa5c07121f11f7e1ec87dea5e31a34978419f81fe067a9fcd17327f1548634d9520a7bb03fc9ee54058c0a50127f3c5c11fcd490e3489242a3db013c8f64a6781b2299a121c0dd0485529e1e994a6a9f70804a7d539f826a4e7aa4fc0d9293d24260758908a28f034c8a353d183da4f429c2c33f27094e061a69380a54f1a74953551f81e2552a7b5c3e11ed5536e0a694daa85f100ca8f53f58bc24fd29c4c601285d4dd61a99374a51f080c9c4480381b2200a083c0e5020d220e350928e90eb1a84441485f8d4221d213dc1fd04f52146306885e90930dfc42847b184122122153c0d7054e51fc3d8546581125192aafc14521f12d360758b4ca34b01148d254a381ce528a963c3db258d446e1ed911aaabb0da485c555b855e4c9aaacd1c911221c12aabc1550a1d55561b49234a85b1834a1655538e7250f2aa8d1cf0645553e247913caa9b0fb428351ada13607848d6482f841220baaa5c20304a20b02a88c0f301753a7e1ee84510781160e3598582800b012c25e8e9f000a000ca88554980f601d415f5547808e04d43ac553983da15840d381bc812b03ac0678b4d01293dae2bd83bc9ed3187422f47df83f20e4609d8758801300ec3ef875900120e427b3c0f12a493d96a9c8f691eca0f447b583c71ece131c15e554581ee0692aa1c0f308624992a9ccf691eca0f4c7b783d12a723daaa9dc1492a16045297bc5d504ad47ae3db87909ed347ac7b383cd1ede0f247b483cb1ed60f14a9d8f7121da1b6c97b554181ee4922a9dd1eb1ece0f24a9d8f68aa7f03b406749578416255aa9ec099012e177aa9dc42d1ed954160799504aa731b6c7b851eb878a47aaa9bc37b12bd54d622b953381da122aa98c60f21f947b609f91ecaa5f0fcc20c5145a28a18b273fc3dd07790a560f380ff1cfd0a3614a85d5051954b644f8726aa570d1c5015529911a21142b555278cd20be2a92c08b21c94ace35284e32565548e2f193ecaa431a0c966551f815e547610f809aaa37182c2bf551982ee1492a8bd0a124cd206e1d2858b1035208e8d4882309ed4e5e1688110821f043c9cb551581025452a2ac07728a9545606980a6aa27092c2ef4015802a06f2a74c37929d154463bc811eaa1f069c0e7550da74202d2a85c023003605241f4807caa130f7c03e4a67810a299a9eec03701c604c49ee46cf8d9e1b6488955078a3214aaa82c42f01694f7602393dc872f03cc1cb5503a7521dac0f35501829a141aa7fc3ab0fde1df408f54fd829a51729fcc02d03c60b449fc54fb8aee078c30885b6a9f3009c87254f78a3214b2a7ac3e1077d53ce21980b48a07053c37083ed0a0553c607790e487370dec1ed839aa9df10bc24554ed87ca13faa75c083014d53a61e483a6833f04c40cf811ea9cf1f1c3bd54e58102034c06152358e6e48d2a71c3df0775538604480e701690bb617682e50cfd537e10390eaa9bb083418854db87d21412a6cc08b21cd4ea602593a8a9af0064010807ca9a701c403a8506a9a3011c8d554cf80960de495c50ed87d643b2a66c20d0b695326046808f0bbd52d61f481432967132c27f43e787ce0e72a55c2710181070e0fd81c294cf11040614a05940a27c41a18a66a94f0de42b783a8a93f020420b80a8a8cb039c872545d807a03bc03e444f889e11642ef428587d2124a13cc279050a177a9dac0f3084a023c05b4243846602a211cc2390b7e090a92bc3e10af6495a9cac7570f8e0c129c9c049079a15bc3ab935d8f4a074a915c0790229441e03a8073073a00c40e250e1807204d402383d926b9437e388873ea133052408a4ea580ea437a002c7eb235200141d34e2f8876122a5a6c09304f2033a5a3c3db08ba4b1a4abc0f921c1242613e81e30052033a185c03b07a246a20dbc08501810316717816b1c6d00960db8025004e03141854901968e05bc0b58cb688e7095c12e80f101690c2e2ec855f18f202d403980f12769031601284730cca06dc38b80c50e721c744ab890106161b7436f8603121126ae25e8d329213176412e84330862345c684949d294e33f2185c10900461ae42ec8db70ab631e421980b1086252cca328257172a242436d945b24d2082c87581bf078a51c46818d0d19fa07c41854909935624246834901804e19b42ec855f0cca2d3412b91190c06071495a807b00ee1ba448084fe969b530463c843301622d344f249578cca06dc38b80c50e72255c9b88d978cda) (q (ReplayFast.packedGroup 6 0x1af45ad84bf2c2a2a4416689451282206c508849916220d2ca16869b17be17b40dc874f171a566cb2d923317424b7c5f185f925e14b7e1fe9615059a598c38995f925be1432b2dc687105a20ac422880f0f7a159c25986bf05c5566e19a9445290a596aa16c4bf0d7a2d6c58896151522206c5f4942d0a7e179c5d09233105a2114acd8bdeaccb17e48a553efaa7a059a987c6f30e42226498788968d7b206c24c86f314222c440aa83410d7a143232dc3450426179c32d481b90362f7cb359665178617e434d859727de450a1dcc687092e0ee2b32d66517d14bc69788720acd714dc5e856698ab616bc71052238bc20a7499b922324a157ce35a95f2accf1ad488956658a7a2f42b2bd25f09b5206e5ef965710362f42b31c60f08fa57dcb30d0a30869206e40d8be2acbf1adc889481b8a6e2f0c40d853b1741206e27184970c0a499c40d889917c2597630586b52c89596e0e381b906963bd2a16cbe317d250b45ad565797c6595c5f4475d8d3e1d72b2cc2c50d363ea61b08607042a3ea2b2bc4bf2cab1cd490b44a189424dcab29c6070e411d76343849709c61d744d452f18b2e178434d86871136226497888451086159c16c86c2a7eb21bc415850aa43712cc90d850aa5e3165c2a9869b0de21a1c44d8899108a210c9fa886ea50b0e3c8ea928525e1594641695e787f6579a25fc4bf17cd1f3624c8687058a05541a086bd0a22172c2e387cd0645591e8fc8120ac4b175412d4a0388c2111225fc4bf0d0e591c5018bc3092e138caf7821d2c9e5892501c6872ca2125c271965314062c0cb279302aca71a1cb29964913de0d0c91c8a56aca7138c24b86872c9d5946b238bc2ac9f4bb444556478a6e12fab12c7010e0a17c453e834f13a957463028720a65b1554ae852b38b164cda2bac5ff0ae943a619a94851e4d205e2e283228c1b0d849af44bf897e2f44b128be8897f12fc5f344c1a15e51140f144bf8d62591c1b484c10a7214d45e192b31742125c271860d142212fc5f09645111643a225fc69f074a12fc40b874d21d34c0c58844c1ac9e591c1b482cd0d621a1c5e88bc3093243a4271869f102e21e426086c502364cb2b27c53f14222f445d0923322da2c44b26c88f2605591e29e9646ac9708541914c958b2e3252959c6b925661d148e646bd858a1a1c415883122da203c3de91c909660b7c19186bd0b921d7ab24c3490e09591e3438b5b17ce2f445088155069249fc98f56458d3e138c24b8819108612fc9689142aab30d0caac5643a2464c7a959c68717c62f0c5f092b3174159062f0885c921307f44844b2396462c82817c2cf205d58fe834906f0d7e411a591cb3d08ca2c8a511d5771cf51e4e511838f14ad0b2e3fa84da859314c483341bb85960b243a38793037558f61b89566ac77501c1d083e30c8158e607793b8ac6f05949a956358a4e1c72987c86f22ca4c3aac1c60f08fa191232fc6f10cbd38be1b382cd080257bc0b285270452089c292853b0cde129c2548e2f2b0558ceb168354ac63226493355f788fa57dcada56298c0e58a2b17ca5d25ca295ab16c6fb0c2243cab15cefd0e223beaa08cf111e0e1c44787465f9fce197c43791c9113250427f3c5c91fcd58a63028ad2aab3556443d56278c224662b12c69b25a9588e3089322ac430f94283561f83fa0adab0ec6f90c3643cab0dd2792465144e0aa8512ac3321ec57852178d620dd490b55f5abea0cea717c06f008600f40348e2f26fd56d623e95b4ac2f11f41fe8436ac2b0d4c85c56138e5e0652b08d53d2b8d583ea699248a1ab119c86a9232ab8b55341f695c4a53b0db494e560d8c2615fa1dcc69f0772450ab05c025264558261f283a0ac0f118c4139128a487126492152aba92a4aaab02c061006556ee24b95baac0706a412c5601880210e2affc5550c020fec42e55fd8256129408855fb8cda0b341b3914d02c2480c0ae914eabf31adc93055f7a8ca117a05cd4c9017157d610e835c8cb7196c19155f38c2a15fa9fdc68d0dde125cade41dd83ba4fea19bc35d066d57c62b08392a7e3199c9f855ef82ca4532af6c22306d60cdaaf5c6a90afd57a633486710dd11ede3db87788e1317bc3048708abcf182442e53f58d8212b49fa55e580a2014c2c255e38bba09623d1c1cf0f461de2af0c07b03c5577e01d84b4abbb0874aae55bd8aaa56f2889d113022d55ce1679572abb71194a9755d986e24d12aebc5ed0ac9575625795d390261d7aae8c60110ad450e3439142ab2f1a1cacb55cf8c3a101c2ef55cd8116059a9e0d18f21b24f02ae5c4171e79450e34f9142ab93038c0cf55c7821e059aae2c0770b71570e3ea877a908317ec2cb85e1071e11949fa88410c4d57068218c1b1e4d56fea708194ab7b1a9443755bb89c612caadcc5dd04b956de020803d04bd56d61fe84388cb7196c42e52158d664852ad9c0a30be608faad8c07700e20adaad7c5f310b9103e10482b686fb0df420755ad893256ae1fd8510a33b17ec8ce55a98852177aad3c4992b49390e0b78e42ab4b0fdc28855a3a99202d2ad0c3532325567e07880baab3b174c21a559b8b2e4cda857c365215d397672e8fae9f0300bc08b4e5d9cba05a47c0559980be202423a55978d3e138c362559580a60edc019559383fe078aac8c0f32a4955f60e1828f052e080cabe558f8416) (ReplayFast.packedGroup 6 0xd3cb94497b855e476432380bd1405127602094de89371a7494a41b58d2e50820b8c97d12f600ca050d28d0185027eb8b888f0f1205cc04f80a102e2222c407888d108a1a342f7838f2dde4c7496484b703e60f640da849b093a04e48b7573d8d6e0b3c33f573b925224b403e550980a65422acdc5dd2b35575634895d4ae731d0c9405737a92e4ee2b9ac2cd26d2061c9a2536d91321ef4162833f0d2606e41704f598c0e3d6293bc353043a4db438e444987f65adc93b8448ae671a3c93d57318b8a44f2ad2c885231e5692ad5c49f2b555cbe1ee83beae5b0a6414651358d4a44d232fc4970d46197a97ac15525e95cae14e919cac83154cb2051718aa617a48b892388f931f24191442181e643b220dc4210b7a106a828c55b0b693d66828972b0ca23d62b95d13d0c964142b94c5e30e055c9e1a385f104261f4444781550e061944191541d8b0a16041c0941cae4b081c0e0572385a6089c19d5721a99202cab8fc7bd05c55a16850918f093e5a148a551358c0244d2b8ec6a12599102e2058386ae371a8c96657198d2a0b829b3c117290a4d9ab8bc5ef25794706850913e9953022c01947d38cba19541b087d32381321eb698ca909be321ab8ac40109555c4e2cb858b17e956e629e8bb0a38b56e421b4869868e21a48e292388ae31a7c1d286010ae1474e34f91d2a2f3154c8bc552f8bd654bc8ea569b8d3a5a6ab88c0451d755c3e1199462ae075c0c8ea570d8c82190c07c848aae17177421a5709a4662eb2b83d0310ac23fca95bc69f256d587e075827d2c3d5c161d1960cad1b244c472889311591676b46889a8ae3162c2b843058b3a0c12b81d20d257559860b290c6aba30ff4066847d2cc23da2ab8c19b02e116762ce81f12ae1201e403847aa5b3463c96c448fa466123cae856d389de12fa8bcc5ed22f1507eb6991b6955f18143038aae883f0e3c2f586650cc6588c157821907e24e8c12d81b3013a107c98e4adf8bf2181c56f538f8d361af49c7941eae034e94574515182aa4542a97d40b2a5d5bfe10e825a87671c9c39285c507655bf610a95e6901b203441b44af892e12bab7dc499071e12d2b7cd2f70c8d41368268ff8895f137c25756f789320e3c894882b101e12d28a4c5e1071e452495d56d3ada6225a893c5e1071e0fdc894846d224d5bd635192d4ade717e439356f18b124e223d9c46727ce221c866459b8b361eca8a4d1492bb5590eb2193e6addf47549068702addb137c81d56eb86ea4732b74c5e327cd5b8621b8530ab4f569c89192baaa9f505c44248938c0e08541b0834911265922a45c4cb0579319eaa7887098c30fecb704c5d98ba319c2c58c6098b7316ca4552c588c60fcc9624d439a861682b73c6bd2dcb11b486b56e387be0efa361d29703ea07dc36152798bde1954325927924dd45068a0933f0e4a45b432a926eadc3181495f56df8bf24afa886c5f301464432b6ec46321995b6e35686e8adb31a5425956d788ce178c2a588870e015b5639b9216ada71d3497256d18d361c82951d23309324a8ab67c52d08695b36014802d02cd5b2e066845ea7771ddc3d093baad93020406056c784a63d9a28dc67f021e146c0b356c58d2e1c52b61c0f105815b0643c880d2b754ac63799271093e4ac2b5fc63529915af6012953ca4e713a493956bba6a619ec8e89626ad7311f43078640a5e7088c97956b7893e4962b5acde928915aceab8920d25c95ac60aa9450ad5f0fdc42e56ad86862c72959c5ed2565589e37e9626ac931a34b2455f187a657c2879c6fb21e5573e37d95cea1e31bec878567f8d4659fa98ec691263915d63508574ac171bdcb0555fb8bb257ea8eac69123a955be167956ea66f17b499b51bb86a646ea0d6c1ad28d54bb634492ecad570fdc20e50cba19603029f9c5ed0b164cdc9f992a6ad5317aca9756a786822c72b52c3e909155836357960c8b9320ac418886f2392172419156a382aa4c7a433d16510cd5a6eb4d92e48fe71fcc2a5552f871e54bab50c07109154a562c5929527e6484ab4dc58b2d3554be231952ead3f20dc2a5569da3920c8ab4dd2ad24255a6658b8aa9053a29e2b4bc215063946762f2919ca1c7060c87154618c225182b4ac60f08bd5a4e233862cad2311b42f2862ca5af181496b568f8df6156c30b90f2a62b183c98a5489826a5222235c46b08855a3637a8607042a2172b3ac6f50426179c42e541f8d0a507a604c46708da302258fc46d163d562e37b967494ff0864ac549d9ad1a29fc1a089d8ad1b0cfc1a289f4ad17286c0aa8bdaad131874992568789d2152a147c2190c220abc14756858b861442b41c59127115a06233854aacff181489e567b8c0e59ea122c2450bbd59f60b68e54acf7181456d55d58aa60e3caea56798696084414e95b2acef0d24508566387fa598ab3ac61d2c1508f6108829d047959ce1a082deace31bf419c867b2a6159beaca8584ab771a1cadd566d8bc61c02b35d3b308760f8c248565b8bf2181461855af809e01340ca559b808600f421d52d187e6189c968844283bb08840ee52e7a5ce21e2a16c3eb09154bc6a42811705aa0cd296bc3f32b5d4a56343929490370a7478846bd8d36468a25fc6bd16b60d9c40d84990d0e12fc5e184e30d3e12cc405918f214248cc5d0854525ae2fa296fc607128b21c4247914a897f))))) (q (q (q (ReplayFast.packedGroup 6 0x36c2911c66d0cca00949278025244630029b9cc010abe071c01292230cda1994927c7410dc9488e39e921d8ab62fcc5fd85892cd1480e336867b050209f417b417982f245ca8eec55f049e476e10181c082f3173c2ec837110c205e414951958cda19ec3df51799ad648746ab515d8372361a3dfc2f702f60bea16ec2c50d26084c0dc92510f7e0b728aacd830ac237d2895c02506b1448e2c6911ea07b1b9c1f692689aa335f470085611bdd2d3e2e785d923b645ca5a5c66d0ab619942d782010dce0fb42d94b45a9a62b1e1f4849092f718444bd49a38422488a4d0c3eb20a120a65a78b450b162d2a260c5d50c85048e091924f06ce44ac0ff882909820c4240dc4c1249e048c1b3912b03fe0c42260c8b50d6e0b341b392032256493c096814f103605840ae84c09053048c9278367225607fc0e586b7059a14dc09689a102a60c440a785430a8220a44d18ac7236e234444c8897092a45942868bd9161e5b4c9764ac797ee2f545d2869b091d268e2a18b2b13462f745d696d3254520a65df8bbb176e2ec45cd869b0bfe1c8446883fb112e12544144a7787ee0fec5c249a38a863012494c68d1775234626d83a30ae923161f491dc8aeb46dc8a9857490370d9c8958147029e22d492781ff0d6e0b34901812d06762684afe822909811e2625f8be489831adc0ef95952cad048e16683670a6e22d4afd881b2c2a08748a681530dfa48ec08c84c1067a23442a1852d118a048c5f38bd116221a3c5f387052b4e3d244428b8d0e82463ca9895ad1741048e1b3853711a2206cb0a821d229a054c46284c1067a048c5078a1b09321434891932e82470b341b38537025a44ac40d9615043a45340a9852d24760464260833d060212e44948bdb161e1a3c9818f491d92222c44786df0dba1ef43c48f411e8e354417195711346048a494c2cd06ce14dc096912b116a57ec468881b2c2a08748a68153118a05740b086fd0d6e130419e9203249e1264286916d111e227435b932f236e2fe40ef95951252595a462ca0b177a2ec458591952605206e92786b7059a0d9c90188b52bf640f434b9373094657e48a68161094a00cc0ef81db02a648ec08c912b09820cf4468853710361c4439c86f1118a15048aa48c585720c0453b8541118929de8ae917914ee2fd45eb8ac7177145e65458a95158e2a3a8aed5f514ee15045444a77853a3c3a40dd24f0d6e0b341b39203116a57ec81e869726e6128cafc914d02c2129401981df03b6054c24a86fd2476046489581c309820cf446886f10602072c29b96c50a56206ca989155118a457453b8ba321d22a228aeca8f21d22f4a53bc6f107f64964416916d14ee22748bc91b7152945565848b1516162c4c53c8aa9161e48cc2aa965094ef20ac407882d109a2fac5da88750d2a161c25984dd0dc523165628abb14ee2af456095ad0d2206e44624ac78d42123a40dd03d06ce0b3429b86b72406493c0e588b52bf6234491d81190d2e4dccafc914d09460584252803303b6077c0a9915d0572455454a881b158d45568aa91b6a63f2b0414e8a8ea2ab1a8444d8897109a45948aa8bb5263e2f4a8aec367059a14dc35b9203249e22d4afd88d1207a1a5cafc9373229a054c2518161094a00cc0ef8bf50bfe1a848ae8bd7263e2ee2b28c2110bda5942afac541174d40f61ae84c08db33f8c84885492115130645a86b7059a0d9c901912b025a429c897934b0982199c36c84da91a3150c45a95fb06ce44ac16686b72406493c46896150d2e57e49a59373229a128c25281610066076c0ef95f50e221b7439c82b92d3e2b3c5fd8c0117e60a742c4903cad3f23441b396150a862a6aafad24f06ce0b3491d88d1023258540e1854317e62c7454d90e983723bf2468c8d10a86301a468c54311a1268e870877893434d4cb9181e2930757d419a44c182ba058445a924f06ce44ac0ff832f044e565426049298db2443a468c3670a6e2c745ee8bbf0d1e23443828885231e1504b8448d1867a0d3485c8a9a918b5c7c41548b5859a0d9c29b809f0a8622d44d1812d268a266c35085ff12522684857833d118a13f446b48c58a6e22d445c8929013e150c9138741130522d6494812d06ce0b3404f93450a8643a446288cf11a21a842a188d125aa22d2874c98312520d9c04f90af2e82062c2a1874123b20d724c1c9292e8214dc0bb806b007a14b4b4f8e7a925323c41b39615013e42bc46a803f00825d1cb1548a3897e260a04fc367249e44ac0ff806b06220d9c87490b9067a585410e801d249e44ac0ff81e32e82054c29b86fd127224a445688f112c625244518035013e17a449092bd110a43fc8c79451124943a61b3924f225607fc8b986b721d21a5cba29372a1d322b41b388f111aa0d2c166835d283643a2ba2c03f11e223544728069081e00740ff81e300825d144aa829d2e933bccba3c1b912915d162d2860b099e15faba0c06906ce44ac166812d26a64ee403480190a825d02a1cc69b0d0e5b4c96c9438ae875b4c3625741819e0652864d02f21914ba624f92e8ae7f16ac2d6807cad3f3f8c0b48f4921f23e72af5d69f22ca1d34937864f2505537e033806309fd458e3078053009a0ff48b1541d87e65012964c6052da14a5630986af2bc94a361fd92be889b183c2268640a2df185c0f0941d2c15280e2d295ea92fb) (ReplayFast.packedGroup 6 0x2fcc9f6813f05c65c9454d829f0c72457458e42e38ab62fec34e8bf30d0a05ec0128a9b0bda0a7c2e78daf0c860b8c26e86c110fe21142b3823112fd0b8e2408e10827f156c5f993ed053e173c171813f01ea03e46b5864114a652a45f4413f85c6156c5f993ed02f6009454d8665027e1594529c17b143a50fc6b58a5312ff38643888dde827f0b8c2ad8bf327da0a7c4bf863f17d252a46b581a5277204fca59497f85c6156c5f993ed02f6009454d86650acb1c5c8ee8b4a89035b4c5df42e38ab6082c2da89a10e3e01e41f68be9222e30aa0bdc55b0aca0c045f98c0717f617a434582e3067a05ec6028a490e0505ee171833d180e2fcc2f4896912da350c2b2817b053e173c187973f0dba2c7415886471b56120485d8a9a85630a6415a82b115362b3c0dc933704224892171c969180e25b45f98d430aca0a7c6b78603061e5cfc58e82e3056a25fa171c565163a180c6038bf30602176412b8a9b05c642ea6b7cc0717e61a2c2f4855b17f615941808c0525ce4a9a6a1cc0712d257ec5b3817b2d5a0d646ef4c53980e5ab45b34a758b9e191436e864694d333146e484171ba1292695692a6945b32e46ab82331aa526f62af855d00d258124d6c2691aa925d610081e28b1b34dc69d8233196d15964b4858d0aca25d4afd835892eb2fcc4d68c068acb1634a5985650fea2e5458e4565a96605ec14f833d06ba094c3fa8b1d0bae157468b863d0aca29d44ba8a2d07ce10da4baca690bd21a3cb778a488acb175c5f98c070bd21a2c95e888d108a15941c4843717325bbc5df490f87da4142179c66d0cf60bec09f922d034a01d403982f290cb01d403990508b5b07c40fa8d708b1b0a7c2c694c3256a173c39f86428b1b19b4332858d256a1ba2179cdeb232a0bcc5a7458d8b1a37ac0bd829f0b9e175c2af84dd0b5a1914a59928f0286243c4d984f9086e21922d6c0411bd619b42e7855f0cca16ac2d697250db6457c323807d0f7f4914a59458d853e23843df858c91c319b433286e90c721b9a2c6c29f02f64bf435c866d0cca4ad46e186e5026e18fc6d7896b12ce07d4070957085bb07d407082a882f719b4332858705ba59443748bf311c225d42c6817a8f7f01041f48deb0cda19ec07b814d00fa07ec3df417b8ab62fec1f4866d0cf6446417b82fb244205ec629458d8cda161c33286e907d20a7c372863f0c4219ec2ad855f038a071c88c81e5045a0bec9108bfb12d6259c2c689bd026e518c6d3856f1b1126f66c5856f1b7526b62ec8257163a25fe8698a9a92eb25d4336858705ba1994b2886e92a8223824bac29f0cda19942c382dd2ca21b94470863f17e61ba435c855b136653144d6947303f204dc4ba80e117f625ac89149759ae215846d248e197e6594414f866d0cca161c16e86e90d7237ac2e786452966050c6b79221121e26cc470490f8abe010410191e3038123862e78587053e19146f586210bae156c2af8d4303fa078c15782b1240601f47b4890f26fe26f4470897f037225d42318d7e9a8726b42c38b43296619b433d82f702f6350a910c55b0aba13341df4d6f8cda161c16e86652ca21ba42e7829f0c8a52cc5f986b9180e18842ad855f00f60f1427c83e507be488413d817b298626b46a1c1f9298a51cc09b8d6f00924e4c6bf8d7d01c615bc6a153938ac2069c6f88def01c64e4a6b7cd6f0ac2364a910c5cf0b0e0a7c322866d0bae19ec2ad855f05ee072c0f192031ed2156c972888d109a2fec5e7913517590b762ad8bf305ba4fb2869c34d24410b765f98587053e173c16e8645180e17643018b1d090248e485d833d04ae2a6a240c29f12da25a45f48b1d0c0617a418085d9111a1fdc1718a9b1b560964920809d090212145d690d317310b8e44587bd0d160d340dc82e2aca32fcc2ad93ed97f6162c60242dd92d22fcc104829f180e0b7415791730bd22c7456795fb16ce5ab49f6855b17f6221486c888b0cf60b1443d835f230a2f3c9fd8bbe85bb0a641808bf3163a2a6c1a682dd2bf62d9a8f7c5cf0c8247bc07c9240a96719b433d855b0abe0be413d901aa8e751cc6a9537388de3572553d337154d488e09b819b223d294e19e94752886345a14fc29f1802294c3a08743004a180c36e8bf324462a6c5a5cb1d03723612529c29f1802488c7108be90ab616bc95486e12bf20fac9dc8c2a853f19b433d855b0cca294c2d7945b053e1b9c5a583ed29660bea942cd871b6208cc66a486597e6301c5df8bcf17321a2c94247e3840245ca14fc55b14a616bc36d93730d72161c600855f0e820094b928bf317f625ac4b38a9b163a17842fb81b9266e35cc6b88d810fc604ec14f81f510ca447c1ea862682eb19b433c867b0ce619940bd817524c557e62ad95ad80ea01cc2d955a78aba0f9a9b9c55b14a616bc3368665041649a403a83ed05821b9c0128740a43b17dc3458efe94a73004336866514a61b9490e4a538e86300435c8a532447156c5f9858917f5294e9118c0114a633cc9b98d6b2b4e36bcad695f5959e0a7454d55ad8b9e17641b88292ab4f19b433d82b901ea0b041b881d705ed4dce0228dc326e636140f8803901aa04dcab8d5a717e5294e6e193731b0a07c401c92232ae236bc5298d6b026e03845f9896b2b4f2efc88f83c5071a37b46fb4a538cda19ec0bf8a52aae3480c15c524f8c4a)) (q (ReplayFast.packedGroup 6 0x365e6cb8d089b134dc468445999be234242a493711be50ec613582a682b7056c6fc85992bf1056e0ad8d61076237bc2788537057a37ccb698df509e214646a28d090fea34a425e8a3d187e05a42a49195199237c46bdc4310a610ec62788d09077e331c03d83e11be637dc35f83b11b71289e1f494be82b7166427885090ab6157429d818102ee060c0be8537078633a46a28de51a5237bc04280ff144e372418c815b0f021e0c3bb876d273e299c6f994db1be1289e33c85d72a32437c6fc45998a7a13c62cc84f125ce37e439992028b3313c42ad86b91bf216642d7873525cd16666fc86b909e237dc2cc8df31b121afc6dc92bd0c0635eca6281f3144e36945368df51a121d14afa91951ac136963978de51a12188431f95f51b4a3584070813928c64a5c116823304d63324a328ce8944f34246fb85991be61afc6dc84f11bf21cbc35c85cf1be2289c3228d6f84120ec2513cd090d7e36e40a3803f082615246b081a502ee52b403a807300c203d407493ce8b3313c46fc872f0d7219b49738851272629b2278c4f11bf1104e2ad841289e3166435c87430b321ae42788df5144e35bc6fc855f004a5c946bd86b90ab61c7c3888da51b9208c44e74a279bea3a448ca8a26aca304048a74e918b321ae46b7c73f1bf1289eb288d6089e313c46fa46278ab6289a278c5990d7234242eb84f1297e14b484c807507d20094295802721ca10da278cdf70b321ae468485d71be6362435f8df91b724af40a386031af653140f984f11ade189c21b873f004a37a2278c5992da61884297802509e259446b081392d5a12e42a3843f1d225a7ab56c1390eb6034406d80bb199113c631084f12ca235842a4969f9be218fca888da52e1e33222cccdf91bea1664afc87390a5957e639f92039bea009468487111b9228648ca8d6102ee5a7c6a2816d1991189e01f855b0aba121423e84310a8e0ef49019467009e04040c3925a8b3316643a18df88b3337e42cc813f0ab6284450a8a13142e17fc8db85e10b12226c6fb88552bf2516c36d8627034a37cc2a48d60aca3342401f814502ee06940c0818300ea01cc03080ef01ea4f3e5a78d9a8b3334242cc8c1b0cda199437486e525ce4e4e6fa8d0928861c442958d451b9259440b58d60a5cf14b46fa45998b3237e2901c66d0cf2151c6c9c18f09b516662cc85cf0bae156c36d86dd1be636e409d93931be20f549738da524d20f849d68def1ac215246c98ce908be4f3a6c9cdf101c6364c68492032d9e351488f816b03e237248ee8d7aa5cf37c42ad855d03ea0394b568ce92d9e447c02580471bde4b9c69456cf8bae157c01b94c519925c94a7080252d9d5ab66f880e503ea011488f92b529894e4e09d945b2bf21664684803f0ab60fac8778957272612442d98def1b4a115c103804b079633a4a6280d7223d595e31c85aeaca35ab46845195804a3424b288cc9232a595c6a256ef88625442b28c16f2ca15ab62eb814525f20692b4fc0ef21ca009c9ea565782d6594697e8dc89bd337a487256059ac257d60a29544ab1f01dc87c5571809a480aa94c1b31b15535e2ad855d2e5d51ce218852aa7e71fd469444f389e65b4c27b4d93809201146c94ca98abe157401e8ca89b2733a46c993ed83fa09f48b940a5810603740525399846e27329c9c55b03ca07e40fa8df71b4a18f41f585b2a6ff09641aa52fd8e2237e2973c45d09ae0f0a95ec049008e364c1778d28a55b04cc14a52a784aa5192922c20b0c7616ca91fcbd303722a3a895d12b06a948b66e18d8505b6377a912c0d501c2338a910c949266e23524d0c201134147be31d91ee9dff17dc77f51df8bae510421b94d7016540f6336855b0cca40f43724a7194e201442e785d906d6477c538c67b14e1480e01f855f0aba02440818032a3df57e4ac751e38f1606728edcd211a6615bc69551b98b125aca8cacde700c254928aec68b24f5448eafa8c009b3b36746b14e038dbe1cfa6f5cdeb07b20f5c7024deba73238426d5c55d12bd369e0a591169b3b35542b78d6a96972d2c7104d8b8bd21a2ca9492e49b130f4c1ec8df2877f156c2ae83bf0a660ef26b7c5cf0bae121ca2086449a87158467e4b4b9b3a15bc7014a71853e4d4a4b6c2092b0d1efe0b78cd2871738846fc85611b0d0ac6a398d6a853f05740b0914e82f7063419c413f82f60a7c33685cf027e1ce44b689690562190c8f7926a856305ec0128a9b12d225b42af813f053e199439c923f0382173c2d582b10c8e0e2c92080f325090e2e2e7829f02f604fc39c82b10c8e16ac6f680251536259c4b5896912da2fcc2af8665247e070435c866d0dce1efc0a191ed163a5cfc0dc80d1090e35ec6b98d5317320e2c2d68c6a8f7f0a7c0bd8665027e1ce491f886085630a7c09f85ab0b0e2fcc0bd8025153617b44b4896d0cca1ce438b833d0cda2c74158973f24821efa529c3ed090121fe3fa94b28d8733ec34ec16919f1159610689a08903082c82843038abe476a179d3b914e10b8e6bf8cbb082e35ea09fc17b004a157c602855b17e64fb409f82e32e4a2fec34e86851536259c4b5829f0c4212045f48565193e2c740dc933727e635fc6b88d81108a0c0c072854907aa21fc3618d5304c21f8c179497f9aae08c46ae4565827e30142ad8bf327da46e4171448182f600942af8c050ab6) (q (ReplayFast.packedGroup 6 0x4fb415f822d1a7209848f448259a1a33e4220818b19ad104e660810102720c0469e805f1012209442984129b93531c0ad4413820204e40ad8dab0ab63334665847b088218843128cb1197e03ac10482c127da0afc2798413045a009465e8261074a47a42cf8d8b194111d6660810102720c040ad8dab0aba37b41cf8079086652dc69e875500be1d8c4048475199a35246ddc16929d534f601c80371bed33066ca82ef28e1310e0688b83296e0224a79499382b6428c080815b1be236ac70480e3295204e46f58e010096264c66980370f02068a4c9c15b298e37c2411c15b1be2157469e8c43104633dc669482382b637c469e8c430cda199437481011b9236ac6f5855d073e428c2198ccf199a330435f854901c6208c3fa8cb29047332c0258ccf0cda19e426d8cb5097a264c4114d3d9a7a07dc0fc81f31b3e530c6b94d3d9b8607d40f88daf29863612621cc43020237240ad8df11b5637ac69e87810202036c01b815b2146426470047818202056c0b48d170f02353a69ec10102b637e46dd81691a061e0469e4dbb82b637c46d58df91886040406d80371b9237ac8518dbb2133012c0d14df99886040406d80370cda19943748dc902b6157484c8d111bda0e7c8518079082237f487c93a91a961d940b48df8a1331afc5f24d499a1a43e46a44c438202056c6f88dab2952310ca4e4dfba146056a621c10101b600dc6e4815b1be236ac2ae8ded073e428c03c841121f2520c0418169014e1d9462193a91bfa15246fd4c439bea07e46214e918ab63a448284fd383ee07bc0fa8d850c06370a748c8e10b6537e60539515010633bcab88d4a9afb180c4258d7d097a0bbc68f4df79976180c6604df583f207cc6de86031afd37c668a8df1023137ce02796509be334240ad4defa3d60a826f2c0e101b632fa6cac04b009236523c1c7831bfd372609c8dbf826e36fa6d2c1e522e6212a5c1c0e31705365e6a78e091a6626acae442898cda19ec2ad855f03c60a2417c49ab9c2226ac7004d898c7e1d12674c67b0cda0be2654c7110e8904060ad8ca90201163e07f94888203163c0ad855d19ba0f9c08043db8ab64912080d4791ad633a46a981f3007235941eb8cfb1366359c0808d5701ca0f6caa391fe87b755c469a87651ad2157467b839f197210440418242820333ec6b2804d0086157c2ae8d8901be32e40448033020252cc67d804d0aba157c0218d651b12037c65c80890066040468e89b31ace4fb4075866d0cf2156c104910b07b6358c6ce84db097a2f1a6c4cce927da33ec6aa80491ad635941eb8d5303e600e46c487570f4a35546b581f3214636749c54d899366359c09a91fe9a8b10441cf4d29a7da19b433d82fe99d335ac3018d5928f219b433289b31ace1ba435f94c30b9e45e43228bfc9467104c5f24a318b9e156c2d784810c8d22ce32094988b1f056c2c78ce9116526f604082a69167156c21f911b1ac61104518458f8b1e056c45989bd2146358a4dec15b28f215740ad83e7017a173c2eb855b137a0514851845f1c0228dc51a85891472445c32249bda146342a459c58f017a056c021866d0b9e175c2ad8665074626f451895a728f2117c70489b3146e28d445985890b1628e451d86e90c8a4eb44394a2f8ab628ba1c8c3cb072128c6a3c8d64945f18f493449bd8746163c05e85cf0bae118422f89bd02b626cc1d1855d14620f9c5174a319ace0e8c33686791a3a136c25e8a30945f156c51b8a350cda19946b58d9d0b1628ec17786e8937b056c694858f02ee056c1d185d70b9e02f4230845f1166010c92d89bd0cda02f433c8665116619ec021867302fa498a4dec3a30cda19e42ae89b30202136c518839f145e28cc20884df228e333a3c1ce0f097a34c22c7c15b0f0626f42c794c71ad1163e02280bd0cda173c2eb855d0cca32e401b86c301a626cc6b48d671b56428c60d8fd31aca117c6b1839f07ce35643748441082235ac09d86bf0b1d26f63c1815b1a8a26f46f6807529753506710924f1c1526f60ad80bd0bae176404d80430cda19e433d86730cca35040889263137a358603181a49a8302f4021804f1a8135160ad8d2981de0694684c0791bd933a60ad8ca98aba4eb41ce4109809e0424654478382ee1e0c67d458f8ab630e461b85890b1e4792664c7110a59292e388852e8f07056c3c0c103245637b2278c66d0cf2013c02984da877f0134984415b9a12156c2ae84f10a12056c6fa85191a8a0efc6b08145149614ec0c0817d078633a46948def010a03fc0ac87810f061ddc3b6939f14ce37cc6f883e909fd292e29b84f0877f34249f98d891be604e42788df50a3235140ad85090a6e365c1df8def097a292c80e854900fe020c6f883971991365e6c48df302b6365c1ee8def097a28326cbc3c51b1237cc2788df50a3235142ad855d1be215246d2853b07860fba2ccc63f2785056e6fa859902b613c4684866d0cca14646a28d97213257d46b08169199210c4079929f0dce43b43744d9789e214646a285991a12009c1cb8cc902d258122cccd090b3235840a294a109e2365c28c8d450bae332421b816d1b924bf42984db984b20d726cbc5991ac213c42eb86792a3116666fa815b09e214646a285991be234246c48df307aa365c9f98da5827203fc6d284f3103e51326d2c55b0aba12e425e94f51bdd) (ReplayFast.packedGroup 6 0x5cec353854306ee22042a292350e662504498892512aa258c3d9c5e30f65266e399932a932711b480048a387fa124243ece371dc605a47684357826e3c5a164c9692656256c43e8b83145e228c39a92270592264c4b142c980d601bc28389632da60d5c90382c893275b4c913803d0086585c61b803d0086264c9f38885111e463c3a8854b08c210dc21e83f10a2e42944cd969b133130de00f85432ac92e0e4aa8a2f097e01b403785b9145e01ac037850709de25242cb803f1e8529369d289be945f01ac034806d00de5cea43ec87d12d127061a98824932717a42f888d893231a0ca13487d80da01ac35882cd06da4da40c3831105f1215e2a988570f4e4942429d0af1225213e39c96c490974e940f086e105e9209610c8db68fdb0144027867d0cde0bfa3cdc051009a17742e982968f2f037411995390f361e5c3eb87652be2003c05447a386f2017c3f7937d074d00562b080152be11e7e6f781a08e7b057416a9352882704c464943bfa3f20672140c6f723cd06263c48a3e80af092497040558bd6503200bc0cf002e347402b80d102020e242eb81891a5a036466c94e128ca10d40d2814500a9062606780171a3a015c0c4843126c609ee0128530831334c400bc0d105e6005a05fc25306b90156031867b007a19e401280af0a5a453c0af8110802f015c06786790cf6062414080cf031234d407f8057077e033c69a8057007a03442af805b19ba035c0428d57251e1e046a98055002e014ca6b83dd0f460dca02ac55f00b6156c13d8194802f04040678d6306f235ac02a8059007635546ce81a7002e1d243f7879f294e02fc0e84189819e06246b2841300ad062606780d901ca33746ab81891a51104eaa18d68877f009c1cb8d688503359406c80e519ba355c02d8111183652ca02dc03d0abe15741df40578502015c06e80d319c6033c0c08d5680af52cc14080d3019e034402b93ed2772337202bd4b3104a1e04209837329ae0a0406980cf00ae016c02c80d102021cf44258d671aaa36746b18379097a0eaca7f87ed00224d72425c84b1a4e33d2425c2090b9e176431f90e3057d1cf614080d3019e19b433d8d1d0e7a33621b9c66d0cf20dcc26d48258502037406980df019e35946768da927da19b433d873d82fe0bfa209c2810826037c0678d6501ba50fc6d4441381a249241f4828101ba034c06780d119ba355c22b84910c7e35b21b9c3dd28cd0a0665980cf1972051406881a4819f016c08080db01aa104c06794b719621e049f68cd3197a0a0466583790ade0dcc65a818b196e03fc39e882507564f1ca2648258502332c25c84bd199e0fa49f4473d819e036c6594373819e036c06a818f1961033e0678b83031e033c2098b8327da19b433d819305fd033e2af8413251e0354080866d0ab619943c080cf19e6337c2b087d519d6212c4128cef06e6014413d873d05de1ba467288530d7e30dc1d2812d18f51cf60cb8cd71bce06521b9c0d5019e20943ea8ceb0202104c3c08cf30abe4a3c66f856100b60164068866d0ab61994670856f10a60dcc656859f0dc6213c31f879512da08b4a9c43738412173c2ec86b919ea18fc4b682bf004a0a5c1b9873c90a733bc679866d0ab619943748ce50d7e32b2412c0d5019e1f54675810108261e04679855f251e337c2b0803d01a2156c1f494b5104a33842b789c10f45212e01e80cf0abe104c94780d519be1f5442587f519ad212e21f80d519d60404209878119e61584336867919b2212c1f48cef09b612f4636819b1499212e06a8cd90202104c3c08cf30ac203442ad884b19de519c25e8c77132215bc67081fd296601f40a38cd690970354080841300b203444128ce1294e15bc3f687a52715209602887a28fab114441147a3905e52ca140c4531045033e0c5804d007a02248a7841327da1e042af928f00aa034433d828108ae033c130887d0faa208c09480fd0202175c33c855b1a36347c6908d2b23b60e5c0d3837927a22d7c29287a30f3d208e2ad855d1cfd1f562098089050200f43c08d331be6345a3d1c1010076156c0d385610e92055c648478187d628ba140c08901a20a0422b80ce86330de41d342818abe104c9478089009a00f48a793ed00b2098418c877b05021e9469c950f1a6d0c6607e805702390a06209828104c2022405993ed0abe4a3c02c877b0faa1e943c083191af2543c6c847819b1e543c6bb431986320d8a23dc7a30239104e07080e3244a37946d48089072e36b21cfc55b2cad056e31c84908203056c4d9815b0aba0f9c080839f082607cc411860319f9104e68b8101873e208c0ad8df11b5604042ae8cf70c06051c851884b21f20bbc209847b2952334c3c08d9688f7180c42582ef00b207cc6fa8cbb1afa347c69b854902d2067a209ce1103e636021cfc82302b637c46d58deb020215741cf8e05082633dc0a38ccf21f2352c9ee87f51a5d104e688839f82b637c46d581011886040420985491046056c6f88dab1bd637ec660813906021574a4e8cf7028e0e7c6a48d3d199a104423ac7550ec636ea209c15b0aba35140ad8df11b5604046218df102b636ac6f58823132637ec23a8cc1020204e41808dc91a7a104c3aa805f0ec620246dd847b1a1643d46a3447b9b56209430181471bda352487c807500f611ec2208d3719b618843128d3b0582)))) (q (q (ReplayFast.packedGroup 6 0xfe47f6834b11590fe619e83f8813f239c01a81bb12aa0064034806d057e0104adb915911e20cf4489887b2392227cb794035813e258c2b98035007e00f402085eb046208d471945eb929200d447881b9117e232a2b9c03511e208b400c803f00824864ba44567807e010416d8efc8a3b00fc78e4415858a3ea21fcc22d003200f40208043243223c44a485ed0372215c7f68ff31cae3fbc1f88711082a216a01ac03507f223b446a43f991ce0fe4478895b058a1a6c7d4834111590fe601a809f12c60fd634b88b4806b027c01a89628377027c4b1403591aa00d41a9833d0375073628e81668377244c47888e7058a3ea434d895a806b23541a9891300de1bdc46a884f0e72112c19e803d0082010c46b82590982161c01a9617117100d647383610c0e0854391883f003a01b400c81e30bd600d4350882512e647544c5403591ce0d84303821520321c8c41f803526be3ea444d8651058a213447b88a1120e242c1fc83f50ace15cc0e681ba91af239c10a836100de1bdc42787390896009419e8607007a010c12388d70c1e585c2ef85eb07e2406246bc8e7042a0d8430388b90bd6406446b8fa9058a23dc1f988f891af1a844a745eb803a01b400c81e311ce235c1628fa90d4220942f5897291af23dc2f589069173239c1b0860711721c9c44b9165216a21ec47d88f9246623fa225c60b0b4a448491b8a032876091c884844b08465c3245ac7390e2d0d3616d8f28813f239c46b834d11b6027cab188b5121a2664b7a88d8916b236c1a685e30bf20a7445a89172cda223442a862d08c200f402188fc813f0d342f185f911b60a7445a89172cda223442a862d08c200f4021809f11fe23f62008436813f23ec46b80192dea027c47e48db869a188446b88db11a924661a188dc922f1a343458988921b23ecab1898891b70064034803d008201b410e82bf04b122d649088ad11e20d344738a2f257622343d5967911b628bc45a88d5043a24c4af796f51271239e00c88e491b70064472834d0bc6236c1b0890c91b7239c48c92bb110a436446d48dd86c22372473c34d0bc6245c1b0956111ed235e46b834d0bc60064473891906c2558447d491d843a4532486d56111e123b66db821d1225237e3058a0291bb08547ac434d945e25541a688d691b7244c46788f091af0064b46434d91ae2214850834c91af4b944a4434d91e222d401e80431996252449896172dea248449c838f069a04048c488d4919f0d8499a4825a46e26fa246d1372cd90d361c788ce859304b417a401991e200644a488d503720b244b18825145e12340348041008601bc490838f200a1ce44a0849313262552164c8d505920d3491c888d110a211485092210b0e4e948db894e904b123446b884f1049235e0dc803f008222b4874834b0e223bd2412c069007a010c03788a3087900661648069007e00f400d8019003a01040378219244e25544a4882512423c0412c833d0532235c4b186f71382009445c88ad1226059c9f1893912822494248815508ce3b5a46bc5e10bf200f40219239111a21543168461086e0ff4200892522d624e2412d22712aa28bc01f8043071e235c4b188251e661c4479b48d7945e5c0c2c38589274a253a467d0bb241a42b237fc299227512b635485a50dc5123651788dd119e0b24246895b007a010c46b941f111a221442290a10d7a4b242568587274a27144bc961712e60e3c856890a895b0b24246895b0d36235c44290a10e4a0d7c4458843111a211446e8683283e154c467822d0dfe1bc4aeb86c1095a21bc161957511b5237616488d7110a42848db895b0592235c44290a1149a161c964888b108626244df8977228646344c748d7891a233c2f8895b0d061c0c19e90af11d9233e46a922712aa0864164848d12b617e42f18db7067a5482429c5e3259912364ad82c90d36258c429848d0de201ac034806d00de23c4b9d892111aa22e44e08939115a1f34489485392c6252447881b9045a214c189833f06aa232e01f80411de9214e4a488f10372214c45fc03f008258aa45cc03d00861004293843a891b233c037848d00d601b4034973a891b12344658687117201b4037848d119600fc02188bf11fe26643a7838f11ae489c4ce85b91e6922fe164869b0de244a4415880f117e241c3e6891d2b76236645a898e917f44a4415880f0d0e5bea45cc8bf2dee22e2465c9c3133e1a44b7b448d891a01ac034806f082200fc01e804100861e2428388d91386232c486838f0e9e38ec46e85190432489c5fe882504b23b54249846d0e22445c0b48fdc91b300fc01e80432da6237c7a28f311c7e1c441c780a3104a236246fc03f008622fc1c78f30891b1044034806f131a086491380252b9e123446f498d807e010c4c6838f1e65263601f803d11b222fc0518e4091bf00fc01e80431c82572c79948cf999a0b244e5898d0f125b4cb7389c9244e233c46f4ccd80d601bc4e5898d082200f428396d30a6239da467c0a3119d23b685d8703068e23b2665c92524ce24c265ec3f7257d32de023928a938f00f40218e7d20fe105c84648db938e236c48581b92d6532c68558cada17a4b22649c655234526764ce85971331228e451843a9923154c9004c77926250c449c4c43893e500a5c1c5e30e0d0b261648b8312d130dea29850c970701ac034806d00de) (ReplayFast.packedGroup 6 0x14dc49b81ab0a7e24ba2b5c1ab125e106c49b856b12c214fe29f89670d424b54493453f928e33f441f918f0a7e248c91989268ad75b142b4c73312ce46dc44c880f1a22249a20dc1ab0a6e24ba0d5c93f128e00e40d5891f0ad2254c693896107ea1ce420d931d124d106e4a3891f0ad2254c37b803b020200dc41f88470ffa1fe493e841b1246118430786472c765c8473845698ad2502c69041ab8356349c4b0884f2d8a254c399856912ce505c41f41ab807200ec0d58d8b12c106ae01c803b0a4e24dc493849f09be1a440d58811101621148c7856b0b7a142a690c0370076348267ec039007617a467e4d0b8bfe452a3c3c6a70dcd1e1601c8d0a82e700dc0aa87850f0e05ca688cd110d2a23ba2b4c5e10ad134a69c4915324cd349e01c803b1b1515a601c803b0b1215a2690c46d0835347ea0590ac9a37197419147878f0e126440795de8f0b1944327803702aa05cc9e087849a231264aef4d0d8f5608e2685c80f0f7a577c32e82e099fb1a2c2b5423d806e00e411e4cf982660474a7390f699ef038420946018d4a0e9430083fb093e1ffc2214b4f826a3b2200cc019169d33d600c8df2918b00644624a71803229c214fc019053d05d600c817499e70064b9f4cef80325422676c0192191339600c96ba99c7006498a4ce1803259ba66fc019205d336e00c90da99b30064afd4cd780325652667c01923d9255e00c8956999b0064a374ccb8032366a474c01911d131de00c909c98cf00649a54a4d8032497a517c01924c1280e00c924c9397006493149c98032456a4e3c019248121ce00c8872938b00648e849c3803244424e0c019213d101600c8404937f00648b0499f8032453a4cec01921f5266600c90ea80670064019407d803201f24c9c60712b5263e11a82311c49263673682331ffd262e00c867705aa0b4c10e9314931349fc286497d8c0a1a8c39090bd2db925e630d861303c525de00c83e923950476099811c882703fc209401583e600521c8c04b072125ce6a1810092d31ad48b749638dde45c22b8c6850ae1256e3518c6692ab1bccb7e494f8d1a586a489c60f12251b3e4d986ce8bdb11942f649498dfa4bca4a0c3eb1d2124e62af973c92631a3c4be47d38c0e1f4a483c695120d0c661e38318924b034cb64492185a257f232dc6f50cb5245e2e9966a92270ff4afb490d84425022235c5fb08d5242e37892d6920f0b14b3942df8d2a0b7a47fc68f2ab11f3637987cc91fb1bccaf34005826a001247dc6b52359010601d94ce80131794aed4007882e00243b280a7000e003c02048f984a23d9a47bc41710491db63b68351069e29e2478cbe5097e2eca476c69526c9239e34b871c91cb198433384da91b7105c7e748d988823a6a46bc139026e1b1246ad129281e4752465d6e9226e599245fc2af28c922e6b5c923d041611f430783fd2b6a10d40788389020245f4b1382b6916b47ec27948ad803240bc8c247eb8032042c8cb4475806e11d23b6d38113c90e9e3b687eb0186003c1d348a1879e00ec07181370ea9227e01b80d30e951b3e0a483e50a0e1b3c94f4363823a570c1b1485b8d6e04b426d485785ea4ca417c482f8d0624a2365c6cb0daa043a2ccc3e90b31209606d8dba8e6b00dc71846938bf62154400846525a117b61f985fb0885169e0f5830929ce04822b3c26b04d2405a133ceab1d4e099c759451d88da49c48c788352d0d144e00c867723a24662268c02b005e059a25bc0ed273912c609a813320910fe610f80af04b10aee45591aa837704d408f41ab896e193c258406f84be096c0d581c480db006403e882f04161b92035c01901f2255c41786e480d30064027920a8087182c24285a70c81010601d8417079e4ae201fc5d504b900d62ee8436803f0a74ab5401991e200d44b48019129217a434785430a7a151463b8924803300644b1401b892e324200cc8f10082006400d806b007e01b47958311003d010600d8019007b1a5c38b401f8ace147200ed0291cc608dc7f940198036144c00c8069007a010403687330e6a0afc12f806d00de16e400c88e5129223c446a895b12aa165c15d401b80de17b400d85130d6201a401e804306ea151490b873109224f6c00f895480371c442f6806f0a261cd400d8069007a010c0dd8491087a00720ddc5450a25006e00d85ed0a260064034803d008201b403783f90e6a1c442dc82bf06aa0964acd895b0a261cd4035806900da01bc4a489552e7606ec49043f9add6144a00fc95b12920fe4490401d80d601a4036806f12b625244a789412e76126c490401b80da01ac2f683110a26007438780190036007c03686b1059a0da417c82f722e65064268853d09550076036806b0bda0c442898019003a1ac499d82cd06d2184ca0a45ed8bda144c35387330d2e01ac036806f06de48d48e685430b6613fc37145ed8a261a9c399801900d200f4020806d06ea485c39882bf0baa4dfa2f5c693264115ce2778f40869b0d3478d42bb803201a4020806d045a0a740dc82bb1fe1144e01a896887f31044034806d00de18842cb85b90926271a0ddc597007e010c1c78f34813f0d8410a8512806b1bc400c8069008201b44738607006a06ec15f8955013e0d84489915907f1027e47380350376255430386f1013e0fe646a8211053a252400c806900da0afc02088f10372)) (q (ReplayFast.packedGroup 6 0x2b6e0aa894495b3055434c4ad78ac20f4c52f4ad5a16a45940aa95570a1a172c68d4ad18682105255bc69525452ad67a493712121235e1fb85e508da235c2874ab3a3a61894b434321842a0d841904ab18a9e221c3834aaf8d2e1ccc38b49e38b124cda4e2c6872e851fe6772816f1c7110663fc841893130e3c943931c8cbf1a54162865e92a717bca009270891b1234b32494d89d2474c2c8881a82e307840b8494788a2151a491c5ff0bf22bda48fc1690825092e079824b12235324a8644f7826a13dc40f81ba921b0ce49eb867b05aa338a46bc54f02d25aaa46ac3f72dbd206e07186c50d82235c97547d18b8617049fa415981fe0562376c1230d461a845e34699a59e010a325c64b0caa262232dc0430e4a1c9c8b6934088f723549699242865720b441891c90cb500360f493bb0ed60304005800d08f508860a494ec82e318549c383b5019a0dc414b82250442337c01981292bb1010e44e8725113a1c9c19586050d4622749a896f3267e05c45fe917f17ea010c34c8c27274a0784096837105ea1b7483a4699865622748bf96f3267e05c45fa86a3231a2f22195c89d2de64cfc0b886050c0e1a8c572854115ad0c961ee84532a6505c634c832b064a22740b84699864a22748bf8bf88897131c2a341718e4a1c9c351817086570c9444e9351111e0caa192c043113a4d448bf884f17ee213c39386070e4a1a8c8c58acb179646345d4431f82aa0c7a021c32508961bb4388869900861eee354860b0e01010e021889d22fe2eda380c6970b4a4484a1d95e524d61b8c1f4814f00d51a6644e80430d311bb62258325008622741fa8699a2fe5bcc5fa918b0e4a1c9c61186a315be4634622431f913a1f4418f865d0f75112e34c8043113a4d448bf8c4718c6462c3938c250c0e4634570432b8e4a1a8c1954325913a4d1c44e9351064a223c195d17f23161c94393864b0b76181c380832a864b2274b79888f064a1a648c587250e4e192c2dd86070e02112c0b88c3b231a320a34cc89d268d112e57e8adb238e2ba2192c89d0e4e227444785bb064a4cf43924325913a45fc63280438a12010c29641718c0e1694b8091c7246259ea021c89d0e4a192c39386070d461a648c5817100860c94b79935107ea112c9a8917f18721504640444b9036254c0aa8a3b14a246344f1432b923e32ba0b8c89d0e4a227435196f322fe2fd48c587270c0e2e9c5e4918d1591010e021888f067a4cbc1928153113a5bcc9a8917f0fa20ecc39287270d321a8c0b8832b16be112c9188ab086574d4428493690a560cac37687130e221e12195c52b22c61bf430385f50ab614b487f917d0e261c441959413145e2b9a0b8c6070bea10fcb79935122fe14245fa855b2bca243437e852b02e214b41fe89230bbd24364a38ab28087223c19e932f113a5bcc3e88043121a0ecc998490da2fe5bcc5fa8171156d010e447833d265e0c940a9889d26a245fc3e885090766462c39386070a5a2434021936915a9010e284852b0e224d440b8804315b124365af8b6d24622aba192c5090a5a2274488888f067a4cbc2848325129a243429586fd0e261c444e28ab521fe0ca41978f92956b2274488888f067a4cbc192894d121a5bcc55a8ab7a3164c143934ab592221424192894d0a562274447833d265e24343898711138a4d44021918b1751271644e96f322fe2fd48c58ba50f0b0d4c37e860f07fa11f4b5c923d04160adc03a80eb28821e1422f8ded2a620cac26a490d8a1214ac37e96f322fe088c0b88bf5121a29c4a98490d82e245fc8c58ba482e32ad49188ab52de6142430b86a92bca156c11186fd23161c94351852d0e260d4c2ef852b080627141ff90ff0cfe24340b884a5184d2ad6b79935117fa4d4428486170ab6088c13086fd23161c9434c86a32bca247c389835311a614ac20189c507fe54c433f890d00661294614494d913a4d448bf8b5f2de6462c39287270d46112c4a3923112992ac68c68b768897181c5578ab1156a471c55940438086112a488c325113a4d4448893512de6462c39287270c961a6435185bb0c0e590c40d895316f22adc8c68b6e92a7254c55a83f51565254e4a383f5129b2ddc8c68b6c928f2dac8c68b74903717d430385090a5a42bc40d8ad707ea2b6240dc6fd2bca156c40d90ff12460fd40918ae69247089c11486fd17fa2b9434b8a4d217d206e491881b15c9248e1fa8ad12dee2bd248fcc8515fe463461e4911913a45fc192850912221c9c2fc8bf507ea14b2488c89d266645fc5af90af15f10c9644e87d1064a227439347bb986e0c8432b97308967202c3dd8695120e4ffc25948e387ee50ac941444b8dee1ce41fa844b109d234e37b860b0bbd22aea6480b68897112ca09484787d6124a41fd27102aa55423c2c3fd288203ac8ba845e8ad71bccb57456987fe0e1a29fc037007200ec77d8e3308663bda20dc037007639b4836843320b106ae4768695035508f62f1936b2cc906ae24b95d282e7253401b803912b215ac0d58961083624dc11e895307ea1ce419e852b1156249c0b989112aa6234c47786950f0a1ea4415823924660a6491e8922847b106c49b81ab12c215ac29f8711067a00dc01c88ab124e05cc488943d11a623bc2f386950f0a1ea4415823d047248cc47182992276248a29fc6970ad21c5a0d5c1ab125e) (q (ReplayFast.packedGroup 6 0x4e34a898031005a5c5433f408f857a3a9404781490e5e228c92490f90fea56fa142d06b0ac23fea047cea5277a1b6c451924924ca5384047960d19de584a047c8a31d4a02d404794e10c420a1401596e30e5a117c36d8029277a1b7c67486f9038a2c7ca6442bb915e0aea451cce918f20af436f86db277a3a9439786f90c42228c14290ef158e52d4b0693e3133d228e9b882bd0e66228c711c53d0a59228e75286211c46228c21c83e51d270ffc1ce4e23857a33a43998ea5249230743108e230a7233f2711cea5249230747494ce98e5e388c0128ce9030e39e2674ce23057a1b7c3978ce89cf319ec73c4d79808e35e2744c04b008e3d4a720c3e506fe0e72711c2bd1c821b7c0c387330d92396a451c8a3087937de6fb8e231fd607cc80f4e41857a1ccc3978e790cfa390222dd2c108b539063698e889c5738ac7ed4d2b9db205a4720487da2025842062c0c510fa34ac7664e439c863ca2750c16f1c793a6650d8a1323722852361c07b27891a763618cb90d3a32ca724c16f1c913a56729816d1ef9159e2b3826698c7331c6314e939426283c5068a1b22ba281a748ca0f1422286caf58a069d1f0d041a78b649d17583442b4b25969218045928b09161a2c3c34594309d131ccca1083589d0f3c3c3128f469cff04dc88e4e7da1f239e64c183589ce3176412e4e5fa71a483a101c203271a446475a4e5b86d20d62616c2490bbd30566048c2d1812119460a4e578bb2096a728cfe11cf205bc8354da9886a02d260eceed1e4e05bc72045978b2e164460e49958c422652591cda9164537ce37c810f0a7a4fba4cad46d13290f7e1ef83c092c70b3c3f5434784260d1c4b14d7fa40e0cfc54c436986d24c325f8cb0908ce2c425f5c5e30bc22fc2300cbeb178a2e8c3008bd2870f491c1c34b499e463c5416d8ef8966f178ca118e3e964b2c945a48b370c022cc258fc55b172a2c7c6bf8dd11b7a37cc7044e3f8d1e5ca271dc03b006e38ea6fdc1c5271a37ea719c2e70cfe176472b4db79b6e38ca6bcc04b1af12c8e75f81331dc12c7e3108b2308ce2c7a5f7ce3f291e2fba6fbce231bed36de0708db69c6736dc07280dd1ca135c601c80371c65228e1f488a2945b0ac45168a92997f040412f8cbf1b4636bc5738d709cb3119c2368b849caf0a4c8b94ded9bda07c40fc90069c9b1514a51499f8d62215a088c111133d38fe2cb94869c6300ec01c8f5a9c573ecc3128fe09bdf011c6f74df1808e37c2083c0e1020d363e6c781069c4f04c4b23819c9c4b07bc0fa8fa29b1f03946c74e2383ee07bc0fa8df91fed37de6fc8df69bf7157c33f4df9a23234f26fbc1f103f23fc26fac231152537ce16d8b130b122c526f8c04b00923d7a6f7c049008a3a2a6f6cff503e6412a6f2c0471bc937ae0c384da9bcb0114744435798ca0d5a64acc9517c90e1e1e0838691ef3e1c73188f72061372636d874488b7116cb064dbb8a8a1d026dbcdb701b6038c72f4db79c9a037c7d84d9d9b3a3a540698e4c931b26346db80df01b2388a6dbce5101a63a624c6c0db01c60354715485d931a21726d5cf4f1eee3a4c5338f749b5304dc0988ec290070134073807c820f200c0838ea8992b164464a4d9d81b6035471348a39146124a6cdc6172bc9365e5438a8f12a62a326c8c4651741363e06b8e98958b2b145494d81a11215248474d7d84662a4a6bcc0451d1d2b961198ae49ac7035c06e8e22958b0a7456240c381861d9c8f14d55826204e47634d4b95220a7456148a980fe22a267cc0ff19f113361ef84cd0a0b050c28246778cee19ac17c4d498df2174437b873f0e821b6c3224d478e5e1cfa6a2c5d7086d0c662208a6727c20c626a1c0df0e961d643b3876529ca118c0534d3d9a7a350c0fb81e92021350e69e900903da407a69ec1eb03f207d48064d39833a47f40604cef828633ba1d6c4bd273e4f1c1d6469989321a62062c87d02de031269bc6b309b534be98b96d09a5b4e0c4f24d2b82da38c2006c269001934a60b48e448b4f04cc2d34d279d4a492268fcead088240ca68dc1b11499263674384411e75001e1e78006803b007472d898c9a2314dc295485d9e3a3a1c76e92ad1d95209e27488272d6d1f465069271141d193e3e8930e8c9b17c410886ef07f61824326885d105a223492c864f260d193632c864d285133f65048a171422283450587b31435102e0b3840b006532be1c38032995b48c4a094c85893e4a94b5b4c838d5e2142380ca71129112d634a84b48d531aa43804c81937e4402289c67b0a25258e1fd85fb12c5231630b960a8b1f013446244f781fe0f542c796d309ed319609c813b1dc1318e2eb85cf08bd311e048809705250fae07983e329dd056e1f5815a988b17542bf4c3da80a18946944c3b9036153261cccad2d0130a6b32931126c9309e6488898984b137c86b96649847137cb72966496f31874b654b778bf22b6a5bac1550646473c4384b6f832a03342a34b6d88da44325b5c1691dc9247e7788edd1c8a247c765483f842620fa57fc04f00a20bd257ec051040201f2259c2c5093205549e084b295f32b5444b91b695ef226cb79431f82aa0d04abc831e91af1fdc8b2875111ad2bd686b96f295d35aa41c78d1e8ff31fe478f4ae7846e2b962b08a92931f263c75082331c512b86348930e95bf00ec01c80371cb1) (ReplayFast.packedGroup 6 0x10f20bfccdf05f1037e33d898a800f037c003417582fe05d2169c15d05a5234e0fe9156913f1bccaff41cd813207321b2c045113d0a1e1b297348127024c14348bd81de22f21b4c6b106d10c1e2ad88d280d70fa40354305860a0c1a23ac0db08e933863598ce09b1f363c8384eaba9923aaa71ac533091135266a48c1b1ebe35240a786211efa5534a528e349efb3d7c6a486df0dc238d27afcd49029e0fa428386df1e91113ea32824d089d3ade02580451d6d35269b88d491e913d0e2a187409e73038407190349a934dc46a486210a863d7c3a14d498c4235241f48541277d35269b88d489b771c1c346964e9a933d246a4814d1b763d0a79ac0f7092136ee36d954c9a9336ec79c85370a8615040c98621158e3cd426484dd1a923e4c1a38f7d221d3e4e2b38a0714162844507960714113df602693cb2766258a6ddcf391a360d7c2b384dd0a8615046dd4f75864e0d5268dc4cb03292d162a08b44865b1bf40b0832f065a0a7c68d86cc9e733ce4a218f48958f03b45634f3983163ce230dc6f706a6186a086c10d22713ce60bb94431e71186e30d81669bf337e46fb4f638cd244e279ccf390c42529279ccf391ebf1b6c7434f5ba73644e27acc6fd26313ce62a08f389e9f1bf47a74f53826e3c627a7c32d053e19fa79cc62109722b1c5a280610da652d4263818d1e9e18845a28ac701a23ce47874f4f8dfa0cb414f910e9e733bb459186db1e5a3d1c7428ec91e7207dc1358355045a0a843da87772752000ca264dbb9b763d3a0acc08502b13d3e5088af514393aae56990e49c4b0f9421c9608983f03540708eaa8b2f38947d081f11f590a1e1439104855b165c60f42ab855a0aac03e4f43a87e55047434ed99e4e3bb40b58ed89e7704dc0988f629c53035406d8e289cb32a1c5469271151d364672c8d909e6b1c3c369873a91b7236c7294f318d461052794cad32b213c7e1e983cd1e5d3a1e7438f3c9e37044c17c4f17805206bc8734e819fc639ec0b48f9c9843481c7404c1f9842307a78ac10302cd22f645e93d49e0b0fb48d94ef981b203947564ef781ba037c81b4d299de234a476e4ef38e2a0d626cec5e30bca28aa6b1cd631b393b967528ac69dc305bc7224ec782623b2a71ec1371e3911962328a088a073b5c77481691c79023e04794430a053ad61a2834915313a4e103938c85b70b6c783408f811e0af2726d2b51aff2e544f2499f829e13fa047c621011e3a9475a46f9a40e35fc58d452995262a1c5448a8b151a4b14548408f8d4e14a4281808f031a1b840c391cd11024ef44cf42d382c20b4c019461b804a043a294c08f0a06063435388810a7a14a404586a7011e1cc42e786f91d4a186c87286972692571a30dc621277a44cc72645298a52140c047818d0d4e1cc4440853d0c424f6c1f284ff029e4d549358e4c8a531a9c0478503031a1cc42e9853d0c424ef47528e930c3614a47a44e938a565b147264439887a3a4c21c45038c423a942818eb58a8a2b1a569c24d0bbd15be2b790408a07023c9de8621057a1a9c4408ea5057e4dc456985031cb539362968e3495a70af4353808f11022b4c75a8d271c9a14f41ba82bd0d4e1cc40ca814309fe0f94957852d2b393ad65698375057a1a9c04793bd239a1cc49ed83e51d6a13fa16dcf0505b63bca761c6650cf619e44e549ad935a33726b1c0e11ac539868e68e609d6b050c0a78e608adf403c2b790329b1f189483b4107820e363a6c8cd9117193ace17686e49d53019403647198d2e1c62569c53d011e4dc45694ea7a0da05ac7ce4e959c923a547df4e9182d63ca273ec115020a39f2745c1691ce53986995899e9cb73c447a586251e7d38d6845903f0c4a4252715c2532b3d34aeb8390408c370b0415f861b2c152b4e2958f4881d703ac03647eb95c60e9456945679a563bb2133c56704ce1fac8154337866e0d6a592cfe51f69023e2a2808e93672c947d9472d9dbe38d40b78f068e570d6c60e40b7811602da1a3c9b30c01023e7158347057a1ccc36f86db0e5a1cac397808f29ee3a94a92818b030e18849de82c1158e10f49e592c705263a2a715c34728860af43998347011e1b7c3958ea5030e4924a928e5b0a62188460e8cfc9c4700c425549439286068a201c40301350d1e15e87330db61cbc0478e2b26e20d1ca328e231d4a49243108ac727960cdc1ad80c519f90d1e7118ea5249218849de82c1158e137429e8195028633bc27f960d07ca3d1c743970b066e0d1a715c08f1d4a18849de82c1057a1ccc36d9371017614c49248621158e1374743853d0a623a446958e2a9c93392473581691f1939260b58e489c87390c77746018bae10d21a3c6010b122d7c54a8ba517f20d1c5ea4df38bae10ea6ddca1108ce2822674cfdb20c605bc7394b2582de3982451c9cf053a27823f5c2712015116e28c852e811f0af49b8845b011d044633d86790221116e39986211b75023e674872f0c42228c04786df0d921b4c9de94df0e5a2c9405892490e661b6c37c8cfd163e1facb06845b19de4c8c7269612964b061c0c58b250bb247c4a65829722652c9637c8df3021e511464047eb816249243108ac729be4ef426e8e230fd52c7ea608cfa8fd7188467e86f9163e547c12491332ae61faca608d68963f38ac3108cfd1d0e2fac37c94c1163e14f45924b1f838a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f0c5e88be917ce5bd45d94dab97ce59dc5ad4d4f8c66177a6a4cb5319622d42699c5d30c8d116622c93db2c2134465b0815517ad326612693a111d532565618b1117d259645ad4c2f83ee07bc0f48fe8982f18ccace4a318b9e28c43204c158e7e3872606c12d168b0dc417a464f8932193a563d619167d26f60a791ae935f4ed42ef498b8bfe1814b14909b185d25ee1f683e90c8925561f49534927b0fb41f48648922b04041e983c71c0123d62c596b283af075c17a406d80da336403688f5004a0d523abc1010076005c69880470ead23d60368cd906b11d5e09980ff25150a863a08e1c84874724a9640eb8932486a036c1230a8614dc27c84fb0542090c1aa8951122a0d6439c86f70d2e0ad43ab943f0d5603ac0368d1b06be13147598631245e0fc445888f5063e24f24a8c2b3056a01f2150c543054124b65c68a1117422b0c5888a9117be0fccab442a182460a8242ec6d31e9d212e37886a110da46da063c611018e4c922cbc4230c8d146e91e86db2b05130691c85e912aa2232150c59709f60cf43ab8359109e1ce41508b550a6e44845db86a1141624b42958bb1219e2af4308851a854314dc2cb8359109e1ce435586970eae0cf4295923d05422e7c5048b5309662c22150c84f0e721aac34b84fb09f20cf426e83551096217449e82a10c9213043728431090e23a2150c73919e6121c05882a122bd2176302923307f620b48b6880100860d7c1b0897b13c212cc554484b96022adc5ac47578b2e2d9c1ac85370e721a5c5df8a1d0d560cf45ee84b316391b5e8b391690e0916c685090c48b2f048c121c53700220cf45dc8b6117ae285c600824315f22fd4096835f1096163e5b083611591146e3218647090e33ca238c26b137910f6948923915250ab64a88af085434f6c2ea910704b102ae0fa8c6a8023188400880ab0ab647741508f050a8604041c486210e8659a41c58c9885430044055851b09f213ec156843d23ba0a843888c16887b04041c4866d0bae199421a944123be1c4475442ad8c4202ac008855b09f249a428d810107124774156843d1c5614c470c8e0719a245548f0443d82020e242eb847108690ab628d80ab02020e2400891dd0c421d04156903d0f623512213c10107122d0c6b58e0919a6353c9ee8d32855b156c31087411c160a8415696688543382c08083890cda156c332862109f213ec075926918c60e2c60a40ab8a8202ac28d80110542094c21e93710dad0a862c7862100220a8426584c901561bdc9b88f490d2e443c36f84c51eea109c7ac8354884f50fc0ca8327ac3e0bd2055c5370b1e1bdc2648713221e0044a1f851b0c4214ac193824704a60d4c055859725560dc4213843727b61d5a055c011064e163c1a982530a561c44389943f09921bdc28d84f909f603ac0558d1b2c2213444d793da81570044a1f832704a6146c27d84c909f2163c388871301d62634116852b08221bdc9b884c70996131425c818d0156140c75984fb09f203ac370885c864f163c37b8713221e131426584c9002250fc31085b1054213e438880eb06aa3d641938194923f51940ca442787ca109c1ce827909a2346a3abc79b12c51b5e6c88f3c8d33185cb084597a6aa552428340eb809a03aa156cc9508da0ab2150c5b129a646fc28340ab931a3bc415087610155163e3108f43283615de9b88f48815702ac722427784ee0a0c2ef406d8dee1aac27d8697021e01b401081668a37188400883e90a82512a23fc5e3228a2e0a008cd491c4a0042238c5350a5900467858010829b156c31089952cd102a694289ce80233524310801101521c446e440a9815205dc0548011029a55340d280e901a255043709371025a131c42e8f3e83b3076417a44598bb610da196cbe5097e3032054c01101521884ae242a19d8e1d9c3b98dab023e03fc76e40a9825a02a2121c1550d3107461bc83c7075502a600886d70d5635240e880a9098a14dc7ac808b0a5a4e6c37b851a81533524688824300221b846a481d128861b5c36d86ab0c42104419684c50a8614dc2a0818d29ee3d6437b810f2c22059c03f8f111ac62c8c25c862105ea15dc30f835504c208b476581210ef61dd43dc8763054202a40fa8e64865b2b1c1f684fb08fe2bf436b86ab009a506c2c784590dee14dc103832d2c21090e6a48d111a92074400886d70d56131429b94f71eb2134437b961107ce4f6a0e8cd491a22188400883ed1a9207444b786d726e21b8436d84fb097214dc29686f7098e150488787570a7e10cc5918f3f08e23ed47ab8e891f92165c0729289048511c65918f1101c22174070880328ca528c0f28201045a09846f882a10f3e1ed4238875883a300449b886db0c4207444c58d63123d074636d81d086333f4418c8fd68eaf081c12a92ca8487047c07f8ecc83a336dc48f401180223e843108b4480271c442984011802255047d0401189963d7c9b88ef11f4235243108f5f1c6a4dc47d18f1109f24dc425c8f4b01c204c4023862112de10b471d841103ee391479b83d30eae1d543a587a50ec61f743b9811f0016004400980a904860e4c116829d1dfa16240e181d11e053e8e9b88eca9f433d7c9b88e5a9c6b38d42954f9381fe0efc08f4f7d81fe51324a8ccab16fe2cfc4a88ca09ebf3524712c7110a5a188429a87409317115c563443d9c4a) (ReplayFast.packedGroup 6 0x20742c3860b0afe0e8c95b4005800a58d4861869708ad14a69c88baf09de2f2a00dd383270a29e2002c01b000a2f145468b89161a14ec5ce8ae9175d001600d8005160214a49c1856c8a530fd45b184e90a763522002c01b0a5215b435186f1000a2c2c5838c23162d0016162833f000915b629d848902e500165458a93150e137c002452987ea4e4429d852920ce0cfc5858b0712fa2c2200dc71d0d2e11cc00d90c308af521422b8baf0ae62f2a22bd3911e81006e29d801b17122ebc5e58b9d083f13bc658401b8a764e4400d8d4916c5006e9c8853b083e006c833441f8d46499c3068b8517362e8c20f8aba80374e44351853b0de2226444e87510036115c855851f86822c2200dcb07058a2e1c00d8b8e89632c3c9388b0688ef56b442344738e36239c3a1445f901a152a206cc8718920f0e27484df18d10a9e1628005892e5752000c001000a2f0c5f48be717c62844b3288970e9a24c45884005854e00043a08005078614ec836909119fa0d24205cb5709be2d521e1c0010e822f3484884df17790006002815f00010ed62f492cc850b2f9c508834f16210006000800517ce36ac1da8be916b62f0c29d8ba108160d84561840d24622f841d2905d258e0f0c1e09055006201ec2d58bdf03820a12206cbe916b614ec2058361158618441af962d055e29fa205cba1178659fc44b874d080f48e45ef42bb9e7612c47aa400180020a9e0af800482af1db450d8a9906962c6a000c157000a1bec3108c2120ce3efc09c854920c641b431f86390c66409483580e103ee0f6415d80011c924b8c4d74001831a061c0c5904f1eda3abc1358047054e000494b42b59d6a2a041a88b6482e7419c7df854920c5058603c96a082af00140ab815f82ca27020abc22d0c42055c8338fbf076a04e42a486b920c641b431f8639204a41ac07083d903ee0aa43da87e90b4215b474f8173275241720abc00502be101c20684010ba617741f881570db21bec2918c5308e6092caad8e9502c2286c5068a0913f6281c93385ef1c361672133c1f315ad057e00286fb2c46055c36c846118a605840af8fe31f3a05ac23b415f800a062c0c6815f02c6099c848907506c22d5c2748b6284cf148437d86d908c2099c31b863d04921bac87a8c1d08ed099e89082671d3e446412f82572a0a086c2054161955a2b341a489e082af00140b08407081a10042e985dd0e7e1bec2918c5308e6115c74a82510496055a0b0c0050df6588c39f853b056a314c28f845f218e270c253860b0c6618d40b0962507863f6c76c94a31faa2364504451f8a76115c22f89c302c23b6222fd4851dd90ad639f8005056a117c4e18c170c6a058497b83891db206cc50d89fb1b160d0c4f8445f8a761ae41168621030e062c22f860b0c6618bc31a889502e640e479c8d811d6e07dc15487b5290a3554a3193a907b2420222fc6fb21e2117c31f82492c01117e35c8c1f290a355422f95130a7e147c058864519e61b740a8451f8c4218e41f58f471d923c3c77d8f3303ee011c56b44779416286c506868d219a1a8c96d445f8876307412f8389143654a450942b5800a14ec39f82b51386058476c845718a50ad6002853b0df6314c22b816f08be18fc31a82b52b4639dc2a48e7288bf11dc319962524ca552c22f8f4088ef177ca428c1d1e823c2422fc5491e79115e5058a07141a25f450441618c6618d40ab85d30c5e1494254929f27e1055e37d89c30c8a147c9d186c70da23a4c33f400f8df6467a002c00502ae1d04836800f23260a92007cfe3212241b42a4908b0a8e11540078ea702de058473d80f321ca45f4932415782ae37221dac73f20d90d961d48546854b2f9c54883511421055e0ab80050dfa0a948338fbf02721524831906d0c7e18e4319854708ae0ea4812906b076a10fc75781f707b239aca72876706c9003e5078a1d001e286a1dac0f311550a960ab80050a8e0ea441d82a51fc63a9c0b78a22854b00140ab85470752183c21f86210f223f7c8539577031606340ae81611ca63a6ca228fc5080a00cca72876f0ee21ee440483b501a618fc7d9823504d60a921dac43f1fb60f544c6845f076a45d446d84768f2320ec3c8959f0c7e05bc67485491ced20ee3b68a1a8f231cfc35c85470c4244ec3c8816f02d60664434819b0a9220ec31c894708ae544472888df1d6e26cc74a8e2d03ee0f640b99297031a09ac73748699cee55dc7cd483b99d255dc7cb4791940e283c5068a1d13c2181c65e43a98dfa087406f890d031a4bba0abc0050752055c39f43a99172151a114d16725b9055e37e85470c1e54c4ada917d0452244ca2488950b4a560a002c3a916ca37241d4878b20ce3efc2a4854720da418c21f84570e8218fc31c89471d5e409460f906b20ba07dc5ed813902ae00147b64157830e3e340aa815701851e2e5ed8bcd18a6127c50d968b15b225141b085ff0c0a2b345fc817117550ea66e483a7874e2d5c5ac8b672dea2d521d3c3a720ce3efc2a4813920c641b42a3894708ae1cfc3a0843f20ba3adc46f8eaf0d72188431c863f079605cc06a906b204a07dc94b91f30eb2297c135876b03ce21a21d3c349143a0d245078343161a5bd4585400f9fc642442a381390a9210fc845894708ae420c75e83cb01aa030c0ce800f010a1e2c3c8883b0fca0e9c68583a89b93)) (q (ReplayFast.packedGroup 6 0x1d042bb461d87522f8c2fc8bd117862b6c5ad4503a6e2159a1d4c3a90c3a38bc30e853b01be137448e82a52cb6140c6388c55194a18dc55145038a0619ac32a86a3187e31cc2f18dba8c3b0ea4200853b1dca037c693861d0a4e431c72084348c3b3a943a0861d068a0d6c7e18f9102d23cac56c8e6c8c3b28f430e84dd1b56140a30ec66b0c3a1a8cb478c3f18e62dcc4498ae28c3b19ac8db86a318dd140e44b874d1132203c5c18c7318ae2cfc24b96d888ab4dc4a1e8353089a4f5caf69133038a45621d4c0df0a760ea2226c5670e2203121d4cee51a4e4dc45f18ba1178636445c692670a0617941f9889b013a526a1c2cafb1f690cbe2fc831286430d4c9b7431397a22f0c65e8b8c85271d4c59940df94222fa469394df1d4a0c842a382930c1e510c18986fd053e037ca92838507ea213c295832f21f90e16a7b835d1839037e14f815d0dfa183c1d480df22020e14366844d0d922172189c3210a8e0a4c307818b09a20c4c39c884f0d5214acb7183fd08fa5a52189c32102a60c4c3948b5a8627063414983210316054c8ec828506262d6a149c29317d10b5e1a485e30e150a4e190854728864ef4752829305ae1154160913b1e1e148e6a58be288ab2b8434b83530e390b5e14983210a8e510c7528187031a349c16b952506aa307216bd443277a2b8437b8697004a5b1436f86c92c22187416b42938642151c9de8ea529be062c0c694f70a560ff4149815d0e020a7c15f84552a4a06d41fe818d0cfa212421b83e9247613fa22ac69726920d4c8be86c915065892149d4f70d2e1bdc2a393bd1d4a1154160815317c62f445e18b5b0bf2256c52e861d0525115626885470a560ff4a7b86970dee4ef475294df004a562c15f86ad021e58440b385d508aa022c12d845907ce1c441f289c724d50c86a218ea529be054c69386fb0a3214ec0b285230a423334574884f0e560c845f4472bac4642c4395432196b60c841a48be686432f0c56186a306412ba65f486fb15d21a5cb6286c90cfe0b0c3788bb317422f0c5888bdf092e499c3518c26960b36445f14ae9a8862b863a08f488e532f445e18be7152221c48b6972686270c4c5e88bc314ba1ca218acbe706922d6a149c313188e0a4c0b385d906290c86190860c95b305246f44ad79da62dac71c4a8585862f0c5f48bd117c62ecc5ef84970d4617e45704a838dee022ca92816722b207147118dfa864342dc1904a8197862fa45e88be716221a8c854443d887a48e46284a5f8aaa21bcade86a118e929765ad8be906c22b0a51ecca714b631c46528c3116fa315493391372c91288e1d28c8493b321a4811434d9f1e41148138f6f1ffa0d3467c49d5991e05545c046159b1e40b216bc61505ad27066aa8eea936736445d38463172526be08083891a8926365f78bed2e262ff245cc8b9179125f60e182ff03864b2c10282f4917322e45ff496d806e38da4aecb9717b649c45e6494795fe0be40bf867d0ad11dbe46c8467108d13be3b784ee922701e40388490921b561c4b688db84161ba246ccbb909be2f22277cc0b09de304a45ccb93162e5ccc5eb48ab979a2d5c1a18b0c90fb39542a48e7490db199433686e890d341347fc8d7d1ccd211e5cd84df173920ee2e98644901b089420145a58b4a25d2404c2cf286d1ee623e895c8f2311cc3a0478bac4a19123b8c5d50c891dbe27484df181d1b4631f87408d8f1bec28b853b2c46528a340c08b1e2919aeb2d87208bd317a41a2c34506a20d245414345954a0d145bf4663997a306231bc68d0d4650ca2f4ca5d2a5627522d0c4df14a1167652384e9147915c601d80391f4d12c62588eba8827038c209456dac4a21f2258ceb90a923a6a1d3c6630cd61ba21b2c6612a4d0c6e4ec8a8506962c1218ac6ad021d0b5e35688568543078417a42919b023f82061c0d50185099e346868b0d1e2ca20afd0af13c10016b5f944880030004332871d0542057c00086650e3a00141528dd8800b00140af80010cca1c746ec83651b55057e00086650e3a057c1508621020200ec2af8c151ad2383c35c80cf052204e4a6b88e11c3a330436e8e1904ce071c6c1415f8002199438e82a1000a37641b283a70f162d92002c001199a46d2000c00500021c7434b88f0800b001400082d708e6057c1b296630a8d0b5e000800502be0b5c5e08bc5175e2e24921912709de2f241fa8bca85af0004002847307ea4e441b392f11e810a9e2588b1722da2274b324005800200141538b5916ae2d9c5ae86f3093e1a8c5aa84df0d22419c4738b631602193c16b9438854f0a9c38e88e708e61a0418a8bcf17ba2efc6028b1d0d3e1f3450e43158dea0c545e08b0d175e2f2c162869b0c9d0c569c883152ba2151a18ac6a30dea15c424f859d0aa615b43279067058a0c6c18a8993155115b637a8b0b157a0b142b6459d8dea2c4c1e18bb48ae31a8c37a8bd3161e2ec45608553058a125c2b6c86d0c190a9e1538bcf17e62f745cc8bbf09be490a153c71d0d021a5c153845797822f145c48baf179613bc92142a78d464e4422b82a724e238348b692b100860c5483342a78dea2f4c58782a71761115e37a8b8b170e2c1c1e1c2c50c9d0ee62fc8944800b00145e78b670dea2fcc2a9871d0cc21a0434b8bbf163a11cc29d8c050786125c1628bad0d3e15c43af83b917f6) (q (ReplayFast.packedGroup 6 0x222ac267052610f4314828508aa31cc57886070c3911561498267087a0a14335443d86ba20f2149c455087a09dc133821d050a144c1498c7315e23234303894502a64532289c21d06d6184415792530a26260c0a98a8085272f0c3518663110a1c1c98185bb0525115621e8267050a09dc349866b18e62bc464686a30c0e1152335c66b0d1b1a344424693aaf6151a346c663178519ae9a193031641198e35190a10e42181c575849f25b118de31b888526ee2bc496f8c8c8c6f1a8c8509685189a1c82314caa515422a7428d8a7c8c3b1a8c3908455112e32343a693768bbb564c17f4277978609dc5f145c987fa1c02197c6ff2b6509de2e4826704ee2c4430e85f9065e2f4424f914b113622643d58855101e2a441a585e70bf24da48a68523041e1774316958124a2118404e8437071212d4628461d82a60ee45e8427784ee568413345c984ce09dc2bbcbb3054a1e22170c1650dfa149cb3091b50cde444c78742a586ce33640da87ed18ed09de1528c7118e62cb42fc82770bc60d3c2bb8a9d259a31c46398e3f11161ef432b82e1037231b22bbc267043a0f7c29687411e9252148a642a58d4615dc15285c9194a315455182770be25bd49668c8b0a76596a2e4c577054a099c2e4852d0e820d7483645c98d46172459f8c57092e1a8c378853b0cd6226c44c87ab0bc258dc1618c91193517865528af1003e326a2bbc267043a15dc6528c552dea57bc6454577850a099c35183df0bf215da2e4c5f904ee214a2bbcbd10ea62f9a28dc68f25b911563a98662887b099c1efc21d2bdd099e5ad8be904ce2f0c3518bb317a22c440aa8341058a1a541ef426784ce2fa202ac69100a9099e1338455087a145e293884f11e110f65e188f108aa099c21e835507e910f622a8267087a23c4281c0c7109d11565e188f108aa099c34b85032c6a0d5437b80252d1e4f8c5d096310dea2ecc5888be1092e0b1434a8a5e8a07140c5d98b11171a2a443a78bde8a2b1794349450384ce009422a82192b9e25a45f18b8d17422f846c8941c88ab2f0c21ecac30d462b4458840c78c220dc415791d914fe031c06687110c8e50b4a3043df893e0e1c43843b582aa2dd42e2894487530b1434483878dea172218ac1552b550ab6779871884cf2d6c5f38be911e2099c1569231070e2c445f08bc317660b142aa83a8855b29741a48fe71766224c57186a311260ea41628aaa84cf2fa4156835f04ce2df45b98b7f0bf21a8c89e88970e9a59b43468b7084cf0c54156835f04ce329463986a3227e225c85a837106be2b1a133c3b506920ab41b8826718e10ed61a482ad06be178c46e837115c64fdc35191c111090b5e25f8c54855b0ab463a8b81076a2d046518ca7058a0b5a1dac2ad194e2e04655834916820b1471f888521b20ed45c085c50bf60c8c61a853b13a90ed66538b8119560d245a08e3f111a215442285e3193a0ed49d291c30b0e086455343b5970232ac1a48b411c7e221486c8af314ba21ea156c3df076a0e1c1568ca517ea0d242ff8753191614ec51e42ad876a10f46508c73070e17e4390889b10aa21344228dab167e0ab464d85892de217844f1862918662a9414c80cd2d1110f61c385f90e42225c3a689312c922c9a1dac3b507bf2df45b98b7f2cca225c3a6893116050ed61ef8c71194a0d2435189b5167a099c3478171192e596c1da43df8bf236ac1ef8c7313762cfc35184150e422bc444d909b02e220041d18c9b0a8e30cc2f6936d18325a3c55243df8bf2178c13b92cd0d462f0a16bccab18b24fec44582d687531bbc34684972602592213bc68f0d162ce2133cca716fa2bbc7988b3c81bf037c15e424784a63aac64c8d3284433b6c0b58eee81bf037cb6a80df011e2f8a06fca1117d2037c69386f10752091c11086970e720fd44279553195a4dc4a6f8ea504ce14ac05d853b0a2e1a74b1396291259099e2938ce50f0a151a110c24701be349c13382210a06091c13383de8443349c29685310a2e0f7c13b93bd1d4a0884a9d843687bf3a948c390e484ef0d740624267848e037c48e42478752037c69382670a8e0f7c37b8739109e48a4123852b09fe146c1fe847d028656c45bc8b6f198e09da123c84f07ea1bdc012852b0a36091ca9843df84ce14b406f8d270879099e1d4826707ea0d541d482670e7214ec75286972502213cb52943b070e0f7c28a851707ea0cf4a6f86fb01be349c01293712c4611542bb8a5d15ae06440c982ed272e1ab4935867f059e5474a038cae8aef14ec28b86fb2c4658a475296a50a2a0cf412986c7127a192427f85870d9a050c161819506be44f444d8897108a213485a885f0fd65a5c5b88b6923aa2dea22acb5f15da105459d42679a4e037c133843da6e20d6476c4345a9823572133c2671b564dc41ac8f2a84cf14ec1d480df04ce0d6c1a28ea51a4e4dc406290e50056538c46f838713161c8444b874d087a2f9a1c3c6a30d4231ba133c3a90a624ef475294df0a76037c6938dab26e20d640628387032233bcab388df2c520ab413384550e090e1e05784330da61b2428a85170a761bec088867f0d8e06541788cdf246e0e1a22ac8852142297439343a98752187406f8d270aee4dc49de8ea50a8e1154160913b0a463c3c7888d2701be15dc75293bd08aa4dc4388844d25c22a1419c45778a5a) (ReplayFast.packedGroup 6 0x468c8db86550ca62f1c9378171105a2afc42a856b04c65a422f0c89b112e235c44e44e78a76162404382a70e52139c9c185e116c22f5c54b874f1725178615393830bf25994236863715b6226c1098b8b0f5648fc85944e78d4608b42368b6117ae344424f88710bc22ee2236c6a30bf2599431b889b113a2b4456d88550ea224dc49d8b8b27fa5a4423681f70a96153c27384eb033622ea394c5890e5214ec15395a10d9b1b345eb8a9717260d2c93880a307ee20b43d58789159244ec14c823903722fb23c4c6f10c0e55a45f646cd810e17e4b32889b112e1eac42a91651cb20d2c366969117164afc2e59251171d1b3614c913b0d991e1e1a0912c8e9f0b1441f47298a761624394872b97822f345c48bc9212e49e48d147298a76162438cc2a71172599444b91650e9a24c44ae46a98d4623b434a880b185242845b0860d159118ae3148b548b1314ec2c4813f163a2f3c54d8bdd0c56183c38c86970e720fd435483550e522e641fe96270f091ca624f910d24e211844168641108a161c99b8bf28e332a6c58e835d180e42ec442918f237a054c0aa90a716cd18ae0438bcf0a762f7424f858915362c741a5813f18022db45cc83fd177e137c47688111016203c3d5918f10725a8c8de854d16ce05a44a4823f159d162604386fb0e322d9c58e8bcf0dea0b142c4860f0e721aa45fd84490b8b15540d58bbe8b131bec38c8b67163a0b141a08bcf0dee04fc0438c010a762f7424f8155186e2b548de835f10c620c48e483232c9616fc2e28acf019a4f8cb448b99053211b43158bf30b1205c45fd4387870e46f2393c68f080d04a62688aff02ce04a40bf40cb819650ba38ccb1d010e301c5e7870ba606222c40788ed177d1bee10e85130df6087434646b58d6a301a37dc3df043a1bf409f8c07163a2f3c5ee868f25262e64a988c01126222148c7914d02a646f2369c49f09322eba28ad6650a291b3636986070df64c7c14e86cc8df72f2437d8bd68dff0bfc17c949513391bee65e8b928da72b3c5648abf1582235455c46cd95362a3465e8a868d8f2aa455f8ac11572127c36346c9a57e2f6a363d5a52e2d07b66028bcf17321a0c24f8367059a07b4471451b9792146c58b46bda5ba4ba449446b5869e2c721a8c34f06a229ea34ec6d70d270d3c586432f874a0cba346c33d225d09063468bad163a09045e7468d8dae2c2428d8b9c8cd74c0c5c18b34830b55cc0ed824f030a0a32331c0272b111976598834b153d18de5b08b5911aa2d42271cb6116c62d54271938f16b918a655e8ad11615188e7a494431d0118765878ad1158117de5878ad117aa05c4560423f8bce0a74108823e8bc30d041628695070d15de271875d1a264dc4706451784265a720dac3410369145635e8bca8a23155442542ad8d2e0ab2270c69b0f9906d634f81b4898708541b0901889833f0c73681691f2112ee9028c072d162f34566899317b512d63518ad088d70d840aa899282e31ad46cd817088931a8c3528bfa862b50d418a432fa26a09c498d428795a2433c5874285858a1d72136d103078106d624f815507520c5206fc5530981021e508800191e20004043826d01be1ccc34b86a70dc61e1c106873306de1a9c39896c50b9e14f49ad82cd036a05740c382ff1c4625e2136c08700025954000854517860004043826d0a7a0a149958bd117c62d6c5d08be10e66127c0aa83fb17ca14449049682850b14f45e88be316b62e845f08ac3093e12d40aa83fb074a0854288882d1002213444f84430c464e22136c00106ea021c00091cd0e6623c2043c08700025b544784241893e0cbc92c4087810e23c20f6c1531305021e5f18001048214f42a282850a2e31cc4db8c8d18ae2cbc6198ca10bf648cc1fd86a5074a20b44158c8508922004426881909c2110c23591352712130c31181ed2a8e227c3b5808704da0302142c0010a2e1a9c2a28c330c2614f46468c57246620b428a8c190f561a9c1b78287059a184c94a855b167e0a144c185e102ba12ec64045178002178c29e8545050a145a272d4a30316060469444bb83be061c17f44078e0622148c781550a1e14342e5865d0f9109060008dab0a7a101c5bf8ca5167e315c34a84bf191a05541628c73093e26e44db8545186609041fd882d10560e1c07588010f7a12ec27084e508d6241c9089718880f00046d5853d080e22148c785450a2e16f42f18bb3214a322a28bcbc317a2310c5d044b58bfa17dc57640018002284221ec2cd13050cbe8b6964c852714ac427400180022fa213bc3fb22625ada133c60723362512120cc73191a56ac619400184ee099c37e80010526145c1208a71044654c42a343138d2e1ce41fa94130f090906133827700020a4cad0851716222b0c5e18a910c0e08445e8914b112e459444c880f11361eac24f8a910696142cb5b85bd17420c4c04e824103722f7a189d61717660e2425a429384ce0a4c2bb843d16222f0c548831317a22e34351849f0696171430292d917421e9c197457784ce5684000451386a644ba21ecac30c0e0c4a149c2670aee000613b826705260d74000843d08ab29c439e836b2c4e51143cd89be887b0a4c133843d0c520d74142845518e6466c31b44558c520a14346937680030a4c133843d0c520d7414280df0a5e11541b595ed011a39ac0bb80a312e2)))) (q (q (ReplayFast.packedGroup 6 0x99c3808355047a006c27142678d460ae481d8263093e4b64405883510ee5a644768bbb17721a245594263a63e2f5a11dc0cb010e1d0c11f82bd0a52384c70b83fd0a7607b454d8c01180a2c745e78b2b177e2f741a585e70d3e099c62796c103564bb438086c501d61ea489182d90b9608ea11fc53b0196021c11f846d0a76021c065823f0e8607b415386cd06aa4e0c11ec2bd0a5241a20f6c23d004a1bdc18d81ed0c1e032c043835107fa4f8c880853b04c60ff4012860f22021bdc9f186a307720ea401286f727c60ff430791010d460ee424f92d9101610121dcc61d16b10d4611e831b03da032cad0853b06a22e245ab8bc117962c341fb82c50682055434d87cb102e34ba1a8c351019a0dc48ec435186a22c3c1d4cb0108d62aa21a8c35115822ab41a0856a86a31a8c3038ad116a232f45ac429f901e23b211ec31b03da032c39f823d247a0abc29d829f0976098e5e5826316190a7e23e91630c1e08748be829f135e094cb38423d83da032c043873f09060c6c307853b0a5e17dc70e8e1f0752568c27490912492188a0f6c1ed07fa08f4ac5853b0636032c043874306a21a8c20383b5a37606349ba423d876a14ec18d81ed01960d442068e8f047a2ffc5b28bdb2d160ee21dac53b063607b41fe80cb010e10fc37e821d0e0243fc1da835197820d445e443b5924610443518721113222744218751075213a42a6840d076a152a206cb0f0d7a2c6a1dac6a309fa1a244b28961129a2fe21d4cc030d7a2f6218dc0cb0a761bec5e78267980a2c745ee8b670d3e127c0aa96a7075246f20f6c22d0196021c0f6853b081a099c18d833d076a11b65e48b891782178428a43b58c6e0a9c23682c5076a2f5a133c1ed0a76099a206c26706a60c6e295847284cf1c6439542638d36139a11fcc05179e2f745cc851d180107b60f680cb010e103415e8c05163a2f3c5b38743177e1bd4709828483db087428983df01962f740f68c068197021c2c48263047e032c29d826706360d545ab8bc1161a0fd437c81550a1e2f3218dc35507ea0c6c53c8b0f16022c6cb93916d22a10c6e0ab868d26061a3c44592dd0627203c4768bb084cf14ec1fe87010626099c1ae8bc1179a2afc54686070be2464485342678d460ff4380831306ba055c1338a7916360c6c554426789fa2b341338bda89fb1a8c981868f110a4b7485096531581032e131823f0b1213f429d80cb09762f045868b57179a22ac0aa850f8c9642a227ec60f07fa1bdc39c83f5004a48bc91e44bb89762c3c5808b1b06920ed432892dc89773a3c32d40cb88fa458c30783fd2aa645f4080829f135e0e2406580b10a5a36a211fc23f0a76098c1fe858917922f045868351151a0d2c25d870116ae2be40b88bc6897708fc586858904c62f2429d8bc106a22a341a582b9157e0a7425d84fd225a2d5a27ec351151a2c341a586970dee1ab466c9113282112ee3a0835d20510d4658683fd06a2562c3808bcd16ae22ac2f1872686a32c3455f8351179a56843c38b5686a32afc2fc8b0d0d26178c48c875316ae1bb437e821d21fd0c6e30384fc847f0d4404385890a76098c1fe823f0e0212ec5eb8b1716c20c6c32e44bb8bf2599425d8b0f15b62c0225dc899101e225c9c188ed16aa2b545d844078c561aa45878b1716ee2c0211fc6a3047e2f5c58b849f25b2202c4768bb8847f599444d889d0f561d442038a79161e2aa41dc850f047e05ac25d450f82d212ee2a684df1615101eb328899101e226c3d588ed15160d2c00fcabd1516007c5da423d847a146c5eb4351810e162429d826306a20ff4ac586a32b4218ac3548b0f162e1a8c24f92d910160ff4ac585f915b62c04202c8ed0c550d461a8833d080a2c6c8c98e8e880b0cf41a7834923262c021a8c0870e821624351853b04c610141ac8de31bc24f8c143849f25b222141a884bb16c9101635183fd0dfa087438090ff12461c8444c8897101e1d341a88b1b06d723b45de4351847a146c33542638b121bc4131853b0a2e194c1a8873907ea2f045868b89151a24d4656833d06aa0fdc0518bc70bfe101c55f8a7106d61cf489d8949080a0a64b918153178a143c0dc8d0d1059101e1fb956917890d46329853b06a214bc5e68bc1161a2e24546835d0d1e45042f780a306be101c735808d16ad194e29d865307ea554c2818bc117120cf45ab8abf07ee05543e9809e8ca714ec2fbcbcd17822c345c486930d1e17bc93c8753080e181c5ab957b157d145e131853b0526145a2b5c56b0cba2ab22b5c6a30c0e433c65e8b50850f2d641438ac08a2f162429d856b02ae194c36381570bee25745b28a9910625a2c16285168bef1a8c3478d9725ba13f45ac85ff0bed1b1e0ab835d0a5e1ca43638b0f12a62c1a394c52f17b62e5c4ae8a99014645b4735804306be0232363c6a30d1e365c96e85f117164c4c051835f011a39aa2b5c58904c614ec2b586c70d933a3c580834916351b1e329865b8cb61a365ed8b650cbb0b141da465b8d464c0c347888525ba42845ac87250c3a0d7c06691d88ad70874346853b0ad6194e5878b0712a62c6a2b5d57b043a1bf429d860f19b245342ef815307e215ac56686070d9115ae351868f21521b1c5c586070bde5c6a273cb5715a22afa1a8c3510cb9098e2c480870a76139c5e08b89179217942fc85e10cb6) (ReplayFast.packedGroup 6 0x2e62004c23b01be06ac043811b177e2d543518ad10012149c4278bb924ce22743a8968080132d54043811b0d4618a400480de8477037c34b81ab010e046c05c84df08162efc35186050c522b4400485272c6a213c1aa88d90ede499cb47889b176e20044268855074a501489a84470b7a072c05e8371047900265c3800917720fd428183548357021c08d80df017206ac2a38e2f09d2568418992671962226414f8b868357021c08d81ab2d6e20ac8b6880f113a23b49338bbe8357046c04381ab180a0b1c5dd41ab810e046c06f80b9035608ec5ee8bb10d461a541118c2907460e945eb88df17a908ee34b82850e72554c6569281089208ec476822310220e943fb8a9523622e42142c165050a1004293963524ee5614b1b82b9053a30045dc82c78636499a14ec4010a4e58d4ac2963702ca49dc23381ed15162af414e82e0850b26cc14282c686272efc5cc8a9b11da4b0c8d842c783da2e1c1898a8a850b0c841af81ed177e2bd45dc41ab8d2e137426f8bbf176206ac39c9553095a4a0411dca8b176e22245c341ab82ca181426f88d90ede599444d87f70f5621540d58b870802149cb1a9277067a5614b1b801e83570fcc8d885e52d2210745458299013a0d4cb7f411b810e02e41638b9f0de608ec5d484e916121a2434f811b01be1bdc5cd82bd050a23b45a9880b01d60dbc8c785c7237a06ac0a982c3066a1ac466c933926b61c3c8898572858f14f408d428596120b1428f86f5175213a437b8b9b057a15dc1428d0f1ba61c4c2a886b1222508ee08d80b91612021c06f853d173e1ccc5cd88ed1016463c8de96a32d8a054c9ad8b52823702e40438b09175a1a8c37888471736125c34a88ed044645ec405880f102630a41d190a110722e9c39087250476153446f85c10c0e06645d4875f050a0b1c1b140df81be2c3406f811b16350d3e233882682370d3c06f811b0a7a2c3cb5b916d111e0d421a7c0b901be2c2211fd1d3132221e42de886682ab0554b5891cf2c95037e05c811b047e2e745e6834f01be2f2c9ac8885231e0ea45e094512d62054c5ab836f0879037e11f8bcd069e02e40438933125e046c5ce86b907522f041c38bc9246a0dbc1bb8bc516ae037c55f4387869e1a3c2fd85e308ce5b5c4a7847f166e2ac41ec81f70336066427a41ed89be07b21b5c21525e908fe1c3808706d6046c29e8bdb2d6e08fc41543a98a7a046a1c3c36b010e4c0c442918f2d6e222c40788ed2b72046a1b5c0b9175602e404393031116203c4768b9a8237046c586811b06d62c6a194d1430652565a1b5c11b01722c745849267112e1d341a8d2e516250ca60fc939486374c44476431388c61fcc8d842cd817a492a121c9070a96153c44184ed244509061b082432d2d08f6b96862c8013599444e87511136215440087f70c0a34849fe80090bda492c8ce90ab23620f4c02581f701ae13ac45d4227874a088a0f6c45f11d9046e08d808703da0d64747823c844723b498590dc823702e404381ed0236089c111823b1132225c407874d11da4c0c5de423ba36e499c5d24223844e11246038b6717f61bbc16285c4823707b4747811b0172021c1118b9d179e2f343029231274a2f242c38467166d088e05c811b010e088c11d8bab24ce226411fc80f06d508ee918823a8447021c3858c0683db046c11180b92bde07b211dc68f260612344429517174d07b60f6823b047e2eac6308bda847f1a3c98192dd110a545c5cf41ed83da2f72113cbcf179a2f1caa7930283db1ad41208c06823702e404381ed044e2f3c55f8b5706c2046a113c23f044e4c0a11fcc07159a12d45b242279116221440790a111da089c5df41ed81720b341b3898302a605940f6823b973a2f3c5e6869d178107b60f691bd22da223c44e93031756499c60342278d46499c3908607157507b65ee84fd17b502e62a280b882372f345ab88ff157d032e24f82c502aa0e1a05cc0cb010e14ec29480b9175e2f3c5e08bcb161a126434a869b25b226a205cc0cb010e08ec29d80b90a521044310843f02361a8c0f688f3161e2c644778b0b093e5b0434392d9106a30ec93a41ed810e046c35180cb047602e42088621087e07b424f92d9101620d443b88ed0a522eec493892b0a9a0c6c2a541ed810e046c351823b017211f420880cb03da14ec310843f151e24dc49d8bd9069613a4344823f057a2ec48308497044d08fe35183fd06aa1c0456086070e420c4c44c411b847602e423e8411010e032c0f6853b0c4210fc54d8c05163a25ac4b38bdd06961a7c2748689093e046c15e8bbf20c2089eb6092ed10364d3a08dc23b0172021c06581ed047e1bdc09f9531163a30141fe83550652589c1138bbf0d3e5b048bd9213138a046c2c3830105ea511c86095828173021c065853b0172115a16ccbcb0d1214a40758bae8173021c06581ed047614ec11f860f0dee02e416c431b8d12206a05cc6a3057a14a42958e0f017239dc18d849f25b220d42a681691f3652147a0431b951e028c5c542d99536301458e8bcf17322f7434f84e90d1249c4416882b108a206442185790d820e8c2c395f317e64acc5fd42a7a706006c580423f86ba055c11ec73f047908ee06580870a7614a411d823f17822f2c5e48b0d175e1b4c28a8267a5da226211fc23b0196021c3a1823f0a520af41fe853b03da)) (q (ReplayFast.packedGroup 6 0x16c268828510b6014c14f855b274a043c676826f039a022c1a087f916aa2d6424c826c853f014c26886f7077a01d414e808b2a4a0094676429d89a20ef41ee911b053e1162137c1ab00121d0c36f85410e821c44386852b04c61b74186830f00b60a1442d805309a21bdc137808b02ce4fe4456426f835600243a186df0a821d04388870d0a56098c36e830d061e016c142885b0ff2297414f826f05390a7e41189ae853b06ac00487410e221c3429582630e5a1fe42a087430dbe1b74186830f00b61aac37b810f2c220734b12826d224619542c7931f093218aa142d6cd031606ac0048743061a1b7436f812d0d561d0437b8541092a19f433c84cf0fda272452682ff2c2235e403f808b0ff2390c136826104fe15b43968d63270607040fb896d1dc6355479283d911761d2ca3f898e84db584452e826d27060d04b128b5316ce2d845ac93a7003e119c750426d94ba0c04136826fa74e3b8c79285491e4509b6b0885f502a615b439691230b1e4c7c562850d105645b43de889d0e42195c16f85eb1515016e09686f7032a56bc226892128ca10cc21880891006528c215805b07de4f4c1d788ac84c706ac0048743061e0c3436e86df025a1d0437b8541032e031c9d6817703024ee4439945d1242098c42d8939137e428c97c42638d5619f426782ff04da098c9c1942f04b6086c526426d83b62034526426389461aac1318a4d2b26311420142639e0e06bc0d4825b1dea0e74891852310d2163c562931f003e06e4544400d9d2e3d447d5800d1f5d06d60da8ee884871c7460e8669047b022c1998166847726cc582423987aa1d6a113c35902ce022c60e42239526158479041ed87ba12420d5c5430011015e078805727b1066629695c082cb10947944113a92e1fd40a381130dfd055668486008237051494d40df86b20d744c197230cf60b5464040c780c2358205cc6112c160abc42787390b2d028e032806306222bfa00fc4670a9e20dc41a91650b610026043801f01be595400f800901be02e45ce8bcf02362f2c42783f501961ce419e8bc70d42031ca1e80a31712149c5d7848f1781028e54686a10de2181458683f308c646c42f980a30fe21fec85087fd265a1eb489e8445041e09bc1af80bd157e475c14c823903722f12063c0cb178e1a841fa833d0e72213c5868b5706aa105455f8611055e582c3238423018d046e0048bcf01722e7406f86b90d36046c5d78529091e32c45e08e2f1711046e0048bcf01722e749648897216a226c40087f70d361814586801f01be2d5c2738341058a2b541b88bc102362a341aa91b104262e2419181532185046e012962d23b20b345c4401f81be002408d8bcb0d2e2f2405c8b9d003e2f0458681650e661a9c04788810dc62afc2c38155151a0d2c4d18bc482ab4d2438b8b57067a0b140aa41658172007c2a3411b80021ae405c8009173a007c5e083fb05b22c3200fc53d00122ebc00080b9173a2f2406f801f17961a5c5e7811b2c6a0a9419e84670bf624bc586893316ae0d541628241157e5a3c5e391b71136226444e884d0f7a1d44121411b800200245e48bcf01722e7423385fb003e037c244819902ca1c4408d93711e7d05960048b0d0002037c5e586970dee06ac1a0834b16ae2a340b28321043a0d7c9b3937b036b05ac76b41ab9ba24de479141999e7a5234a42811702323f6c7cb802700e202d4745411b8912421c8458f3f0a32523408b81191f323f74013807102d202d443e401f8d72002405c8b9d179214a461c853d179d0026043811b01be002400f8199161e0fecb5b882d231e200441a81ab0e661a9c4408aa90c1206d458b846708860e94b758b1483572c641139655162d007e00480870236037c37b819903561a5c39986a711022abc19e81ed06de4d2491a87310b9e444c11196b7105a20ac3d5880f11da007c5dc422385722f5c5d88263011e137c78641ed8d4e1ccc4408697036a07b4b5b882b1062203c8e488ed157a0dac5aa41ed8d4e2d645eb8bb1011e23b4373881506021f0448341b58e66485a0d5c1990012021c08d80df2722088c34f81ab06de06d40f696b7156e463c5dc8835044f119cb4341ed97ae2ec423381ec836b320c0da8ab7190a0e945db41b597aa089c5d841aba722088c358837510a206ac23381ed0369088e5dd8ab717b106d65d881b516a906ae5eb8b61036a2ff20ccc53d0013046c0048b1d0c0a06649468b0e833306640048b1d0236021c06f8b0b0d46137c0cd8b17109e032c2938b15160e0e948d0927c8337119c6124199810e046c0048b1d163218149648899101e20644218b1d163223cc4778b0b0d0e4fac95b84af0332066c1e3832881971ce43dd40098236021c06f80b90356002415e852904462efc5dd8b5504761a8c344834101962ec2111c8ed1016428411e86a3259259fc1118b6306c20e8c1d28acb21362fda11ec6f7027e2d9c60286f5058a0d043ae85770aaa374c6878bfb0e26599a11dc529057a2efc5dd8b550d464b246588689068218a444d8899170e213442184010a4e1b042c393a504da2edc1d2968320b637f4b198bb8801306ac043811b001208ec26f88ed156e202ca8b8bdc84772efc5d8831516a9002606f808702360024476880b214208ec293884f24ce07b42338c00847723b440590a124ce23b440788392dba) (q (ReplayFast.packedGroup 6 0xdcc0ca837105d2088c7554091803606ac3c89485001206ac3a1806d0e821aac37b828500360b7c1aa832b004a01fc048808b2a7a0b842a080090972122448b80d101f206347878f2d1e822d3c7648e85024209ac8654285850a006c0d58790847b19f4252823c850b0d2c0d580090e821bdc38787430d5601b41ab8377050a11321bbc00903561d0c35587410e1e1bdc142800903561d0c00d87410d563cf42a081230656563411d435784a61ec446d96c28697006c1a5835706d73074a428e9486af00241a086ab06ae06ac14087410d2e0a121abc1ab00120d8c1a5801b06821ae47878f3d1e820d5c36e8f470c4a2f8c2a48eec86af3cf47a083d51e1e159c6db8f1905b607d41ab85490316061c39a8de5223d0d5e00484b91e7a3d041ea82db1b6e2084776423997ca12fc4c0898504710d2e0d5801b06ae0d2c76c87410653045c08c802f005a009c03c807700e202d4872871d038a0ca21abc1ab00120d5c1b1c06d0e850d5e0d5800905021d043a186970d560a140d5874300360d8c36e8f3d1d0e0d5c5f143638696006c0d587430d720d8c3a0436786f63daa1b1cf3d06ae3c6416d8f0f1e7a03941a29465045a49dc0c98f0f1e3207d47968be916b63bb41b0879e868b07d416d80e5001212e4776893f068a0f547a043579dda0d462a48f408697006c0d5879100120d04355808b03561d04091832a868b06843c788212e221d621a0c1ab0e850cae387861b06a90ca69d19180839307240e380730052439216cc9c1026a3afa16ac2d905aa42141e99078864300ec773431f84423a447c7431b86363f641e88fca86370f541e78fcc85b30f5416c42db86ae319416d409f9f7a027c7c543158d6e5842189c45303d90b86096800885bf048c00442db9f6e04dc77542d9879e0f5c83e42d587a20f6483d42c7ac220a9ca588d5c854b13ec27c807c853f156c34c4279808e0114746423382460d620a8c23302a1098e588834116b508ce1a08b6108ce2d4a111c5830c3d076607690ee832f24046ae40e79dc607dc6aa8f2507b246a43bc81211d89027e0b48e68803f0b6c77a801f04460d3202dc12d0329007e71b82331de9006e07394850a56039c02d81ab0e821c34388809f003e550c0c3818d035600243a087430a82048c13196cd012e2c04780801a803f027c0d580090e82039c0c3818d00b61c343a1854104f206ac0048541003e0544750409f83561d0438880e700b61c340cb84232a8606ac004874102a61d0c35586f70a82048c0ec94b12c222c745848b0f162e2c2c58085f524660fec24c809f15f20cac5548b15118a29e213cc08b04c71aac37b812302ce04a4252810f0dbe136c2ad829e83b300242a081ab003d039e073852a836b06d479140e781ce060c02d800903561d0c35587410e1a1c4437b8541050a113421881d9035600243a187410dee1aac1428197801215040a88f2281cf00240d587430d561d0438686f7050a14ac004805b03561d042a080e7003e065c226843103b306d40a8cbf1162d039e004812d03561d0438886f70a8205442268195068a10aca3280e70112528c13c93d30432439c8c281ad16890546004805b035615040cb801f963a2c245878b17003e2c4202dc00903561d0c35587410e1a1bdc142805b06ce002429581ab0e861d0437b870d0d560a1402d8183031a1134218854103b20542105cb5517622e6c5df83fb063d05460d580090e821c443a186f70e1a1aac142805b031a060c1a2852b089a10ac2188433032615041b8892104c6054415c913301e2234c02b942f041505460c1818d1e260644591800906e20d140c986ab0d7215040d584b9020e0b1ca1780b105aa19f41788def1e460a9416c81512a250b66741926d05b50b568fa867f00a22934166c1a91e2d0b1e0c18193020e063478981911646002435c84b905420bc41678def038e3c8c74182db24da0a967b283cf0b4e404a150c345001212e488781cc84c706340c18191001212e436f81cc8417082c8fa861f059e098a142cc1b02324dc4608911280b70024091805a84df2f845f48ba117a22ecc350916709324c3a131ccd70b0505460a8861f08961b6c2c141518d561ba40a8849d09b507661a081b516a62d842338b5a839b3c8c7688ec51e4a3b8c07dc54909ed016e004852b03561d0c35587410e1a1c4437b8541025a016c89c88090cf619f40e68177031604a4b088097011603ec780938281f70bd457f87430d561d04386871103b2075c150827f053e216c43586db09f201f407d8e4283b31d04388874310120bd457f86ab0e1a187c0ec826d0afa1ba4721886b09f201f407d8f01057103ee0688d7912da3c4c59186b90e5a03ec936842d1e3d073602d8aff001214ac0d58743025a202489c82d1137e19ec17a87410dee15040e68195089a51949e994a2839b00242a081ab032e07341a08b5316ce2d845ac801f16b5073600493ad28aa016c57f81ab0e8604b489c867d0d561d0438687110a82098c15081cd27565174a2c86e8839b0a849d694550b6651543749541287e3c1c72f806f039a2d22131d45505ea1d0c3558857275e09b437495412756098a136c6db0af6216a131cf070dd2112c2bf8f232c4a25f40e6c34d1c6e3bd43128233152d016e004852b03561d0c35587410e1a1c4437b85410dbe1b74186830f04c6) (ReplayFast.packedGroup 6 0xef426d415b8232045c03894f8824f10a41be41039e5a410c8128eaf1cd607d423840e79ea63bb204fc63301e62442049cf191e1e3cf47768351068901868ec92e123ad013615d9067064209e48128eaf1f7e035400140358ab6182c142401f89a24dc487c810321ea216c03c816705ea0ef404b9108801b002429b852b0036007c31c8035135e0034317800929ee1bdc29b870d050900d6006801b003e002431786b7024653dc37b85370e721c34b088035004a549201ac07500e6018482893d90b6a1acc1379610801b0024096800d275a006c004801f009a506c39c95010e1a1bdc9e480c70c7218bc04986b7135e15040c182f90cfa258c26d83670069024e9e481c8809b007c00693ad28aa031c004801b0c5e4eaca56945d2836049c37b873920a253249ec94f1043616d45268d371242335a006c01b003e18e400689af0012506c37b870d2cbe1132006c01b003e0024006812d086610ac317941b0dee1c34026960b06e2247a026c6b700a21f8c2ef94c9222606bc4908975149a00cc2bd8568801b0024096801b001a0dc41a5400d8036007c31780230dee1ce4004870d009a532435b854129460034af28585076e337c26a400d8012006c00f862f00461ce40498def0c72041c2a087110e1a1adc37b804d222606d4a6484330a6e104431081ab097216d403981e5041a081c97f90e523ee0b6c29f822d0586027c792800d0a9208e204fc2db020e0b8404f91e5054618240e6409f86360f3c0b58ed481271adc4bd949507c247dc33e84da809b327c80d4023a836002200fc04d02ee01349d694550046072c00d81ab001214dc04f80e7090e10b42119541199e57d49dc837328361bdc39c87111a9e01bc88c86b702460a9c049815b06e24e944068947069a007c1d188290aea2c520adc00928361c44a2a806f02460a9c04981af223237e400d8621045601fc0c18f0713b2007c1d8898f14f1039e322815b0c22182c0f180310739027ea2a80ef08621914308860b0a5a078c38882cc809b006c02680e7001206ac00d8023009a027c39f86f70a6e1c44386948504da18cc88c825f0d6e048c163426f866228ba136c53710761dc4322815b060e184409184d12d9a57841ce409f88621dc432286110c16506c29b87112232536403981e302465b32026c04d0012027c3fa844d2835027e026802300360024a0d80510dee1c342269371022e04640178027094a01dc9fc86110c8a0dcc676404d801204b421880090a6e006c322852d0e2217442e786112b06528c386965f0046446497b819502460bc415382a080470024096801b0012008c3088645090e01349dc8c0c809b006c011804d01ce006c3088645084610b421884110356002439f86f70a6e1c44386960b08aa5214b6682a70e5a071c13694b106290136004941b0036008c3088645090a108c216843104c2002490a958308221884388844d2c16115408b811918364dc4153802f005a01dc0978d3d1cba027c1de81c5064237c456f929904d9008e011801b090e01349dc81c983060bd2026c01b03920134073c73929ed01360118431001214dc0e4818b1ac6063400d8485085a560c0d5873f0e221c34a428e4304de132422584c525fe141c2b4806f00c60134073426f8dee006c319800906e60a120e4c01b0012072439c941a8393006c01184850862002490a958303561cfc226811726e200bc25282de8047008c00d80090306506c39c973705e9008e00d80090392062c0c68107004653dca4287390e221e2c721812301cf1cb46f7800909720a9c4b682f52556039a011c1c9031a002429b801b0c8a1dc429687110e1a08f4091808b001214dc2e785d12b9a13440118cec8393002429b801b2b0607240ca94a3050e045c33181188393002429b801b0c8a173c2e881c904de0a1e226852c84df14b4386965e8393002409181c8839b09bc16c835706250726004801b0c8a14dc219852d0e2217442e7870d2cbe06d439c81931bde041c1af85f509720d8c1538ee3039a0c7c1eb82a700121adc29b801b242a560c2088621035634f459191f703923c4c161853f04de4e5463591e50a92082c35d8ab7050e2f721b1c0090326041c00d87710822188425c822d04ae0d8c771831f07ae0ddc0e6d2ab03990dde00486b7164647dc403938d0a924bfc79243639bde006c310822104c60b840fb83d706c64aac068835686c7002435b8def164647dc9c692ff06af0b648f9854902d600ec7ca434b851a0a3ca3243418d6e215a136cfbb04da3f02190c3d907a2415a001c2a923e61ed40018ea31c610c4e2a4816b1f050b8676f816b1d9d0b7e1de885a85b33b7c19091f2850b1adc091961084db3eac7d287971c9d088e8f983c9079e3cba0adc83b086d03466aa82d8809b0b4c633401b803614dc004401b809a52340d5801b0f2200242a0804d030601349d68f35001206ac1a09455025a006c0ad9639087203420adc74100da1a5c35582f505f25b6c33e826d0b65034611d8f3c809b0024142804d0a8202464898118809b024400d81ab00123b641b18285003602442b380f31db206ac00480d1009a0c4ca32808929c2093412a842505021d043a180250d56113c6c9953f0cfa29349e981b081a30a1400d80910ace3b640d580090a821d0c35587410d2e0a04079848902b607b421286e9025a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c6d3817d287e0014083406180b6015c00280090a82006c001863b03561fd4a5e8e95032a025473e814700c102565a682810c6a1c3c04a8355067619c433d9112812b0abc012809480c31cfc1ac806d2bd2260a02dc0090a8214dc00d80030c6a016c104806100461bdc39c870d292a449435b8123006a0a1426883bd0cf237aa030c0030012016c6d3801b0a6e015c60d80050c6a56bc062844d01be292a02dc0090a6e006c00186350a5a1bdc386805b030e52cc142405b8012006c00185370a5a1c3437b8057000a18fc31a805b089a03d40be9455018e018415b852b135e1adc89c82f504ea258a030c0090006006c02b863b0a6e14b402d844d28aa05f40c08711000a556c295942f0d6e44e442b8921059e335ca8d405b800652f43fa80090036000c29b852d0e221bdc02b80050a8218d40ca83272ab631e404a4057800a00242a085370036000c31d863f0c6a06ac25c80f101a2016c104812d277206547b396c724ca43d4116824923b20944208823d00ae3d1c03086f70e72009412191af224a56a407e815d025e0b547968a5d0962011477d81f30205018631a85371ece03c493280570c7e380c39f86ab0daa37ac02990a30c0210d42ed83ff0cfe0b4cb0840578a5a1bdc012805680b7000c078801b0c7e18d404f805b034a044c37b806102ce0554b9041678012027c0898005024d044e02d800302fa50fc002801b020f18ec0d581130e7d016e04f800300120014083805b2d8e049e7b1871c80b7006c00180090a820344002805a820f027c00d80030012150406880f1000a18ec0d5873f020e061c7b382b302262bfc1524113abd250da083c01b000618ec31a80091a3606541d3886d0fea5c8476c40d1917e528a04fc0090a82006c0018635013e4eb4a1f817d28361bdc03080570aba156c33c866d02cd027e00485370036000c31a852d0dee1c440308057004a056c7b38b1e80c31bdc078959f004a568a002c003003600240c1818d02460014030809f06b2008c74a409f8e7235bc2264061800600141b8818d030603c4207825300c2306c76c406186e2000c00280f1081e006c31a80230dee0094049400580121adc0c8818d0006060ca59800500c23a542b380d105021c3c88940618006060c00281912966002435b818d28361bdc386911308990016001819129660dc40048123032606340c185410a6e006c31d863f0c6a06ac25c80f1013e034437b87392e420014a6495a31db208b41288c2d024e104408c9371022e04bc07e810702e60182083c2d504c60a442588ded008a040e08180d501b23f6a081c1030eaa32dc3ca87dd1eba00547b94103807600e480140d18012048c0c8818d0006060c00d863f09721b241ac8ed926e205cc7c68f6d20c613dc833409f81e2506c37b809380ae568a001c0090a6e000a026c1af2c0500362bd89748007002409186b7025a006c00181770302060c006828106aa0d640639455004a476439c870f02365cdc490913905ea215c33e82cf0c16013488c95e32a3a335cb078d3680c332545f2404d81de09344b195a2801b000c0c181810012048c00d804d001a0c04b9b87390d920662006c00d001244e4334871d0036188400680090d6e44e4334812d0cee19ec08d810305ea048c15a911904bd013600181830012003407793b9227219a438e80030012060c07793b9227204b416782f50036060403081ab01de4ee439f93ab0b4a57a2001c00902461adc096800d0392000c0c5818d009a0dac1aa832b012e096488c9185035a0bd2026c01b0e72028c00481232d9a134435b812d001a188425c95cd0d02022c07e84a5025222b4a4b949503fe0c448929525025e37aca35839d09b208b47a38f0f03ee089c76480e1289a1edc15440038036072437b80090a82048c35b812d001a000c0ca804d0ace3a543878355004a444a026c73901461bdc35b94e128ca0224a518025043218441a581db2c16024c32295a924ae26fc4a381131241000e0e486f70012048c35b800d009a1c3c1aa80250006444c2b3400383920024091801b009a0d54012822d0e1e064c39c86f7025a003412a824d2cbe3c3c04981071e7a000ca4a82e905ca0bb426a910f0362128c068809f0c5e5374a6480631499027e004812d1bde006c3108c2f073a3a0c11140038012006c0e4804d02460d54012824d0006024e37b809e8007003400481ab003604b42a081c90dee064c026870f02460d54012965f1e1e3c640fa8b2304aa08b419e83710c42041c79e80030c5e532456981271d06024c2258d790445000e00481ab00360034096854103921bdc0c9804d0e1e048c1aa80252cbe3cf40838f0f1e3207d45918255045a0cf41b8862109723d1c1eb8093089635e400191f307ca14fc1d04093801a3cf4004812303563bb40498351192901360c9801b03921bdc0048541025a003431084b90e3a0dac76c8c1b0232045c9b8815b0cca0ca4097822d0c6618e41f5824b1bee01347c4904302d63ee2026c0fd009a073411382dd02d61ed47cd8f4d0eee06ea113ce9b1eaa3f3c7ef857101ae0f4465b41cd9f0a05ac7d941c98012048c35b800d03561b241ac873f03920634a428227004e04a46ed8dd90d95072635c800902460d64364812d001a12e476c8f8d1f7e40947b681311efa04643bd81470f8e410c0fa830882cf) (ReplayFast.packedGroup 6 0x25ec282408ba96233ea014c5dd05f100860148021004e087c671406f87ba016a030cf2b01a23bc202dc43111d5015e1e383d11bf900d6008808e803f027c2604009920228b2001c0090246007c00180f100c1007e00485370006016c1da8035055a150402b8025007a01b429586ab0d2e1b8c30d84d100de007c1fc944f07ce116200fc0090a6e000c02d83b500ae007cb66946a80df002401a86ab00ae14dc001805b0dee0ed40128697021e573202dc057003e43d400485370006043201ac06f0006002400f805721ea05dc091803500b6009437b85372d9a134435b9497292a0634051818b0a823d24389861b050a026404b88e9018a082404982bf053e09fc1de808a818b015c0bb801f21ea00d400180090246016c35b806f0a6e3d24389861b012e5b34a35825881271adc8ec8307077a078c045cdeb0cfa4612037c003003e015c87a8177006a037a02dc35901bd00d6004853700ae007c09196cd09a21adca4b9495031a028c0c3817721ea15042a18003011649945268cdf115a1bfc0a7885b077a3dac2ad88fb0afa016c37b8ced006a5b1c12381650e261b645f28a5d0c2a0b5a01ac01f00ae43d400180090a8605dc0c68123292e061c35b80a30a6e13440458cdf0dfe053ca4a85412d9a293442d83bd11f6016c456857d1ed61c6caa18005023200d202dc3590d923d24829954324ba297202bc0090a6e007c001812300ae06040c1805b061a4ee46d380c701ee03bca2b80930dee01bc34b82ad291a01b42958921285e02e449c885b19da26fc1bd8436817319f4526804d2309024e1ac86c9291a3caa02dc0572e6e007a02bc093001214dc091800301e2040c02b82ad0a86150401e806d0a561adc34b86e3067a007c187830d004a1bdc694947304aa093421980b1085602bc79f85df1332216c02d80670b522934ab9861e80b7007c187830d00121adc00186e3133234a409185370972200c02d89c68127015c00486b7024603c40818697000600f403686e30b5614dc15685410a5602e419e801f061e0c3425c8d2909ca10cc0588431138e266479f805b80b6024c48d8905130e12cc4cb40578012048c07885410a6e150c00f8003292a525c9558057092234a479f810704a655b401ace5b0069015e00f9497292a002409180f10206150429b8003018a009437b8d291e92094c123852b0c1610c402b40c58012007c955812301e214dc00180c51db214ac21881b5020f3cac13180931de1040e0018359020503c660d801e812301e42da4057a99a192201acb1717fa30045eb8b6109c22ee200fc0090006008c01a801f030644e433486f70d6e51540be88610236048c02b806186aa0a9c79540578046000c0048537006a007c0c191390cd21c5437b86b728aa05f4430811b05a20b3c33e93ad030205dcb07852b10b650bc66b834123b216dc4c68f4a806b1aac34b86e700da1c5a00fc057001201840c682c903fa44e433e86690d6e048c29b8129012e0264045812d2966150401186f7000654f413f801f068200d48849355274e216cb10843704763cfa030c0230006002435b8057012234a437b812d29663a0404f80610981027e04f967d1efd027e0b5816f1c95024600481230d6e04b42a085370a86008c00180f10122094c38b824904a21c6c33480050a5644e48fa85d3050610c41af819311a607f418391a50c62078c01681171e3a2c8c795853f036a098c11081f907ae041c04f96a716cd041e28f8b52813f11a488f93950d36082c24783b881230d54153815b1e55015e004812300121adc04f835500ae14dc048818d02520b2404b911904b1024600486b70046027c1aa802500ae1bdc0018e811a520186389911280af0024091809f001214dc02b818d1eb5015e04f8355045a002429b800300ae3d2478894731e7e04b459180e500063c740fa8009097202443c787b505523bc4008809300c102463bb81211d95015e011809f06aa009400485410dee000c02b937110b63e0408380030012150401180910d6e4dc43fa86f70972444c3898f7b1f3a2ad436c84f72115041e08c80f307ba041c12341198c92191c1f081078c160ef204fc0090246000c08c80df001214dc083800302323d2406f80230012150429b8f2b054e1c5c33086690a5610c48fa809f22325be208cc00902465214001811909820a9c63f806e82330024001802326e2015c3fa85410a6e056c38b871b0cc2046408b852b09b601e403b812f005e00b4215843108660ef40e288c52df2528c2dc91a51bee0b5404f90291f86106c92e89a4813f098c0a8809e824f1adc0bf4023801208cc011411382f60cca011c0090046048c00186c920d904362968f48820f063408695cc82071b2479540df9e563b8477840d182d63b7204fcfdd02d63e6204ac9ad1aad024e2a48f4480c338f40d0405b9efe0c6474e40578cce19d433786792225006e36f89bc800b1bdc01280f10125000e00d80030c6a002429b805700b600140bb8061183a0a0435b812306b20d54b5e832a80c35214002c00902460024001805700b601842b3943f003618ec6d38005018e03d4a2a93ad00fa04bc0be81810c7e12e41aa822d049e10e41d082d51ae23a1479e8f331bda011406c91a90eb21de43b28121293e391a002c05b00ae018400180090ace369c002812700ae016c03085670006)) (q (ReplayFast.packedGroup 6 0x12c6a888c0811f004c2ad855d002a01b4b7186b9020200ec6b48dff1b5a033c02583c700a21b7c0558dc080a33874009c01500da04041c4866d0bae1994028814918360454013808f01663a949de84ff2a160fb421b80130dc9023e02880151836052433685cf0cca13fc1f6897b039a1b92028cd190e220054028806d08c20cf426e8003017e04fc047873714b6298c539854b110e48e205fc0bf0ab646dc5308a59149e29bc2a586a30d164b6a05fc897113a1d343a8854b2c5d01ae12a96ee80a301440b7866d0cca01ac3728711017d05ce6de8d9f0c4a370a0b7c5cf00d6191400a806d000605bc0478a1682df19b4332805100d61b9438885cf0c8a1d02068c1371a0501ae00a86db1a31014600a80030cda199436f814f00a203440b788b100d505beaa186e10c061b7c08cc5d904b204041c4811881a3014400a86e10c061b7c00181010712173c2eb855b0abe1574320806d01a25b8c0b78a6114c62d2c6a0959327da5b1c7b484371812382a0b7c101243e361a028c01500a201b40a8c3e9133d034637086030dbe000c0a840518ab6157400a806d2dc61b8436f85cf0c82180c0018101071203443d8805116960e2c530415182020e241c58a5681a3005437086df0b9e1904001866d0cf219cc2ad855f0cca350453588c916960bbc0ff9593036a03240884015800604041c4801510da03440b7958f128205440b780d1002a21b4332866d0dce05cc08083890bae517cb70416f802a072406880150cca19b43738d150e2253da068c01510da03440dd8941040e52440b741bb81a2000c080838902a105fe08083890bae5b820b6c1b127da36520b2c1eb03d2367a068c01502ca03444364165802a04ec43686650cda1b9c00181010bb2156c0b292b5172a05fc4a088e10f0205b40f2847704ae104467d89cd13e227ac453858d071a11d4659417f82fe005443686650cda1b9c8f786650cda0054373886d0c760a6495a8b950b0e00940dd949d19f506ee2ad8b3916762c9c59e8b3f0d223bfa0bfc1af002a21b495a8b9501ca057467d949d120606ea0b2c01510da199433686e70bb21c440b289410f0205b41038db882cb199433680150dce1c4408083890bae5b84332866d002a1b9c388886d0abe0594119817f045508ce31d87408457005467d80cf035e0574a4e80150276000c080803b128633ea0fecd53056225fc549417b841218fcac341559ce205ec08041518c02164c0fe4015983608ac6b4822b000604041c485d7002a10ec0f1409582ae08f200ac22b035602540aa823301e6005447386dd0006564430185d90cf6095c68382090da218fc15f8e19253a25cc50240158dba005408083890bae10ec09ec00303c50056067855f01e60424b6381512b2249941b9822d0822535c66080571c32040401d8d01027a1d5400a8d8284673874115c00304661b74115802503e608ea11ec101198a35dc5728dde8477284c4b98d16846708ac678803c845753dc0aac1551a2908866448cb281bb033c6ab80dd1971055604a80030cda176433d866502aa0094678833907ea243468381f303b5078ea40810082ab14b404a81670bb219ec0aa83391a0e308472b8781044249520aac52d012a059c0aa81e3044314f436841e38bb2180c6dc41558cda1994371878102a9025604a8593012a04041c4947a812b078c001820b012a146408083890bae53dc2958025135e5104a9240959856146466493730cda173c33c86730cca53dc2958025135e5494a3281f300e6076c85781b513c2527404a41e383c6000c1058c2b0dba0884113c1010712175c2af8223251e0c0c21b827a84474dcc2ec867b067204041c48d2d004a2814a4e82b08443082c615871103c602fe29880bf135d082e0018a1083fb04043c98a3e83e7157c76041e394ea346400185d90cf6073419c8d070c06076e2ec82571a590736388852d0a7a1d02072c0cf1aca03946ab405780ae04020e4c86d000639320e1ce7102020e242eb843714d235dc51289e7037227420dfcd5d027237520ddc1ab0006040401d81a319f506d61748e3282bb05742d681ef1ae504ee09d8dbf1acd06c6025804519d506be08083cf07a23812028c66d0ce601449f682ef1d8506ae0df8cfa82ab0c340aa41a199b244aa06bc0d719b906661298de882d7368c69d816b1aad065ea708c6282ff0954b92417b9aa6357465c8ae71ad505ce39c945b21f105be00b81010ab615747078d4d1b06370469883d103e20bf407f87790eae4e7c25c94f51bfd05b6218842081a31fd406841178cda19e433d86730cca05f408b41679af60094b7741658bb219ec397833b06b104ee09d81391ab105762d68d9e82ab280c1ae40158f2a1f7400a415184aa3b0209ec1f703de180c6c240bb804a02ea094c901032e32e40b68d34823751dc5f2411987164a145494117818e06044e5410d825a151a04dc13d19ea013c08083890bae17644a8810d086e116c0c7809a821b12140c7845b2a3902b667a80ad015e14bc29d81070b9e190ca168646820f14f439f40938b9e024a081c55b0e8a2634b3440f184a65bba04fc5cf013e190a077c06700ca414206fc9a120350346336867b10c2080417d40c5818a35640998d1c818b04c409b8d228147070c17b409f8aca191a04cd0710a9241ca049c4cb0125025e3fa81948127) (q (ReplayFast.packedGroup 6 0x4c2ec855b0602180c12b809501265bbc65f823d011e2a4c00489dd13b6275c52492e48013176412b8101071253dc0044093803a004c2e785d90cf6191439d872f0666022c0498a6d1bbe52a42f4408b9bce022a04ac5d904ae04041c481fc8127004ca3a88a51465022e4d7845a80a3004c011839f00d6176433d855f1a8e0ccc04580512e4a30846ae846f01cd014603580230026351c2ad85af003a19b433d80511cad022e33d85d9066603940d780130ab616bc31081010076154430194cd04ae0f846108cc11aba368c6e681bf08de35dc6e8837917ca28445f38bdf097e2d6c0f7856308f24ae4384929680ff506c15e406b803a008c00985d91a8e01ac03f94f7066d01fe01180131a8e00742ec8e791bce0962035c66d0cf219cc3328dfb00ee39f2028c0ad05f1008e00e80230c42004c00185cf036a191c04f92b5144e26843ea815d1b2a015c09d81b50b0e040401d8a1b14264b94b598db11ada38546e2888d019e518c185884503721f1418240238026000c2ad85af0e8a06d200ec107003a4eac089401d803a008c01285cf00a201fc322806b2dde022c65f823d011e273a03fc0250abe031a028c0130ab616bc03f4023803a1c4400981070b9e008c4bd80930c8628c404f80de80471c4400980030331007604a810700a2004c2e780a712f64ec401186450a8205dc02d801c8047004c2e785d90ab64144a66820704022e54011825721c614dc2a089f9139a277c4f4864d13d9029e009852d0a7a1cec68c409580a2041c00985cf000602544bd9500812b004c2ad85af195206d2035c55f038d0146083811700a2004c2e7855f00d61d144bd8645012a071c0e28e570d8610c402d85330a5d02562e786450bb2095cb778095197d01fe009800302dd01ae00985cf0c86040a028c107022e19b433d814f00a2061c0c682f880a3041c08b814f198e24540098003020200ec33685cf0cf219ec339866503920734322809300d6005c06294710222272c03f895500a210443aa8763014e32e4a688cb4839b06d40098ca88393000c2e785d906ba09640dd81670c8906ee009816e829f004c00181b50b9e053c3a2897b0a0d06d600985cf0343190ca4c41178026041c1f690510402156c2d78093299a406a089c177022d041e08381a10026157c0da80250226000c0e38b9513d627dc4f896d312e63842089c1a10cf606d4012810703e6000c68c85cf0bb206ec3228167197e08f408981da8377004c2ec87431a0e55740ed41b5820e34640d094f70bb219ec19c80130b9e1d14322816704b6308468341078342157c0838025018f5c940638b950367000c4f241079a32041c2964175836605d20d0cd1919921c44083c013020d04f6009855b18b604f20ccc55b0b5e5262003c1011c12001c669417994da109a0bac0130ab6285450d8a1311ea28620b9c0130b9e22ca0b7ca6d1a2d04f6009855b18b9031e0098c9e80a3079414489b080270144063801280a3004c09e954100a104f609e805110da250403b9545002504f6009805101ee4ee2028c13d002650fc0d0813d0026000c2ec855f2756515412d81c103864dc4028413d80261994336813d0dce21b40b793ad07b505be09e866d002651540bc8adc827b004c08083890bae4ee497c813c80a3068400980030bb219ec0ba833303b500763368673030205f4761401380a2004a00ac55b13e227cc4fc894b243a27d2009c015003a004c00194c31afd005600a86030dbe1b84001810107120e2c509413f9ce204046f08e2119aa2b9c6c3401d803a01469b88014803b00746b4801d002a04fc2af816f038e08b40d980510db637e400988e700060344080803b115e284c505838d1b5a0734a31416f8006004c0288d7e827f004c0288015000619b433286e5256a4dc46bf405180260054370801d0c0604fa00ec01526e204f40b984310026176412d8015003a1b6c2af81c7197e08f4028873902ad0146028855f0026176409e81730862096c0e38b95002a007436d8df901ba000c08081bb13e20e344f5401d802601442ec813d02e610c412d80150cda19ec2af86650e2e1b94b92801d288605ba00ec5d904b62e5400e8a7880a3004c2ec813d02e610c412d80150dbe1b840284173802a000c2e78199036a1b6c3228df9039244649b88a1702020e2400a86db1686039435c803b22f205cc67f804918d507362ad8e98839304041c48199002a06d436d8df91686173c322801301ca04f42ec825703922e540dd41c982b626ba0ddc0030d72040401d894b114e370c73f8d6a836b004c0cc813d135e000c33685d90cca1b9495a825702b635fa0ccc603002a1b8436f8d4114ea000c0a8416f867230846f0415182020e241c58a62827f176412b8101071237646d68e191b0645546fa40e796222f9c5ef90d3152102fe8f9808f846208d465d405183e60462009c01502020e242eb8013011e02fc0a480511be651040cc4051802a023c8ee8013000638ac02886db0b3204047038d831c3233442b08417144902fe0478013002a01b408083890cda175c33280bf068e37cca20878104a60544372863f277a0b0205fc0130ab6157400a806d2dc6023c0b6800300a21b7c36d8599122a3a949de80e723ba38ac05f40e7804a213c16040bf82020d741168d691c0e039c6688ded019e52e2055c1010712) (ReplayFast.packedGroup 6 0x15e39091b70d46293a029c007094101464f0804f86c227ea014caff024d009630384c28047181c120401d8f72192200dc03b0f4500660228d42802f04e445a401581aa34e2009c3cb075900263488988800f0064a46800700c6019c00985070029001e0038009002604041c494d325fe005c011807d07d21804009855b000e4bfc00d8e190236381c080801d0006189c1c78463082e28d40cb8cd08047001c0a48d14803b000c0098101003a28a200bc0090046004c00392ff0036386400180168047001c004801325fe006c70c8101071219b433c86730cca317c6fd91548037004c48740178ab62902004c007002e1044009855b0012046c2c98e1d1ad2383c06781390faa37fc00d84df2da6345400180130fea0dcc528401b800e040409e80410c7e07dc6d640178012006c00b401d871e299200dc0070026156c004811b0b26383c3ea81010cda19e400d84df2da60e3c68a82cb18f5006e08080070026156c004811b0b2635a470787d51bfe0de40258139019e38741e9803b027a18fc6d681f700be1fbc3eb8395003612e427a858b0755006e00480070026156c08d85930faa3104a488782802f001c009855b0236164c70787d50cda19e4a4984ee801300240038e188013001c009810107120024300839f1c3900260098009073e005a004c013000e164c196855b020215746b48e0f1c0e033c09c841719a2002400d94f507c2136425c8481299a36640b282388013002405d401b800e004c5f284bf0cda19e400d9493187d006e0098be5097e001c62b810118a2105c66886850f0604248da927b189500660038d14802f3874003c00700c6019c0098507000e005600184f1002603bc029804f0ab622dc46688c3118e162c4d5400980262192003c0090046005c00c80090026199400d8003000e009438b83032dde18fc0bd8a6d1bbe3614916939919a5001e00180090036004c0038a27002e006400e80150606004c51380150abe4a3c6c48013029a269c5fe809b2965005614c80510c7e005200ec009000e051c00e401b800e002443f801b001200940018007028e5ad404f4015802629b49168014803700640018173000e022c00480131a8e1cfc3fa867b0cda0bfc9f69612800f005c00c80090026199400180070036009438b83032dde05ec31f8b9514da27346ef8d85046e334a00dc0070012004c6c480070012005c00c8167298604fa003c009002e000c00c801302020e242ad8029004a0c0c00d89af02aa015c5ca80d113de27dc4f889f313ce162c24d947d05c607c400340578606004c1049497056e42bc049401b804a0c0c33287170006004c08083890ab63d9c0c4801b172a52cc4fb89f113e6522c158858b2951006e00d82228053002400b80190abe00a4947817e8053000c009855b00522e544fb89f128d227ca014c00302e6006c10594f7044d005e0048017004703d41794017801247740098003003204041c480171ade008c51380570e2200a202bd1dd00263624028c01302020e24014c9a707162992011c013000600642e780510026002400b91dd0006006433685d90cf6156c2af808b0046351c3a2833704a60abc04d80288047004c2e78641029a054200bccf106ba53dc00c800923ba000c02b82af1b4a008c07882b3045a18fc3ea891502da040401d806b12ee04bc0a18017022232cc454875480d706ac29884111ada033c110405780261d1468c40238026000c00c85cf0046014638888b280470064004802302fe004c00185cf0bb25b1c0dd86411a8e0cda011c00904a605fa00ec013235d00660048013090201e43c0855b0e3e294c001911718560622004c01d0cda008c0a2807f0b9e0144322801d00460514004866500d61c5c0098d5f28aa06949d694ad02ee03a400c8cca8047002400e805100d60094009855f0122289c3ea96ef00ae03740518621011e04ec0e38022811f040401d86031982025465f8fd3047a023c4e794af1521028e012866500d61c5cb7780130cda19ec6af80a70c06028a053c0130ab6025465f823d011e26343df89ce81230074004805100d6009400985cf0abe191404894bf0292510c3fa807500f637a40e08cbf02523f4c0bc40918cca1c5c01285cf0c8a004c2ec855b1abe0244abe898d1b5e35aca5485228123173c32280130ab602544c68daf1bbe52a46c28231152101ae00985cf00061c440d040518026156c028801d0026156c035958f012243e2049cd2d038501ae00e800900d6024c09480130cca1c5c1cf809f935e078a049c02502b501ae01280130ab616bc2e787110c8e5bbc012855f2e4a000c0544009803a19b4004814500d601fe07b817d2772024a035c07f00d6004c2e786450e8901fe00e80092bea01ac00e8009002601fc2e78643002635045fe89a70c0652b408c409383063c6a035c0090026156c028d455275a16d2011c5d904b6040401d8389197e057411e808f152647cc0258d508013007400985cf0046002415e94bf0a5a14d44bd873a8013008c03580130b9e014400487450276188432287d500ae024c04f96ef01ba05d4080803b02ba02ac65f80bf0479027e2ec817504ad024e2e78051002601ac01180090e8a19143ea80570c4204ec00e80932dde53dc0944093820200ec1168e57072e379c044816b03623f4c8f9946301ad0026028802300d6)))) (q (q (ReplayFast.packedGroup 6 0x3ab4013811080734dc4788401980723e1c00c94431e21006600c84b900723e1c0c38f6100363ed400180d51c4d006601c8f87207e01cc81b95431cc6146400180190216451a00cc0391f0e40fc0c681870a32006421f85471cc243d4788407380363ed481d800301aa15241ea801700cb12e4043405b826215241ea80010972048440f84f28073006c7da803902123d84001805b026203541ba8027052a1dd421f877f0a8e14240ac405b8006006c0848f611f6a04c406a84b91f2500e67888153017a006c04b40278262201200dd48d1e21006678880192b1e3e1a00cc039004e006400d801d886240fa00dc01b003a40dc2a4903b098e4ef200ec01d1d5a006c0438003097203540cf8064803b009c00c801b28ca016c00e845d2945016e215903e803b033400d801d060201ec6d9807f0116185c60683c08097022421281d9012a12da013c0190822054c00e8e6328aa3ed41c28137104a1d8c3c691148033006c00e807300f6012c75694550032114424540199f6a04dc0a981e500ee01cc81b805b003202d401381151e2100667da8e63070a0062032c4d71ec1016e1e78102809701dc039804b034a3ed2025c01b064a40dca708e6303ca063c7b080f527b9006e00d8039a8aa3ed200dc05b2066012c00e81e5026e00e47318afb006e036c00d9037079246aa00dc07b00ca01cc03b81e5003a40cc00d805b1f0e00e47318afb010254d4756408181b600dc09b80b7206e122c040843f2a06410205bc3c900310206025848b092610fc67981e70ed61d641c883c7207658848184039a07e020403d8db3000e14dc81b80870a9200e2040c01b0a55016e0c3801b206601cc932805b02ee3ed202dce631ec2036c02d8f610006389a00dc01b207d016e25c84bd00734ef481d401ba066012c00e81e50036398c01b80391f6a05f47b0813300b640dc77b83c9235205dc3bc8f8701fe047202dc01d00723ed40be8f610266006c7318037206610b481881771f0e03fc02d80d303023ab202dc3c7009607948d48779273e047c81d84b9277900e600d8e63082240cc025801d03ca01dc09b8039206e10b481883c708ea3e1c87c8f10807340cc02583c908ea4f347c3876700725394020c18b1d5900e60c58d1e80371044819804b003a07942188433206e40c41e7803b00823ed409b80e30072006c3a58ff3087e347c3ce820703f6528c807856f04c20752020d033003a05f47b081330082006c0c08ef88083060468f4039a0660de401d83cf009600740f2807700e601ec09b80e311421d2c3ee879d2be2410457e900f034e006c21f8d1f2946098401c401b80960f3c01d81e50e961f94020807700f653a4acc801b2dd900e60f281ce803b01dc039807b20422674102820d201e3fcc82081a728aa3ed4040801d00b640dc05b90330072104481f8433206234ac1bc83930fc21f6c3d287e527a2529c130843f2946347a01cd037041a00741028ff300e601ec03b899d201e079403992651f0e00e409881091ec100e6071803900921d2c3b38a67020102de810820d010200741028ff3007201cc03d8077133a403c02494551f6a016c81b80e303ca02dc00181a30a9240ec263899e816f01cc032807b026204e47b0903b138e133202dc08100f602dc02d903e816f4084102820d010202ec6959031003a51547da904100e601ec03b899d201e10fc05b8493082203dc81983790fce529a07bd021010202ec03994551f6a43bc05bc43f040a08346959031003a3fcc01c807300f601dc4ce900f009241040f28621247a183c3e180b7020e4d847c38ead03ce1dac3ec87e90eb2529c2d18131027240cc35c8f61099a40ea05dc3eb0b2a183c05d401da0820f5c1e983cd206e40c481983eb0b2a0dec00e4081a04251547da82051fe600e4039807b00ee26748078049041a41047318081021e06440c681931ec23e1c756811307ae0f641e983cd206e40ec8189033098e03da089c0db03ca01cc03d874b27ba11d43b390370822539421f848a821f3ed409882eb1ec10206a2a8fb51cc608147f9807300f601dc4ce900f034e079481680811d5a043c0c78f60821f0794039807b00ee267410682051fe6403c0d394551f6a398c81680811d5a036c8208131021e40ec8708779100a04460c58f86821f04c473180db041a4104039807b00ee2674807820503ca3c447f98039009236cc367903107a646a43bc880521ea3e1a040c0db201e0204a55876b0f424f92085c4110a5504263fa8f10820f036c06a8e6326c23ab2015c02b070236a2081c39b20610406a708eac81ef114496340f587aa0f241e7903b206640c422e84c7258d02ee6d980f3085e02ea003c3972dde25bc003805a81e3000c45840ef943603a61a189e4808b0d8450e40198102011406d80370032068a00ac26b0029039e2a1808681cb137c06e40df8e6650f206ed16d0ea220748de854d0a96104c8d340d780062872010ca0b08f6284a003c0070041003e003800e81a3001c20440cf800e48ba063c0072c2103160038962817f001c12240bb800e568a056c00719d902ae003917c8153001cb1640a7800e54f2051c00721e5027e003961c8137001c9f14095800e588a049c007021d024600382ec811f001c269408b800e4f4a03fc007264501e6003810a80d7001c26a4067800e177a031c0070cfd) (q (ReplayFast.packedGroup 6 0x55bc30f40118a4e100429284a700224efc1ce843a8023129c200852718f9001600e84110136035c001802d0a8e1adc0968011000a0604a17802905920be40e5867d05a20b3c468885b19ae2852014d455275a04b437b97370296369c9dc8697291a02ec05c939710b624e4056809506f64be2002c4110136151c09680110d6e00740018a11005a188437b8195005202c405794a3043200fc0028073254e02ccab980b51b26018c056804b05ce0ebc04c93df0c42446c01592a90e22042c592808f19ee006201fc12d0d6e0b2417c8365018900a601684110136151c09680110d6e035c0018029007e0b2417c81cb0cfa01da01fc029005a104404d801d0a8e04b40ca80110d6e000c50886210dee0014039803f1b26018c49c81d922360b4404a8436807f04b435b867d05fe24240269593019202e2014c02d0822026c00e8547025a065405e80110d6e035c0018a112c2a18842fc86f700520014039804109b6426c33e89e105fe013c0e596f31136225c3d7916504e6085401f40419422585437b81d9099e01ac1db893905a2034c07a80c90e2227840278040805304b435b82c905f2077c33e82d11b26025466b821f2211007601696150822026c37b817700ae13442a381870d6e004400e82c900520be41b280af014e19f442d857d0539007600886b7005a5854b6681530822026c06b80031422188437b8005067a01cc049809500fa23145058a15236e225c8b2801c80e71a5c387871311ca525c0f686d8800b035c001802d2c2a001434b810e802300b400880050d2e4aac1b2405781ae054c001802d2c2a18842938473067a01f431084110136035c03f81870a6e149c239833d0a4210040a98003142200b4b0a85f912d201cc03c8057248e226c44b899f10aa42d417c82c313f60c8c2df85cb141228545068c3d011101fe33086ad2e7101f64f090d113f501ce0c385370a4e104404d818b0c4211cc2908003005a25a4051889500f200c42b4839900e619a4940874300fa5b6c0eb85b280fb0c3c17380f7051901ce37b806305fe1a5c38794fb00e62654849407982c603340698184805b000c3108411013600b4293840108e60dc40c9818d285e431c04b84a9094e175430f80332ade095421d9107122d00b6208809b005a035a002c0050822026c06b9635000600b61af802c80cf282c9198a08800b104404d963501ae0014001802d805a5bca00ec01d1411001600190b90c42104404d80d70e2e1d0c356871d009e278403380b1015e10ac21988c5000a4eb4a2a81a501ba4ee4092923b2db60bd44a3867d03964edc03bc8d11429001638e80670856231410c96350822026c85c862101ae1c5c3a186ad0bf21bdc00280792b9a040c0968057005b225c8b28a09141600769198a0e800b1c740338433086202c410c86210e2e1d0c35686f7061a1b7436f809907de001412b81ad1bf6071488c801d070600b403b40678432188438b874304b60974101821904b6001631084110136035c38b87432c6a0434002403f940227f491989fe800b00fc002803d0dba1a5cb1a86f70d5a1884208809b28d644640d6803100c60bfc24a835f06e255249d380670b020e749ed40678c42187c05f83f12de6000c44b91650a16283a002c03d0dbe1b74187830d0d2e1ab4208809b000a239a01fc03d0dbe1b74187830d0d2e1ab431084110136239ca8f80058c420014b1a86f722b24e8c1fc92f704be031c03f80670162528c0d28195012202d42a34005ac6a00fc05880af000a10c4219913300fa0a0c13f83ef05fe034c1d78546807f369cb1a86f704ba00fc10e8219169a031caa48111073a0dfc048819482234e9c89991c48137026c06b407391e201cc2ce410b8c4216bc5f78f9e8137568408580030dee026c4f0804f02221a5c4fd89e5022a283c29996351416283419e865e822b0b14089c6f114161a5432786a30a822832088c0030a76043e3788a1913f627945078a0b0d361a1c1e1410b8006281a084c553071e10642e6409d90aa1fdc2f2841d0c5a027414c9326820f0fc4ac58a7682070dc435682f5032a50dc33b80c585160312080c12d2bb1009e01389e081e31a0c11f402781e2009a05cc0f1017103de07882aa81eb03c4abf40c581e2031206ec0f129f902b607880ac81a703c466f40cd81e2336a05dc0f128b902de0788956816b03c4526409981e2271a04bc0f11385025607889be806703c4019407d81e201f2047cf791eae15247bb408b89d21a7c06e40898bf65a4a040c6af2c8901ee3538733269901de38685270956018a033c21b00cd01ceb6985a080cb1f3c44d83b280b720b444d8c930a15012621988bc808302647e34039905a226c86240278d6e470c0f0909b0c2e077411283b719c2337c0959344803b023c8c1401b80924a82003c39729aa001a00cc0191d5a044400c8ead008240dc00d8fb5003a398c06d80270ec600e481d81091ec204c407f8169104a10441929033077e4e7a020c01d004e1d8c01c903b02123d8400c8ead00363ed40208f8711ee03ec25c84bd168e40ca00bc05b002d007601c903b00363ed400e90370a92019200ec0191d5a01cc01c903b02123d8425e9033003a0c92032c06500e7006475694e1007240ec00d8fb502123d840208f8701f6007481b404180320102013c77500363ed40848f610032) (ReplayFast.packedGroup 6 0x282434b87170026032c0144013803e285c00280470b92004a01aca0f00960fec00f8a1d0c0a10fc508882d22da2114400884d113a010c9338a0d006a28540658a170082119c22180050746426c00940358d560d7c00f8a1d0d2e1a848d18a1707ea01b43718587142621d499b81cb139e0a3ca1e8050803f007c02480350e66000c4fd8a0f058a15144cd8a0913c2085401e804d105a20c4400884d23920c741af91cd0a8628541978a0c809b1514033404ba466282a01ec33d00790126016803f000614e4a128a111412281c5058535141a4b145094035805a00fa00fc02d00060dbc50c86a7246a1ccc06f801e805b000c508802d003a000c2a28a090d620dd44288a1721aa14f4507402d8006035c0168a0f006a282a016c5370006287434d86f10d72082c3448a0d09d201244fd82c514160af424b8511142a012c44c92c90c1a00b4504404b892e1ae4b2e886f0e86384a024c20b000628740018a0b009214ec50440498006107c7178a06806b1a24b6980350b8603aa023c355054e0002020c025140d00fe0018a1880771a9451140378006285a01ac49904ce5b42019c0e51139002e19f800b2ce900c6510802514a9005e1ac8016805f125c93e83a509be1ffa013d0f5253e041419a401fa2ee004a00dc08b111d0066351849f25b2221438385bb0b7a4afa00bc0ef00010056515802514e5004e15c8027003100361a480e8800f1bcc13b40019e565234a428f9100024dc48348fc3001a3dc46f1906d142249740038e6d002612e425e905f08a20f747c083ba80273df43ba87630262020c412901d082214242954001a90a4dc46f18f91003e41b40038fc3001a3dc4834906524ba000407d400d82fa3f0c00b802f006200d4834925d20da004c01b818705d63e44829818f028204e47588085002a40a402680b720b241bc01d8033036e1dac00d800c806f3f0c01a9069027200c492e802f002e411c0c38f910322063c82991a51d6202140ce80c3002a1e3c21f9029289e41bcb1f86eb12b21f7a01ad3711e5500ce138800c8063005c508402f81aa063c75840178fea061c030401387a20f2c82c953720bd00361779014801734149b880130016371c0208d251ba600346eb842d2a6e257c6e5802f0796005c9ea87ef1ab61df47be95071a7d004e00980351ba5004e0098d5b1b9e002c6e380411a4a011c01f85590aae34146eb955f00924f5469f8cc301fa00dc041874900661dd46738031023d00ce06c800b1b8e01046928047007e15642ab874900661dd421f8441023e372c25c92c6806715642ab80a08063002c6e380411a4a12e425e8b471b95004e0098dce802f155c2aa84bd0755004e2a480e307aa01046928017001b002c6e380411a4a12f48518dca8017155c2a9800b006a374c1e883931a0a10446eb800d1b9e105c66188bd1ab615242958537010d003601a8dd3008234942aa80311a7e03fc00680131b9500c600580351ba6154c2ab83d11bae0e4c2089506801b002c01a8dd3001a155c2a983d1072610442288160801b00d46e98d05008234942aa90f91a7e03fc009800d1b95004e9cf93c700b50036006800b006a374c68285570aa60f441c984111bae57d46ad80411a4a43e469f80ff0076011c01f8559064a0f740378ce70916330c714808501f205a43a487471b421da43aa8761014a0a6c492400d806a374c68280411a4a43e469f80ff0aaa10fc00984511b95002e3f087db0f4a1d9c00583c500ba0f441e783d3078e374c6e78ddd1b96012c6d08d05006603b40798ce719862494a72826104d210fc6c68f6b00620032019c5590aaa052457e80328097002c1e38dcb07a637741e78dcf01f218f4877400b9a0a002c9b88dd2801734142aa80411a4a1f6c3f2805b1b9600ec3eb804f1ab6014c69f87730ece1f844198799008e00fc02b8071028e36d40258ddd00b2017c0f881eb03ea35d46c68da103520034130827d19ce047400580c080b712f40e840598ab2154c02c80e101b63684661952511f208b40de8d74800312e40004057a1f2015c69f404f8fb600ec02740578fb6014e3b980411a4a00fc402404f8082349402385590aae05dc0c08d3f19ce03fc0428746809b08241f180f900d1012e2aa85530d7e07e41ec859e80831fd4682403f806a374c09a8d050fea349201ad3711a0900ce0e98d8c804f228c50b4025804a286c5048a0b2292284a012ca09004a284c4208a0a804b28645088a130d2e282401287330e2e00d403d85872a5e282a012c69714120fcc2fd8465143a009c4fd80330426085410b8025007e0c5c57b40338de217940848a0a804b28741f985e513f600944f0820f0426085c01f889b00ca499c8db835f141a00cc50a403f87e617943fb8855083a4ff42cd8088804f1bc42a983f30bf6179402087f710aa5904013841d01120d4c11789ce804f009c01f89ce8083226c02d9267141e014c506403f87e617ec4008855013a09944f04027804e08440af40278de20fcc2fd85e51216216444d886324ce5bcc8db972b141a0d7c0138a148067185c0f0909b02020a5c1db80c901a500b60b889e08057186405540298dee0ff4307923d0052033c1aa40298b921e1200ec003141500463419272800b104404d8621003a00142938401012e149486185d50952129c0088075122e02bc12a80332ae6))) (q (ReplayFast.packedGroup 5 0x74007400b806e1514001854300620054005803d004a310c5c4400fabba4d5c01c801f25e23c9a004d3570012001c85795dd13c200840bb808d004e3072004c007215e1404aee836913c200840bb808d0fea3072003c0370a8a14f40738003036600a4507868f00262822000ca0d000227844fd8029000e2874351860d112e42d446789e4800300a40038a1d0002283cb7a8a0a8003001c508800f000200240028a1880030a9c0178000801f14ec50b8007143a00a44fd8a0924ce225c3a6952313c9002601480a90432281c00780111411001e4fd802300121a9c44089e1042a00cc2a28029142e28242f185fd06ea473429e8a15141e1554003400986ea00cc2a284b91422005c5fe8a3909d214f40048a54802f00a45088545002e28ec3d98a46802f00a42f18a11004647342a286830d3e13a400b87031116210c3608591146e1ecc5214033a42e008e0148a1100461cdc50c869f09d21514504853d141e03c401d8c850b0e5c1450a40238a8a28245088029142e1ecc5054001800200164fd80050e6e008c153803f13c22794022887b239222440198028807f001401182a70e6e48c401489e50d1e273c50e8a150be217fcb8e4023805227ec01f802313f6001439b89e50d1e035c3828885008258f44f04005800a27ea020c21506c2181c3914033a1764cbc4e940018066000200bc03f13f500160028016802b001400a403f800a03ba01ec0051b3900e60028156806b00145f54033800a1cfa017c00506b500b60028acc8053001450d4023800a0d62010c0050a61007e00294f6803b00141ae4013acda223442a88010bc6119ca1482650cb223f2005ca1f004a28e2004c69f069e4bec92c8a23148a20ac5358613010100160d9802d007e0024001801f143a001439c8a171422002c5048537141a066c505400b8a760016001801f143a283c00e89fb058a044c001801d13f600240098711141e007c50e8739142e17e4504804107f600e40058005139d007600480031422007c50e8a0f0e72285c2fc801c8027000c508801f143a283c0048739142e17e4009801d803a048c50686a30066452a009c003003e002439c8a170d2e27ec162801306aa239a009ca1d0bf21c7419e802313c2001402081070a824afc506400980061a5c0099281140e007c50e8a1114160024504804107e6118c50b83f501962854350802f141a1aac03686e30b0e015450940098d2e004c9408a0b140e007c50e86f1142214cc50684970d46137c50995d500120b140dc89fb287a273a009c697141e004c50380290d560082014c013140e007c50e8a0d0fa21a8c8b6889d23460a4c50b4013806a) (q (ReplayFast.packedGroup 3 0x52005c00b143a150c000400b943a284429e800d0016004c01c80108017001c005400d8a862872003c029001a283400388cb1415001e0068001000e2872006c1230019005696a8a0a80270874001912f07be048c19e820b002300a450c8a0f141a20bc00d8704801b000c4fd80010a86150429b8a09141e00a450e800d0dad001e3108006800b001401b400f81a200da005d555006d0026abd8036800f001c29e836f00120cf40054007800e0db4007801d000e00dc1b6800f067a004401580350a86000c0148a09141e310c50640078a7a15140098007158200dc2f180071576253c55e4013800e00b2008c36d013e) (ReplayFast.packedGroup 2 0xc0148005141a002c0008007141e1db400c40078a76000400589cf1412499c44b874d21762792000c00500020874af780050002087400586fd000e0034504800f00120fc44f08607257e283a006c00b0452283a002c0050a6e283a002c1230016001c0028a190d36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36188 : (runProg 6 (evenMask 217) (s36188,get4 s36188 0) p36188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h10 h32 h46 h64 h78 h79 h90 h91 h96 h106 h111 h112 h114 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36188 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,Z7540,(R u1 Z4 1)⟩,⟨(R u68 Z1006 68),(R Z4818 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1905 117),(R (R Z5649 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2818 53),Z6646,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3866,(R Z7823 u46 46),(R u1 Z176 1)⟩,⟨Z1163,(R (R Z5102 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2062,Z5808,Z2062,Z2062⟩,⟨Z2946,(R Z6893 u10 10),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4286 u90 90) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1394,Z1394⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6122 u10 10),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7101 u10 10),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z4561 u106 106) u112 112),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u65 Z1698 65),(R Z5571 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,Z6382,Z2661,Z2661⟩,⟨Z3445,Z7333,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3727,(R Z7642 u64 64),(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),(R Z4841 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1950 u46 46),Z5699,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2859,(R Z6710 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z243,(R Z3911 u90 90),Z243,Z243⟩,⟨(R Z1203 u32 32),(R Z5165 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2121 121),(R Z5845 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3010 57),Z6949,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4422 u32 32) u96 96),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1471,(R (R Z5356 u90 90) u112 112),Z1471,Z1471⟩,⟨(R u111 Z2334 111),Z6182,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7129 u10 10),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4642,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R (R Z5601 u32 32) u96 96) u112 112),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2691,Z6453,Z2691,Z2691⟩,⟨Z3501,Z7399,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3776,(R Z7687 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,(R (R (R Z4862 u78 78) u106 106) u114 114),Z1101,Z1101⟩,⟨Z1984,(R (R Z5755 u106 106) u114 114),Z1984,Z1984⟩,⟨(R Z2906 u118 118),(R (R Z6744 u10 10) u46 46),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4027 u78 78) u114 114),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1234 u96 96),(R (R Z5239 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2212 u47 47),Z5986,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3073 u64 64),(R Z7041 u10 10),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1506,(R (R Z5402 u90 90) u112 112),Z1506,Z1506⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6254,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z7163 u10 10) u46 46),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R Z911 u90 90),(R Z4676 u114 114),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1816,(R (R Z5617 u32 32) u96 96),Z1816,Z1816⟩,⟨(R u53 Z2726 53),(R Z6518 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3570,Z7451,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3826,Z7754,(R u68 Z160 68)⟩,⟨Z1129,(R (R Z4889 u78 78) u114 114),Z1129,Z1129⟩,⟨Z2030,(R Z5779 u106 106),Z2030,Z2030⟩,⟨(R u121 Z2930 121),(R Z6825 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4186,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1313 u10 10),(R Z5274 u106 106),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2244,Z6050,Z2244,Z2244⟩,⟨Z3098,(R Z7071 u10 10),Z3098,Z3098⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4461 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1568,(R (R Z5517 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2576,Z6318,Z2576,Z2576⟩,⟨Z3372,(R Z7237 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u91 Z961 91),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1854 68),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),(R Z6566 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3639,(R Z7484 u46 46),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3696,Z7567,(R u1 Z11 1)⟩,⟨(R u68 Z1013 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),(R Z5657 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2822 53),Z6666,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3875,(R Z7838 u46 46),(R u65 Z202 65)⟩,⟨Z1172,(R (R Z5116 u32 32) u96 96),Z1172,Z1172⟩,⟨(R Z2077 u112 112),(R Z5818 u112 112),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2950 57),Z6902,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4291 u90 90) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R (R Z5341 u32 32) u90 90) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2295,(R Z6138 u10 10),Z2295,Z2295⟩,⟨(R Z3183 u46 46),(R Z7110 u10 10),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4566 u106 106) u114 114),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,(R (R Z5589 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2667,Z6402,Z2667,Z2667⟩,⟨Z3456,(R Z7349 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7651 u64 64),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R Z4846 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1957,Z5722,Z1957,Z1957⟩,⟨(R Z2881 u64 64),Z6721,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z251,(R (R Z3988 u78 78) u90 90),Z251,Z251⟩,⟨(R Z1208 u32 32),(R (R (R Z5195 u32 32) u90 90) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2128 121),(R Z5851 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3027 121),Z6976,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1475,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1475,Z1475⟩,⟨(R (R Z2395 u106 106) u112 112),Z6202,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R Z3237 u47 47),(R Z7135 u10 10),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4652 u112 112) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R (R Z5605 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2700,Z6470,Z2700,Z2700⟩,⟨Z3530,Z7411,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3784,(R Z7723 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1105,(R (R Z4867 u78 78) u106 106),Z1105,Z1105⟩,⟨(R Z2003 u47 47),(R Z5760 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2911 u118 118),(R Z6775 u46 46),(R Z2911 u118 118),(R Z2911 u118 118)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4036 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u57 Z1253 57),(R (R Z5243 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u111 Z2221 111),Z5998,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3084,(R (R Z7049 u10 10) u46 46),Z3084,Z3084⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1510,(R Z5410 u90 90),Z1510,Z1510⟩,⟨Z2472,Z6270,Z2472,Z2472⟩,⟨Z3319,(R (R (R Z7169 u10 10) u46 46) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z4714,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u4 Z1825 4),(R (R Z5621 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z6538,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3589,Z7461,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3830,(R Z7762 u64 64),(R u68 Z164 68)⟩,⟨Z1135,(R (R Z4893 u78 78) u114 114),Z1135,Z1135⟩,⟨Z2039,(R Z5787 u106 106),Z2039,Z2039⟩,⟨(R u121 Z2934 121),Z6843,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4226 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1372 91),Z5283,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2248,Z6070,Z2248,Z2248⟩,⟨Z3102,(R Z7076 u10 10),Z3102,Z3102⟩⟩,⟨⟨Z654,(R (R Z4466 u32 32) u96 96),Z654,Z654⟩,⟨(R u91 Z1592 91),(R Z5525 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2583,(R Z6334 u46 46),Z2583,Z2583⟩,⟨Z3384,Z7251,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4788 u78 78) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R Z6586 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3645,Z7499,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3712,Z7586,(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,(R Z5673 u112 112),Z1924,Z1924⟩,⟨(R u117 Z2836 117),Z6682,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3879,(R (R Z7845 u46 46) u64 64),(R u65 Z212 65)⟩,⟨Z1178,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1178,Z1178⟩,⟨(R Z2081 u112 112),(R Z5823 u114 114),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2954 57),Z6911,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z436,(R (R Z4369 u32 32) u96 96),Z436,Z436⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2320 u46 46),(R Z6150 u10 10),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3200,(R (R Z7117 u10 10) u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4600 u114 114),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1734,(R (R Z5593 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2671,Z6414,Z2671,Z2671⟩,⟨Z3472,(R Z7361 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R Z7666 u64 64),(R u65 Z33 65)⟩,⟨Z1087,(R Z4850 u78 78),Z1087,Z1087⟩,⟨Z1965,(R Z5734 u112 112),Z1965,Z1965⟩,⟨Z2892,(R Z6733 u10 10),Z2892,Z2892⟩⟩,⟨⟨Z270,(R (R (R Z4000 u32 32) u78 78) u96 96),Z270,Z270⟩,⟨Z1218,Z5226,Z1218,Z1218⟩,⟨(R (R Z2158 u10 10) u46 46),Z5954,(R (R Z2158 u10 10) u46 46),(R (R Z2158 u10 10) u46 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7000 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4434 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1490,(R Z5388 u90 90),Z1490,Z1490⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6218 u46 46),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3259,(R Z7147 u10 10),Z3259,Z3259⟩⟩,⟨⟨Z859,(R Z4657 u112 112),Z859,Z859⟩,⟨Z1796,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1796,Z1796⟩,⟨(R Z2714 u114 114),(R Z6490 u64 64),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3545,Z7428,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3795,Z7739,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,(R Z4873 u78 78),Z1114,Z1114⟩,⟨(R u111 Z2008 111),(R (R (R Z5768 u106 106) u112 112) u114 114),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2918 57),Z6787,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z334,(R Z4046 u78 78),Z334,Z334⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5255,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u111 Z2228 111),(R Z6014 u46 46),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3089,(R Z7058 u10 10),Z3089,Z3089⟩⟩,⟨⟨Z595,(R (R Z4451 u32 32) u96 96),Z595,Z595⟩,⟨Z1520,(R (R Z5509 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2507,(R Z6290 u64 64),Z2507,Z2507⟩,⟨Z3337,Z7192,Z3337,Z3337⟩⟩,⟨⟨Z940,(R Z4756 u78 78),Z940,Z940⟩,⟨(R u4 Z1833 4),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2743 117),Z6546,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3595,(R Z7467 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3840,(R Z7786 u64 64),(R u68 Z168 68)⟩,⟨Z1146,(R Z4898 u78 78),Z1146,Z1146⟩,⟨Z2047,(R Z5798 u112 112),Z2047,Z2047⟩,⟨(R u121 Z2938 121),(R Z6862 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1378 91),(R Z5296 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2261,(R Z6086 u46 46),Z2261,Z2261⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7081 u10 10) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z675 u10 10) u46 46),(R Z4488 u112 112),(R (R Z675 u10 10) u46 46),(R (R Z675 u10 10) u46 46)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R Z5544 u106 106) u112 112),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2634,Z6354,Z2634,Z2634⟩,⟨Z3390,(R Z7256 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4793 u78 78) u90 90) u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1871,Z1871⟩,⟨(R u53 Z2762 53),Z6606,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3671,Z7510,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,Z7606,(R u65 Z20 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1945 u46 46),(R Z5691 u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2846 117),(R Z6694 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3883,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R (R Z5125 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R (R Z5840 u112 112) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2999,Z6940,Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4382 u106 106),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1450,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1450,Z1450⟩,⟨(R u111 Z2325 111),(R (R Z6166 u10 10) u64 64),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3207,(R (R Z7124 u10 10) u46 46),Z3207,Z3207⟩⟩,⟨⟨Z771,(R Z4626 u114 114),Z771,Z771⟩,⟨Z1739,(R (R Z5597 u32 32) u96 96),Z1739,Z1739⟩,⟨Z2678,(R Z6434 u46 46),Z2678,Z2678⟩,⟨Z3495,(R Z7387 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3760,(R Z7678 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1097,(R Z4855 u78 78),Z1097,Z1097⟩,⟨(R Z1974 u118 118),Z5744,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2902,(R Z6739 u10 10),Z2902,Z2902⟩⟩,⟨⟨(R Z279 u78 78),(R Z4018 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1230 u96 96),(R (R Z5235 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2189,Z5970,Z2189,Z2189⟩,⟨Z3052,(R Z7023 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4438 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1498,(R (R (R Z5397 u90 90) u112 112) u114 114),Z1498,Z1498⟩,⟨(R u111 Z2441 111),Z6242,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3301,(R (R Z7154 u10 10) u46 46),Z3301,Z3301⟩⟩,⟨⟨Z882,(R Z4667 u112 112),Z882,Z882⟩,⟨Z1808,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1808,Z1808⟩,⟨(R Z2718 u114 114),Z6502,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3550,(R Z7440 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3803,(R Z7747 u64 64),(R u4 Z153 4)⟩,⟨(R Z1125 u118 118),(R (R Z4884 u78 78) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2013,(R (R Z5773 u106 106) u112 112),Z2013,Z2013⟩,⟨(R u57 Z2926 57),Z6798,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4166 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1290,Z5265,Z1290,Z1290⟩,⟨Z2235,Z6034,Z2235,Z2235⟩,⟨Z3094,(R (R Z7064 u10 10) u46 46),Z3094,Z3094⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4457 u32 32) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5513 u32 32) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6306,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3353,Z7202,Z3353,Z3353⟩⟩,⟨⟨(R u91 Z952 91),(R Z4764 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1838 4),(R (R Z5629 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),(R Z6554 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3620,Z7474,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3859,Z7803,(R u68 Z172 68)⟩,⟨Z1158,(R (R (R Z5075 u32 32) u90 90) u96 96),Z1158,Z1158⟩,⟨Z2055,(R Z5803 u114 114),Z2055,Z2055⟩,⟨(R u121 Z2942 121),(R Z6879 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4270 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1390 91),Z5304,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,(R Z6106 u10 10),Z2276,Z2276⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7089 u10 10),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4534,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u1 Z1663 1),Z5557,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,Z6366,Z2647,Z2647⟩,⟨Z3427,(R Z7286 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4797 u78 78) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1881 53),(R (R Z5645 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2808 53),(R Z6626 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3677,Z7522,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R Z7542 u46 46),(R u1 Z5 1)⟩,⟨(R u68 Z1008 68),(R (R Z4819 u78 78) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),(R (R Z5650 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),(R Z6650 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3868,(R (R Z7829 u46 46) u64 64),(R u1 Z180 1)⟩,⟨Z1164,(R Z5108 u112 112),Z1164,Z1164⟩,⟨Z2066,Z5812,Z2066,Z2066⟩,⟨(R u57 Z2947 57),(R Z6895 u10 10),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4287 u90 90) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1410,(R (R Z5333 u90 90) u112 112),Z1410,Z1410⟩,⟨(R Z2292 u106 106),(R Z6126 u10 10),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3180 u64 64),(R (R Z7106 u10 10) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z4562 u106 106) u112 112),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u65 Z1700 65),(R Z5574 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,(R Z6386 u46 46),Z2663,Z2663⟩,⟨Z3446,Z7338,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3729,Z7643,(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R (R Z4842 u78 78) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1952,(R Z5713 u106 106),Z1952,Z1952⟩,⟨Z2871,Z6716,Z2871,Z2871⟩⟩,⟨⟨Z248,(R (R Z3923 u32 32) u96 96),Z248,Z248⟩,⟨Z1205,(R Z5174 u112 112),Z1205,Z1205⟩,⟨(R u121 Z2123 121),(R Z5846 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3011 57),Z6965,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4425 u32 32) u96 96),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1472,(R (R Z5366 u90 90) u112 112),Z1472,Z1472⟩,⟨(R u111 Z2336 111),Z6190,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R Z3233 u64 64),(R Z7131 u10 10),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z784 u32 32),Z4646,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1765,(R (R (R Z5602 u32 32) u96 96) u114 114),Z1765,Z1765⟩,⟨Z2692,Z6454,Z2692,Z2692⟩,⟨Z3503,Z7400,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3778,(R Z7693 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1102,(R (R Z4863 u78 78) u106 106),Z1102,Z1102⟩,⟨(R Z1998 u47 47),(R Z5756 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2907 u118 118),(R Z6746 u10 10),(R Z2907 u118 118),(R Z2907 u118 118)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4028 u78 78) u114 114),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1235,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1235,Z1235⟩,⟨(R Z2215 u47 47),Z5989,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3074 u64 64),(R Z7042 u10 10),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1507,(R (R Z5405 u90 90) u114 114),Z1507,Z1507⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6258,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7165 u10 10),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨(R Z913 u114 114),(R Z4682 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1817,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1817,Z1817⟩,⟨(R u53 Z2728 53),Z6526,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3583,(R Z7452 u64 64),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3827,(R Z7755 u46 46),(R u68 Z161 68)⟩,⟨Z1131,(R (R Z4890 u78 78) u114 114),Z1131,Z1131⟩,⟨Z2032,(R Z5780 u106 106),Z2032,Z2032⟩,⟨(R u121 Z2931 121),(R Z6828 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4201 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1314 u10 10),(R Z5278 u112 112),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2245,Z6054,Z2245,Z2245⟩,⟨Z3099,(R Z7072 u10 10),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4462 u32 32) u96 96),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R Z5518 u32 32) u96 96),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2580,Z6322,Z2580,Z2580⟩,⟨Z3373,(R Z7244 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z966,(R Z4781 u78 78),Z966,Z966⟩,⟨(R u68 Z1857 68),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),(R Z6568 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3641,(R (R Z7485 u46 46) u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R Z7574 u46 46),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),(R Z5663 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2833 117),(R Z6670 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3876,(R (R Z7839 u46 46) u64 64),(R u65 Z206 65)⟩,⟨Z1174,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1174,Z1174⟩,⟨(R Z2078 u112 112),(R Z5819 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2951 57),Z6904,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4294 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1420 u32 32),(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6142 u10 10),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7112 u10 10),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4570 u106 106),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1724,(R (R Z5590 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2668,Z6406,Z2668,Z2668⟩,⟨Z3469,Z7357,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R Z7656 u46 46),(R u65 Z30 65)⟩,⟨Z1070,(R Z4847 u78 78),Z1070,Z1070⟩,⟨Z1959,(R Z5725 u112 112),Z1959,Z1959⟩,⟨Z2882,Z6725,Z2882,Z2882⟩⟩,⟨⟨Z254,(R (R (R Z3997 u32 32) u78 78) u96 96),Z254,Z254⟩,⟨Z1209,(R (R Z5201 u90 90) u112 112),Z1209,Z1209⟩,⟨(R Z2131 u106 106),(R Z5852 u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3028 121),(R Z6978 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1478,(R (R Z5381 u90 90) u106 106),Z1478,Z1478⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6206,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R u111 Z3243 111),(R (R Z7136 u10 10) u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4654 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,(R (R Z5606 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2709,Z6474,Z2709,Z2709⟩,⟨Z3531,Z7413,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3787,(R Z7728 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1108,(R (R Z4869 u78 78) u112 112),Z1108,Z1108⟩,⟨Z2004,(R (R Z5761 u106 106) u112 112),Z2004,Z2004⟩,⟨(R u57 Z2914 57),(R Z6778 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4038 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u57 Z1254 57),(R (R Z5244 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u111 Z2222 111),Z6002,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3085,(R (R Z7052 u10 10) u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4447 u32 32) u96 96) u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1517,(R Z5411 u90 90),Z1517,Z1517⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6274,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3327,(R (R Z7172 u10 10) u64 64),Z3327,Z3327⟩⟩,⟨⟨Z917,Z4722,Z917,Z917⟩,⟨(R u4 Z1827 4),(R (R Z5622 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),Z6541,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3591,Z7462,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3833,(R Z7764 u46 46),(R u68 Z165 68)⟩,⟨Z1137,(R Z4894 u78 78),Z1137,Z1137⟩,⟨Z2040,(R Z5789 u112 112),Z2040,Z2040⟩,⟨(R u121 Z2935 121),(R Z6844 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4228 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1373 91),(R Z5285 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2249,Z6074,Z2249,Z2249⟩,⟨Z3103,(R Z7077 u10 10),Z3103,Z3103⟩⟩,⟨⟨Z655,(R (R Z4467 u32 32) u96 96),Z655,Z655⟩,⟨(R u79 Z1593 79),Z5538,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2585,Z6342,Z2585,Z2585⟩,⟨Z3385,Z7252,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4789 u78 78) u90 90) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),(R (R (R Z5638 u32 32) u96 96) u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),Z6594,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3647,Z7501,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,Z7589,(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1925,Z5677,Z1925,Z1925⟩,⟨(R u117 Z2843 117),(R Z6685 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3880,(R Z7848 u64 64),(R u65 Z213 65)⟩,⟨Z1179,(R (R (R Z5121 u32 32) u96 96) u114 114),Z1179,Z1179⟩,⟨(R Z2082 u112 112),(R Z5825 u114 114),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2955 57),(R Z6916 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4370 u32 32) u96 96),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1447,(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114),Z1447,Z1447⟩,⟨(R Z2321 u47 47),(R (R Z6153 u10 10) u46 46),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3203,(R Z7118 u10 10),Z3203,Z3203⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4609,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1735,(R (R Z5594 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2672,Z6418,Z2672,Z2672⟩,⟨Z3488,(R Z7369 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R Z7672 u64 64),(R u65 Z34 65)⟩,⟨Z1088,(R (R Z4852 u78 78) u112 112),Z1088,Z1088⟩,⟨Z1968,(R Z5736 u112 112),Z1968,Z1968⟩,⟨Z2893,(R Z6734 u10 10),Z2893,Z2893⟩⟩,⟨⟨(R Z275 u78 78),(R Z4008 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1221,Z5231,Z1221,Z1221⟩,⟨(R (R Z2159 u10 10) u46 46),(R Z5958 u10 10),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u121 Z3039 121),(R Z7005 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4435 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1495,(R (R Z5390 u90 90) u112 112),Z1495,Z1495⟩,⟨(R u111 Z2438 111),Z6226,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3291,(R (R Z7148 u10 10) u46 46),Z3291,Z3291⟩⟩,⟨⟨Z864,(R Z4659 u112 112),Z864,Z864⟩,⟨Z1802,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1802,Z1802⟩,⟨(R Z2715 u114 114),(R Z6492 u64 64),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3546,(R Z7430 u46 46),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3799,(R Z7740 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,(R (R Z4877 u78 78) u114 114),Z1116,Z1116⟩,⟨Z2010,(R (R Z5769 u106 106) u112 112),Z2010,Z2010⟩,⟨(R u57 Z2920 57),(R Z6789 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4137 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R Z5261 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z6022,Z2230,Z2230⟩,⟨Z3090,(R Z7059 u10 10),Z3090,Z3090⟩⟩,⟨⟨Z599,(R (R Z4453 u32 32) u96 96),Z599,Z599⟩,⟨Z1535,(R (R Z5510 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6294,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,Z7195,Z3341,Z3341⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4758 u78 78) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1834 4),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),Z6549,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3596,Z7468,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3841,(R Z7790 u64 64),(R u68 Z169 68)⟩,⟨Z1155,(R Z4899 u78 78),Z1155,Z1155⟩,⟨Z2050,(R Z5800 u112 112),Z2050,Z2050⟩,⟨(R u121 Z2939 121),(R Z6870 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1384 91),(R Z5297 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2264,Z6094,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7083 u10 10),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z677 u10 10) u46 46),Z4494,(R (R Z677 u10 10) u46 46),(R (R Z677 u10 10) u46 46)⟩,⟨(R u91 Z1597 91),(R Z5552 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2635,Z6358,Z2635,Z2635⟩,⟨Z3422,(R Z7268 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4794 u78 78) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),Z6610,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3672,(R Z7511 u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,Z7607,(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1946 u46 46),(R Z5692 u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2847 117),(R (R Z6697 u46 46) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z225,Z3884,Z225,Z225⟩,⟨Z1183,(R (R Z5126 u32 32) u96 96),Z1183,Z1183⟩,⟨(R u57 Z2091 57),(R (R Z5841 u112 112) u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3000 57),(R Z6942 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z493,(R Z4396 u112 112),Z493,Z493⟩,⟨Z1453,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1453,Z1453⟩,⟨Z2328,Z6170,Z2328,Z2328⟩,⟨(R Z3208 u118 118),(R Z7126 u10 10),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z773,Z4630,Z773,Z773⟩,⟨(R Z1760 u106 106),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2679,Z6442,Z2679,Z2679⟩,⟨Z3496,(R Z7388 u46 46),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3762,(R Z7681 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1098,(R Z4856 u78 78),Z1098,Z1098⟩,⟨(R Z1975 u118 118),Z5748,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2903,(R Z6740 u10 10),Z2903,Z2903⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4022 u78 78) u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1231,(R (R Z5236 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2197,Z5974,Z2197,Z2197⟩,⟨Z3061,(R Z7027 u46 46),Z3061,Z3061⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4439 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1499,(R (R Z5398 u90 90) u112 112),Z1499,Z1499⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6246,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R Z3311 u112 112),(R (R Z7157 u10 10) u64 64),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z885,(R Z4668 u112 112),Z885,Z885⟩,⟨Z1813,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1813,Z1813⟩,⟨(R u53 Z2721 53),Z6506,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3563,Z7445,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3806,Z7749,(R u4 Z154 4)⟩,⟨(R Z1126 u118 118),(R (R Z4885 u78 78) u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u111 Z2014 111),(R (R Z5774 u106 106) u114 114),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2927 57),(R Z6805 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4170,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,Z5266,Z1299,Z1299⟩,⟨Z2239,Z6038,Z2239,Z2239⟩,⟨Z3095,(R Z7066 u10 10),Z3095,Z3095⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4458 u32 32) u96 96),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5514 u32 32) u96 96) u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6309,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3355,Z7207,Z3355,Z3355⟩⟩,⟨⟨(R u91 Z954 91),(R Z4765 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1848 68),(R (R Z5630 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),(R Z6556 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3632,(R Z7475 u46 46),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3860,Z7806,(R u68 Z173 68)⟩,⟨Z1160,(R Z5079 u90 90),Z1160,Z1160⟩,⟨Z2056,(R Z5804 u114 114),Z2056,Z2056⟩,⟨(R u121 Z2943 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z384,(R (R Z4274 u90 90) u106 106),Z384,Z384⟩,⟨(R u91 Z1391 91),Z5305,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2278,(R Z6110 u10 10),Z2278,Z2278⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7091 u10 10) u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4538,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1689 65),(R (R Z5566 u112 112) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z6370,Z2649,Z2649⟩,⟨Z3428,(R (R Z7289 u46 46) u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1885 53),(R (R Z5646 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2809 53),Z6630,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3679,(R Z7527 u46 46),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R Z7545 u64 64),(R u1 Z7 1)⟩,⟨(R u68 Z1010 68),(R (R Z4820 u78 78) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),(R (R Z5651 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2820 53),Z6654,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3873,Z7835,(R u1 Z186 1)⟩,⟨Z1165,Z5111,Z1165,Z1165⟩,⟨Z2068,Z5814,Z2068,Z2068⟩,⟨(R u57 Z2948 57),(R (R Z6897 u10 10) u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4288 u90 90) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5336 u90 90),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2293 u112 112),(R Z6129 u10 10),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7107 u10 10),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4563 u106 106) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1703 65),(R (R Z5587 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z6394,Z2665,Z2665⟩,⟨Z3451,(R Z7339 u46 46),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3732,(R Z7648 u46 46),(R u65 Z26 65)⟩,⟨(R u117 Z1065 117),(R (R Z4843 u78 78) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,(R Z5714 u106 106),Z1954,Z1954⟩,⟨Z2878,Z6717,Z2878,Z2878⟩⟩,⟨⟨Z249,(R (R Z3986 u78 78) u90 90),Z249,Z249⟩,⟨(R Z1206 u32 32),(R Z5176 u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2125 121),(R Z5848 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),Z6966,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R Z4426 u32 32) u96 96),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1473,(R Z5371 u90 90),Z1473,Z1473⟩,⟨Z2346,Z6193,Z2346,Z2346⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7132 u10 10),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4650 u112 112) u114 114),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1782,(R (R Z5603 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2697,Z6462,Z2697,Z2697⟩,⟨Z3505,Z7401,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3780,Z7695,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1103,(R (R Z4864 u78 78) u106 106),Z1103,Z1103⟩,⟨(R Z2001 u47 47),(R Z5757 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2908 u118 118),(R (R Z6747 u10 10) u64 64),(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4030 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 Z1242 57),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2216 111),Z5990,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R Z3075 u64 64),(R Z7043 u10 10),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1508,(R (R Z5407 u90 90) u114 114),Z1508,Z1508⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6262,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7166 u10 10) u64 64),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z4694,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1818,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R Z6530 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3585,(R Z7457 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3828,(R Z7758 u64 64),(R u68 Z162 68)⟩,⟨Z1132,(R (R Z4891 u78 78) u114 114),Z1132,Z1132⟩,⟨Z2033,(R Z5781 u106 106),Z2033,Z2033⟩,⟨(R u121 Z2932 121),(R Z6838 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4202 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1368 91),Z5281,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2246,Z6058,Z2246,Z2246⟩,⟨Z3100,(R Z7073 u10 10),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4463 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u91 Z1590 91),(R (R Z5519 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2581,Z6326,Z2581,Z2581⟩,⟨Z3375,Z7249,Z3375,Z3375⟩⟩,⟨⟨Z970,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),Z970,Z970⟩,⟨(R u68 Z1859 68),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),Z6570,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3642,(R Z7488 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,Z7576,(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),(R (R Z5665 u106 106) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2834 117),(R Z6673 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3877,(R Z7842 u64 64),(R u65 Z207 65)⟩,⟨Z1176,(R (R Z5118 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2079,(R Z5821 u112 112),Z2079,Z2079⟩,⟨(R u57 Z2952 57),Z6907,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4302 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1429 91),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6146 u10 10),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3196,(R Z7113 u10 10),Z3196,Z3196⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4582 u106 106),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1726,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1726,Z1726⟩,⟨Z2669,Z6409,Z2669,Z2669⟩,⟨Z3470,(R Z7358 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R Z7659 u64 64),(R u65 Z31 65)⟩,⟨Z1076,(R Z4848 u78 78),Z1076,Z1076⟩,⟨Z1961,(R (R Z5732 u112 112) u114 114),Z1961,Z1961⟩,⟨(R Z2883 u64 64),(R Z6727 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z257,(R (R (R Z3998 u32 32) u78 78) u96 96),Z257,Z257⟩,⟨Z1211,(R (R Z5222 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2138,(R Z5854 u114 114),Z2138,Z2138⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6981 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1479,(R (R Z5383 u90 90) u112 112),Z1479,Z1479⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6210,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R u111 Z3245 111),(R (R Z7141 u10 10) u46 46),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4655 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R (R Z5607 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2710,(R Z6478 u46 46),Z2710,Z2710⟩,⟨Z3534,Z7423,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3789,Z7733,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1110,(R (R Z4870 u78 78) u114 114),Z1110,Z1110⟩,⟨(R u111 Z2005 111),(R Z5766 u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z2916 57),Z6781,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4040 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5245 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2224,Z6006,Z2224,Z2224⟩,⟨Z3086,(R Z7053 u10 10),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4449 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1518,(R Z5412 u90 90),Z1518,Z1518⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6278 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3331,(R Z7184 u46 46),Z3331,Z3331⟩⟩,⟨⟨Z924,(R (R Z4752 u78 78) u90 90),Z924,Z924⟩,⟨(R u4 Z1828 4),(R (R Z5623 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),Z6542,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3593,Z7463,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3835,(R (R Z7765 u46 46) u64 64),(R u68 Z166 68)⟩,⟨Z1141,(R Z4895 u78 78),Z1141,Z1141⟩,⟨Z2044,(R (R Z5796 u112 112) u114 114),Z2044,Z2044⟩,⟨(R u121 Z2936 121),(R Z6847 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4258 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1374 91),(R Z5293 u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2253,Z6078,Z2253,Z2253⟩,⟨Z3104,(R (R Z7078 u10 10) u46 46),Z3104,Z3104⟩⟩,⟨⟨Z660,(R (R Z4468 u32 32) u96 96),Z660,Z660⟩,⟨Z1594,Z5539,Z1594,Z1594⟩,⟨Z2613,(R Z6346 u64 64),Z2613,Z2613⟩,⟨Z3386,(R Z7253 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4791 u78 78) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),(R Z6598 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3649,Z7502,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R Z7596 u64 64),(R u1 Z17 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1931,(R (R Z5687 u112 112) u114 114),Z1931,Z1931⟩,⟨(R u117 Z2844 117),(R Z6686 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3881,(R (R Z7851 u46 46) u64 64),(R u65 Z214 65)⟩,⟨Z1180,(R (R Z5122 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2083,(R (R Z5838 u112 112) u114 114),Z2083,Z2083⟩,⟨(R u57 Z2956 57),Z6934,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4372 u32 32) u96 96),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1448,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1448,Z1448⟩,⟨(R u111 Z2322 111),(R (R Z6154 u10 10) u46 46),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R Z3205 u118 118),(R Z7122 u10 10),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4622 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1736,(R (R Z5595 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2673,Z6422,Z2673,Z2673⟩,⟨Z3489,Z7372,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3758,(R Z7674 u46 46),Z35⟩,⟨Z1090,(R (R Z4853 u78 78) u114 114),Z1090,Z1090⟩,⟨(R Z1971 u118 118),(R Z5737 u112 112),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2894,(R Z6736 u10 10),Z2894,Z2894⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4010 u78 78) u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1224,Z5232,Z1224,Z1224⟩,⟨(R (R Z2161 u10 10) u46 46),Z5962,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7011,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4436 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1496,(R Z5393 u90 90),Z1496,Z1496⟩,⟨(R u111 Z2439 111),Z6234,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3292,(R Z7150 u10 10),Z3292,Z3292⟩⟩,⟨⟨Z873,(R Z4660 u112 112),Z873,Z873⟩,⟨Z1803,(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),Z1803,Z1803⟩,⟨(R Z2716 u114 114),Z6493,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3547,(R Z7433 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3800,(R Z7744 u46 46),(R u4 Z144 4)⟩,⟨Z1119,(R Z4879 u78 78),Z1119,Z1119⟩,⟨(R u111 Z2011 111),(R (R Z5770 u106 106) u112 112),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u57 Z2921 57),(R Z6792 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4138 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),Z5263,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2232 111),(R Z6026 u64 64),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3091,(R Z7060 u10 10),Z3091,Z3091⟩⟩,⟨⟨Z609,(R (R Z4454 u32 32) u96 96),Z609,Z609⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z5511 u32 32) u96 96) u106 106),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6298,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,(R Z7198 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4761 u78 78) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1836 4),(R (R Z5627 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),Z6550,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3611,(R Z7470 u46 46),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3854,(R (R Z7793 u46 46) u64 64),(R u68 Z170 68)⟩,⟨Z1156,(R Z4903 u78 78),Z1156,Z1156⟩,⟨Z2052,(R Z5801 u112 112),Z2052,Z2052⟩,⟨(R u121 Z2940 121),(R Z6873 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1388 91),(R Z5300 u114 114),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2266,(R Z6098 u64 64),Z2266,Z2266⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7085 u10 10),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4510,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5555,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2639,Z6361,Z2639,Z2639⟩,⟨Z3424,(R Z7277 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4795 u78 78) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1877 53),(R (R Z5643 u32 32) u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2806,(R Z6614 u46 46),Z2806,Z2806⟩,⟨Z3674,(R Z7518 u46 46),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,Z7618,(R u65 Z22 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1948 u46 46),(R Z5693 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2848 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z228,Z3885,Z228,Z228⟩,⟨Z1186,(R Z5158 u112 112),Z1186,Z1186⟩,⟨(R u57 Z2093 57),(R (R Z5842 u112 112) u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3001 57),(R Z6945 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4398 u114 114),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1469,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1469,Z1469⟩,⟨Z2330,Z6174,Z2330,Z2330⟩,⟨(R Z3209 u118 118),(R (R Z7127 u10 10) u64 64),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4634,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5599 u32 32) u96 96),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2681,(R Z6446 u64 64),Z2681,Z2681⟩,⟨Z3498,(R (R Z7394 u46 46) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,(R Z7683 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1099,(R (R Z4859 u78 78) u106 106),Z1099,Z1099⟩,⟨(R Z1976 u118 118),Z5750,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2904,(R Z6742 u10 10),Z2904,Z2904⟩⟩,⟨⟨Z281,(R (R Z4024 u78 78) u112 112),Z281,Z281⟩,⟨(R Z1232 u96 96),(R (R (R Z5237 u32 32) u96 96) u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2198,Z5978,Z2198,Z2198⟩,⟨Z3062,(R (R Z7033 u46 46) u64 64),Z3062,Z3062⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4440 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1500,(R (R Z5399 u90 90) u112 112),Z1500,Z1500⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6250,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨(R Z3312 u96 96),(R (R Z7159 u10 10) u46 46),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z887,(R Z4670 u112 112),Z887,Z887⟩,⟨Z1814,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1814,Z1814⟩,⟨(R u53 Z2724 53),Z6510,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3566,Z7448,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3808,(R Z7750 u46 46),(R u4 Z157 4)⟩,⟨(R Z1127 u118 118),(R (R Z4887 u78 78) u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u111 Z2021 111),(R (R Z5775 u106 106) u114 114),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2928 57),Z6819,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4178,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1310,(R (R Z5271 u106 106) u114 114),Z1310,Z1310⟩,⟨Z2242,Z6042,Z2242,Z2242⟩,⟨Z3096,(R (R Z7067 u10 10) u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4459 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z5515 u32 32) u96 96) u114 114),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6310,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3357,(R Z7211 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z956,(R Z4766 u78 78),Z956,Z956⟩,⟨(R u68 Z1851 68),(R (R Z5631 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),Z6561,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3633,(R Z7478 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3861,Z7810,(R u68 Z174 68)⟩,⟨Z1161,(R (R Z5081 u90 90) u112 112),Z1161,Z1161⟩,⟨Z2059,(R Z5806 u114 114),Z2059,Z2059⟩,⟨(R u121 Z2944 121),(R Z6883 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z387,(R Z4278 u90 90),Z387,Z387⟩,⟨(R u91 Z1392 91),Z5308,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6114 u10 10),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7094 u10 10) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4540,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u65 Z1692 65),(R Z5568 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6374,Z2658,Z2658⟩,⟨Z3430,(R Z7303 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4815 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),(R (R Z5647 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2810 53),Z6634,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3680,Z7529,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3692,(R Z7562 u46 46),(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1911 117),(R (R Z5652 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2821 53),(R Z6658 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3874,(R Z7836 u64 64),(R u1 Z187 1)⟩,⟨Z1167,(R (R Z5115 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2072,Z5815,Z2072,Z2072⟩,⟨(R u57 Z2949 57),(R (R Z6900 u10 10) u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4290 u90 90) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R (R Z5340 u32 32) u90 90) u96 96),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6130 u10 10),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7108 u10 10),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z4564 u106 106) u112 112),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1706,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1706,Z1706⟩,⟨Z2666,(R Z6398 u64 64),Z2666,Z2666⟩,⟨Z3454,(R Z7342 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,Z7650,(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R Z4844 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1955,Z5721,Z1955,Z1955⟩,⟨(R Z2880 u64 64),Z6719,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z250,(R (R Z3987 u78 78) u90 90),Z250,Z250⟩,⟨(R Z1207 u32 32),(R Z5177 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2126 121),(R Z5849 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3026 121),(R Z6967 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1474,(R (R (R Z5375 u90 90) u106 106) u112 112),Z1474,Z1474⟩,⟨Z2382,Z6194,Z2382,Z2382⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7133 u10 10) u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4651 u112 112) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R (R Z5604 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2698,Z6466,Z2698,Z2698⟩,⟨Z3527,Z7403,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3782,(R Z7696 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1104,(R (R Z4865 u78 78) u106 106),Z1104,Z1104⟩,⟨(R Z2002 u47 47),(R Z5758 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2909 u118 118),(R Z6760 u46 46),(R Z2909 u118 118),(R Z2909 u118 118)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4032 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u57 Z1245 57),(R (R Z5242 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u111 Z2220 111),Z5994,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3083,(R Z7048 u10 10),Z3083,Z3083⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4445 u32 32) u96 96) u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1509,(R Z5409 u90 90),Z1509,Z1509⟩,⟨(R (R u111 Z2448 111) u112 112),Z6266,(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,⟨Z3317,(R (R Z7168 u10 10) u46 46),Z3317,Z3317⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4702,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1822 4),(R (R Z5620 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),Z6537,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3586,(R Z7460 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3829,(R Z7759 u46 46),(R u68 Z163 68)⟩,⟨Z1134,(R (R Z4892 u78 78) u114 114),Z1134,Z1134⟩,⟨Z2038,(R Z5783 u106 106),Z2038,Z2038⟩,⟨(R u121 Z2933 121),Z6839,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4214 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1369 91),Z5282,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2247,Z6061,Z2247,Z2247⟩,⟨Z3101,(R Z7074 u10 10),Z3101,Z3101⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4465 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R (R Z5520 u32 32) u96 96),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2582,Z6330,Z2582,Z2582⟩,⟨Z3382,Z7250,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4787 u78 78) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z6578,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3644,Z7495,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R Z7577 u64 64),(R u1 Z14 1)⟩,⟨Z1023,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1023,Z1023⟩,⟨Z1919,(R Z5669 u106 106),Z1919,Z1919⟩,⟨(R u117 Z2835 117),(R Z6674 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3878,(R Z7844 u46 46),(R u65 Z208 65)⟩,⟨Z1177,(R (R Z5119 u32 32) u96 96),Z1177,Z1177⟩,⟨(R Z2080 u112 112),(R Z5822 u112 112),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z2953 57),Z6910,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4310 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1430 91),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6149 u10 10),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3197,(R (R Z7114 u10 10) u46 46),Z3197,Z3197⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4598 u114 114),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1729,(R (R (R Z5592 u32 32) u96 96) u114 114),Z1729,Z1729⟩,⟨Z2670,Z6410,Z2670,Z2670⟩,⟨Z3471,Z7360,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7662,(R u65 Z32 65)⟩,⟨Z1079,(R (R Z4849 u78 78) u106 106),Z1079,Z1079⟩,⟨Z1963,(R Z5733 u112 112),Z1963,Z1963⟩,⟨Z2890,(R Z6732 u10 10),Z2890,Z2890⟩⟩,⟨⟨Z264,(R (R (R Z3999 u32 32) u78 78) u96 96),Z264,Z264⟩,⟨Z1212,Z5224,Z1212,Z1212⟩,⟨(R Z2157 u46 46),Z5866,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3036 121),(R Z6997 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z546,(R (R Z4433 u32 32) u96 96),Z546,Z546⟩,⟨Z1481,(R (R Z5384 u90 90) u114 114),Z1481,Z1481⟩,⟨(R (R Z2398 u78 78) u112 112),Z6214,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R u111 Z3247 111),(R Z7145 u10 10),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4656 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1793,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1793,Z1793⟩,⟨(R Z2713 u114 114),Z6486,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3540,Z7424,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3794,(R Z7737 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1113,(R Z4871 u78 78),Z1113,Z1113⟩,⟨Z2007,(R Z5767 u106 106),Z2007,Z2007⟩,⟨(R u57 Z2917 57),Z6783,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z330,(R Z4042 u78 78),Z330,Z330⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5246 u32 32) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u111 Z2226 111),Z6010,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3088,(R Z7056 u10 10),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4450 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1519,(R Z5416 u90 90),Z1519,Z1519⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6286,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3333,(R Z7187 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R Z4755 u32 32) u78 78) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1831 4),(R (R Z5624 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),Z6545,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3594,(R Z7464 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3837,(R Z7768 u64 64),(R u68 Z167 68)⟩,⟨Z1143,(R Z4896 u78 78),Z1143,Z1143⟩,⟨Z2045,(R Z5797 u112 112),Z2045,Z2045⟩,⟨(R u121 Z2937 121),(R Z6852 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1375 91),(R Z5294 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2254,Z6082,Z2254,Z2254⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7080 u10 10),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z666,(R Z4486 u112 112),Z666,Z666⟩,⟨(R u79 Z1595 79),Z5540,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2623,Z6350,Z2623,Z2623⟩,⟨Z3388,Z7255,Z3388,Z3388⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4792 u78 78) u90 90) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1865,(R (R (R Z5640 u32 32) u96 96) u114 114),Z1865,Z1865⟩,⟨(R u53 Z2761 53),Z6602,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3651,Z7504,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R Z7601 u46 46),(R u1 Z18 1)⟩,⟨(R u53 Z1043 53),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1937,(R Z5688 u112 112),Z1937,Z1937⟩,⟨(R u117 Z2845 117),(R Z6687 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3882,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,(R (R Z5123 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u57 Z2086 57),(R (R Z5839 u112 112) u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2973 121),Z6936,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4374,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1449,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1449,Z1449⟩,⟨(R u111 Z2323 111),(R Z6162 u10 10),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R Z3206 u118 118),(R Z7123 u10 10),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z758,(R Z4624 u112 112),Z758,Z758⟩,⟨Z1738,(R (R Z5596 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2677,Z6430,Z2677,Z2677⟩,⟨Z3491,(R Z7384 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3759,(R Z7677 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,(R Z4854 u78 78),Z1093,Z1093⟩,⟨(R Z1973 u118 118),(R Z5740 u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2895,(R Z6738 u10 10),Z2895,Z2895⟩⟩,⟨⟨Z277,(R Z4016 u78 78),Z277,Z277⟩,⟨(R Z1229 u96 96),Z5233,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2162 u10 10) u46 46),Z5966,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7018 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4437 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1497,(R Z5395 u90 90),Z1497,Z1497⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6238,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3295,(R (R Z7151 u10 10) u64 64),Z3295,Z3295⟩⟩,⟨⟨Z879,(R Z4665 u112 112),Z879,Z879⟩,⟨Z1805,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1805,Z1805⟩,⟨Z2717,Z6494,Z2717,Z2717⟩,⟨Z3548,Z7439,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3801,Z7746,(R u4 Z152 4)⟩,⟨(R Z1124 u118 118),(R (R (R Z4883 u78 78) u112 112) u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u111 Z2012 111),(R (R Z5772 u106 106) u112 112),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2922 57),Z6794,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4158,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1289,Z5264,Z1289,Z1289⟩,⟨(R u111 Z2233 111),(R Z6030 u10 10),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3092,(R Z7062 u10 10),Z3092,Z3092⟩⟩,⟨⟨Z619,(R (R Z4455 u32 32) u96 96),Z619,Z619⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5512 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6302,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3352,(R Z7201 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u91 Z948 91),(R Z4763 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1837 4),(R (R Z5628 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),(R Z6553 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3613,(R Z7473 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3858,(R Z7796 u64 64),(R u68 Z171 68)⟩,⟨Z1157,(R (R Z5060 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2053,(R Z5802 u114 114),Z2053,Z2053⟩,⟨(R u121 Z2941 121),(R Z6874 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4266 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1389 91),Z5303,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2267,(R Z6102 u10 10),Z2267,Z2267⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7087 u10 10),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4530 u114 114),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u79 Z1599 79),Z5556,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2646,Z6362,Z2646,Z2646⟩,⟨Z3425,(R Z7282 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4796 u78 78) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),(R (R Z5644 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),Z6622,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3675,Z7520,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3725,Z7641,(R u65 Z23 65)⟩,⟨(R u117 Z1059 117),(R Z4838 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1949 u46 46),(R Z5695 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2857,(R (R Z6700 u46 46) u64 64),Z2857,Z2857⟩⟩,⟨⟨Z237,Z3886,Z237,Z237⟩,⟨Z1198,Z5163,Z1198,Z1198⟩,⟨(R u57 Z2095 57),(R Z5843 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),Z6946,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4421 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1470,(R Z5352 u90 90),Z1470,Z1470⟩,⟨(R u111 Z2332 111),Z6178,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3211,(R Z7128 u10 10),Z3211,Z3211⟩⟩,⟨⟨(R Z780 u15 15),Z4638,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5600 u32 32) u96 96),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2690,Z6450,Z2690,Z2690⟩,⟨Z3500,(R Z7397 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3775,(R (R Z7684 u46 46) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,(R (R (R Z4861 u78 78) u106 106) u112 112),Z1100,Z1100⟩,⟨Z1977,(R (R Z5754 u106 106) u112 112),Z1977,Z1977⟩,⟨Z2905,(R Z6743 u10 10),Z2905,Z2905⟩⟩,⟨⟨Z291,(R (R Z4026 u78 78) u114 114),Z291,Z291⟩,⟨(R Z1233 u96 96),(R (R Z5238 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2210 u47 47),Z5982,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3072,(R Z7038 u10 10),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1505,(R (R Z5401 u90 90) u112 112),Z1505,Z1505⟩,⟨(R u111 Z2444 111),Z6253,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R (R Z3313 u96 96) u112 112),(R (R Z7162 u10 10) u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z890,(R Z4674 u114 114),Z890,Z890⟩,⟨Z1815,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1815,Z1815⟩,⟨(R u53 Z2725 53),Z6514,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3568,(R Z7449 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3823,(R Z7753 u64 64),(R u4 Z158 4)⟩,⟨(R Z1128 u118 118),(R (R Z4888 u78 78) u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2026,(R (R Z5776 u106 106) u114 114),Z2026,Z2026⟩,⟨(R u57 Z2929 57),Z6823,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4182,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1311 u10 10),(R Z5273 u106 106),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2243,Z6046,Z2243,Z2243⟩,⟨Z3097,(R Z7070 u10 10),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4460 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1553,(R (R Z5516 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6314,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3359,Z7220,Z3359,Z3359⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4768 u78 78) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1853 68),(R (R (R (R Z5632 u32 32) u96 96) u112 112) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u117 Z2752 117) u118 118),Z6562,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,⟨Z3635,(R Z7479 u46 46),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z175,Z3862,(R Z7817 u64 64),Z175⟩,⟨Z1162,(R Z5084 u90 90),Z1162,Z1162⟩,⟨Z2060,Z5807,Z2060,Z2060⟩,⟨(R u121 Z2945 121),(R Z6889 u10 10),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4282 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1393 91),Z5310,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6118 u10 10),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3158,(R Z7095 u10 10),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z739 79),Z4550,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u65 Z1694 65),(R Z5570 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,Z6378,Z2660,Z2660⟩,⟨Z3443,(R Z7306 u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4816 u78 78) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R (R Z5648 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R Z6638 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3683,(R Z7530 u64 64),Z3683,Z3683⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36188 ok36188)
