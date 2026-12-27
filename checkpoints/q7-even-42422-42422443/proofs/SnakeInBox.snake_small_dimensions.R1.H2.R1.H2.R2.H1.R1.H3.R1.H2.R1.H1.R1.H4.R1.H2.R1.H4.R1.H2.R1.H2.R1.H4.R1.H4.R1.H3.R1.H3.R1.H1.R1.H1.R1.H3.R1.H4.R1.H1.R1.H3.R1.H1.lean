import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s32470 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211543) (lf 8117360110635189665818) (lf 90117)) (node (lf 105014031999119) (lf 1026937272199315540) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441185969377509408) (lf 131955220676686) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1876069) (lf 15235252318) (lf 1876069) (lf 1876069))) (node (node (lf 1384601) (lf 3342663) (lf 120957285662756) (lf 1384601)) (node (lf 7046832169) (lf 12482723868) (lf 7046832169) (lf 7046832169)) (node (lf 1663171) (lf 1135020364117262414) (lf 1663171) (lf 1663171)) (node (lf 1958091) (lf 7305604284502109274124) (lf 1958091) (lf 1958091))) (node (node (lf 11879456909) (lf 3187075) (lf 1540190) (lf 11879456909)) (node (lf 91277957943850287122169870) (lf 139648580960286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1974481) (lf 124803965763596) (lf 1974481) (lf 1974481)) (node (lf 1085497268139327664) (lf 87970459942926) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12416393365) (lf 1035922481221517356) (lf 12416393365) (lf 12416393365)) (node (lf 6936804533563976614036) (lf 11677679662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549287205854937112) (lf 124804905287706) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 1108019664322756792) (lf 990895282047385620) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1138823) (lf 3244321) (lf 936833391197290522) (lf 1138823)) (node (lf 2617548835) (lf 1080989263820882020) (lf 2617548835) (lf 2617548835)) (node (lf 11953940565910847266820) (lf 16107044954) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 131407277777095) (lf 124807858077766) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13624369291) (lf 3490135) (lf 120957419880486) (lf 13624369291)) (node (lf 3959791659) (lf 113255738097692) (lf 3959791659) (lf 3959791659)) (node (lf 15906414733) (lf 1144030862041104468) (lf 15906414733) (lf 15906414733)) (node (lf 1974509) (lf 846773496364531724) (lf 1974509) (lf 1974509))) (node (node (lf 14161207443) (lf 9059926021) (lf 108864805060676) (lf 14161207443)) (node (lf 7010555477762724118670) (lf 9371900839435329765406) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51133264076869) (lf 124804099981326) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007219) (lf 882783598598979598) (lf 2007219) (lf 2007219))) (node (node (lf 102815008776331) (lf 12080685108) (lf 102815008776331) (lf 102815008776331)) (node (lf 11585104751532957843482) (lf 963865983809404974) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777817) (lf 1130524463487221792) (lf 1777817) (lf 1777817)) (node (lf 14020088513050675347548) (lf 9932881940) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1220741) (lf 3457325) (lf 8117396142730743578656) (lf 1220741)) (node (lf 125905692565667) (lf 1144052852877934716) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 9298086856935755857978) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282128667113555558440) (lf 1044959922884509788) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81604190059559036492267526) (lf 3244383) (lf 891809489551409200) (lf 81604190059559036492267526)) (node (lf 11068262641749675245580) (lf 1144031961552699420) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100949364644900102929465358) (lf 9372026971011221946454) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 108861046964236) (lf 8523735119) (lf 8523735119))) (node (node (lf 954862087049461892) (lf 117656804573212) (lf 13959413840) (lf 954862087049461892)) (node (lf 132503030849681) (lf 9371729710346070769708) (lf 132503030849681) (lf 132503030849681)) (node (lf 134705007206549) (lf 1130524462681915412) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852564565) (lf 7674521155976508391444) (lf 7852564565) (lf 7852564565))) (node (node (lf 10478164982626875818004) (lf 15301910628) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 139100906021045) (lf 12080332852) (lf 139100906021045) (lf 139100906021045)) (node (lf 2072797) (lf 1022413883576811558) (lf 2072797) (lf 2072797)) (node (lf 140204511707326) (lf 720658410059857942) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 598033) (lf 3522875) (lf 936836689732173856) (lf 598033)) (node (lf 127005338443943) (lf 954857684640038940) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094345) (lf 9298239979323086733370) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 6789068428839538032652) (lf 893027) (lf 893027))) (node (node (lf 1187857) (lf 3359083) (lf 12348801080) (lf 1187857)) (node (lf 103915460010125) (lf 95668115193886) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434569) (lf 9372081028500401651824) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 846759202847375374) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 927828393717252126) (lf 1253401) (lf 1253401)) (node (lf 837768498751226002) (lf 954857685043019820) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441748119) (lf 1044959918186889238) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 8117288049742616723476) (lf 7986798679) (lf 7986798679))) (node (node (lf 34636696870927) (lf 1026922978548154426) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705583) (lf 8855473082258443518004) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832836817) (lf 96763667791920) (lf 14832836817) (lf 14832836817)) (node (lf 3260685) (lf 855766398881218582) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 90119) (lf 3326231) (lf 990895282450038810) (lf 90119)) (node (lf 855771900802154638) (lf 1026938369496236037) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1441185969377509408) (lf 125358553464916) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 107598678076771388835266596) (lf 1022438074443595838) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1138699) (lf 3490127) (lf 8117360117232259432486) (lf 1138699)) (node (lf 12416524455) (lf 737308) (lf 12416524455) (lf 12416524455)) (node (lf 14832771275) (lf 8855473096552094679118) (lf 14832771275) (lf 14832771275)) (node (lf 2056395) (lf 6051252709085342334988) (lf 2056395) (lf 2056395))) (node (node (lf 14027202705) (lf 3416479) (lf 891817186132803646) (lf 14027202705)) (node (lf 105015240155307) (lf 837756398149779486) (lf 105015240155307) (lf 105015240155307)) (node (lf 16174948497) (lf 1022399588314824718) (lf 16174948497) (lf 16174948497)) (node (lf 958515) (lf 846773496498749454) (lf 958515) (lf 958515))) (node (node (lf 14564139161) (lf 810743599364210734) (lf 14564139161) (lf 14564139161)) (node (lf 9002857884217955877012) (lf 138550143057966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384981) (lf 16845586458) (lf 14564384981) (lf 14564384981)) (node (lf 1024123) (lf 8117423157731438084116) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1204363) (lf 3195173) (lf 990876586725834778) (lf 1204363)) (node (lf 12013838499) (lf 1144039658738401380) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 131956697071716) (lf 15369576645) (lf 15369576645)) (node (lf 135805189808295) (lf 1022435876628267088) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 3277145) (lf 8560118009296671146032) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 1135020364117164060) (lf 11745468587) (lf 11745468587)) (node (lf 1062963874826322060) (lf 1035945568885227606) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 15906676909) (lf 101164465455116) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 98959536390149) (lf 7969930297422576746566) (lf 1220629)) (node (lf 8781505959783715618958) (lf 9371909846634584522782) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632900) (lf 1022399588717477908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023603) (lf 108861181181966) (lf 2023603) (lf 2023603))) (node (node (lf 102265185853578) (lf 13825531982) (lf 102265185853578) (lf 102265185853578)) (node (lf 105016045559979) (lf 1026916379263713326) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961242) (lf 15235022880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054572732) (lf 846761402407534614) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 188423) (lf 3457327) (lf 990895282852692000) (lf 188423)) (node (lf 125906229469349) (lf 837756396002066460) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 8855392020763685584954) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659625) (lf 1859678) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 81605370723245044522893318) (lf 3514795) (lf 118759067680816) (lf 81605370723245044522893318)) (node (lf 97318390292645) (lf 139646433181724) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967751) (lf 1135032458745249882) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114734831) (lf 118756651761676) (lf 17114734831) (lf 17114734831))) (node (node (lf 10256524826167014998022) (lf 125353386082332) (lf 14764720220) (lf 10256524826167014998022)) (node (lf 1080961229026328744) (lf 11543461932) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9002984002601856041108) (lf 16845537300) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007269) (lf 6493947549655459119124) (lf 2007269) (lf 2007269))) (node (node (lf 18144022454287) (lf 16107044869) (lf 18144022454287) (lf 18144022454287)) (node (lf 1135011022429913260) (lf 7822257255745224917044) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 52232909938719) (lf 1022425978204897318) (lf 52232909938719) (lf 52232909938719)) (node (lf 3514795) (lf 8117315072439892623382) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1106053) (lf 3506497) (lf 120957017227296) (lf 1106053)) (node (lf 1035920284480454790) (lf 1080958476085461020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270279) (lf 8855392031758801862734) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 666609716973174796) (lf 909387) (lf 909387))) (node (node (lf 5435957263) (lf 3375473) (lf 972885284268736580) (lf 5435957263)) (node (lf 8707709976289488486564) (lf 7600869293167915466782) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226540187664) (lf 1022401787203895308) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13577312605488242360368) (lf 5903651735997144842254) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5972893719) (lf 1026907585385365534) (lf 5972893719) (lf 5972893719)) (node (lf 64325255864341) (lf 1080958476085837868) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 1130491477735243802) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 7674584206371291693076) (lf 17114783975) (lf 17114783975))) (node (node (lf 52228882882575) (lf 113258758094926) (lf 52228882882575) (lf 52228882882575)) (node (lf 140200551866543) (lf 116560715481146) (lf 140200551866543) (lf 140200551866543)) (node (lf 14765719760) (lf 16845766704) (lf 14765719760) (lf 14765719760)) (node (lf 3211535) (lf 114359276273686) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548875) (lf 3277083) (lf 8117423161029972967450) (lf 548875)) (node (lf 2214846489) (lf 1144031961552699397) (lf 2214846489) (lf 2214846489)) (node (lf 14161584323) (lf 14362034262) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 16845881406) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9597722763) (lf 3260753) (lf 101166210285606) (lf 9597722763)) (node (lf 15637749925) (lf 16912449564) (lf 15637749925) (lf 15637749925)) (node (lf 14832722061) (lf 9372026966613175435342) (lf 14832722061) (lf 14832722061)) (node (lf 1941613) (lf 846764700271378444) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 3539325) (lf 972881979425620030) (lf 1812111379)) (node (lf 131403519221927) (lf 927828390697353246) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107619411) (lf 1022407284896333838) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 828740403070435342) (lf 811091) (lf 811091))) (node (node (lf 50031738724379) (lf 927837189676056622) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825639449) (lf 9297996778346138517550) (lf 3825639449) (lf 3825639449)) (node (lf 1777879) (lf 1022418281220735008) (lf 1777879) (lf 1777879)) (node (lf 2072827) (lf 107762072190996) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597587) (lf 3211559) (lf 7674584212968361459744) (lf 1597587)) (node (lf 1351717) (lf 1135039056419192944) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 139653412798566) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 15235416144) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11610988683) (lf 3440987) (lf 103365904941104) (lf 11610988683)) (node (lf 11745452195) (lf 1026937269984591900) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 8486529212276024311894) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 103363489021964) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 102258473926661) (lf 972886377472131142) (lf 83418980732527781374738436)) (node (lf 62125695688749) (lf 1144001175227154462) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307530389) (lf 1022408384810631188) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859795) (lf 990869989656068110) (lf 1859795) (lf 1859795))) (node (node (lf 51129505521691) (lf 14362386518) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015911276699) (lf 9298185929530488422446) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810525) (lf 124807187562532) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529118) (lf 84672461881366) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1237127) (lf 3211577) (lf 8117423164328507850784) (lf 1237127)) (node (lf 8412526037914533249156) (lf 86867458637852) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528773) (lf 9298122885732774887482) (lf 4899528773) (lf 4899528773)) (node (lf 15638257833) (lf 5534662810227242549260) (lf 15638257833) (lf 15638257833))) (node (node (lf 96217938911371) (lf 3359079) (lf 855787295641944120) (lf 96217938911371)) (node (lf 95119232770189) (lf 1135033558256893980) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 1135039055815114842) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 127552744914956) (lf 16040911055) (lf 16040911055))) (node (node (lf 118207768879251) (lf 131948911755269) (lf 118207768879251) (lf 118207768879251)) (node (lf 1080961228892078224) (lf 138550008840236) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775721031) (lf 1022407285433204758) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549845) (lf 8117261028144852451348) (lf 16980549845) (lf 16980549845))) (node (node (lf 34636831121431) (lf 16912449541) (lf 34636831121431) (lf 34636831121431)) (node (lf 1564735) (lf 963869282344288308) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 1044959919260631078) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211529) (lf 8117396137233185439766) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646727) (lf 3227973) (lf 8117315080136474017828) (lf 1646727)) (node (lf 2751782949) (lf 927837185984806940) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 8412679181188222074958) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 7305586270103599759372) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288604689) (lf 3482023) (lf 108864268386374) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 113260301500446) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448465) (lf 1022413881831981068) (lf 14027448465) (lf 14027448465)) (node (lf 132507057856689) (lf 84671925010446) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3825475609) (lf 1134993976576671774) (lf 3825475609) (lf 3825475609)) (node (lf 101716973740181) (lf 9298239971626505338924) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270019068054) (lf 124807187480602) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577798329) (lf 846773496901402644) (lf 16577798329) (lf 16577798329))) (node (node (lf 88521357615247) (lf 1080977169192976462) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650796044462) (lf 126456320278586) (lf 139650796044462) (lf 139650796044462)) (node (lf 14497218720) (lf 124806918553656) (lf 14497218720) (lf 14497218720)) (node (lf 3326223) (lf 127553416003606) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 107762474844186) (lf 77978150488493595035746308)) (node (lf 10625473221738958618640) (lf 138547525812314) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8338874188302428700867) (lf 138552827412566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 16845930564) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403045515) (lf 3490133) (lf 104464745218086) (lf 10403045515)) (node (lf 8560118009301034123428) (lf 963872580610506780) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906611409) (lf 9371909876321398472788) (lf 15906611409) (lf 15906611409)) (node (lf 8389501029) (lf 87970325725196) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013707411) (lf 3441023) (lf 127556100358206) (lf 12013707411)) (node (lf 105015105904783) (lf 9371873817837565493278) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134467) (lf 1022425976594284558) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 855762000834707470) (lf 2023669) (lf 2023669))) (node (node (lf 85232590831888008332066826) (lf 1080959577006932014) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101716906541208) (lf 9298086850338686091310) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564368585) (lf 1022425977802244128) (lf 14564368585) (lf 14564368585)) (node (lf 14020088513050675347548) (lf 114359142055956) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 172037) (lf 3326247) (lf 7674638256163890004000) (lf 172037)) (node (lf 88255274378863047984037892) (lf 1144046255204073479) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393167559) (lf 7822347331036307374138) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273498665) (lf 1044959922616074328) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 25840603766799) (lf 3178845) (lf 104465416306736) (lf 25840603766799)) (node (lf 12550758539) (lf 117653784674332) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784527) (lf 8855473100950141190230) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584210991) (lf 855760901323079692) (lf 7584210991) (lf 7584210991))) (node (node (lf 117110136316053) (lf 116553869918213) (lf 127556637229126) (lf 117110136316053)) (node (lf 97318524526761) (lf 9372080983420424912926) (lf 97318524526761) (lf 97318524526761)) (node (lf 134704738771141) (lf 1022425976996937748) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 5682272796012252938260) (lf 2007157) (lf 2007157))) (node (node (lf 18143888187405) (lf 1089626) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150619963546) (lf 9298239972726016966702) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556701) (lf 124805576376356) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457101795695841518534718) (lf 846764700942467094) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 335877) (lf 3391803) (lf 107762877497376) (lf 335877)) (node (lf 10846892702916925472774) (lf 1134993975837704220) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416069) (lf 1135009369000984634) (lf 5436416069) (lf 5436416069)) (node (lf 16175145161) (lf 639588119208902668) (lf 16175145161) (lf 16175145161))) (node (node (lf 7600770206283894702214) (lf 3506535) (lf 855785090578890808) (lf 7600770206283894702214)) (node (lf 130304007577765) (lf 1144052852273938460) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416656526) (lf 9372026978707803340900) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040714415) (lf 81373390077966) (lf 16040714415) (lf 16040714415))) (node (node (lf 7895918115861830975622) (lf 139647037456412) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170915) (lf 927836087278747692) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 1022435872735952918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443416757) (lf 6789122476433113088020) (lf 16443416757) (lf 16443416757))) (node (node (lf 52231030448159) (lf 17046683653) (lf 52231030448159) (lf 52231030448159)) (node (lf 4228243487) (lf 1080962874132348980) (lf 4228243487) (lf 4228243487)) (node (lf 12913148743045081579550) (lf 1022425978875985968) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326217) (lf 891816090379272214) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646725) (lf 3162439) (lf 8117396144929766834212) (lf 1646725)) (node (lf 3288670245) (lf 1080959575597105180) (lf 3288670245) (lf 3288670245)) (node (lf 8560262142083443769540) (lf 9371909873022863589454) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941707) (lf 6051225687487578062860) (lf 1941707) (lf 1941707))) (node (node (lf 10805715087) (lf 3473779) (lf 990910677894529112) (lf 10805715087)) (node (lf 26941189316623) (lf 125354929586206) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448465) (lf 1022425976460066828) (lf 14027448465) (lf 14027448465)) (node (lf 1085498367919587504) (lf 7010483402019495477262) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805780631) (lf 783720902222528556) (lf 10805780631) (lf 10805780631)) (node (lf 103916265447573) (lf 102266258800686) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 1022431474957811738) (lf 1777753) (lf 1777753)) (node (lf 15638143161) (lf 101165002326036) (lf 15638143161) (lf 15638143161))) (node (node (lf 105014166282383) (lf 1144027563506122759) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228325425) (lf 116562057658446) (lf 4228325425) (lf 4228325425)) (node (lf 1876195) (lf 124807858847814) (lf 1876195) (lf 1876195)) (node (lf 3277077) (lf 8117288053041151606810) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3227927) (lf 96767358402586) (lf 155653)) (node (lf 720663361889681550) (lf 1026937272333533268) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 175926021652528) (lf 138552290541646) (lf 175926021652528) (lf 175926021652528)) (node (lf 57731139018789) (lf 127558584074344) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1646745) (lf 3408207) (lf 11006623780) (lf 1646745)) (node (lf 7046897705) (lf 13825064988) (lf 7046897705) (lf 7046897705)) (node (lf 1663115) (lf 1144027563506221134) (lf 1663115) (lf 1663115)) (node (lf 1958059) (lf 8117261023746805940236) (lf 1958059) (lf 1958059))) (node (node (lf 14026940557) (lf 3219847) (lf 15570796648) (lf 14026940557)) (node (lf 91277957943850287122137102) (lf 7600896314765679738910) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712273) (lf 1044959917515800588) (lf 1712273) (lf 1712273)) (node (lf 974965) (lf 846767998940528654) (lf 974965) (lf 974965))) (node (node (lf 14563877013) (lf 1080958477495304236) (lf 14563877013) (lf 14563877013)) (node (lf 9002857885867424759972) (lf 125356003328046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691760790363645214744) (lf 137999044821018) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 135255501242552) (lf 103364025892884) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 1204359) (lf 3277089) (lf 114359544709146) (lf 1204359)) (node (lf 3422871587) (lf 1135032459349426276) (lf 3422871587) (lf 3422871587)) (node (lf 14295802051) (lf 16912449626) (lf 14295802051) (lf 14295802051)) (node (lf 131407277777063) (lf 1044959921408114758) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7453250302387237781643) (lf 3178841) (lf 11140841510) (lf 7453250302387237781643)) (node (lf 3020251147) (lf 1026933971449659420) (lf 3020251147) (lf 3020251147)) (node (lf 15906611341) (lf 9372026969911710318676) (lf 15906611341) (lf 15906611341)) (node (lf 16175177901) (lf 96766418878476) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013756563) (lf 116557292929029) (lf 936856480941473860) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 963857187716382750) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51133264076821) (lf 1044959917650018318) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056439) (lf 7969885230639977381902) (lf 2056439) (lf 2056439))) (node (node (lf 837756402512576650) (lf 12483338298) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11585104749883086422042) (lf 8855401021365870575662) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52233044189211) (lf 124805307940896) (lf 52233044189211) (lf 52233044189211)) (node (lf 139104127525053) (lf 127553281785876) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1351813) (lf 3522861) (lf 828750298675085344) (lf 1351813)) (node (lf 125906229436579) (lf 783713199668314140) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 9371873833230728282170) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960214593576) (lf 15235514460) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 81605370651179753903570950) (lf 3277151) (lf 108863462883376) (lf 81605370651179753903570950)) (node (lf 11068532859376786292772) (lf 126450683035676) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100949364644900102929432590) (lf 9372081014206750490710) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735087) (lf 936825694615896076) (lf 8523735087) (lf 8523735087))) (node (node (lf 954862087250813060) (lf 9060433948) (lf 127557308317776) (lf 954862087250813060)) (node (lf 132503030833321) (lf 113261241024556) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002018649834406084) (lf 124804502634516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852564533) (lf 8117243013746342936596) (lf 7852564533) (lf 7852564533))) (node (node (lf 10478164980977407000588) (lf 15435874309) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139100906021037) (lf 125356405981236) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980353237) (lf 1022418281623388198) (lf 16980353237) (lf 16980353237)) (node (lf 1148555360443678910) (lf 8560009908611962896406) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 598041) (lf 3350935) (lf 114359947362336) (lf 598041)) (node (lf 127005338427555) (lf 963864884028997660) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047159881) (lf 9372080998813587701818) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 846758103201513484) (lf 893003) (lf 893003))) (node (node (lf 1140973581) (lf 3391851) (lf 990896384243367998) (lf 1140973581)) (node (lf 130304812884133) (lf 7600842271570151194654) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434513) (lf 1022395190134030348) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510992464) (lf 7305586271203111387150) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910037) (lf 954849991481524254) (lf 1677910037) (lf 1677910037)) (node (lf 1482805) (lf 963864884297777196) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 15234940950) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089207) (lf 720657310548230164) (lf 2089207) (lf 2089207))) (node (node (lf 52228882915343) (lf 1035930177937129530) (lf 52228882915343) (lf 52228882915343)) (node (lf 69823216705567) (lf 9372026952319524274228) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832836769) (lf 1044959919931719728) (lf 14832836769) (lf 14832836769)) (node (lf 3293453) (lf 104463671476246) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548871) (lf 3162395) (lf 103364428546074) (lf 548871)) (node (lf 855771350710796430) (lf 1026938371845161046) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 175925618933792) (lf 131955623329876) (lf 175925618933792) (lf 175925618933792)) (node (lf 134705812644005) (lf 1130524465500487742) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1006739467) (lf 3178833) (lf 8560081975002093977638) (lf 1006739467)) (node (lf 15637749927) (lf 15301640220) (lf 15637749927) (lf 15637749927)) (node (lf 14027415693) (lf 9298194954321929224270) (lf 14027415693) (lf 14027415693)) (node (lf 2056363) (lf 6125039685380314759180) (lf 2056363) (lf 2056363))) (node (node (lf 7674638256168252850316) (lf 3441021) (lf 108864402407486) (lf 7674638256168252850316)) (node (lf 97318524510351) (lf 9371783745845017919518) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 1022401787338113038) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 7305703364793423233038) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 11678031918) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424645268) (lf 139649654702126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441764553) (lf 1022407286104293408) (lf 119311441764553) (lf 119311441764553)) (node (lf 1040507) (lf 855765299369590804) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335435) (lf 3227941) (lf 120956614574106) (lf 1335435)) (node (lf 11476983971) (lf 1135033558861054054) (lf 11476983971) (lf 11476983971)) (node (lf 15369674949) (lf 138553766936676) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266394310) (lf 1022438075651555408) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887580933094851559428) (lf 3342681) (lf 101166881374256) (lf 9887580933094851559428)) (node (lf 11611234467) (lf 1144027563506122780) (lf 11611234467) (lf 11611234467)) (node (lf 1062970472298791052) (lf 1080981565830021206) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 2072813) (lf 855787292689154060) (lf 2072813) (lf 2072813))) (node (node (lf 29139004497941) (lf 1089564) (lf 8117504250012521594950) (lf 29139004497941)) (node (lf 8781505959233624260750) (lf 1035914782559649822) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632852) (lf 1022401787740766228) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056419) (lf 8117504219226196017166) (lf 2056419) (lf 2056419))) (node (node (lf 102264984453258) (lf 14227767301) (lf 102264984453258) (lf 102264984453258)) (node (lf 105016045559963) (lf 1080959575597465646) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357895706) (lf 16845635616) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548160517701820) (lf 7010456384819777716246) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 319495) (lf 3309873) (lf 103364831199264) (lf 319495)) (node (lf 125906229502117) (lf 927828389891653660) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489772093574) (lf 9298113878533520130106) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175145191) (lf 2056286) (lf 16175145191) (lf 16175145191))) (node (node (lf 96217938927759) (lf 3375461) (lf 120958090969136) (lf 96217938927759)) (node (lf 103915728511147) (lf 1080989262411497500) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858267791) (lf 1144039658134208602) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194319) (lf 990868890144440332) (lf 16175194319) (lf 16175194319))) (node (node (lf 84023517438318590189256710) (lf 126452763508764) (lf 127558113624156) (lf 84023517438318590189256710)) (node (lf 8855234388183685070992) (lf 125355869110316) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9003002017000365523092) (lf 1022401787874983958) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007253) (lf 6789095454835348815892) (lf 2007253) (lf 2007253))) (node (node (lf 34636831121435) (lf 16107217008) (lf 34636831121435) (lf 34636831121435)) (node (lf 138551150198964) (lf 927840485325258804) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364451407) (lf 1022431475763118118) (lf 69825364451407) (lf 69825364451407)) (node (lf 3547567) (lf 846773497035620374) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187975) (lf 3522881) (lf 1044923081460269088) (lf 1187975)) (node (lf 1035923583082487942) (lf 1135001672419213340) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012103) (lf 9298113889528636407886) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 81373255860236) (lf 909355) (lf 909355))) (node (node (lf 2214731789) (lf 3408241) (lf 990899682778251332) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 7822230222052832739358) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513271052884049936) (lf 1022405085738827788) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 13577312604388730732592) (lf 6493947546356924235790) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214797333) (lf 1035914784640122910) (lf 2214797333) (lf 2214797333)) (node (lf 11363716797751741530148) (lf 1135001672419590188) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135804116066455) (lf 1022407285701640218) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 8117306064141126238228) (lf 17114783959) (lf 17114783959))) (node (node (lf 52231030431767) (lf 1026933971449659397) (lf 52231030431767) (lf 52231030431767)) (node (lf 140200551866527) (lf 117660227125306) (lf 140200551866527) (lf 140200551866527)) (node (lf 120960776274080) (lf 1022425979412856888) (lf 120960776274080) (lf 120960776274080)) (node (lf 3244303) (lf 990874387702579222) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3375389) (lf 855768597904474138) (lf 286739)) (node (lf 2214846481) (lf 1144031962157006934) (lf 2214846481) (lf 2214846481)) (node (lf 13624729795) (lf 125358687682646) (lf 13624729795) (lf 13624729795)) (node (lf 8707908163813707907236) (lf 1022425980218163268) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10403029131) (lf 3293521) (lf 855787294433984550) (lf 10403029131)) (node (lf 12416589993) (lf 17046683676) (lf 12416589993) (lf 12416589993)) (node (lf 14832771269) (lf 9372081009808703979598) (lf 14832771269) (lf 14832771269)) (node (lf 7584194661) (lf 7010483400919983849484) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812127763) (lf 3359103) (lf 118760007204926) (lf 1812127763)) (node (lf 105015240155279) (lf 8486430102297896402974) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 1022408384407977998) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 855787292823371790) (lf 811059) (lf 811059))) (node (node (lf 50031738740763) (lf 963865986829303854) (lf 50031738740763) (lf 50031738740763)) (node (lf 1405154423310975000) (lf 9371783754641110941742) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14564384921) (lf 124807187529760) (lf 14564384921) (lf 14564384921)) (node (lf 2089211) (lf 891794096388620308) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597603) (lf 3227943) (lf 8117306070738196004896) (lf 1597603)) (node (lf 55528894308389) (lf 1135039056553410672) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 138554572243056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 16846028880) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11611021453) (lf 3473755) (lf 12617908272) (lf 11611021453)) (node (lf 12550791339) (lf 1035944469373550620) (lf 12550791339) (lf 12550791339)) (node (lf 44535523139599) (lf 8855464093750886432854) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211047) (lf 12617613324) (lf 7584211047) (lf 7584211047))) (node (node (lf 83418980840614172431630340) (lf 113254932381701) (lf 990900775981645894) (lf 83418980840614172431630340)) (node (lf 7583703087) (lf 8855464062964560855070) (lf 7583703087) (lf 7583703087)) (node (lf 121510330785989) (lf 1022413882368851988) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859763) (lf 120955809267726) (lf 1859763) (lf 1859763))) (node (node (lf 15944730714125) (lf 14362001415) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 9371972905825460846638) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718605909) (lf 1022421580024102948) (lf 68725718605909) (lf 68725718605909)) (node (lf 14093884496544902529086) (lf 6051252714582900473878) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1368199) (lf 3277113) (lf 855771896439357472) (lf 1368199)) (node (lf 8412526040113556504708) (lf 1026907583170199580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416071) (lf 9371909862027747311674) (lf 5436416071) (lf 5436416071)) (node (lf 16175145189) (lf 5682236762817187397644) (lf 16175145189) (lf 16175145189))) (node (node (lf 113810124955787) (lf 3408231) (lf 990895284463304760) (lf 113810124955787)) (node (lf 103915460059277) (lf 1144040757645852700) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416656582) (lf 1144046255204073562) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040911023) (lf 5682263785514463297550) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171548823) (lf 138547525812252) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466419) (lf 139649520484396) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1022408384944848918) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549813) (lf 693635712783958036) (lf 16980549813) (lf 16980549813))) (node (node (lf 52229017165847) (lf 16912523388) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228341807) (lf 8486466143189543338036) (lf 4228341807) (lf 4228341807)) (node (lf 52232641437727) (lf 15235072038) (lf 52232641437727) (lf 52232641437727)) (node (lf 3227913) (lf 828744801116946454) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187973) (lf 3260741) (lf 846773497975144484) (lf 1187973)) (node (lf 3288670247) (lf 95663551791132) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 8486466157483194499150) (lf 14564335817) (lf 14564335817)) (node (lf 1958125) (lf 8117243009348296425484) (lf 1958125) (lf 1958125))) (node (node (lf 5436088337) (lf 3359091) (lf 13289095238) (lf 5436088337)) (node (lf 1433647) (lf 116558836432926) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 1022418279878557708) (lf 14027448521) (lf 14027448521)) (node (lf 132507057660081) (lf 6493974567954688507918) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972959257) (lf 1144001175697211422) (lf 5972959257) (lf 5972959257)) (node (lf 103915996995749) (lf 9372026947921477763116) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076770979996205891734) (lf 138001327013914) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577667257) (lf 7231916391796985692180) (lf 16577667257) (lf 16577667257))) (node (node (lf 105014166282395) (lf 1135020364855738446) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650796044446) (lf 131953878499386) (lf 139650796044446) (lf 139650796044446)) (node (lf 120960776274080) (lf 1044959920468590648) (lf 120960776274080) (lf 120960776274080)) (node (lf 3178773) (lf 6493974574551758274586) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 891797394923503642) (lf 1138821)) (node (lf 10805829785) (lf 139646903238746) (lf 10805829785) (lf 10805829785)) (node (lf 1613893) (lf 139652339056726) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 1022431477910601798) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476787339) (lf 3408215) (lf 8117450189224807006246) (lf 11476787339)) (node (lf 1400875) (lf 1144016568389681180) (lf 1400875) (lf 1400875)) (node (lf 14832771213) (lf 1026937269984641108) (lf 14832771213) (lf 14832771213)) (node (lf 7315693613) (lf 7674584201973245181964) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161191059) (lf 3473791) (lf 7674737355146901635140) (lf 14161191059)) (node (lf 105015105872015) (lf 954849988461625374) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1022431474152505358) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 104463134605326) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957989897477251090) (lf 1135002772535476270) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 1531963) (lf 954858784554647598) (lf 1531963) (lf 1531963)) (node (lf 1777877) (lf 1022431475360464928) (lf 1777877) (lf 1777877)) (node (lf 1711436586065756268) (lf 972858889681436692) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 303109) (lf 3375405) (lf 8117360113933724549152) (lf 303109)) (node (lf 88255274414891845003001860) (lf 1144052852273938437) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486189767) (lf 7896134307331279798330) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243913) (lf 15235481688) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 43432789811215) (lf 3244381) (lf 8117450194722365145136) (lf 43432789811215)) (node (lf 6862972516324592599178) (lf 1026938369496236060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232104534031) (lf 9298194958719975735382) (lf 52232104534031) (lf 52232104534031)) (node (lf 8523735143) (lf 104463000387596) (lf 8523735143) (lf 8523735143))) (node (node (lf 810731505810817156) (lf 116553869918215) (lf 972891875030270032) (lf 810731505810817156)) (node (lf 97318524526737) (lf 95669054717996) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311307415701) (lf 1022431474555158548) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566565) (lf 5903633724897170210836) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129505521685) (lf 737287) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224218816401005428890) (lf 9372026949020989390894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1567303803656110108) (lf 1044959919126413348) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 140204511772910) (lf 7010483406417541988374) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 598021) (lf 3440955) (lf 7674737335355692335136) (lf 598021)) (node (lf 88859811084653856798556166) (lf 1144001175226662940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 1144016568389943354) (lf 5973286981) (lf 5973286981)) (node (lf 16175145129) (lf 5903624713299868942348) (lf 16175145129) (lf 16175145129))) (node (node (lf 7600842263877932630150) (lf 3211625) (lf 104465953177656) (lf 7600842263877932630150)) (node (lf 103915728511117) (lf 6420241643651337650206) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074416623758) (lf 9372081021903331885156) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9372026984762097385646) (lf 5903633721598635327502) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 963853893275631750) (lf 783713205506916382) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148170899) (lf 8855364991469339918380) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 1022438071759241238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 846764700808249364) (lf 2023543) (lf 2023543))) (node (node (lf 17044242358287) (lf 17046741118) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341871) (lf 1135006070466101300) (lf 8523341871) (lf 8523341871)) (node (lf 12913288357382577635358) (lf 1022431476434206768) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3178765) (lf 972880883672088598) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253521) (lf 3211591) (lf 12617809956) (lf 1253521)) (node (lf 3825541157) (lf 12080021532) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 1026933971449757774) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 6493947545257412608012) (lf 1941675) (lf 1941675))) (node (node (lf 11879456911) (lf 3539315) (lf 118759873036376) (lf 11879456911)) (node (lf 34637904994319) (lf 126454441230366) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178595473) (lf 1022431474018287628) (lf 132505178595473) (lf 132505178595473)) (node (lf 8892402629997261095088) (lf 7674566188674247294990) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416393367) (lf 11543814188) (lf 12416393367) (lf 12416393367)) (node (lf 101716973625493) (lf 113261375242286) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603545) (lf 1022435873004388378) (lf 48934106603545) (lf 48934106603545)) (node (lf 135256306680024) (lf 855787293226024980) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 87421577519247) (lf 1144027564110495822) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228325409) (lf 117661569302606) (lf 4228325409) (lf 4228325409)) (node (lf 1892579) (lf 124808529936464) (lf 1892579) (lf 1892579)) (node (lf 3293461) (lf 720660609083113498) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 286725) (lf 3277079) (lf 101165404979226) (lf 286725)) (node (lf 855771900802187414) (lf 1080980466318344197) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 175926021652512) (lf 139651802185806) (lf 175926021652512) (lf 175926021652512)) (node (lf 107598678076773038304280644) (lf 1859772) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1646761) (lf 3440975) (lf 6789194543922755797030) (lf 1646761)) (node (lf 11342766245) (lf 14227767324) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 9298185947122674466894) (lf 13893198019) (lf 13893198019)) (node (lf 1859787) (lf 693631314737446924) (lf 1859787) (lf 1859787))) (node (node (lf 11879587985) (lf 3375485) (lf 882809986878046270) (lf 11879587985)) (node (lf 91277957943849737030778894) (lf 7822257243650597011486) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948497) (lf 15234859020) (lf 16174948497) (lf 16174948497)) (node (lf 958563) (lf 7305658328797149446158) (lf 958563) (lf 958563))) (node (node (lf 12416458905) (lf 1135001673023848492) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424759956) (lf 126455514972206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549287205854838808) (lf 1044959918455324698) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 134155989614776) (lf 12617678868) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1335431) (lf 3326241) (lf 972862188216320026) (lf 1335431)) (node (lf 11208532131) (lf 1144039658134208517) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 17046683738) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288167) (lf 15235334214) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1155085) (lf 3211609) (lf 127554489745446) (lf 1155085)) (node (lf 3959808043) (lf 1035941170838618140) (lf 3959808043) (lf 3959808043)) (node (lf 1062970472298791108) (lf 9372081013107238862932) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16980484325) (lf 7674674273965792755724) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161240211) (lf 94560953008133) (lf 8560226106682844512324) (lf 14161240211)) (node (lf 8781442908838841073806) (lf 8855401012569777553438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972254741) (lf 15234875406) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 8117459183229922230286) (lf 2023651) (lf 2023651))) (node (node (lf 86871821664394) (lf 13825515598) (lf 86871821664394) (lf 86871821664394)) (node (lf 94905178124557991190806554) (lf 9298122879135705120814) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909840411) (lf 137999447474208) (lf 52232909840411) (lf 52232909840411)) (node (lf 1139548161054703836) (lf 5903651740395191353366) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1613957) (lf 3359023) (lf 101165807632416) (lf 1613957)) (node (lf 99517413531813) (lf 810734797835190300) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 954865381624414266) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404901) (lf 16846127196) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81605370723237347941498886) (lf 3318163) (lf 8117504237917893689392) (lf 81605370723237347941498886)) (node (lf 11068532859376786292748) (lf 131948912263196) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100949364644899552838074382) (lf 1035953265466703962) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 114358605185036) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 125351036682245) (lf 120960775323736) (lf 1237015)) (node (lf 132503030833297) (lf 116559775957036) (lf 132503030833297) (lf 132503030833297)) (node (lf 8117540287063797563540) (lf 1044959918052671508) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852433461) (lf 82473304375316) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302559) (lf 15436128358) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 138550545711156) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909938767) (lf 124807187578918) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195139) (lf 87970996813846) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598057) (lf 3375425) (lf 118757993938976) (lf 598057)) (node (lf 783718705347707014) (lf 94564040146972) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13490512069) (lf 7896161339924160348238) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 7010429357724455305228) (lf 892971) (lf 892971))) (node (node (lf 2214731791) (lf 3457387) (lf 104466221875262) (lf 2214731791)) (node (lf 130303739076749) (lf 9371729702649489375262) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513254010252492816) (lf 1022398488668962828) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 13577312605488510992432) (lf 675618015739559950) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214797335) (lf 963857190736281630) (lf 2214797335) (lf 2214797335)) (node (lf 29140480991253) (lf 8855401020266358947884) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 16845553686) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023655) (lf 87970862596116) (lf 2023655) (lf 2023655))) (node (node (lf 52231030431771) (lf 954876376337989637) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216607263) (lf 9372080995515052818484) (lf 69823216607263) (lf 69823216607263)) (node (lf 14832771233) (lf 11811971120) (lf 14832771233) (lf 14832771233)) (node (lf 3326221) (lf 7674737329858134196246) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3195163) (lf 12617728026) (lf 155659)) (node (lf 1318945) (lf 1080981567373705302) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 138552693194836) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 138001460740158) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812045835) (lf 3211601) (lf 96768163708966) (lf 1812045835)) (node (lf 11879653541) (lf 15435874332) (lf 11879653541) (lf 11879653541)) (node (lf 14832722117) (lf 9371981930616901648462) (lf 14832722117) (lf 14832722117)) (node (lf 1663147) (lf 6493974566855176880140) (lf 1663147) (lf 1663147))) (node (node (lf 1204243) (lf 3473789) (lf 936853182406590526) (lf 1204243)) (node (lf 105015240155303) (lf 7822347315643144585246) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839167571) (lf 1130488178395004942) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 7674638246268285353998) (lf 974931) (lf 974931))) (node (node (lf 32437673631771) (lf 11678048302) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 7600896323561772761134) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 1022408385615937568) (lf 14564384981) (lf 14564384981)) (node (lf 1007707) (lf 104463537258516) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597579) (lf 3260709) (lf 10335535130) (lf 1597579)) (node (lf 12013854883) (lf 1135033558995271782) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 139653278580836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394278) (lf 124808529166416) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887652990688889487364) (lf 3359067) (lf 855787295105073200) (lf 9887652990688889487364)) (node (lf 12550774955) (lf 963886874261880860) (lf 12550774955) (lf 12550774955)) (node (lf 1062970471896088716) (lf 1135024762163773526) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484269) (lf 972880883000999948) (lf 16980484269) (lf 16980484269))) (node (node (lf 46732801187861) (lf 229383) (lf 8560226107782356140102) (lf 46732801187861)) (node (lf 1450033) (lf 1080950779504443422) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 1022405086275698708) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056403) (lf 114358739402766) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236565) (lf 14228168788) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399648923) (lf 1135002771931217966) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584816600607743361050) (lf 1022408385884373028) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9335178535360133824700) (lf 8117261029244364079126) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 581639) (lf 3424565) (lf 12617777184) (lf 581639)) (node (lf 6641602578041397330052) (lf 954849988058529820) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 963872580879171642) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404873) (lf 15571116136) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113810124972175) (lf 3424613) (lf 11811930160) (lf 113810124972175)) (node (lf 97318390292621) (lf 1135032458745249820) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 1135033558256894042) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194287) (lf 120955675049996) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256777027746147745798) (lf 126450682527751) (lf 15570108510) (lf 10256777027746147745798)) (node (lf 1080961229026328720) (lf 126455380754476) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002018649834291348) (lf 1130488178931875862) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007221) (lf 846761402273316884) (lf 2007221) (lf 2007221))) (node (node (lf 52229017165851) (lf 16107044871) (lf 52229017165851) (lf 52229017165851)) (node (lf 138551150198956) (lf 8855364995867386429492) (lf 138551150198956) (lf 138551150198956)) (node (lf 52232909873183) (lf 1022435873809694758) (lf 52232909873183) (lf 52232909873183)) (node (lf 3383707) (lf 8117360108436166410262) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253511) (lf 3547567) (lf 10738188320) (lf 1253511)) (node (lf 1035923583015338118) (lf 1144008871808172060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399365) (lf 9371900865823608832078) (lf 14027399365) (lf 14027399365)) (node (lf 811051) (lf 5903633720499123699724) (lf 811051) (lf 811051))) (node (node (lf 3288473613) (lf 3441009) (lf 13154877508) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 8412526032412612132894) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712335) (lf 1022407284762116108) (lf 1712335) (lf 1712335)) (node (lf 132507192074417) (lf 7010456380421731205134) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825410069) (lf 1035914784774340638) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447603) (lf 9371972904725949218860) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108004270019068102) (lf 1022413882771505178) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577781975) (lf 90169885884436) (lf 16577781975) (lf 16577781975))) (node (node (lf 52231030431759) (lf 1026933973664432206) (lf 52231030431759) (lf 52231030431759)) (node (lf 140200551768223) (lf 12482986042) (lf 140200551768223) (lf 140200551768223)) (node (lf 14765719712) (lf 1022438074040942648) (lf 14765719712) (lf 14765719712)) (node (lf 3260687) (lf 120956346138646) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548883) (lf 3440925) (lf 104463939911706) (lf 548883)) (node (lf 2214830105) (lf 131950321729626) (lf 2214830105) (lf 2214830105)) (node (lf 14161600707) (lf 126458199326806) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 1022438074846249028) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476770955) (lf 3342673) (lf 12617826342) (lf 11476770955)) (node (lf 15637815465) (lf 927843783054671900) (lf 15637815465) (lf 15637815465)) (node (lf 15906513093) (lf 963886874530332756) (lf 15906513093) (lf 15906513093)) (node (lf 8389533805) (lf 7674566187574735667212) (lf 8389533805) (lf 8389533805))) (node (node (lf 10134659219) (lf 3383707) (lf 120959030493246) (lf 10134659219)) (node (lf 131404458762415) (lf 8855364983772758523934) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916739) (lf 1022413881966198798) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 103363623239694) (lf 679987) (lf 679987))) (node (node (lf 50031738707979) (lf 95666572050478) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416622761) (lf 7896134300734210031662) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 138001327063072) (lf 14564384969) (lf 14564384969)) (node (lf 2056379) (lf 108861583835156) (lf 2056379) (lf 2056379)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 8117315077937450762272) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 1144046255204073477) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 139654083887216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1022438076188426328) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 3490139) (lf 8117423173124600873008) (lf 774698310208405636)) (node (lf 11745452171) (lf 1080980466318344220) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784583) (lf 9298185951520720978006) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523751535) (lf 7674701295563557027852) (lf 8523751535) (lf 8523751535))) (node (node (lf 83418980840616371656237060) (lf 113254932381703) (lf 120959567364166) (lf 83418980840616371656237060)) (node (lf 7583703085) (lf 8855473070163815612446) (lf 7583703085) (lf 7583703085)) (node (lf 121510599237829) (lf 124807187431444) (lf 121510599237829) (lf 121510599237829)) (node (lf 1728691) (lf 9530228750) (lf 1728691) (lf 1728691))) (node (node (lf 51129237069845) (lf 14362402902) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150620029098) (lf 8855473078959908634670) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294557) (lf 1022425978070679588) (lf 51133398294557) (lf 51133398294557)) (node (lf 14093884496544902398014) (lf 6125039690877872898070) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1630343) (lf 3309881) (lf 104464342564896) (lf 1630343)) (node (lf 1368103) (lf 1035914782559158300) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 1026922976333479994) (lf 5973286983) (lf 5973286983)) (node (lf 15638241481) (lf 5903597691702104670220) (lf 15638241481) (lf 15638241481))) (node (node (lf 113811198828687) (lf 3424615) (lf 12617973816) (lf 113811198828687)) (node (lf 103915728511141) (lf 1135039055815114780) (lf 103915728511141) (lf 103915728511141)) (node (lf 936862535504150670) (lf 1144052852273938522) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114718415) (lf 7674512145478718750734) (lf 17114718415) (lf 17114718415))) (node (node (lf 118208171532435) (lf 139646432673797) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959857203) (lf 7822257251347178405932) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1130507970141470742) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547861) (lf 84672327663636) (lf 16443547861) (lf 16443547861))) (node (node (lf 34636831121423) (lf 16912449543) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228341791) (lf 8855401024664405458996) (lf 4228341791) (lf 4228341791)) (node (lf 69825364418591) (lf 16845684774) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260681) (lf 101165136543766) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253509) (lf 3293509) (lf 8117360116132747804708) (lf 1253509)) (node (lf 3825541159) (lf 1026916379263352860) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 8855401038958056620110) (lf 15638077641) (lf 15638077641)) (node (lf 1941731) (lf 675616916227932172) (lf 1941731) (lf 1941731))) (node (node (lf 5436219409) (lf 3391859) (lf 114361826525264) (lf 5436219409)) (node (lf 26941189349415) (lf 117658348077086) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178595529) (lf 124807187365900) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789224625) (lf 6789122473134578204686) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5973155865) (lf 1144001175831429150) (lf 5973155865) (lf 5973155865)) (node (lf 103915996995733) (lf 7896017207143898185774) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108004270018969750) (lf 1130507970409906202) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16443580633) (lf 96766955749396) (lf 16443580633) (lf 16443580633))) (node (node (lf 88521357582479) (lf 1144027563506122757) (lf 88521357582479) (lf 88521357582479)) (node (lf 1144019321196232862) (lf 138550948364346) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 827491) (lf 15235219512) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 846764701210902554) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 108861986488346) (lf 1204357)) (node (lf 10805829777) (lf 1035953267681312868) (lf 10805829777) (lf 10805829777)) (node (lf 11953868501719538221060) (lf 15301640282) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214782563847118798886) (lf 1022435875957178438) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624270987) (lf 3424599) (lf 8117504232420335550502) (lf 13624270987)) (node (lf 3154485291) (lf 954876376337989660) (lf 3154485291) (lf 3154485291)) (node (lf 15906513037) (lf 1080980466318393428) (lf 15906513037) (lf 15906513037)) (node (lf 8389500973) (lf 747674510265991180) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403111059) (lf 3506559) (lf 891820484667686980) (lf 10403111059)) (node (lf 131403384938639) (lf 8855392005370522796062) (lf 131403384938639) (lf 131403384938639)) (node (lf 963886882651390098) (lf 1022435872199081998) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2007267) (lf 7305793436785970806798) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897477251082) (lf 1135002772669693998) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11585104751532957909034) (lf 8855392014166615818286) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564368585) (lf 1022435873407041568) (lf 14564368585) (lf 14564368585)) (node (lf 1711436586065756252) (lf 990873288190951444) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 565253) (lf 3391789) (lf 96767761055776) (lf 565253)) (node (lf 88255274414894044227608580) (lf 1144052852743716988) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 118211393151171) (lf 927843783860142138) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243881) (lf 16846094424) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 43433863553039) (lf 3342685) (lf 107763951239216) (lf 43433863553039)) (node (lf 1417261) (lf 1080981565829988380) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 9371981935014948159574) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927759) (lf 8117450174931155845132) (lf 7449927759) (lf 7449927759))) (node (node (lf 954846693886673028) (lf 116557292929052) (lf 990906273539784784) (lf 954846693886673028)) (node (lf 132503030849709) (lf 783720899202629676) (lf 132503030849709) (lf 132503030849709)) (node (lf 134704738771093) (lf 1022435872601735188) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566549) (lf 6789077440436839301140) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129505521677) (lf 1106010) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227823600260169882) (lf 9372080992216517935150) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810645) (lf 15235055652) (lf 1810645) (lf 1810645)) (node (lf 1148555360443678910) (lf 7674566193072293806102) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 204817) (lf 3473723) (lf 891800693458386976) (lf 204817)) (node (lf 96218610196643) (lf 11543085084) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047028805) (lf 9298185936127558189114) (lf 7047028805) (lf 7047028805)) (node (lf 8855486620552901755048) (lf 6051198665889813790732) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600842271574581174406) (lf 3260777) (lf 114361557975096) (lf 7600842271574581174406)) (node (lf 130304812916909) (lf 94568603549726) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071970524325265550) (lf 9372026979807314968678) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 6124994650483552600078) (lf 1974385) (lf 1974385))) (node (node (lf 963857191877664902) (lf 10604290078) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12550824099) (lf 9298086849239174463532) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038389123694614) (lf 124804636852246) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800679) (lf 7010483405318030360596) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636696870935) (lf 17046683655) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341855) (lf 1144013269855060020) (lf 8523341855) (lf 8523341855)) (node (lf 12913288357382577569822) (lf 1022438073504071728) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195149) (lf 103364160110614) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384593) (lf 3227975) (lf 855774095462613028) (lf 1384593)) (node (lf 7046766629) (lf 954862082686615580) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 1035941170838716494) (lf 6107553867) (lf 6107553867)) (node (lf 1958115) (lf 6789095450437302304780) (lf 1958115) (lf 1958115))) (node (node (lf 14026940559) (lf 3252619) (lf 14497054808) (lf 14026940559)) (node (lf 34637770711055) (lf 131951999451166) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712329) (lf 1022435872064864268) (lf 1712329) (lf 1712329)) (node (lf 1085498367919390896) (lf 720654012013346830) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563877015) (lf 927836090164428844) (lf 14563877015) (lf 14563877015)) (node (lf 134702591025301) (lf 116559910174766) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549287205854937160) (lf 1022438072027676698) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 135256306679992) (lf 882808890990297108) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 105014032031895) (lf 963886874261880837) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228259873) (lf 13825163342) (lf 4228259873) (lf 4228259873)) (node (lf 1859779) (lf 124809335242844) (lf 1859779) (lf 1859779)) (node (lf 3326229) (lf 87971265249306) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 548869) (lf 3293463) (lf 855787293628678170) (lf 548869)) (node (lf 855771900802187406) (lf 1144030862041055237) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 175926021586976) (lf 14227816532) (lf 175926021586976) (lf 175926021586976)) (node (lf 107598678076773038304280612) (lf 2056380) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7379454317793767374980) (lf 3457359) (lf 846773498109362214) (lf 7379454317793767374980)) (node (lf 11879653543) (lf 14362001436) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 9371972923417646891086) (lf 13893197963) (lf 13893197963)) (node (lf 1859755) (lf 84671790792716) (lf 1859755) (lf 1859755))) (node (node (lf 14027071633) (lf 3391869) (lf 107764890763326) (lf 14027071633)) (node (lf 97318524510375) (lf 7896044219945569435678) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948553) (lf 16845471756) (lf 16174948553) (lf 16174948553)) (node (lf 958547) (lf 91268994875406) (lf 958547) (lf 958547))) (node (node (lf 14563942553) (lf 1144008872278605868) (lf 14563942553) (lf 14563942553)) (node (lf 9002839869819446395028) (lf 131953073193006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549287205720621080) (lf 15234973722) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 2056315) (lf 7674701299961603538964) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597575) (lf 3178789) (lf 118757591285786) (lf 1597575)) (node (lf 11476967587) (lf 1144039658604183652) (lf 11476967587) (lf 11476967587)) (node (lf 14295834821) (lf 126459138850916) (lf 14295834821) (lf 14295834821)) (node (lf 128108608413863) (lf 16845946950) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 24740957921293) (lf 3227993) (lf 8117396151526836600880) (lf 24740957921293)) (node (lf 3959775243) (lf 1080977167783411740) (lf 3959775243) (lf 3959775243)) (node (lf 990906280788394124) (lf 1026938369496268886) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1941733) (lf 828739303558807564) (lf 1941733) (lf 1941733))) (node (node (lf 7748434236364146507923) (lf 95666437472284) (lf 13154107460) (lf 7748434236364146507923)) (node (lf 8781505959783715651726) (lf 9298122870339612098590) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51132995510293) (lf 16845488142) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023635) (lf 891790797853736974) (lf 2023635) (lf 2023635))) (node (node (lf 102265185853586) (lf 13825064967) (lf 102265185853586) (lf 102265185853586)) (node (lf 105016045559987) (lf 9371909855430677545006) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608357357961290) (lf 1044959918857977888) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1139548161054703804) (lf 6493947550754970746902) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 122887) (lf 3408175) (lf 972880884343177248) (lf 122887)) (node (lf 125905692598437) (lf 10603446300) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 8412670162993851039802) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257893) (lf 127558583386206) (lf 15638257893) (lf 15638257893))) (node (node (lf 81605370723245044590043142) (lf 3342687) (lf 114361021104176) (lf 81605370723245044590043142)) (node (lf 11068532859376786243596) (lf 138546787336220) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912858300559) (lf 1080989262411497562) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 972854491634925580) (lf 16175194343) (lf 16175194343))) (node (node (lf 47830836387863) (lf 125353251864604) (lf 14496284760) (lf 47830836387863)) (node (lf 797232803100295312) (lf 117659287601196) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9003002018649834406036) (lf 15234924564) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2072821) (lf 5903651739295679725588) (lf 2072821) (lf 2072821))) (node (node (lf 18144022454295) (lf 15436144742) (lf 18144022454295) (lf 18144022454295)) (node (lf 103916332548268) (lf 139650057355316) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364451415) (lf 1022424878693253158) (lf 69825364451415) (lf 69825364451415)) (node (lf 3416479) (lf 7305658333195195957270) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869320014184452) (lf 3408193) (lf 990879885260718112) (lf 79791760605869320014184452)) (node (lf 8486285992611741450374) (lf 1035922479140667420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 954876376740692046) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 8117234002149041668108) (lf 909411) (lf 909411))) (node (node (lf 3288473615) (lf 3285391) (lf 12752224318) (lf 3288473615)) (node (lf 6936768500368374268044) (lf 98966650126366) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716465226540187664) (lf 1022399588180606988) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13577312605488510795824) (lf 82472901722126) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825410071) (lf 86870479028254) (lf 3825410071) (lf 3825410071)) (node (lf 31339638464533) (lf 9371909854331165917228) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 1022405086678351898) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023639) (lf 7231862348601457147924) (lf 2023639) (lf 2023639))) (node (node (lf 34636696838159) (lf 963883579015348302) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015911243935) (lf 113262180548666) (lf 105015911243935) (lf 105015911243935)) (node (lf 14564335777) (lf 15235153968) (lf 14564335777) (lf 14564335777)) (node (lf 3162383) (lf 891795195900248086) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286731) (lf 3244315) (lf 7305766421785276301338) (lf 286731)) (node (lf 2214846493) (lf 1135024762902249558) (lf 2214846493) (lf 2214846493)) (node (lf 13356277955) (lf 139652204838996) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 15235268670) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1812062219) (lf 3244369) (lf 8560118003799113007142) (lf 1812062219)) (node (lf 12416524453) (lf 16107044892) (lf 12416524453) (lf 12416524453)) (node (lf 13624713357) (lf 9298239990318203011150) (lf 13624713357) (lf 13624713357)) (node (lf 9224444023323630321834) (lf 6789122472035066576908) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1543675923) (lf 3506557) (lf 114361960628286) (lf 1543675923)) (node (lf 97318524477583) (lf 7896134291938117009438) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107603027) (lf 1022405085873045518) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 96766553096206) (lf 974899) (lf 974899))) (node (node (lf 50029859676187) (lf 837765197128482862) (lf 50029859676187) (lf 50029859676187)) (node (lf 3825639465) (lf 7822257252446690033710) (lf 3825639465) (lf 3825639465)) (node (lf 14564384969) (lf 1022413883174158368) (lf 14564384969) (lf 14564384969)) (node (lf 1007675) (lf 8117450179329202356244) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335443) (lf 3309861) (lf 127553684439066) (lf 1335443)) (node (lf 8338730055520019054755) (lf 1144040758250029158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 131956831289446) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 1044959922079203408) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9887652997286160605188) (lf 3391835) (lf 990895283926433840) (lf 9887652997286160605188)) (node (lf 11611234443) (lf 116554273030172) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472298741900) (lf 1144031961552732246) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1941677) (lf 990895281510514700) (lf 1941677) (lf 1941677))) (node (node (lf 83417800140907063963435012) (lf 1105948) (lf 114362497499206) (lf 83417800140907063963435012)) (node (lf 3288719405) (lf 1134993975838195742) (lf 3288719405) (lf 3288719405)) (node (lf 119311307530437) (lf 1022407285298987028) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056371) (lf 972855591146553358) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236557) (lf 14362001413) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399583387) (lf 1144009971320176686) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825607806998102042) (lf 1022413883442593828) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089087) (lf 693636812295585814) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171591) (lf 3473717) (lf 7674701306558673305632) (lf 1171591)) (node (lf 8412490009117514285188) (lf 963857187447488540) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 8855401027962940342330) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 16846225512) (lf 15638257865) (lf 15638257865))) (node (node (lf 113811198713999) (lf 3457381) (lf 127555160834096) (lf 113811198713999)) (node (lf 103915460059301) (lf 1144039658134208540) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813078204559) (lf 1144040757645852762) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718439) (lf 9396011020) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777031044749778950) (lf 126452897726492) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1080961229026295952) (lf 131952938975276) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761367) (lf 1022405086409916438) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 7010456383720266088468) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022421519) (lf 16107233392) (lf 18144022421519) (lf 18144022421519)) (node (lf 138551150149804) (lf 954862083089530932) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825364451359) (lf 124805710594086) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178761) (lf 96767089967126) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384583) (lf 3195205) (lf 127554087092256) (lf 1384583)) (node (lf 1384489) (lf 11677319196) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 963883575995449422) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 846759202713157644) (lf 614443) (lf 614443))) (node (node (lf 5435957261) (lf 3457393) (lf 972886383780364358) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 102265185058846) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948559) (lf 1022408384273760268) (lf 16174948559) (lf 16174948559)) (node (lf 132507191877809) (lf 693632414249074702) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972893717) (lf 1080950781048127518) (lf 5972893717) (lf 5972893717)) (node (lf 101716973740197) (lf 8855473077860397006892) (lf 101716973740197) (lf 101716973740197)) (node (lf 972895731106496662) (lf 1022418280818081818) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577798361) (lf 91269397528596) (lf 16577798361) (lf 16577798361))) (node (node (lf 88521357615255) (lf 1026933973798649934) (lf 88521357615255) (lf 88521357615255)) (node (lf 105015844126878) (lf 125356808634426) (lf 105015844126878) (lf 105015844126878)) (node (lf 14765654176) (lf 1130524465097834552) (lf 14765654176) (lf 14765654176)) (node (lf 3293455) (lf 10067099670) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548899) (lf 3473693) (lf 8117450182627737239578) (lf 548899)) (node (lf 2214830097) (lf 131950455947354) (lf 2214830097) (lf 2214830097)) (node (lf 14161633475) (lf 131955757547606) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 15235317828) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3424597) (lf 855775194974240806) (lf 13624254603)) (node (lf 15637881001) (lf 954865381221548060) (lf 15637881001) (lf 15637881001)) (node (lf 14027366541) (lf 9298122900026426048596) (lf 14027366541) (lf 14027366541)) (node (lf 7584194605) (lf 720652912501719052) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094675) (lf 3408255) (lf 12751454270) (lf 10403094675)) (node (lf 131403519221903) (lf 9298086841542593069086) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916691) (lf 1130507969604599822) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 12617629710) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85231410240267290920763402) (lf 1026916381478387758) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622745) (lf 8855364992568851546158) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 1130507970812559392) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 936830092662407188) (lf 2072701) (lf 2072701)))) (node (node (node (lf 106501) (lf 3309863) (lf 846773497706709024) (lf 106501)) (node (lf 88253503491431971867082756) (lf 1144046255673950320) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768226848774) (lf 139654889193596) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243941) (lf 124809066037336) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1171471) (lf 3539291) (lf 855780692532379696) (lf 1171471)) (node (lf 12550758563) (lf 1144030862041055260) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 9371972927815693402198) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 8117423153333391573004) (lf 7584211023) (lf 7584211023))) (node (node (lf 117110136283283) (lf 113258757996572) (lf 13288325190) (lf 117110136283283)) (node (lf 91882494582086001678942224) (lf 9372026940224896368670) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510599237781) (lf 1022424877485293588) (lf 121510599237781) (lf 121510599237781)) (node (lf 9224480056518695862450) (lf 127552879132686) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129237069837) (lf 737285) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029082) (lf 9298194936729743179822) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605853) (lf 1022438072698765348) (lf 68725718605853) (lf 68725718605853)) (node (lf 14093884496544365527102) (lf 6789122477532624715798) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 139271) (lf 3359035) (lf 8117450185926272122912) (lf 139271)) (node (lf 56628003282983) (lf 1080950779503951900) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028807) (lf 1080966172667232314) (lf 7047028807) (lf 7047028807)) (node (lf 15638241449) (lf 7674485122781442850828) (lf 15638241449) (lf 15638241449))) (node (node (lf 6420178585566483398790) (lf 3457383) (lf 8117423177522647384120) (lf 6420178585566483398790)) (node (lf 97318390243469) (lf 1144046255204073500) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781587041621250719886) (lf 9371981942711529554020) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718383) (lf 666610816484802574) (lf 17114718383) (lf 17114718383))) (node (node (lf 711652314142883974) (lf 139646903238684) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550840499) (lf 9297996777246626889772) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1022425977131155478) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 6493974571253223391252) (lf 16443547829) (lf 16443547829))) (node (node (lf 52229017165839) (lf 16912539772) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341883) (lf 1026919677798596660) (lf 8523341883) (lf 8523341883)) (node (lf 69825364353055) (lf 1022418282294476848) (lf 69825364353055) (lf 69825364353055)) (node (lf 3293449) (lf 855787293360242710) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384581) (lf 3342661) (lf 96768029491236) (lf 1384581)) (node (lf 7046766631) (lf 1035923578652311580) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 9298122896727891165262) (lf 15638143177) (lf 15638143177)) (node (lf 2056429) (lf 82472767504396) (lf 2056429) (lf 2056429))) (node (node (lf 9731956877) (lf 3424627) (lf 13960183888) (lf 9731956877)) (node (lf 34637904994343) (lf 10603937822) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174948559) (lf 1022421578413490188) (lf 16174948559) (lf 16174948559)) (node (lf 1085498367919587536) (lf 846764700405596174) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10268893333) (lf 783720902088310828) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447589) (lf 810743596478529582) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 1022425977399590938) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443449529) (lf 7674674278363839266836) (lf 16443449529) (lf 16443449529))) (node (node (lf 105014166282391) (lf 1144027563976278094) (lf 105014166282391) (lf 105014166282391)) (node (lf 139650795946142) (lf 139650460008506) (lf 139650795946142) (lf 139650795946142)) (node (lf 843875) (lf 16845832248) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 7010483408616565243930) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 8117504225823265783834) (lf 1335429)) (node (lf 88521290481808) (lf 1080989262411497477) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953940559313576148996) (lf 15435874394) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563297027211302) (lf 1022438074980466758) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476885643) (lf 3473751) (lf 114360350015526) (lf 11476885643)) (node (lf 3020251171) (lf 963883575726948380) (lf 3020251171) (lf 3020251171)) (node (lf 14832672909) (lf 1135023662652145748) (lf 14832672909) (lf 14832672909)) (node (lf 16175177957) (lf 91268860657676) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013723795) (lf 3539327) (lf 8560181070686570725444) (lf 12013723795)) (node (lf 131404458745999) (lf 9298113863140357341214) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 1022438071222370318) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 7674728318260832927758) (lf 2007251) (lf 2007251))) (node (node (lf 102815008776339) (lf 1144009971790233646) (lf 102815008776339) (lf 102815008776339)) (node (lf 11585104751532957909018) (lf 9298113871936450363438) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777865) (lf 1022438072430329888) (lf 1777865) (lf 1777865)) (node (lf 1711436586065690716) (lf 120956211920916) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1155205) (lf 3440941) (lf 7674674284960909033504) (lf 1155205)) (node (lf 99517413499043) (lf 1144052852273938439) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486173379) (lf 8855364999165921312826) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227529) (lf 124809334472796) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 43433863667727) (lf 3162463) (lf 7674737344151785357360) (lf 43433863667727)) (node (lf 26941055082509) (lf 1135024762163740700) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465414) (lf 9298239994716249522262) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927727) (lf 891789698342109196) (lf 7449927727) (lf 7449927727))) (node (node (lf 7822230218758660702340) (lf 117653515763717) (lf 120960238452816) (lf 7822230218758660702340)) (node (lf 132503030849705) (lf 9297942734051098345516) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510330671253) (lf 1022438071625023508) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566517) (lf 846759203250028564) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237020685) (lf 15301640197) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399665325) (lf 117659824472116) (lf 103916399665325) (lf 103916399665325)) (node (lf 16980353237) (lf 16845668388) (lf 16980353237) (lf 16980353237)) (node (lf 140204511772862) (lf 8117288050842128351254) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 335889) (lf 3506491) (lf 8117504229121800667168) (lf 335889)) (node (lf 127004935774371) (lf 927836086473162780) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973352521) (lf 9371972912422530613306) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 6493920523659648335884) (lf 909421) (lf 909421))) (node (node (lf 7600842271574514024582) (lf 3309929) (lf 120958627840056) (lf 7600842271574514024582)) (node (lf 130304007577741) (lf 9371720695450234617886) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 9372081023002843512934) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 6789077437138304417806) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963857191810515078) (lf 10604306462) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824083) (lf 9371873825534146887724) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 137998776385558) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 7674566191972782178324) (lf 8523800663) (lf 8523800663))) (node (node (lf 52228882915351) (lf 17046757502) (lf 52228882915351) (lf 52228882915351)) (node (lf 34638576082975) (lf 9371972909123995729972) (lf 34638576082975) (lf 34638576082975)) (node (lf 12913288357382309134366) (lf 1130524464560963632) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244301) (lf 12617695254) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646737) (lf 3260743) (lf 104464611000356) (lf 1646737)) (node (lf 3825606697) (lf 1144013269854748700) (lf 3825606697) (lf 3825606697)) (node (lf 1695947) (lf 1080977167783510094) (lf 1695947) (lf 1695947)) (node (lf 2056431) (lf 846761401736445964) (lf 2056431) (lf 2056431))) (node (node (lf 10805715085) (lf 3449251) (lf 14765490268) (lf 10805715085)) (node (lf 91277957943850287122169894) (lf 138549069316126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174948553) (lf 1022438071088152588) (lf 16174948553) (lf 16174948553)) (node (lf 1085498367650955440) (lf 8560009904213916385294) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805780629) (lf 1026915281966759980) (lf 10805780629) (lf 10805780629)) (node (lf 103915996881045) (lf 117659421818926) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691760790363645214744) (lf 1130524463084568602) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 135256306548920) (lf 972880883537870868) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 105014032031887) (lf 963886877550231636) (lf 105014032031887) (lf 105014032031887)) (node (lf 3825606689) (lf 125358150811726) (lf 3825606689) (lf 3825606689)) (node (lf 1859747) (lf 138003474776156) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 8117315074638915878938) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p32470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ac956d2ad0fa5280e9598dab020a061404385bd14054ace22f81730b0e4ac627592af914e4ab647e888ea557019c3ea88e71152161a954c68909514a9e3448045007e12a2414c7230cfe1c6c36e86f90dee1dec149810908e6062472792a7057a0b6c16a8d071b7e00dc13e92a90c86236c4818829047a0d8c1cc52a988ae11747138e1900aa011404352a78f2a0f32952c68b0cfe471c04392a3809e0caa950c7eb105723f4415529f944e28a404352938e5619fc3ca871b0ca64a4c37c861105aa0f2294ed15508054a6e48d927d24e14a660c4808683531cb43919298834f06a401481a6a53316442b852978b9631da94ac2db07994a4e39587230e9a194c3be83770c214a463668326a51f059c0ba855aa323456c39e9190a51b0e8494385ae8a9b09e411b45458a8a1c7c2a6528b882a103c2a152898d3a1e7a914c7930dae48a2943c86110da22da942c8ff11394a0e464888891c31ad42e3875f11c14a060c482930212021a93fc86d10c149f647888d6a4f70cbc18048579226215c3d9c78b0f661c3c1ce5279a312241293bc4311c49481e34b9206a3ef17dc8fb52758eba1aec3d8527381f60362938c4310c35485e8c99216a4df18dc3724f4f836206ec7a7526d89de135a935c32f080d49a623f84a4a4cf11c40435265903a202e480880aa3c347840334855918a2152925c5892495498e35086f6a32f1ad48cb52618f9a1ec292fc6b50f61497636686fca4b7239433852598d921eea92bc6cd064549563b587baa4a710c489b51ef8f121d7c3da47c78f8e241a3e6c5b70f1a244c48b87cd0f8e241445791ef0cc61e7a928c2b30d1d493e06a84d8a49b10ac25251978f1a464c8cb9216a497144c2b852498f2a0acc1f486d7076a1ca43e15197915a1ec43e68703232d491e48a88aca42f1e342d585a90cd2485a3dbc78b0f6d491636087b6a4871b243e05241880e48fe483890910cd464e3c48913122e1f343e38905115e464a91ec11d02bd145628a8517006948ee3ca83eb0f8515d68f48844869b0a541a34349869a01f41a4456f8aea1c9c2b75239890e121401a52378f161e6491ad1fd246148ce221876d0c661374269831b01fa035a918c78b0eba1aec3d9522f8bee187a916c5fb0da2110c3b68632a45711fc8e4522987d21ef2471c28b050a1842133c5fb0bfe099a470c8e30f6122d63e688e10ce11f263e488b4a44f16dc912c5cb0f16488c3cc89050f9a22b44899178a447172c23e86c10f161c0c38387b1230e169a910c909115d120e24184810069461e8c388aea43f00c40d2521d861a0d3a90dc3350dc9486646a8918a42f1c343d852158bfa17fc01a52138ebe17443d847ab8b821aac3d55211920e2424475520fa2a623a2906c69723f21b94422891511d1472635791c8a4171ad4904c78b0f65481e19a86e6a40b17e43a786a50c21480e82a8f8d03723aea900c0d505660f9c19351ff85660c9a8fed1e91225235647f88d4a3f70a9417f51f9853a0cc417f51f78862187a8fac8d711e2227a8f9c101069d47c633888b311e223928c1d1830f7147be3c685b70b4e1c1c3ce47b18f161ec28f6c2a506660bfa8f5c8ad23d3245448251e791e221228f2c0df01ba00a403d8158a3c709943698268a3c3239c3ea4623881e111a188c0530c460c44133438b80860a14112825087030e04390838aa3bf014c143830d04c902d601f82db016947763fa819d9206207a0cdc19d001a066a8edc11b02321cda8ecc3570769475e36680b50d42025c15a868ea3ab01043a5874d0285474e0208181010d46fe313846b237d4746112824ea39f1d341c251cd80aa104c23f8444a397119423384a4a3931e54156868ea3770aa48dd400180220004293841ca37f014c8df51c780a60a2404351c5822e04ea8e1c3ef0dae0fca8e0c117030204ea8dfc269006611228dec185043d46ee3698324a37301542358086a0df41bc3709062a36f0b6c1a851b58f2a0fca8d9c2e1234d46c61cc91af8e9a0e228d6d1a723571abc17451a981fe087a8d3c03f016946964818828a33f014c8cf51a3850a014c1128268a3430c348ce519f84d2007c043519d80a60a1c135519b80220024000806708661f3c43cc90110f1466627e8086a32f24143d051958f12215c42f87cd0f92241445a91938b5216ac38391918cc61e828c7c7910d4a1d3c3d3485b88ea021a330c6610f4224143e6885711e60e7433687168cc319843328717073a23dc47f885aa31b04540a0518b8db213728c4c91510ad461e3e38916a30b10f401a5183a2da0e828b2c5f50e861a6c8b2518186ae0e228bfc2050626080a8bec5f90c1d45ee40188fd0fd545e63c586c108fa1ec438685a6a2ef0a841d0486b923e101c3e5c7cb10d545d6237877aa2e71e7c332839c884b109401a5171849645be2fc842b0c2945a639f869d0f3521663c591690f9a24148b188590f8e245c3da87b70e06197c3cd5163873e1c248b1516d922e45ae4848858a2d31e2c42b8913073e1c3c3da516786aa0e728b2c2350c11458e1d086650f3545863c588ad115e1f343e38905122e1e6432f87b0a2bf1f9c480888a91c719c448b890911c545761ae8268a2b71e3428785b30b4d456620784650e921d2c2165157865e1b0c1ed84030f6645564329153922a244a8a8c7c91239453e03d808106a1) (ReplayFast.packedGroup 6 0x192c36386f8a3d314442e385a890af1e6c8f488569cff446430191069c9f23c4443498f87b60f5c4c74e4b8b8e1ec271ece3d1d2206cc7fa4e3d835a06e473f4e338f1248d43cd4e278a4a4b2270cc55f0e6d20fe11a883e9bef01d403983e7043d233e1b08736909f233c478884e9b7f00fc021833d05520baa41fc7430bea1a6c197829d0c0e0b0c46688ff107d36ae34186fc908b24544224d5f86160c4c1de40af80ce4b0c05747bd8d921ef26a4c6c70c59349e8c4886494331b2c27b86f693c71d9c2c8877a931b140437b48a78bf21d24329860e87930f2428092a6905316342b6482591e2233a3eac59b0a911f4e3c9879506260fd23c3c6bb0c351cbe47e87d300cd1c8e44a821910c62092274c4e9255a019a1e4cd270e361c8c94989e30cb619fc3ea86fd105228644c692c70c9618d43c3872f0dba36ac45387791a92021c0c18dbf0cfe1bf41e4833d1abd280e0338a03046d36fe39d86990bea0e1c11886070f36359646688ff1215357e6fb87930f2a0fc41fd8e109a930d143ca83cd1c0d229e719871b0e464b1c6d580f30efe38f422f817309d2223c47e88a70b0e161428f854f1abe1124018840f1c3214946a481810279357e71385511c95349e38d87232526278c32d867f0faa1bf4414898d258e192c36e84b11c6636ac0798d270efe38f422f8173259e112c6df8e2701f6013425a808723a605ec6a48d651abe393a967ce331c7a117c2a792b1a5621612966c17b010d349e71992cd0b2e021c07d8d270972392a966c4b1089636fc07d89c6a5971594104529ba5361612963d2a913261dfa727c10f0aaa16140a58dd591461ffe48087fe9abf1e4c3ca81c507e6357c0e88e0c938f16840434993830a393a4c6c67f0c9618d42fa8689009e015426b898d0ef2264c6df89c691eb242447a87169b7f38cc71384b71a4d271e396805100aa1c8c2b989e71c7a1554713499380a235924c6c689009e19fc02a84d70f261c8c38d877f0af2277c4de89c713521aec2e58591136a144421891f48fab20a450c89e30cb618d494986f5131a14243ea89930e461c6c3bf873b0d3217d43c3872d23a615242a3841b0b62181446688ff12161e623eac7230e3626343bf86f50c96196c3008de91c7a264c04391d302c20e5c0c2817b1a9236ac6b2803901e201246ea92cb04d20e2c0198dbf085a09e470c845b0a4a019c3ea88e711524b1a965c0491bd203c43c9868b0cfe1e54192832307e607140ff8d891c9606b42a992c1252f086494b88029bab1e4c3ca83f107fa38424c9ce3d1bd21cb4391868b0cfe0144027805300aa35946938dd5064a389c2b982f90aaa264a964d2c7026222943fac9030fe94b1e22d8586a58b019c05492c3a5721f424c6c6f50ef226340838df7258637a24c6c7790dea196c6fb8de9131a021c0c392c387fe36aa4c6c67f009e1a2c02983251bd2349c6ea82f913194b06087814a943319fc50c8d06a36b1e4c8da47dd82fa055a0cec19d0fb94afe2d08509010d27be4f78c3687931e541e48e06a57b1d0c47bc8ff11ee1c5a959c8fd114d4a9640e87e792021f9a94dc8a7252f23f44104a4194824a5c6564a418b8e17446404a1993c620a494987230e361bd4520877f143206142f84a198cb6192c391871b0efe4af437a86350bea1e1c39686890cfe4acc1a092a5010e46e41e8831300a228b42b984d70d761d7450c929b141d4ace95e879517ea1e4c3ca83f125654af63c98c36a3eb1d842ac91f50c35290694989e30cb61e4c95e8a4119aa1bd4344867f0b4216440438cc301f6136472585c519254af64f186f50cb64a4c344867f0b42164450c8e4aa5371ee494d89f2a577223495cc9030fb9286650c85c70b96283c63b808701f6136250cca19195a021c2e880fb09b23202959c3d71c214aa60c38e4f820a021a4f7c3e11711278e41492930e561c8c33f871b0df21bdc3be89ef052604244f18e4f010e471c02a862d255228b24f1c9e31c9f010c0228e4f1b7e180c70c49e382121c6c391877d05260cb44f78087238e19fc39587230c5a015439d86990e361df41c687930f0e1e5495489e3145e0f5c201923f0f354aa67278dd50c32389a949c7230cfe1c6c32c86f7143b11cc3bd4a0b820e021a414c8291c0d27be391871b0ef606243be48298e461c6c414877f141627bc0c38daa93df282c38d872310521df432c865b0efe4a4c6d585e70d1219fc37e8e33254e041404391b9009e389c26b8d27096e27ba505c71b0e4620a43be864b0cb2196c3bf92930cfe4aa495985010dfa164495386890cfe4ae404391b9009e28745058e2709ae10c44f752b99c661a2433f80fb1a4e392c26c84b9252a31ea95bc68909554ad63ee890310014ace38d8723105216843bf52a98e461c6c414877f0b421c6c39188290efa4a4c3c987951bee196432d929f07fe0fec6f48e1106820fc294ac5c70b9631c2501d1a50fa120a6414864b0cb24a4c3ca8a03252a37a437a92a725520f2419e82d51b7e09c48ce8dd4a5530e5c1bb8dbf04e237548e3834123394a5613982791baa36fc1bb838a940719fc5018d078a021bf2501c795252a4a4c41486f5254e1de471e8e3308be0cb432c8297071a30ac3c386890dba341c01b80ef255212ac2d88a030a3e1cf4216879d081e241c7138909009a219c205817300ce)) (q (ReplayFast.packedGroup 6 0x2bf40ae8c3507ca426412b830515fa2e1c61a83e526264c52182c91b11e2235c42486790ce61d8435f85f70c3e10bc2188c0109ae02dc182829d0d5e2d3a12bcafd185e1d845c386bf0f1230d484c891b11e2235c2fb861b07ca454412b93170cf219cc9388c0109b2244c48a890511961a4427487891396021c06b8657012230a439d86050f32106c2d884a6828f30bc60b8761170e30cc57e815d21224c6c61a86db07ca1754918891911fe227447286350f0615e4988931b170e2bf461a83e5262a05746178c1726361b6c4728281170e2bf461a83e5096227344e483f71fc6443c0a3931891cb2e1c57e8c3507ca4c5457e8b87186a0f942fb9231123623c446b876122a2095c35f861b262e12c4472489f8b36302a443c763182e1e0c3be85790e96302c2868559113e23c4443931f898a4c7623e8c20a637305c6178afd0daa112c60085d324a542466178b8715fa30cc848930f186a0f9498a815d15fa305c5c38c3507ca17dc3b09231123623c446b915104ae1afc30d931724e223964e582f50ce230a432b808709d303845c38afd186a0f944e689c907ee3f8c887814709d119c6918891b11e223944898915119617dc3c486990e76181491b8671083616c423d84a4a62f0fdc88c509987ca1754978509198664c5c848908d1bd2379c135826d045601f4347847f2635424698e807d04d642441fc930f21314c766178c170ec22e1c35f85f70f122bf498e930f186a0f942ea92f1123623c446b861f085e4264136802b01ae11fc26b509987ee426298ecb87182e30bc57e844b1802037405f84311e514c6e5c38c17185e2bf42258c0101ba02fc2188f0aa63303d42745317970e2bf46199313261e30d41f2931587ee42e2989c6350f0615e46178619182e1d845c3878915fa0bdc9878c350baa4bc448c88ff113a4c462ac851118414c3e3c987630f7513a622984e8813b035c04d809d0d1d4c36033812f0fea1f425b8cb7106660cd459f4b7197720cbc5b84415889217f420a8736a6171a1c15c82b70e6e4c2628c851b0069028e34380a29c4f05bc01e8e2681471a140519214a60f413486a83ff2165454635d861c91131e2c36084c10f724544444530581fa131c97e5303855203f4081832523460baa980c413088d4bfe38e87250ef54bf604e80d8a5931d242fc86110efa0a3c96452fb8e92194c3bd52f987661a3a97bc69b046a0b0a97ac78d0f1633523eac7d525e701542b752f18d7e1d743dc52ef8bfe1a1c12882eaa5db0d1427d52eba1c20ffc83652e98eba1d7c65d51759e360be484c460f8e9245d430752e7a00606bc75152e58ece15c438f877ea5c71d9c3a5858d0efd4b8636186bb176d1f563b3856f0ae2105422347858e961f523c1c7830e321e1296ec9c70be53ade75b8f89037241424e3c59f138d3a0e0d681b91d054b4e0be817b0efd4b46394872125931dec3be818907314b0e2d085f0a33f1b2c23f84d89f27165c2b74f579eae06ec0de8e689eaf3e740dc8eca9d273a4c7ae81bf20a13b5e7cb8ed7096e3e4a73fcf19221a12dc8844e599dde3b5c0d98e589bef008401181a48b3b1d2c2ce877a89f71b2c27d86fc89eb1b2c32c84f50ded263e49585b91359215e3c4885692d70104022898092971c7c2b0877e924f0e343be49078e761a643cdc7890f3522b62fd92c280d3011445389c113a64b4403488ad008a229c4838927128f0f5c4d149278086011483f92d30c9639fa483c045114e0f4496985fb0eca3d5a456c0690d9a274c3c48045114e010402183c905664b544ed898f0e9a0d5c1c3838d128e0ef40c589c10d321cec483879b0e4e1c943b38773120a24ac34789b10a92245423d89ad115a26e42dc850d0b59241e6df86cd0f121a6439d879b120a245445689071256249c1ee895c924f0acc1de818b0f1201d4039807700f226e42db922525ba26942fd80d5233e0caa483c7890e761a643cd89071212219c01f8043008a41fc75d8e33080639fc15f8926928f010c1ab874d00820e1c1c692d9008a229c1e883e71bee0eac4a589692592251a4a5c7890d321cec3cd8e33120e2424433840508060cb491a896b041e252a4c7c98f13414b76347873708f6142c2d652d58ec648a2967c3dd1c6521064788840931f01a403a836300ee0e646df83cf131d3d5e366864b0c5a0c3491a498f8082010c4c4d07b1f0a0d9c86a49818b3615123dec03f008a1ef2493c64b13011ef628084ae80d30f2403489270e4a26243de89db131e383a4c4c72524b20fc24adc47d22b5249e03487250bf6274c02288a7008200fc1e492cf25ba276c3de83eb25aa3d5c4c4895b25b20eac493820f1a5a33ac96fc1b31acd3d5e2fd92dd1eae276a96ac07500e6087a967c0690bf6274c02288a707924b54392925913b501a64e983c9259e01144538069003e01dc13292c325bb4b4c1ed898aa5b71a6439d8e32a5b3010402192d78e9a4602969c9c10e764b4a7abc3eb00e6010401f804300ee26844ae874d06ae0e241df83ab068e25ec495832f041e3a367f98f5703663a328aad15508094b564c5873f07b64b4e4e089c50d3238ca968c3c9259f276c3b192588f3b1e243ce5167854a459a964c20f008200fc95352c38c961d946a442cb85961a3a956d23504aa0cb417f52a79eca3a640d98ffca5271b2c27b86fca46b) (ReplayFast.packedGroup 6 0x4c0e9819311a57e30d2981c4c32487490c60b4889a6062bf2443d1eb0f41221607e80dc8d7f393c45945c38d561e9a261c6d5237d0f9635585c30f49051e0a384df170e30bc57e84c3186a0f942768c0087cb0f943ae80bf263a2222261c147170e30bc57e876325da130c92d8c008987305c3b084df0d7e02fc21884c3110a2354443861aa60b3004981c5cd18414c062e1842c85eb2e1c57e87bb0daa300405f8f3501ba037c07c8029013241b40ab902d038e3fba0a3c14725da0bd297ecf0103a23b9a97ac2950cb94bc628792ef88fa169a294c529112e22c2976c76b0b221eec48a92e50daa4b06223803102ad0bd657e8c3505ea4afe2e78c20a46f04740ab49158ade15b428d815685eb051c5c38afd186a0f94617891505ea4b043b38295257e197248ad2e3181624543558c32922b1a4439e92370b66308217ac91518660bd4960c5910f0524563a391e885eb30bc5c38afd186a0f9448a891b24fa1d7435f86350c3a1d9c17a92bf8e9219c62c8877e85eb18d45c38afd186a0f9461786bf185219c417a9314a41b1d2432e4147828e4834619874723d21ab41a4528d854a0e92906cc1715fa490c906525b8daa1eea906cb8715fa496c9068c0125131b54987520d985e305c3b086bf086202fc90688878c6a221a939c885250a1562938c0fb01b9496e5c38afd186a0f946178915122e051c4e789cb24e2021c14a925b0f0549c648b810524b6245c3e392210be630842d891670b7a302a92dc7c72442166c6108c0b24b316cc8b35255853a237a922c18f151d135634084d4a48717246105233881e1122906cc2f182e10c42fb8d5f11b24a0c98f4147939e051c8fcc74723eb1aac8f4c5c10f4947963689232815f00dc05751d78f1e4a32470c78b11c119863c48660a2e71e248b9409d809e02728dbc33b260546462fc92eea2f317dc8fa51778a0e4afa8b3c7892321458e198920ca2af00fc8eb51518f12458a741c78b22ad183e2fc860e9abf1d8493849938b9645e24a5c5f722a124563c592f092131c9c4a5490383763a0a480c7951abd23fe3c7916691fb012496047878bee1e1a47dc293132523e63c591e891e71e3c8bb454d80761532478c789251123be0bd839891cf1ae48fc48dd80a247920a1c03f0285234608091b687431e3c1d046058bea1812097c039025d186e2fb861a847300ec11c423b807608ea11bc03b046d107e01e841e883b00f420e40ad806e02b2054c037015102ae01b80aa829b01240a6414b8092052a0a7c049029d05260248148826700e409940c1808e0302062c0470189030e02380c28193011c06440c7808e031a12dc04b04b509660258258826b00e409a4421807a108211ec03b047904c601c8130886b013421a4433809a10ca21bc04d086d1ed63c587b48c3b17dc30e483d921220f23ebc9150fad232648a88d090e7239c439483591ce20d2416c8e710591f8647387e09123239c46e47ed91ce1fb243fc8e7112121f6473887e90e323f4438483391fa20ca401c8fd10051fde47e87f690db23f443e484390da210a40dc86d1035228646488a09133232444c48199192206246fc8f124b5233647888ee909b23fc426489791fe225a463c8ff1199218e43188c6917b218c45e487790c621da455c8631155225643188949103218c44048c5918a237a425c8c5109520de4628836905f2314417401992060062437c90310dd2036481880c917f240445f471791f61c5a3ecc8f90e2d1f5e479871680cf1f6403347d18fae019a3e7c7d100cd1f163e7806680331f1400c518387c21b0c3c58191054a460a430c86110da247c3dc48af922e242445785aea47b1e2c922439d8f1e0e721d2c78f07490e7e3c7839e87471e3c1d147a18f121e823cfc7890f3d1ee63c587b88b571e342d545af8f1a16ba2d3c78d0b4d16a63c685a88b5b1e342d646078bea181a304c5f50c11484e02a9300a403013c97e51e38d464bb23eec0510fb9476602792729a9317ec6a4519f89de467a8e8c6a125251ef635087bc87931e441e451c58f26490a8e0c79324b146fe3c9925486230a1c188518d80a6478a05ac1010169238e2fc88e28c47015431151698db248028aec05124791eae3c887aaa2b31b0490950998f2a4762848c28523a136fe02091c092270a2c8df48e580824712132c05304c909a6029826884db014c136444980aa1122226c0550899111e02a8446888b0154222444b80aa112a3dfc7930f7d1f063c987c08f771e4c3dd47c38f261f0a135c05304d5093e021824e91af014c8ae43bd8f2a0ef23d4c7910f5108be2ff822e883317f420c41418082050209ec041027904ee020813a81b7013c06d40df809e037a319c5fb0c65229e020918c82b301440ac415b80a2056a0afc05102bd0576028815c81bb013c06e40d7809e035a06cc04f01b104fe020813e82af01440ab489d8082050a308c5f90c2118c62fd86308c5f17ec317462d8bf618b2315c5fb0c550936021824c84a3010c12842538086094a216c04508590ed63ca83b4876f1e541db43b98f2a0ee21ddc795077521263c491688c2717e430946158bf218523d6c7910f591e9e3c887a68f4b1e443d24799809e4c1230fc78925e913a634f88a6860b1a8c6df426780a6099a12bc04522b1051e619814704ae19cc98742578ce630bc60b8789170e))) (q (q (ReplayFast.packedGroup 6 0xef41af815ea75f1cf498e53ad8fc21fe29d5c355073d4ea603d834e8b0747842c153a7824a147401681a48b0722a42c153a58e8e1dea9d1c6ad07861e9a9d0c0ef09d64aec056539f838a02ea9cec11d02b14e6e34183bca7330a948eb53978eb21cda9cac6d10eda110c3155393825a2b5a9c8c2350e86181a9c7c6c30f6d4e3639e879ca7171d4c3d353898e8e1dfa9c3c2a90d1d4e1611a836aa707143c2d453818ec64dfe2cd877aa6fb092c1c4537b86ae4c2c84c537988fa1b142625377875a1cda999c75726654d563df87c10e524d529bac4ed262b11fc368931491c71d2447153738e7e4c729b8c7630f7d4dbe0488034976b1b0c5da536d8e7e1e829b5c69d0585458639f9161242d4da60bb8156a6cf092c308536586ae0eda8c9d1930f6949563629254a6c70ae41dc53618c6a18b28b8c75522e14d7e39f879ca6bb02fc36283008faf1f5c482535b8e5e1faa9acc17d02b94d5e144826aa6ab1a0c1da44238846150a9a9c35707094d461d581a6a693175c9a442e385c61a3a9a7c17902ad4d3636c868ea68b0eac1f9532386ae1cda95fc2b307ed456e99189169b131a6439d87a095fb026c06f49cf855a426217ac095234d02ee57e80bb268e30d495f8c2105ea4d1457e42f581764d1c61a8afd257e0bd2318c23f05d116562878d8885eb30848fa8c3301764d1c61a8afd07ba273c60082f523de305c2ca8c0b0b6618c24e7c76524b24d1c61a89cf139611f491e89172442456c605859b0b7a1dec3bf85ed0bd21944083934b830a021a471c76511c54c5622184d28c631d942878d89262a1d7c6148c170c8e110c31848898c8e22229a4c3dd24794d1e3b486cf0f754d163a587470e92302c6198c290b664c529a1c69d0f354cf68b085a70cc619a43d091fd0f61459e3a288f69b131cf42d9916722c2169c48b933c8b2b144c05d876d08862bf42ca858d25c61e542b98bf302f6064c0ab811d1b114d06436888ea67f454c2d3933d8cd21ec298ac7410a1e1a643d08905248e4c5298dc02b06c116563b285fb0886144c971858d0b29238e32386318c5618c433986d311c64c6c132533ba3fa1e6a996c6d30c554c86096852d0f42226644c890ea63708943085311881e111293cc79b24f20e7a92cc59f0c9e1dea617c5130a85167614582648b2b1cdc2b9811f1fcd051e2928fa081772bf461080bb1802496405d8c01184230bc57e8147182e4a2461a9275122e0bd4910932c828f02ec6008595028d02ee610847d15fa17340a38c2f0b3e167460b84310a2202ec89b8c3508ce49d42f4933b122d4a0e91085a6a4b317242e78c17098630d2929c21f0be11a4621784d28b3b051c2cf8afd0b9a020c4e587670b3a2454605846708d617a43bd85b10e721d1c9788c330f921a4498d459581061d9c2ca84391229491620e887700cd47a6352874f0f494176234846b0ef51a4634886991852183e32a860e88531a9c214917c913f23d448b459d8ece167c042808300fe144c2ce91b908e215cc44f878493930acc19548dd8132035a44fc11502ad051e6178afd20ba051c60b88dd186a49d448b9221113e30cc3a392451841227e617927524a6308417ac9170f8e488492c889f2505051e82e8147185e1d9c2c882f5139230d493a931118661d1c8f4889b0ef54c466109283922e1f1c9109259181613b4921c5bd0bd1417657e9243028e2bf42c893111391406e08e8fe782f6055a46ecc17185e2bf494493251802112c5c38431017e3c9c46e80dd01f24c147f3905d038e406a4e6c4f90be127263b387d502f6055c46cc915114300c422342f58ece2bf4944931918022e1c17a80bf00f6037479a489b852e19722bdc293073102ee35e85f70ec210c42bd8d5f0c6a14443b180bb18661d1c3bd85790b361564605889b24424c8205dc6bd0bee1d84218857b1abe18d423e89c9139a4cf405d877b0e96302a2bdc47d0a22234c46c9221250622842d784c503b6157205dc4310d7a11f4288878d0ec217dc39e915b116622c4727927d250a23dc26284bf1abe48bc2ac80bf0176118413b82230af61f4441b8258a67b14442bc859b0ab2302c44d922122b54cee91085b10b4d4ce62ac928511614cde0c0813aa66b0acc1da53058132037a444c6a711114c0e8ed813a828f2bf49829303028d4c462619310a5d74bac8664147985e051c9068c170ec24c142d092890f06451c61a86350d7649d448d927d0c3615547f7817902ee45748368fa1205a06b4547533384960e0a982c14715fa4c149069252a66316f42f9531d8d3a1e828b3d2210f8e459a976c7ff0f8948363b380810b2e1e0c906877e828f30bc57e8147264a30d49768c170baa494c36c8c2124ea144498e842f264d4cbe2de842b0a2616243aa8542a5db4bb4610524d89da11fc35385bd249947a63a786a523d14cb66198747248b491447c85b10d571aac3d2532b81320362994c5e30f054c9e276847f09a54c9636b930ea5db30bc976876725c6164461a8c0b0f0624543bf875d0c6a10bc39c87470e921e1c6198c2911a616cc34c93238f8e1e82990d2f10b6a2a3a98fc59b0f054c763b0891b123249f494287870ab218d42bc8782a637243c3d053198dae46fa929cc01185e305c2259252a62f1b5c3e05315a48a16a2989c6a70eaa2226215917c828f2bf40a388891802) (ReplayFast.packedGroup 6 0x378c1398dd0aa3f0a0413b8dc0aa3b20140a5551b9b3606b46bc55198dea226aa8bc1ad0222389aa8ace3f03623602a89c4b50aa23192a88c5e50f49543e0bc81f7043d543638e87250efd542e33e868509be134c6ae8d57096a15446378d4b0b46356aa84c17f1139541e0b485531bab052c6ea857ea99f1544a675505822e0502a81c7250e3a1df2a65c177299554060ce8218a9ff1c748fa54e18bf217fca7054fd8996111aa7dc165029553e602680491aad53de29381bb14f953d639287310ae153ce06684d8a9e319bc2d654ef9c2e149471d45358bf217f429a842ca9af17e42fd889b25ea537a6f9c04129ad36ee6dd8d4506ce37caa76c181113953ae2fc85fb156a2acc31b8ab0a9d3245c8b5839ea9cf17e42fd807100de1972a72d4d50f0137766cf8ded07fe3772a6cce4103625362a71c6590ded2876392871d08ea287282ec7250e3a4172a70c28f04a1537e6d48df507fe379aa6ece211c6e15546ae54db852e0e62a6ccd851c8206ec0de8d451a06535e08b8093242953562fc85fb29a7020c040865ca9a314dc9e353678eae4d9aa67c45f096a10cc9a0d34109c95336339867b064d503e0be940ea997045409d54c98ffa22ac2bf54c7881e10b2a62c873115115ae2b4856b0e6d530e40f87f5025d53061448268a97f04540bb815a8c53189c314877aa97b089412643e58ea20f92a5dc101234d421e17e9086a9730d7415b83b4a96f05fc09d459d8c66167431554b58c2a0a448be54b38d5e0bbaa58c18311c952be0808109095152b6350850501fe12aa379c0f911b91bbe37986ef0d1d52ae028804f041552a63b191c0a94f1f1c48353a38e8e4e8aa52c6c70c961bdaa51c5fb0eda4e5aa50c549093e151a408c7ed1021527e1e0938aa72f144c9cb549d87d64712380c5af0f9224748ac46ff8e0219cc37f549b8d4228624c6c6a11319357e2fb8d5ea93305e40ac54978f4247ac9775495a686484490d549382f60572a48c4430eda15b2725c75f1c95523e99d87b0a91b1f1c3cd4147a24e051c8a3548ba4fe247c904516f8eaa45baa44c6370d66486aa43c28d068d52161a483352165520e904866b0739520619a82c2a8ff1db4315521b8d2e486aa3ec6450d8e1bda2c9c21b0b2617c28dfc6c9237d273610e89cca7e71ad41eb93f29a4f349c201547b8c6a0cb43725479885613a2a3bc635262549a62769268a2e31abc8b84995920e2652a3ac2910cb92e6e1bf854496ef083c1ee886b2411265634a94710b6216e42db879b0e721cfc5bb8ba9132a2e6aa39c35728e5265621586a70c2a010c12189950b36150c2a285170272120ca365473a3020e0c0c0813ca8e31a543cf546fa2a64822a36c6a7094a12b48be81030cae1954043546b8c6e1812a34d20f0f614d9e3549366a6f71e549bd546783ee1f72a32c65b00d2021aa31c11f0242502e3ba940a82a300bc014815127a908de1b38236a773112422291cd277151860bd87770ee6517e0ad945d8242047c39b545b812203dc8d393f501ae516623f86d92869220600a800d096e030c21988810fe1515e3698322a8ab00bc0fa934ea8a703e40f8821ea8a31494a27c10f026551363398681095112be2578679094d1c8e079872309c921d60bf813c905f20bc43a425b8c32096a004c0090155512e4408838a89300dc07787c4a88f18842688446a88b00bc01581aaa887061407c9266a88306e4098484b8bc21bf226dc525081a107226ac4d509b50cde3e8884b066d21de1ed83d317ed1f9620e88770fc950fe23a8473010a020c1cc874d0ef54ea604093a8802705240098258a87b0d3c14982950f0550ee235844aa8731b5c1f687c0a86f19cc34084aaa86b1abc9c3543390ee1ff2a18c6e1229950be08e87dca85b4f1c09e874d23b550ae34a94298e7e1e6aa13c6790d1a0ba2a12c6ad0ea61eb2a11c48b093a1a3aa10c27b007601240b391e08a7314bc29c8736a83f132c06d41238246024c1d681aa8fb349f43ec541d89da1112a0dc60d085950660918736a82f043c098541582624eec47e5413850a09923fdc53b02791f8e031806100ca08dc41787fb0fc65046097800d0151503e2b2815aa81b1d24308540b8ede1cdaa04c1170279501e2c8815aa75b4eb409854058fda230aa01c82f0ff5500620792330c8e10b29ffc08b018602ac95c87e8a7fb04bc9dd814aa7f714dc09e480f822606640a58803101d4fe60cc93f790161f6a9fac09101ee03623d9d15323121eca9f9c78f27e2237c42e891b0f654fc6385871327df48248b6d16d0739461698493d50ada05548c253ed851e093a9f5c1cf02ca3d9c08987eb1006052a933c04524cd4fa68f08067100a22040a6801508654f9e1f880d507e54f9628e8736a7c714442868c9ea7c31d6428a8548a7bf1c3c1ce503981ce039481c4f67811e030a779c0f301d23bca462c039007a00ec7b34893918a224a9eec52302614f6e3e888c50c854f6634e873d0f354f5e4318808a7ab4c242b853218e7e4c829e9c12700694f461528300a467119491953cf844208da9e6c2d7049d4f2e18980fb068d4f261ab92bf87764afc1db53c7830622729e2c2ad07714f0e39083baa78347f43ce53bf82f205729dec0f901b94eee3fa8800a7731b4434753b7812606929dac09903494ece3a983c106ae1e9c33d83baa763)) (q (ReplayFast.packedGroup 6 0x585a264c46b099157ae1e095eaa7c304dc9f0436f851e0dba3fdc1830ff556ce14595b2a79f09c49e7544788d6511a6afc6bd1abd519e08f9466a8fb1a7ca3e53af8b724eba9e6c28d279940e607490389de703d477948898e9222224a5c75d129523f60b188fc8f0f1d743c3414382fe050a468c29311a1035e07b80d6aabf0244aaf563382fe502204dc0fb0135531e23294c69bc703dc6f1453588de14d2988c46526210f2633b83c88c471194311509180864242b18c6d901aa0caa788c1cf03a63c42b01c35b2c0553260b794c8ac5f46241ce538b878a4e2ab16c5cb0b55522e1eb819129160e82b15d1870f7158a632f866527dd4a6614992988c5f1b4c3175627851a0b5c1a8482f851a09321bec181113a0df4ac045818c2210b22bec57d00c6160211cc45d0c06469c15e8421105e08e2aa0c5550226053206bc09127ea1b6406b53e983f64fa436c88dca7d307ec9954003a7d2550400188050299589602481690e5d588e042807f068e1b341a8423984ee180c1108238ac431b2c1a7561f897207a406346fb8d961becb0ec67909b1586e2c8856eac331b6426b56178c1a09429eec11102de06d49ee561589721392b09c2832c2305d4397560f827a22740149585048a469ab06c5510b09582e0ba8586801700f4438872f00161072b04c1012275581e8af84e4826b0d9c09a553f8a4e54fab02c6730d060ba242dc0fd01b5188614a885a813f028404f868e899318842648446aa8f0d9caa3560386b200d2b00c033049d504e1129412941705e450554c5a98a1072991c795264557fe36b83ed0f8557f6350847f233e0c2cafdc0fb013957e619a93432bef484437355f586661b92af9c71f0e4e1dfa484c56f0ece24242b64c838bfa17ec39887250ada2ca623384468ba7174c5948b190b8a2cc22e9c5d318f2173465745d38ba6172464155f18f261b5c3dd87250d1d57be0bf821ea2f755ac089917a86531f9c3ff80c3001a0522190c3290d060c82af6c6b9060157ae84c87532bd319ec3d655ddabba1292253c4a709561a9ca6355e7a42a095c207873706ba00d2af2c90d104a1822af1c5fd0bf210b2a35c69328d5578607c932aabbf03fc89dc093234d44c6797913b096e44c2aeec6af234e12ba839c23520e5576e0cc880b0fe5576622c840d096a564aa0bc163282d5626abf84b52b11575e26a9233239a1b4426c55a38726568c0a45419888a55d42244125824a5062aeac1bf2ba7022cae9516f8d4e45baae9c0e301551846353861085a30b443474017802e08e2ad3c40d2b4d57462d185d8ab9f020403e821eab9b088412c55cb807a11648f055c981ca4a5aa80d5010155571e2348086ab8b023cab755c388ce132c22255c1a3c222a42c2462b8eca18aaadfc1c5043d56f60a5880911561612addd1e12b73208c10c42f18a9e53ea173c2e70cf60bc29f0c0290046007401793e0a2f745ec0a455b7830e5572adac1f128b55316a62857eab67189c13454c3a9860862ad8c1b32b5156be238842cab5b11ac224460b8e9a182aa02c0ff234d177607484b90b46030ca0285dcab5703bc05555a9811a02aaaadc76b2ab55626447888d10da4ae4ac495a788a610ca94bc165038e4a5c0a555a5852e021aad1c855100d56861448398ab3f038c25c93fea73b07bc9ce559d8116038c061559b8ca61a7c37c559988d21112acbc11d02b556560fd9562ab27155c2195591852246e24bac4e5111e222c43887e7083a0044061497392ea25cc043558f8daa1f02ac6c5572829562e22c84e4ab1300440555587822e4feaac2c01d0046021aac1c01b0042021aabcd579027956068ed813caaff114c25a84e4aafb0034055557b827655e68ea91daaaef1d9c3b2844886df0dbc128413f827e0dc41be8736aaeb1b44316557386f24cdaab8c3791b7d025e04a80970d1d52f625c81d70185506e238941a850b0a14a5e556f896e030aab6c1db05f20302ab5c1db1ecd54ce01c9532aad300e40b7845f2a65559e0fa945a886b103430c8434aacb07fc46e47fb822e1fea3a8c5bf0ea21ea2ab1c17d273955865258a510b96296aaafc0f7234d557601f80ff010d131e26384cd0d1d21ee228840d08661074437887aaab71b543e1555989aa11fc26994370db254ba47fc3d311fd1ece1eb82a10f6550961e29424aaaf1a7c50c44d1899e1344347430b86160c5c34755558aaa052a163c11106ce04ba160c2c10cca0b1a305c60b0715554e03f807d085a00cc128555182ca044c0e392970291553e08881b52a9b05bc29194c9a99204c2aa5c44b089a01fcaa4c02d01b54fee0c193faaa8f09c4110823aaa8b0a5c14786108a93144c2c6874b0a9150560b1810f03be06d4a0a5543a77604c2aa0c87d23c2001c219409b81360c2c06d553f8376477610c91dd0261216e084885aaa7b00f422d91e09493296c52483e1148554ee2aa8d60a7d703949f55539809e01ac195834e9a37039468d55378a6e54a2a9ac163021e0522a99d1e10ff204c2a98c0f72a5f024406b552d808600fc177552b81ea039c68d552982ee045409e54cf881a533a501c221140534d669a81ad1ae15496a9287ceaa4f03ac0798cfaa8231cbc3e787df0fea5042a92c7f5026934de01c803d1a6d548e07d8313069d548667a81b91a69547e1bd94e09bc7024406d4dd1aa3e) (q (ReplayFast.packedGroup 6 0x392a9bdc75307824deab8ec6b51c9559162779644a7df0f8436182a527dd5c6e0c683e329d24822b8cc0d50db2493c3468326ad7311f4b5c57178b724d7ab8ac68305d95c4e35182eaae23242c44b852aae1f378c103522f8d7648baa14c90f26bd1f5e1aa87d728515c361eb8858ae171dac39b57098f6620ea1b9c3730e6d58f60bb963cae0f110c3b686d10b395c161ed9700ae07035419052f18b964bc2333c78b0ccd23d63c7916b11e916562e38594ae031b0c90456ff8d6a1a5499d5483a8de241238bc5b90f3919b68c392ee8ccf199c38b88f724fe2464a4146678cda199ab7ec209040a026406d56fb9e2e075c82653c18d860f6c9e09208a4a31b3492856f9a1fa43b42928f84adef1a7499d56f588d615bab79c5710ade146422356f1850e0d1ab77d5fd23a10ad62b8856f0e5a1cc428d851900aa0ad2b76c7930dae4942b75d0691f3e06e476651d78322475ab74d1011e2e07a47ef56cdad9a0ef2b65c3af0d1d23d6b6588f4856b0ad4347537d8d4213bc9be56e789de5b9623f84a8adc7027cb4653878d5a53fc9c356e1866659aab6fc76b2bfd5b7619986b90dcd5b6e02280430c295b6631a9394a98706b4a61568b8d3a4d0c197829d2d162432b6bc5f70d7a11f446f56d58d9a0fdab69c7f7111d5b468f58d88ad9f4624b6556cd855a0f3ab65c66d0e260e72b64c193031a2b224adc5c512b551ee131947a87730ef41dc8357079d429e85a90a6883f180c20f56c78b664e0ab62c4612b75501e2d09406acb316ccb2c56c38e9252d2b60c46109c914b6295852d08b65702b38c4ed2ce15afe1ab94728607012c0238302ad7b1c843948780ad7716cc2dc8ac8ad731b1446f56ab9ece05c4b5556b783223f0ab1dc2a1066a23ccb1d964cad6b014c02a8632906b096441a8804ad470ccc35c96a127a207242034fc38a1e3f0a9aec3d926b942d6b5190b4a5774aec27256b3841e063c0e056b1811a03ac0d79500ad5f0fe41ff9050a98704440b594c2ad5b00e401e852c8c271a9c30956ab88c24d6ab54c6b70dc95a9e8ed8140919f00c401988ce856b0ad41588034ad4b0644b5056a387f640eab50c3d3054a0e82b4fd3ff05895a7693e8d5e8c3b095430e5287a50e0e82b4dc5ad2d3319bc1d05697812606aab4ac42d095d5a4e014813cad2307cc10f568f8db2134ab46c12503555a2e42082c4a6c3064459848e78d72479c46688e726c2486ab44d1e7119a0bfc372936184aa4d82693c2a50666349c1ce563986b258e2835c6cf0ed218b27e1c47d0b593bfe8358eff03d23f0ab1cc2ab2c710bbe33c868d05dd59de23f9676ad0f010c01f82e6ad0b11bc2f5568389da4df623f84aa8eaf1d5c9be5681810201ec1a34eaf9f023abc0dc9048acff0a4c1a34ef79dee3ee40f4904aa08706fc8244fd398660ccc5c44f119dea3f74770c1d71dc13bd60e981cf1e293b7e76f90431f6e07a477a4edf9e223f4c0eb8edeacfb0604a04567b855a0d5c1df83ba939f0efc4e7567988fa16bab3bc4ed09b110963ab8424aceb123c250868eace71d9c2b8567188fe493ab37c6730d021292b36c46f085957a6af483baacd71ae437256698eca18b290fc02d243d599e1f39640acab16d466a4eb780ce2254272461184621d2432386109d2701fc041821e9ccb3adc74981bb037a39925ddcbbb2caa2dcab32c055088200d2b31c103227559261469648acc30c8c19086d9265505660be8158acbf453cb2ec105043d2eee19a832f1775028605080930955596e09281a4acb3143c2d6565780a2013c104539382120d4220bc4170a392f8e9c98be2acab0ccc5a056539922334c2e28cc0aca30d7497b83bcac9f2bfc1ec8b88ac9b1a5c162564b805a1472b24c0fb06a11096353917d281a090c21254b58c2a52d4126564787ba17548f756458d421b2c23f919f09a6557ca6384a8a49f1b64927547385660f9c1de53ed87ba173c3db52839c9614442e39283122d22d690d88b511d10e161ab9473022e46049f68384a8e70d5ca39824f01020a3c09e8384ac871a8c37e4631855618c25f4cbe907ae303aa3dc6d3064651ec316564185664262b1fc0cd09a958f608a81588c0f1a6439d8606ac7706bc20355c98d725722b1cc23f045d46662819198a42f173c2db818f242d58de6248ab503223272b1ac23505425202b17c9050cd658ba956d2ad115949be199926ea5ef00ac01781a490d71b0c199886b0f6d210e14e833110924bdc4218910ac2b1e0c2f386fea6774cec90454658cb25192a36c74928d9000e0248002a3cb17ec8f2553f82d654faa62c45b298947760b591dcab1303bcac455a382ce568a09fc181027d54e60379538a83b119ca0e54618bf65182985c7952615105602a8414ac27117cb0a560d88c6584aafcc4552c1957d634a95f8ab931a54afa517b83b645eaab6c1132b914a5e08992968bbb023c2ee53f1811e55b2440c0e91101054603a8150a6d304549b446678cce4fc2906c0832419464633a9190a2c71ae48b1554182d25502b05c4632c1504d60b681349417014450542c782da0b1aae2c0e92b8955be074956ea97b03a4a5e443588ba10d2aaac1692aa951060b59440a7ff038c9ff5443852e510a26dc45509b551460b4945084b709dc12d423784f608daa00c471280149663b29258ac4f0404b1356178522) (ReplayFast.packedGroup 6 0x32962c893a497cb2f9456c812d19493a66bf38ffd036e3a62bf3c1b1037a3a1abf0d7e11eca06f473557e183765f82bf2c1052cfd5f8e34a9224afc306fc74c56cdad9a0edab0ec6732c395f7e11a812d1ed95f760dc840aafb71aa4323940cafb30cbc19a8998a27b16343bd51338cb2196c0434f31a27a3cc425b9132afaf13b426a57d59e5a12f4897526da28244dc25b8f348ed31b2c02a804f08fe49b2367c6cf0ed25ad2be9c47d25055f46325862aab23010cac8570188d2503c2b28031088949ee14e927aa47f1a741ed9701065e0a7491f891b122e21043e382c5037a1e7abe7c05100aa15da9e0c73d27815f363579268af9715442aa8feeaf9305a440757c787fa439aae3c0552b8d43e68758f810a4a43e2be2c5b5025a5acabe1c6c310ad4f0e35683c3055a4f0c3d646bf88fa5dbc35f84c4ae8b072478c56798a2259e2b67c70324115a662338448a3ef1d7c2ea87b8a2cf1d848fb46678a1a1d7c33344dd8a1e459a243c48701a6137245ac3d70b8e1d7c28881910b5e5d14b4c478f8b9a16aa389c69711691c463c7879b121a2414b6792788cc31c44382870b0e2619828b6c3d710af215cbe1870922d95f0e904870310ad58c6bad979f2c615f0634a879a87471a74150885f121e16dc0c887a10e120e8a335c7c9123a22dc93f83d70cd55efe148824ea8df0d7415b83bca47f1b0c935923f10ca1c0ca3751f78d7a47da99ec5110b8e1d7c99e562d88fa58b2999d15324151d5e1df967b06ae1d5c99991712cf95cae0498034a51b1b0c1ed87b890c31c5438683e110c24a32b17c7150e1a1c1cb14c3d72c525cacb17879aaf7b081404c8208a9e71d340218041070d13c627894f2a3cb11fc8f2437d8e9a0e0c1be838895b70cd456d50e99efe149c874575f88fe5d7a8d5c2ad077e46aabddc5b30b722ae2138c04b04e1498e3649262af5f1c542d7523fa68648fc93542bb8bea5eba113c227057518fe34c935a8aeb1ae431f80470ae95ee685e860320ed5ede07d830f2de157860f895e0af6b0f5c99d57b387b62df2bd8c0f501de0b1299fd247267d5ebe34d9254af5b0f7452357ab87ba2bdabd4c43d09a55e9e36086c317195e961968d06a71f0f6c9c757a3a3fa1eda9efc5cd26b51ed63af97048cd71edc3da866b27bd525e34684cf065549e615296b8a47b172c91e482d905a214a0c6c18d26761c3c93c45958ebe16529e8c6b50f6d4d6e28785b3292d15d61528333120e15d418051fb8c6e357a31fc3330d721e2434985f507a60a94483890d120a24448f388cd11be46243e591fb27a25b74b7096a10806101c13b80e9096618fc7b3817126b55a76b4e88b28b3b10fc2ce46f18de21a3a917c04d009648babd0c6a124a15e7e2178255245d58ae36085cb0f6123e62e3962b11f15e1e23e9786af3b0fac3df579b921a2334ae457998b361d2c3bf579781060204bcac65d0f05183e3a4860eaf27194c37f460f8d921d8c30757918d6a17543af87b0af1f134cbc6c46908914bee3b38780a503106c2a1460f8d3e194cacd92fb0c1e1bdc940877caf1704141a84b778d6a0cd45bb55a588ea5692bc4cf35039e3fbabc3c6c1250521ae1ed886aaf0b16dcbb757838b2217c2bc0c333053a5932bbfd1fd2e095d5e21c84d494071dac2c8925b2ead20ce48688f0860f0a1c115830704c909c61388a028027200c4198012ac43022c06055fb85b6582206ec0fb2bf6588406e577d82ba055c3b3945caef71d1c3d25065a1923dd429290bca0b3416483285251ec95de60bf88e4aeef0ff486d57758ff204cabb9c47f09de1292bb8c07b02750dae9b9823506d6242a9a6c2b326995dbe28885c525dd5db6b4994baaed7181c902cd651b112e6e8b7842b1735341e3508d068c5b043ca994285a40a0a1431652518f2a494238bc73d0e2d107e22e841ea08706e48215651856e5942b09c0e92c25587e074961e8bbb078c2ee53f181ce4fc2440c453110105460368150ae771d7cb9d522f8eba48babb4c76b0f7d5b9e35096e6a7231a6c9c85443809e510a9c0c74b27010dbe114836eabcf0154af346458c8a4c4abb3d6fd01f608227abcf5720ce3d8c0df8e96aecb00a406d57638a0212ac2579437090256bc4c657618ed6470abafc4ef09a55d7614883808ea732b42da8abe8d571d4c3555655acaa2b628e1c7bb23861efa352c6a52db55d6e06a918aaea7023cba953fd821e4ff2bacc2a507395d5e2f8876b0ade119cb7957559aca1e82ba9c1db101d5d3635a86e29bab05a46ea44e389c612fa3acc7590a86151c213974caea30894b0b574f8d0212b23d4c7530f514e1e3c893868cdb5cf42e5866cae9b04e4043574b8836152aba4c5890bd14e2e356938aae8f17546565745a4fe247c42f87c90a22171c3dc86690b5d5d0e2b8876d0c455d063468324ae7f1b045e656b78b6a5adab9ec6c10b961ee2b9dc6c10ba21ee2b9bc6c32e6d5ce6154832485b31db4369862c85930b2416c868eae6f1b045cc57358a021bfab99c5010bdd5cc62e88a94ae5f02fc9bc572d8e4e1eeab95d62926754e1e36c9386a8ff1b4ca3f484d8d965bba0afc11f02bd0dae426836aae531a543d057278526474aa3dd45d02bd0ac6158947aa9e305ec0ad43a5832253c41d2549f8782426433d949eae4b0a2c13557238d865c8647c971fa30e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c7048c3b2c3e0f8420a55119c2e1a1439886750e3a5444bf395e30a8e179c2555511816e385c33e86850bf6124c26c86232a22386e70d8e2d096e3882a88ce170a6a17ec31187310e4a15b49ce94a118e1537639d86992ea931c670b85350b6253fc63854a1a9ba52842a885531aad528670e85571ab14e760bc939c98e317e46388c770d321cec3d0890d104a1814963c63525fd37c60508e171a5a37c496385350be14b1e6968df12d0a1cc438e95e32503166c2a3523b80a20474b954df18926367c24b81bf19d536e6392871d052a4b1c036965c93d328bc3c046e38e6217e42fe871d294256ba050ce170dc636e408b89e90a7e368c0bf88e5022e1a1433a84ab0142604c0d581a503e6273a6dcc11713d2147cbfd80470bf6125c27686231c6e34046d18e21006e038c0bf84551c022394ab8837f1be236e40ba827b25551b8e70b811713d214fc3718e4293d3578c041813c8dc7045c70b87250cfa1a1439886e31be6024c02a8df72f9e125c0d584d31c3648ec4f389e90b8e1052371c5b11c2e5fec33a85fb306211b4af196830a02188c64186e31b3a366425e855118de16dc8fc8c768dc7320c26f87250cfa17e433a85fb0e3a54443dd8415148216dcc198c7f18fa31ec34986b30c6e4a043715833897a3892c18c6850b6219d42554e1b897212f470d582f90220662c16c1692b7960ae22f8584b0531c94398805100aa15ca9b7c04f26dd1e9e5b687a6b04f045490a5693ad26469ac12c1bd02ca0862c0dc04f30355a662fd85fd2d315cae2ff85fd007e5caa133c287061e099aab2c3132ac9608e0c2857ab04303fcc0fc1852d21540e07c91bca74b03cc10c530d821e4c32707c2db069137d6170955e9a1f024405a49fb9a1e071c0e48d0893bf013c029832a882b53fc6fa83d10cfa1a1c4fd94e11c1e2e2c19589df0bf230b420a87330e3a4e9419e8b531c2a36f47028235178e0f341c3981b077927ee6fa83d10bf617fca81826d13f62e2aa81c4151bea0f44392867d0d0e1c7419198190ef9383e4ed89df1bea0f44343873310ee0f641de94d5160137d6a7f8df52a06379c7079819082a537c4ef87250cfa1a1c38e877f030e607c61a97f506662e2c192968b83f2087a6face051bea53fc61b4df5882a1c9438e877d274a1bd431a85f9185a1cec34c97e929c20cb44ec89dd082a383c6fa8dbd1ba6241c718827b0442243448888250f961814203845902e203cc3e8883704b20bcc1f883ab1526361c0d7968b1a0a0b6c5a9581f8cfa19d437e810728c94e9620a87250bf217ec38e93a50ef953862fd85ff050e09a2951d4e100a619f434383e72546538639994e0b03b03e4af74d0f9a9e076c687581b808217fc2fe8099022e00d2b64c3ab0795336634a869919b14d86b64936114b5540e20a9502b03317ec2ff828b04d160562f1877e9ac3354c6b086191aad604e6f9806b227527ee6e998131c1d10564fd841529fa57962cd92feaa33020c0428398a9fb5fb497f51b7a36e3662a60c4b10c4550fe22b84551c7146de6c686191b4d384e34c873b2bca3622517c5fb0bfe5302395ce130c0636d220aca2f13f619d420a867d0df25fa437b810905261c94a1f85f925fe0624395929e945f28bc4fd92fe945f10544fd867d0cea28bc23986f6945f06248db841513f619f433a85fb0bfe17f438e86f70df21e9c149810904d25614ac18069006a571c5178dd30c323892a70d4d528e5105620a94e106ee38128dbc9fb1c992ece149939296db0de4a76472b9c9a385c3018dbc882b2db42fd85ff052609a44fd87250e661cac2fc871d25fe167c2c884151c9a385c6de8dd31c4a18643018cd696db27ec392867d0d0e17e433a85fb0bfa393470b8dbd1bce180c5138cd919ae1b8419a833325fe38c45b68bb3031250fc8db91c71ba60c9430c94fd1c4953560cf81a1242934de19283f693f7381414b89fb29aa17e42fd889b08ea539cbfa92671a6e2344c044d3793f6539cbfa829729aa499c1cc837906ee0d8c2fc85fb113611d422787790bfe09a46de95191c62379c69b80f51c76374c6a3816f066a09c2a8cc9fb29ce5fd414b94d524ce1de4398878529de328a96ec5bd113949de6a395171b0d27ee3bc98152a324b74392867d0d0a1cc42fd8051009e015451784d70ae627ec93b8a12a5bb6054a8c877925ba605e08285f0a5bb6054a8c8659052e19d48e994ff28ca01a40c292dd302e16f460758178ef217e42fe851f2b5e53bac0ac67d1a0d54662fc85fb08ea5462c09c2f71bcd602e14b87250bf217ec38e889b258e602ac08c101301f560c8d352dfa5be60360dc81af1a5538562fc85ff1c294c0634285f90cea17f498084aab01719f433a86fcb0131a1433a84a8a9df53bc6a358079ad635b415f8ce8a5bf4b7c6965805850e099ac01c07700e60d1ac00c87908651e3e23e878eafff17ec2fe85650891371e6d686031b8d5ff614193daaff714ecbf657f982f2087abaad7550c09323635986b719194a0647587c711da231c398871d0e76362430285b125015fde1458266afeb17e42fd97f380fe01f432e57f18d665252416c393105a4f3abf7c28706a15fb623795e2afd71b846f357e98bf217fc16a8e15851a093a6dbcdb70c063852bf3c6850cea11b42555441801a51029d2c77f08ee4bd25f1cbe31945) (ReplayFast.packedGroup 6 0x4540988ce493f7078c6804605892e124c33a96830bce181209ac42f08e204d407180e713f6125c6968cf0826b11c421781350fbe574c6b789fb88e202dc33e868513f504d6238842f016e19f43428135038a4ffc6b889fb89ae33ec24f8895126e557414a828b13f6376c17c8dca9ae3125c6824d33a82e044c67295551ae104d6238842f016e04d46998d8d0116362a6c6c0b7085e34cc09a8471018a1fa495c80ab1b1735bc4fd4d71aff633f26b7c7250bf217ec38e85010bce226c3bf49fb88e219f4342868709ae33ec24f8937112a29c44fd955c9a6711c40228db8826b11c402282f32fee04d46e582f91b72376a09ac2f32fee11c424b8d2d026a00dc67782f919e134b62fc85fb1a5904d609a82f32fee11c40238dc11ade370c13f8d330bce37326b7c67d0bf217ec69ecd07113504d63fb82f90a0204d2699c4552c2104d62fe85f92b5e147c23887250bf61c7432e889b25ea0a446eb8daf026a34ccbfd877e886f17e42fd8d9b08da124c24b95e319d600dc04580e301564ffc3ef87db038a1f9c06282f3086e5fdc6c682f91b1e34b637a92f4886f1fdc436851f008e369c22b8d3d1b3a5fec69694171a9e10dc6c8816d05061cba21bca2f1b4e115c21791b7086e153ca494d3d88ae011c398871d0af258342a38d912a3e362c13e962526d2353a213d4dd155104ae033812b084d181639287310ada4e74a508a9e89cf14fcb194427885e02dc26f86850cfa135c2fc8aa329fe2aa439d86990bf62a9433e86750f42243441286050c6a1b8a095c42f08a6019c70b812b09ce16c434284df0cea109c25546e38c6e1bdc55344279c2e16c4342842f0cfa02dc26f84d708a603a402386e31a7a225449b89330e621c7494097fb1af6109c272955d111e09bc397962502ea352c6b794cb06f235c269ecaa1153a16cc8fc8aa88dc71a14217867d016e135c49b8e171be634f437192fe9a7b587c70b44e78d0a19f405b84df09ae03a402385f90bf6359c69e923b1a9e2a8c55289371be65cac696810d02c638b423797ed0a3e505ca9987f904de18e443f8da709ce1b7432e4e2d9a5a16c4398871d0a8e36742918a9c9a7b03a4675808b257602aa4fdc28b064904ae22980e909ca222c3f3812b2b89153607f95ee825703a427281e3111e4acc3fb84df025638042d886850cea12ac0e285b10a9a03fc44a821e8a9b071405b89fb1b3a4f7469694cb022a58f40bb8379027a153c6c8851f02ea15fa095c1c50b621a1433a84ab1b46028607f8187043d019e70b80a100ce359c2a684971b3631c46cc812b1b4531c605b8e2a8a9b359c39285f90bfa1c7467592df036e5fec6cf8d930a7e2db4ad7878080cf028405b8e170cfa1a14033854d0a6a124c71684d72a2234f429f95292942386c6384e219c9a5fac7184d3d9c2e02dc2a68e2d1c42544434284930cfa135c9638e17092614d469e81b319fa33eca898d009a7b385c24985351a76350c69e9513896e35b2a88ce2d0a6a1c94398856ca58f33e40d98d389c5b124c715c67d0d0a17ec6954e219c2e15342498d79016e35dc25b8d770d0a385c249867d09ae14d46bd87250e6215b46c08d6d8aa231c22a6d7e70a9926d66738cfd03b637522a6c6850cea12ac2f395e30a3e17ec6b686230e62011c05b80450e3a151c2a6806f04de028c0868115136a35ec6748d771a96115401b80e302d237c62aa8582936b26d40db8ce719f233f40ed855508aa37524dac0471c3e33fc71a8d5b006e038c22a81db02d24bb4aaa454d8e62578c38e85470cea1a1425581070a3e22542fd8d6d0c460114505854d010e53d46f88e43036e339c67c8cfd0aaa26d26f8c0471af633a46bb8d4b08aa00dc07181690aaa35c41bc837f1ade35ac13d8582912b01143988083010201b403d8187112a578a6b6c6850cea13b42554067816e385c33e86850bf6125c0338d2b89b2188a033c0a100cd279e35d948e912b1d642a6c7310e3a109c2a3817f2b0a04ea033ce17092e019cbfd849f0bd104ae0f1951080cf385c6f8849713ce03fc0238e211c5a061c7158d771af234ac074845309ca35c4447888b112a20ac3f380672b7e55ba033c0390112003c8d380b5057a0b846b68d6b04f2153409580669c57078c9638e1f1c56544607495c50fe2542e44a957ea58f078c0da8d3b1a7203a422996072b8938b638e87250e6215b42a38e2d1a7a38d40da8d7a9c5b1a1433e80b709ae38b46bb8d791a5635f429195129c5b1a1433e80b709ae38b40da85a31a7215446374e2d83c6387c715961322be5712710c49f1c2d37c66c08df11a8606d424f8e3e9be3360471084971c5a114c07487250e62279cbfd849f0ada38dcb0380e91ece55ac0e2963d2a15279e24b8e310bf612c4311804701d212dc6bb849f1c3e06d46fc8d392ff6279caf1851f1c3a117c0bf80ff0bf217ec9638e231be237ac0ba8587115221fc27586dd0cba09bc14891e1007636d26f8c2972b0a55ca4f3d7fb0e4a1c74238842716da1e02050c0b71c2e19f434285fb014237c4a88849709b2188c70d87252a2248ec39885fb1c2e19f434280b7092e13643118577093e53fc02289e70bf6385c31194a12c3f166cbf64e099c7e387c2ab8d5a93cf19f434280b709b21c944f38c6f18ee16dc69f8e3f1c56356c0f488fd161e20140f994d50fda)) (q (ReplayFast.packedGroup 6 0x99c02e806101c2019c40380db0962132c0a48dcf1b9210342ab87e18fc2052a0a4c10d00ba05243a98061100a21f46fc814500ce103421984350aae528472384731a5920de2068432900f0244027803f242a201c086805d0291201e3a982f3012202d413385ff0bf24f3402f8807106e3714ae68db0906b20d40a447f7828a017403080670962132c7048e1f029610343f0c80510fa10ca3a9c0f11bcd18e62ab8c968c0b4ae43fa94410155019e70b961f00cd151e22991e080cf385c03387e125fd11b607d956484a71f3c95c824f835e56a2057ca2f1129019e05787310e3a385c561846d2bc6151c28f8067049e00dc07581bd035e38d46be8dfd02e6606cab88d1f1bda011c1298e4108c60a0c955425380ce02bc0de87310e3a385c561846d2bc6151c0d78d7d1bfa55c41068d2d1bb9093e05787310e3a385c561846d2bc6151c552806719fe06c46748cf52ae233cc3028d2d07fe33c2057c7310e3a385c561846d2bc6151c55280af049e094c589863923a6543231cce1708da019c6968cf1052e0ffc6794253954a2b0c70b846d015e34b4c0c8e3b0bf217ec280865d113609bc01b806714e205cc70b846d2bc6147c2fd825300964aac22a84ed0c4631c2129cdc107fe370a127c5052fe902be56185030e3a1c944f486391c761cc438e8e17158611b4af185470a3e2a9403387250bf602bc6818cf114ea118c02780b70a6a1e0455191d3072a532a057cdd100ce2a945388e3b02e617e470b8ac308da1cc438e95e30a8e147c02285fb0bfe00dc53b94f5246627ec44a87cf015e4ae415e80ab2ba60224046824f242a04dc08b8253300d093e2fc85ff00de013c12787f68c7338ec55285f90bf6538467b805100aa60a44a78949128235843a985550c7229e467c4cf78e621c7470b8ac308da578c2a387252e4e1e0253cd4e100ce38ec0b98e17158611b4398871d2bc6151c28f8aa50bf600dc0758a7729ea48cc4fd88950f9e02bc95c82bd0156574c70a808d0fee606c67e4a7780ce03ac0b98e17008a04540bb8cf702ae02240e2950094eb1a1c33e832d064a17e42fd8d0319c633bc17c8a7514ee18dc2808a7896271404a734ac39626019a559cad1156616cc5614d1b8dc62ab2684cd7d035a34fa67ecd850bf635ec6b58d4b007609f402485830a9e15549198d7699ef0144c134ce788be1394957857e98e337ac1ff8dd8962708342f94aa59c2e019c10684970be52a8e6718cfd19ce33e4c0d855519d2071c21b4a7181e203ac67849fba87e38742318e22936b05cc0b28d588fef1fdca7c8d231a3a34446718d091a32118c0b9827d01d637c244ac04d009637223fbc03b006e33b23f7c0f31a351d4e71c953b1c451b8ebdd8752886f044c6ea40c987ae2fc2033c0671b52385c06486e3086e1c9433e86850e6217e42de94c70ada134c7128e311c76392425a8d6c8fc317e42fe85bd2b5d1b8e21b85e88c5b5fac72640c99c2e11b4af18731019210dc38e84930a8e125c692981b1c8634140db8d86884f17fc2fe804f0122109a064ce17019210de2f384368a6b132c31144378a6a5fecbf680450cfa1a1433a85fb0bfe17f425585892466134c692804f01224fd4213c0350e621ccc0fa81f1024d032670b80c925fe10dc2fc8471008a1c942fd871d0efe226cc058769126d032621392ff019210de2368d6e884f179c064412ba5321df2064c4b1008a1a1439887330cea17fc2fe80c92ff614d42558d25009e4fd404881f503e24f4a064c0c908e24bfa064d2432bc5019e70b85f90bfa019c064812b2b5e53f2095ce17025617ec25886231c3504d60b193fc8257385c2368134819317ec25886231b3212f46d1406780ce385c064812b1b3231c42fc8d9908ca531c398871d0926125c6758da327fe07a40e28d4f2ffe4da42a3412b9c2e04ac23695e3026b35bcaf2412b816e385c33e86850bf634ac05b867d0d0a17e426b8aa30d0a19f405b84d70bf217f470b812b2b5e04d421385bd1129109e70b84710bf217ec32e89370c6a1a14933955d295a4c042d88426826b02dc33e8687052a0a2c6ec8dc9064a0be4538412b816e19f43428e2b09ae388c33e85f90cea17ec31640a98fc202a2064c067016e385c33e86850bf219d42fd842f025610dc09a80c909ae38bc316caa50dc62a8a302c7250e3a1e02064c7310e3a11b424995e30fde05fc06493ff038a041c10f40c988da578c24b8493085e011c39287311a06115c0648cf101ce0a04302862d273a1fdc67297fb0ad91fde398871d02521fbe2f385468c5b11b4af1851f092e339c3f78ce502c618b23f7c49719ce5fec67e94f50aaa13b454f460581ce11b4af1851f092e0114674860519ce076cab587eb0fee200c699460599d2023c14080e708ae041c02380b700a2282c0bc80a3021a0454672953302da33cc8e3828f19de33b417c8221018a096c41b87ee8193125c681846d2bc6147c05b80450c0a33a404789fb0192017406187eb0fee200c6998ce700a2028c47d811519e605b467240c9892e33a44fd8457092611b4af1851f0cea17ec06482f3300a33bc30c82fd19ee26d40fb9683162526d6674842f136933ee2d18557101d26d667381130bce52844da4605885e1812064c46d2bc6147c24b80b7008a33a44fd808f01921fac3fb88031a66339c02880a3021a) (q (ReplayFast.packedGroup 6 0x147c3338905248e454c8c4920b13461c34387898f12560e944dc46678e7a5f021e2c315032a0f143434315935a0c543a0873d0d490c564bd83150abf47e44e943159372157c18a89c08abf06543a683618086011453b4315935a16cc9a18905248e20c49788595121a23344d889a5062a272ca448a752db2271218ac9ad0b66491c41892f1134a00fc02296e6832b2a8c0ca897a861b4a743db4195855206544d68a790e8220c403a8041007e010c03b8399062a0c3448b891f22d61f2c4e989a10d5a1d4c49582eb134604b419683d72756101c0d78e6a862b0c144e5430d855226b44188041007e007400f80430d6a274c4d087910e8e53fc356875312560bac1b089a3025a0f5c1aa8f8d246248243338315061a27143ad89b10c661cdc2af877e832b1ef42d88aa314f2257456189cb10621ad41548d89121a233434c89ad0e8200fc02180450d5e0bac4dc832d032a1b9c4d284df2dc92576182897a8f7b1ef4551897b14f22c4c34c8aa3135a1d04418803f0086011415486af095e1e6c17584ad09be2434196847f119a257435a86e692bb26b43a08831142a06544ae4b298d6a1b92589c9d3154a2b0e551897a954b1ab4bbd4aa394f2268449589ad0082010cbef4a79808601144e0874914ef1a9c30a4a758d6a486a538c6a100d127c63b2864b0ef527a6af98784935b21cc4d6497d8e964dfa4b5c6b50d2a523a11ac2352ed525764f8830512f924062fa92bc912b078c0ed8fc090f33bf40ef8eda90e716f44b54831a64a276a3fbc73d0d2a4d6a3f7c20f12b91f8635782ea8f5b398c7ad81af1e991a964e086a513a51d4e1e186868e9f0efc96c472b8d4e1d24b6d46a58e9e1a92343c2a90d5a54b231fc053009e1a34340832a883f574c25b92ba802f180c00b841e8c4f0a2c23586270cb915ce0cf835f28e50b1e07e8467099655242234237846e500c163443587ba0f545c94427a4b64d1c22542678f221e541e542398a6214f439b41958b9618fa064c0c9224612dc88e40c9897a12e488d40579ac6099c06480570bce543202bc0c904ce179421a8267030a03240ca803f00ce106c39886870cea1c742f3854300ae547c09e8b6d05d2008c149919880af099c0648195086a179c02b94a1030a00fc07091bd084e15cc16d82388ae700fc392871d0ae6201c3bd457380ce106c38e87310a861c942b986870cea0ba4147919929de27fa21ac195019203848d380212abe099c01f84fd11f608e669280e71bcd03261338195007e038439985f90bfe1c74064854b047206143a984350e564f34149967f237a4a8c8fa83cd23611d4e01f842723791cae13381950192152c11c81850e6617e42ff8435279a0a4c16d91b08a97019c20d84218d0a19d425242398472099a1c4c067083653ba064c267019219d434280670836129411cc7250e3a6052064c267032a1a1c39980c93042024c08b9571076a06aa064c26702fe0654392867d0d0a1cc42fd85fd019208e443a83890a9613642b8844d2942108469280e91c51152e033841b0d0a19d49fd84a4886b54ac68a80e91bb5108628f806101c2087c0e284368713342c0748d788193099c0ca805d00c2019c20d87250cfa1a1439886750bf617f408684a50a9a07142f180c909b215c422694a102962014404887d115616140338e1d084238a2064c2670cea1a14033841b01c2065401484a50d0e547c1c491ad0bc61c94398854d0ae2071401f802311f6043402e806120ba52840a580c9100a202443e88ab0b0a3874210d5d91c6d0e262de8b6c84cf00646d4425b8ef2537a11cc03f0bfe17f49b7419580320654033841b0d0a19d425685e51b510656033841b30110326343873303f207c41de8d7917d62a1c0c88c1080af179ca7a9698803303ac00c875301ca338c1338cef2a4e201c681805719f2186403385f90bf633d4bf48ced0c06309a00cc75301e600643f78d0f1bf500660728019019234640338753100e348c2ff85f9279a344430185fb29c2344c30c8c268293017403087e0819300644fd867d2ced006600c8057899627ea00cc753003257ec24d8067009e37cc398923b007e024490a810d04ce201c2ff85f9279a1c942fd857700ae12c47018149019234a46a18d2f1a6234e430186190aae32c20a4cd5b1c7e074c3fb40c980ba01840338527037604c43f987f910f221cc210806708361cac21a8dc680af1cc433a87532bf61c743d680670836013c6f9854b0e6617fc2fc93cd0712024413380e101b6582419e80571b8a03246a28e41032a53da064c0670c3234e46da8e1f0a4e08e202bc5ff0ea617e49e6803f00ce106c2fd8057019236dc10b8ab2819317eca6c8ab31c81015e2fc85fb184d0066027803f012248543a98267100e17fc2fc93cd00ae038439287330bf6052427691d901b60bcc1898901112a27ec00c89e92bfe36b46da8db3082a18640644019821a019c2fd8d4b1aa2354c6ab8d610442103412d8bf1003220c24fdc5fb0bfa2ca24f4c895012213b43a991d9009e00fc90a81552d3202448ec872501c2036caff841500ce180c13385f90bf6343c7008dc51bf24a5430c8cc4912b1d4c4038e4c832b17fc2fc93cd1b762344701401980ce00f42fc85fb0442180c00c81951989201e23a8d2c829305240e381d31b0105263a98091009e00fc90a80b5021a) (ReplayFast.packedGroup 6 0x4bf40f381d51f8928de25c81e909ca457cace457587a615d22a3c04d0a8d13763c684dc8c0b03ac302401784fa005a518c183285928ae07598248d7f171435f4271807609c2513c73d27bd23e63af88f894471e3493c436b8e7e0daa510c73d26b5286eb5d965493731a4c4dc4a158d3658d2298c72d0a6128063ca934c90c31b0c43044f188fe13c24fbc6d9292d04be0b1812e81b303f406c483788a220da309c3570c250106234804093db038cb1049e18e9a4d4a4edc74d26450e0e3a68382939301247f746f383e21bca4e2c18103061e0a1efc3df2d450e163a6838493831a84bb149b98d6649ba4d6c6cb2bf9138e35b84e293471e34b5c49a18d2e52024cfd6af2169266e02995389333103ca0e49978b724c824c7d4bd254a20a24c5c1ef26d104be087812e8a67183420885332b5d261e16b96088a8f03cc2a3498583d2058c087855710be54724c1c98320aa41b40f68f009307260c88b81d51e69260e0ec81d71e3525fe82683fb21a925ee3b3939692ef006c21585170a2a120c05884ac92d31d7cb1444d78ce619e426b495783aa079c7de40d789da4c9c26a80d7286d13bea4d91d109de1a8423f86cb0bfa17ec03395ad0836135cb7394af2a5e0cf4aaf46ef8036526c8e8829509de1b2c23f919f09a65bbc07d91b90e3a1cc4392859725a615c211bd49b23a20a5427786a10d9611fc9be84a50202106c033922b24a20d1a110c221046d0e1e3a68386860f1d342a088a6803f1a8434388ad0bf60f2491a94a5003e0c1c8e686ee928f006cad2492b8aae4a5a11cc183047250b2129c03704a5221e0e3814a90bf1fb443e80c3002210ca421c6930d2a30aa3e8c03701de1f4241fc13d006201f404282492c1e5a52414c1d704311fbe24b849b0a89036626580d88b0705a42c147bd8a261d9c41447a580361c9c3bd95f3052e4d2a319c01b0c421bd48a7457781aa1b641f389c8890f006c36c876d088618ccbad848704c648e498481550aed1d3e5288b1b0b722cba395c5d10bae2c8a127c0eb049d1c3e22c8461223d14c60c1853128591b9608395ee8d8f1d9c3a5913c8d3f3e140dc8eb28c9b00b401881aa8c271d341df83828abf13fc82a83f9208913fe1ff9776873b03f4a0f4361a79e4a849f843158d5e0abc05882ea85df05ec0cac8ef0e9a5df2095c1fd203501e60b4814a80ef217c93f87c9122216b4331879e80eb006c0439299052a1df2039c01b0212188409540698d3e194ca064045882656b2021c01b00a24b32020c565281e00c4224403f8e7a16cc4439658803f1a8436384ff0c9a1bda00ec17d0aca503cb8084cb02ba0474103401b832a262c00d801d0ec61c3c4bd401b8036007c1e989a2803f006c4d1872b053a0cbc2af801f120e270200fc01f120a24448c487cb073a100c1a9838d29e5007603489da8037157c3c4801f0e9a01a40ca807500e6010401f8043008a01dc03c8357230253cc1df838d3006006c4cf898712ae1a74197829d143616dc1b0929f0bea1cec3d0890d1222210446696b90f960b1416189f72dce28dc35c97dd0dc9006e00f874d0082010c8c083bf0036065400e8977135a5f6200ec01b003e1d34020804323020efc197897a80370b9c00f807300ea1d3402080432302087c0ca83bf3006007400d892b0fde06944c742e78ec65e7200fd1f9032a007c03b89ad0c260b9c31a831514620bbc51186370f4a28aa18ac2e70c6a06540398077135a0d3c021804505de1d3c18a898312ee25fc19997b8862b0b9c31a82ef032a01cc03b89ad069e010c0228315128e265a18ac2e70c6a0bbc4d0831506621ae414e873f0c26271401f8045285657d448689051086137c8f3918913da51349ae88ff12d227841f587c0862b1d3c173863505de06540398077135a0d3c4d091f900862884bec83cf20e50b9e4d689a105ce1ef43a78983107e0c523dec2e7134247e44c8874f130a20fc3de474f832a01cc03b89ad069e47e43a789b893235e6ca1542e7832a26b44e289a123f2266c4cc89910e7e1adca4a89770e9e0f2c17349d39e6e446417e90a48e1f1eec339870e93971a3425449c5a512184e03489ad146e47e451e8195133e2684a15890d119a572431a807300ee0d3c0218045138a184c51349c580d206544cf91f9147a50ac48688cd2b920ccc02180452f7126e61e59686936314442d649ada3f229c24d2c1b9035a39ea3d2c26520d51c3e0ca8073007e010c03b86830d921c3a356c7a50d5a0f1a4c7c041007e3a323a1c743270903260648f1f1e4212d478e495d87c20a948eb4947afb25ee2439c69307b61b0c937920f246120c60d990028f7b1cac5114753a5360862034d1f900d2274a372c6930082011437286031ee50bbe02180450c250b9e3578695007e010c02282e705de0cb425684a90b62137cafb972880d306544c5875300d21a541e289a28ea721cc3de80690dba1d3c3a9897a8f7b1ce439e873b06c228023a9c0690ea60cc414e86950d6a00fc02283db268657d4b7b8e33121a137c3ad89c5289a5a223a9c19513151d3e0ca8073007e010c03b86af055a1c3e1a782ea878b0f841e246a58f8e5f02034c06913951a1e36397d080d31a843cb8068878b0a94be143a58e7a172c9ad43158e562882182d22f0c8106561e289d3062a0c144e58315032a20c43a78947135a)))) (q (q (ReplayFast.packedGroup 6 0xd9c4164dd79e763ecc7db95471f6912de73884b71ca11f960fc93bc801b389c292800d002a1f926e8c453096a26126e7d26d097212d479442bf857e42ca6e6ced91f2a3e8425e8f791db23d547a2816722f520c64188ea29b930d5c5408dc90e523734aff83d314dd37361eb8a929b971d7c5434dc99b8e0f545234dc786ae2a026e2d069036a3d926e1c51126725dba6e0c483239136ee2f685e912a3061408389468b5314442e485a891770aa42fc86a90d1d215e150885686e71d341b94539822e4eda1b7c46f0ee61ddc1b787370a722542000c45901de1394447888d10e24ae400080aa917316ec45d88b910e2202c20e8011033136e622995929b6f044c22f982c862300e4a0842c9844a0c44029860d2122120c1644db5a8ba52626d9c555021e53223ebc7890fad25a61aa873f12d124c699f89051261225633588b48c2b072444a42298bf21854b61802f04524f926d8ceeb1fe6073c7d34dafa0a23e240d69010845b08b41344d9ba6c22c2a6ccc1b1035a3e7260ac75d0ebe30526c8c45f0b0d363e07d808697bf04945ef4d8d8d6a5cfa6c5cd8b1d9639a40da8e849b17362c81481bf1ea5362e0d981b71f393616a55820b040a03e40434d7b80a60a2c0434d799f4206b48364d6f82f65df26b6cd6d25c92f7e98d81aa89e713e427980868e831d043a28bde9adb1d9c2b78bb50ef6110c44d4d4baac2173c2eb8aa09a93171c2e58a9e909f3ac47c181b920951d0e3a1884f22c935163b3924a9a73154cc164d33a006408c370902e9a6307ac7d84bb58ece5bd43bd49df8cf619cc4ef42858eca0a12512c1912c590a163238284943f560cac281aa9423180c22e93da94130c643cc868e909b140499846ef8e9a0d5c1e095e889df1bbc277884c940f245c3e38716940b3e7c9e3914493fb16dc99e49eba9061c5a4f2c07b0731274631b9390876f0d7c0cf83b693870994144828b0ef926fe150916c936f0a4414b8386819f033c19d9738935b1aec35a8bb4935711c44a8c41108592516024954108aa4bb23f2c7e52b5524fe08981db033124e62fc87490e6d24ce36e948492631e7c3ce865f0e06498241ac6a92819004e13980130fd60304006800f106924a625c80c692470fac9aa4921840a4f9c10148cb8e2a0e7a44cc2a10d6a0cd4b84964c8e234a1c7e146c987a61c42312c191090316dc24046098e125f02240d6a124fe01dc4888d3888670a541438d4887bf18948d142ff8cc20a943c486950d720ccc3cf890d120a24448f388cd11be46243e595ed05fe5b74b7096a107be101c20180e9096609dcb554419866259aa11bc481083100164e889b7138600142198237143e254430485b7240908de21982370d7a226431a898d0d92232c3ae85cb2c56246c412860924c22512304c03b007a1a643044237807600f4a5488cb0eba1aec490894512661a6439d8e132f6a16c411b893092430f2401e80671a6649844f585c70a021b2ca4d91d1135a4c9c2788a090cb6164c67148cb807600f44aa8a250b6e384a44cc8991a6652a4512489980761d742e5962b1236209430387cd1289183e35d8e4a886710cc2db860f0b7a352a307c8990ca6183c6b78922913316dc6b68a048c1f1d246a8860f131a278c3588d6f13fa279450387611077171493044338e92254449086530c1e51e44f189551272165449f40058d2a226400288cb10762414698942b000e25146b58432924b09044bb8542886724948b88928800f16dc3cf4005938622643a586dd007a019c01c8007000a1e4c3b1938100b6226c2388f9123b655cc8764005800a34cc5124005800a18dc4df400791324c4c46488990c6a0014003805b0e96166c2de842b22de150c2a2851706f64cda002c6b30009016e3a5859b00b31d8c3bf4007a65e49345088d5f13e900164649153000e001402d80590eba58ac725970512961e1c219944b04b122664d5873d0b66351444c97289aef0a3c1cc4d7187ae482448b916b0f8e1e7438491729a4f0f4c6934d4b807a1a9c3aa842b1a9643aa6b7c5b71adb1cf46a2889712161c5a4e8d1f913a1286635191e31a5228626b5c335006e00ec1604d658f0659fc37f4d618d9a0cf46834d5b843608740434d599abe48648ac4d578d7610c42e891789aa75d04b0c4d518ca6555a6a5c037007a00e4215916f1d7a3e3c170837f296a00ac01797712365351628796ac8cdb1d7c3364d3f8b6e1e7c8f5976e9a731c1c3ce4d338d32241c6b28d31807600f4304c73b0c1106560bd81f7032934be3b084310d7a171423e851124e612fa00dc01b254534b600d94d49a57006cc054d29803644ca692c01b2b8d183e00d860e8eb3006c3ac4d2380364dea15ac01b0569347e00d9664884b006c2124d1d80364662505c01b1415346600d96029a2b006c94c4d138036579a310c01b0c41344600d94d89a17006ca364d038036461267ec01b27a933e600d930899ef006c9854cf580364642051c01b0145271e00d89c699e7006c95448fb803623ea678c01b22ed33be00d92388907006c241451580361452676c01b238d338e00d91b8806b006c01a40878036021a662c6c311f132c6394877e98e301b410f42bf9d660afc83d4b1b8d925b52589c7312e96019a561c7932e152a8e2c885e894f31cc4393872d0e3e51ea53bc21b258529c6bd197c0947b) (ReplayFast.packedGroup 6 0x4b22294c203149a14a2299c59b1e223bdc2994f118ec61e4c0be815b0062048408f90629def4c3c33e93710ec61e4c1d583cb0e8e3c4432690b12cd914ce98794370a6617041e54533a5124c3c2cd8ef5040650dc20d867d0d0619cc9b887930af20e9c8fc8529079e3ecc175853328153bd62f185e7286d3b8677b8ef51dc2213a858c1251272592cb4650afad924c1a854c3eb1eed429622e845722413de60b88f789e5712f479550918b424c943b1909101f640ba84fcfb103a640b273ece7d035e06b47305091a61e19f43b1879328be080a817c5a10b3e40ba847d02b1f3e06cc7664f1187621e4c5ef46138eae51d43094ef39e2241326f9c1831be53a2e01187790eee3bca71ecf871c123a2c3708e3ca1171dd4b2d5063927259b2827c3fb21713c760dc8ea29de704947f88e209c7b38f48314eb59d6a413a387c70f2b763c74779506b882214726e2cf4d036a3fd2526d06b1b8a3e7c0d88f5492b73764294ca5914a229345278a4b0e7a256c28785b30a51421652c8a51149a1fdc525422b84560992821c1ad20193f5635782d30d1d3a360b1816d1fa926964d28e8c9f6f410c8674fb39f0e34cc7d981ad1f6d41ce81e83fb215541be28e893890f33b7c1ff88789cf306e41b38e78a0d737140d681bb205537166e28ffca0c306cc759505b8d5e0bb2822c1b91d0d410e8468619218540fe3709118a0731abc15582ea9c6b19ccba74a2b9c6a28aa499c93314b940de863909f21ba3fa4796801381ce004a818c10123e601bc03a502f80ea01bc1a74ff3862649c27f8c10100e93e8e016978c9da33a8c76886e11d893e667ba8fa30dc23e627f5d13f21961b848a54fcba1963dd429390bc9bb321e46ec8ef1039e3ec27e3d265033137660e48dd89f8703ec03a4fbda9ae3882481d7e112053ede7ba86e11f4534eea8d8d3a9f6b418c7cc81ad2045240e48190689f6734cc7c381ad1f313e9e1dc83cc9f233dd40d690029f0f41bc81e4f71a052071c7f54f4d837606c47a64ee5834a33bc7724eb59d6a06e47c34ea1a06e3a847b84f8fa1a60ffc8574e03a276469c0148e028027059c0094ea183723a827c4c1fd2ac5272e33d89ca9e735fb42104e5f82b6082a701ce03040508b68d1822d070d269679c89a5035e397a7bbc3cf249229bc9ac8a47066642c481b81d31f953dce15c80da9bd719d434284ac876f52e41db8dea9ea30ccc5374f4ba84e13627a4c1832811385e0248e169e3b1c3c78e95ba9d4b11bc20885809ccf3ddc0dc8ea485bb0ff486b42cb85ba0b2a481c9031ea206bc7334f39934a3d2273ece7d03723d2a522ca451485339696f8ceb301a33940d68ce8847308e41ba8f389ed30a546c74e7385b60b841e58299245209b2529ce7303723d0a30ac87912061852522ca5914aa2914529863713213d961998a429ebf02c405995dc9eb32bec31b8af89e8f0a1c11648e591ca5b341e54df39be655ea74dcf69206206e474d42df859a0b7c3474eaf8126045c0d54e918ce65c52731ce911d5e06ec0de8e629d233a448218f5a9cf70fac1044e399c7239ea7a0c79302fa517a171c46908950b3e16782e29e73060c9814f378d5e12aa794c10b2b053c86acb82089e3f17d42fb8cd6991b2bbc1eb8b0085cb1ad464642d185ca0b4278ec45d08ae446a786c17d2b2d3c168308efb097a416a023c04d0096011c7824efd85aa0d22779d12d08a24492775d03f04f640c270bc04d1c2d39ee73d8f3b02ce3d62774c039007600dc72e482189aa11a44104ee581321362589c71d1625233e2fe88ce9dbb03cc02481652b9656e270ac0f7012238549fa4ebd80923af256dc33315b5208636a84d9090b135424284488e1f03cc10c882110461cbc2a3870e9d9701247654e3581e238d2515ca2b1c693b6e0e381d103a6404a71cc16b1c713b5608891dc9c4f114c1384a2b81ea389a005c1d3145500260058009007a1cbc3ef80ab00224912004c7df00113b4e20793b89d9701340258fc69d7b012c0238edc9d1f014c14380869d1740f478781cf1f9d28f651e8f1b20aa073c7f14e898072549273dc16d02d6058c7db4d8f809e363a738c0e11c56013c043424fa006093c7514e5b80a6021a72ace512286115c8974e5188c2114c89c4cfb83be33ea726c28d05260e02721ccef231538ae7158e4d1c8539067208efa9c9b03bc0748e549c873a540718efa9c5703ac07980e51cad16ee2d185ba8c2b18547154e4192ae413a71ecf2d039e3fa271cc17102ca3cf271bc04f01ee021a6d8c6151b6138d681c8ef31e191bae1468293070d1ba6375865f0dd138ce8618f752196400c7e7958d219938be33b92b69c5b3d7c7a081cf1da938ae7698f47039e3ce2713c0e71df5387e02a8465010d387608981df2a0d385e0238ee2829b043c0a64e15abfe036a709c17b2b2d38267f881cf1e6d25e619a833312f1380e0be815a9c0307f48ae4dfd8d425dca685c4831a1537ee354874922f937e61f08b809be70dd411c4df19be237cc1408273211d37ce6f8908504ee42a26f8c275050609fc8454ded861e0a1c1324deba6c600d236dc6db0d1d1eb601994b485f338f43d6401385f2004a6edc1af035a39aa30ac8790c2a37660e381cd1dc9261625e898490f3376430a88789bb33ba47d281e91ff520b67458e5b1cda3a3c744816304ea)) (q (ReplayFast.packedGroup 6 0x24c84549b78006039c3b19371261e19f41b092890bc21f6c04985b11c2a4d1c1718e1707a24c940028a05136e2c5c57182ff06662c0c1d590b2940b1d8c3c987472cb526de001928906c217849a382e30ec6385446747dba512000c3b18e15130a37649a382e3264a039c3ed8a55149e292c521843106663c2c86084b9217d1f6e94480030ec638544c2934705c64c940738dd90fb62b8c19988799f2240f23edcdcf1f691d3e3a785b50b6e2c7a3e0ca4d1bb242145278a4b0b8a29421b0c003130a1f04987867d0ec64dc40738793012606949a8836102491f0600189850bde4a242cd849709be4c3c339977b268e0b8c3b18e15264a039c2bc87db0ef229343e088791ec91f6e52687db0f82346c559895b066634bc5394985800603fc0c380e7043d233e6e797d524d920b63b19325261e40bc34187210776470a3e0cfcb1c651ab68818f17209a3e147ef910121e64294072898487030f341e582e1070d039e073943900064d1c36e928905c6378c10186ad2bf60404b13834f05260a5413780050702378c3e0849b1056262453d482b905643fa3e0ce391c2e395487b872f9b9e3adc07980e91e011ab6073943900064a246f182030e5e4c3c33e87630f261dd409286ad00051cbe001872f251211cc8fc85a10206039ca1c8de304064dc41f587c11c051f6e3ed8f9e90573e140dd904c8fb7452c83490cb1e663fb48a49135214a03c44c247c18006024c987867d0ec64d1c3c981ab005e0494ac2874d0eee39cc983472f8006039ca1c92891bc6080c049930f0cfa4dc41f587630f2620b4987800301ce50e49448de30406024c33e937107d61d8c3c9859f0b4206ac74581250e9a42ba1b0c777260d039e2f1859b00061f0407f9439268e15e436e876326e24a248fc81f305c6179c073902f06920d3c149829505b61d341378e550fb643dc6e7872f12b63b640da8ef081cf4d1c00193710b364a242f3930f2cde0b8c0f983eb23f21d8c3e081c50f260d8407347bf92b631ac2da8c8086c3061c07f846f1af61dd43bc90371b9e26a4aae826f0522195c4d5966d005a233ca028363057a0d844ad87bf1eea03d46e647bf836a3ec4415900481cf4dc49a3928905c607cc8fc859b00061f047f58f990f7e256c6e780e692b72a7455485b31541039e72a8f2d225e3fa48a090c701ce2612499c0e901ea3c3a397cdcf01d2373401c8e171b9a13944478e8d0e5d20b63a3968c9057043cad1436186c2432a3edca05227e3ccc7f69149226a395407489848f8350e40fc958f1bc50d86850902b1e663fb41b090808f7f3e647f581b51a651ab6049937107d606aa34fc5bd0bdd1856bf096ea8a53382477f44b79f8a41b40f48f0088230eac98343ef879e4c1a1cfc3cd260d0dbe07680ef218d037e06f87be85331a7c8264249a54e376c8228f54847b1ab41e5410b87d65e7406fc7c10e524e6a001c7930ec64c3c341867d0b3614a43a6800301be470c4ed835707760494835861481bf14a406f83950ef20624987874d00060d8c33e8683264a4a249b887630f261b740e283eb1dea1854237823d06920924249810a849319f47388f871f32530c6998bdf024a3ca40d5423da966092c1b7410b9cc624ca06fc003261e14a43a683810dba1d8c3be934708ee0a4432e860d0c29000e36e9289261e166c3b1867d0a5218542378ef5264a4d1c0018349047a16848fc83cd13b60d5c208851d2cda00bc011802904da037c1248d1d02165612124c9b7072a092414c423d80064dc41f580ada3f20f32001c6dd25124c3c2cd876326e219f4294874d1e8218542378ef506c61a0c3399347264a0b8c1e88793057a0efc4ad832d1dfa46841f7902f038a4244070850301f6062c09281ab0c9a0224b3685810c0242c431a877906a6000c6e3839f10ba233454186e9000638e47658ee90fb6086440f92b90fea02b427084b72b7604bc730827b1cb9000e0018e9b105a399c13d823d10561f7c0568ec4905b3bec7758f051d2a5674950823c800738e43ed8dcf105a375c0dc8ecf1d3e3b04754827508a6155c0014dd79eda3dbc7138f94905b39dc0dc8f448fb738e441680ad0fbe1f6c4158dd71b9e0ca47804db9896a36e24adc74d05d60ddc122824b0cba1df2294c5290b361b7498786150d0619cc99287630692256ca59828d069e418caa94db1991611f46664ae98d2a57dcbe0495ba51214a49b8859b0dba4c3c30a9325275247e41e583eb1fe615ec9a396c91dfa3c4420d8ef505c615e44ad92a71bb6376473e8f55037239e47428e811ca612f45744bdf83fe4c12294c7631b62470c9878bdf0d0619cc29482ed1dea4c949b881ff05f224ca6d8cbdf261e1a0c339852905da1eac9448ef5264a4dc41f58db1260a0be26d8d0a926e12f7e770930f0d0619cc29482ed0f56166c94486151e22106c77a93250af22f7c6d881a712b52f7e788930f0cfa1d8c3c982030c9a59b43a48bdf21613b8698786830ce614a417687ab26e2166c30a8f111dea4c941f58f771b633a847708ada8a534c3c2cd86150a524c9494493711b6247e41e54db18ec61e4c1d383eb01be00b4014906f2cd9185634086731c6a14ce2f084a88a534a24987859b1dea19cc9b893250af2106c788853309265decb6485290c2a3d446d845338b363c449878ef50a663bdc6ec50638c1a) (q (ReplayFast.packedGroup 6 0x4e3458e4d2f9a5e2b823d6c08501023bda114c7ad045110d621a8f049def33b4a0c46fb9e0e3bdc37d4f078d96136437d864b09093b064088ec09e0b3c6480981db1fc13c0621a8c8c9dff11c46bd4efd82d205bc0ba8f3c9df7036401695c29ddf3bbc0e597449ddf404c0ea8eee9023204476d8faf03b23eaa77cc1df03ca3eea0f0cffd1e02078482a493faf8e42ca408c1cb038e3f8228ac93f102255aa0e8d11703a23fba211c515084600d277bc46b09a93bae0878dd49da33b4487c4ee9a54a3d9a770c64f0eca10ec9964ed9837a4132768d0e90a42148c7be4ec3a28a3fb42aa91349d833fec0ee8fc08e0311f43804ea59d4a29ba45dc6d91175089e3478097044d08ae144822a864b19ec1924ea98d6a5c7c2d74ea587b60f6452d48f586aa23d272ec6b52e410e5e1cb8e5c942309f4508437d855600d211fc23f06f93a7e39d948e915f22bcb9e4d819f1643641b3907c839336046d181c91a413a6e8098f8b03663ae274ccfa11d9e06e48364a5394a63efa74bd02d1d9e06cc7d04505816614147334e9587b64554b82499f933e3d8c74b81b31ff539a67618f97036640824cfc99f1ea606bc734499f837206b474242dd933e0b748204619a26e453430c90a285bb267c16e90a69c47445c1fc90e088bb1334a1b445180ce11742288e229ccf1a847334e8d809e015426a4e8b867e0d040434e81879a39f61a18345010d39e61f597689ce716e49e04e7184120eac101489f8f161d7444f92749cdb0f4cbac4e67a89a1bf2730cd890d32288c4864e5d872a021a729d2230f3a24149239153132538f61c383ce9c670f6c1e98a9a9c4f48041854e17809e3f0a18bc31724e1385634a91969c1f1a54afb94709c13078c77c4e03a2ea0bdc17d8f069be307ac0f68ee69bb73e3475d81b3202920c64188f749baf375c6ed81dd03c23b9a6edcef103ce3ec26ebcf1b1fc6076c80a498f811e263a6cbc45904e113fe27f8d969b9f3c747ba4da599de5a3a6cbd04f215535a640e881f0ffe4ae4abe814a910f044c4434d41a59613523edcd411b4a35a40f28d96896f12dc3ed978890530394414498f81e6263a538c6b514e1107e229841e9b9b060496e426da6ae09b2297c52f1d49371e143921c9b8b1e34b6b4da78b9a5cba494c0e91251106634b8418910f0594443472b8b961caa302c1b90c0936660b1944e829b058c0a64ca58d965d7a298c7270a611c3e3b38ca48b07195c38743e38092160a039c47300e506361f1818c84a703ac129441f81de107a689c7951a2535ce85c900303ca43326a0cd41039a07646ba4d419c1a072c6c148c59a8223146d04d4997e218dc62e4d33a07e443a67fc1b1035e33fa58fcb1f034d34be1e98aee886b0f6421a4a73812e29ca68dc2092cae047401a4d1181e203cc8624c6b8f3e1cf4b884c6789aa15941054ab39f422acc8704bdf8c9a111a2afc55f20e642e258fc79526ed2c0e73681bf1e7524fe047893e95670d9c8414a739faa469a525c47f2bb9290e8a094312199256e5218fea8f7f256c3df85b90b6e319a522d11721c20fe48664a439f3206fc7684a2b9456352455085d1157128ae5608ac90b8a2aaa502c41b00ce0c7c18c9674936f482c9078b28930b17f42fd86850cfa5e3a46ed7cd2abd0c8e339867b064523160dd81ad1afd0ce619d8339010d20d607480e31d8520b64168f5b1e9a3e02416cdc5209206b48044821904220b47fd81b51ec520b66cc81bb1ea520868148f9d035a419a3e0d5151b4508e621082390cee1a2425243599bfe06c46b9426da82609b41ac838289af11fc26b84a48e5f34446d3470f848e20d2356c6b5182a0e06a3486e686c30d847b881cd03a63eb21b0cff91f7e077c833422184423ff47e281df20d90c2607e88dc8443427c0e381cd1fdd039e74c90691d9a06bc81540479e5644aa001d30f000619f43b187930b3628c2001d28901ce4d6400180e70d5a0d843b1930f0cfa3d043bb817d02b61e4ca318f89005e00a408f812112720c2424f83811bc61b742f0934705c609b4023870f020202d49e68349069e231415e826f04423954826872f20863de2387c0e70702000c6f1934705c605f4356836102b600bc1368047038a1d8c987867d1e821ddc3c994630612127c7c485e11f3228ac7c38fb31be200e40b5870e8d5b178c1844381a8724d621b0d31726b23c34b8743098612039c0be80030f261b743b19371264a4c3c0ad8f891c1e19f401780290242047c7a091df12721d2c3bb93cd1e2259bc2f394bb057a2934110d07b212a43547c2822120190c26073817d00061e4c3b1930f02b619cc33e80310242047ca2e977b12721d2c3bb966d2cde179c9ac82e707024c1a073c0030f82128c36e836109220c24707930f0cfa1d8c9a3849b01ce54c441082e3093e26143c9882d140a1ab2416c0030dba0d84073882c8e5f1cbc7da4309a62e0c24af847db83ae074c77347c180060d844c292890f821f6cafd87631c2a3bca3edd2890ec638546ec47c180060d843e095fb0dba1f6c23985a1261e19ccbbd93250ec604044c280e7268e0d3c8188e4d0e9220ac52247c180064a242cd930f0ce65dec3b18e15130a039c3e0482da64a04041a482db10591f6e4c285ee86c34a2400187631c2a4c3c33e898501ce1e4c1b085e10fb6281471e89b6940b) (ReplayFast.packedGroup 6 0x5e143e4890f1b12317c1d1c65313190cf65f6850b0b6e5e1c5f342e585ca13a460d86cd180a5e143e483a31f460cf45a944e985ca309219fc59b0d9a1a842808d07109a538c19f8d5a85cb0b94271c5b7032258bc1eb807722a247ac46542e597fa30441eb973b123e1f2c2e8875f0d821b3442c8d7103625e9420340bd817a2fd405e8c371846064452082e518ee2e9423e886112b90b963af82e51ef21f2448e83d72e750b968c18b98817b030436e82e509c62e4c62d8c5318861b142db85c508fa5e1445987c91c9e49f44878d8918be13a4988868717e210c46af916726f212fc13b80bd0c85138e17284e3189a142e42b8c3a89c70b94bd384e317962fb2271cc3d171a171c1ed87cd23dd0b9617284e3174e31e465782a50b6e06441e986610e22398464c9479196d138e6028c250b6e06442e291952d4a2e2a270cc8728f231b2172c2e517f630440c885cb2e190b963af82e50d82224c6fc84e113d6301a270c74b0b3627c45c085d10ebe0f848c18c1f25b6281a172c3d71f5e2ff2065c8ad04c249644f885a1138e33c474580cb1e210a9e1ed91168497217473640c184960a9c5fa8c33287207149a39371000a0f4460c82e51846030460142e5991636c46668bb70a2206442e29398854f092c1538beb28724d1c00282e5098b32ac3128ba285cb2dfc60889b31f310a9e1538bf30d2a2f9c69f8bec854f092c0e29439054e0b946108b870b6e06442e291952d490b9663f8625172d0a9e9a3800500060b9415384c50182301c5c089bb1f390b969a380052702016c31a82e5098a357c06088d3137a1f1c7b68dba898b1a5469f8c1e85cb269c5bd8f9917f90a9e5fc85b9134e0bfc5bd424b84960a9c1728cc11986314c63c8cbd0d2a32bc2db819108fa00fc64c874b0b361a5423e803f193251c44868905104a491c2d6850b0e0e16f42a1841b085651ac65b42e5854e092c1728c77197e32ec5208c5124ea32b423e81911236245c4129221144a5adc2d785b1192e142c383874b0b36150c20d842b28d632d2172c2a704960b946278c3b189a1a5491342e5982e0b94271875d0aba138442b84c51929157634a875d0bee157442b962f07ae26fc96d87d716c6329c8b88bd08abb2d6463744e39952215c63944e198ca13161eb89ea854f092c0e287451076337c6498a3b18c6338466a80c188621af43b085f70a22171423e8f79116622c4727927d250a131425f84e31abe15642ae86df09c218f4b128a231b8a1fac15380c090771d14125883b1922337421886bd0ec228d451c8cd30a2216dc2e2847d2f0a1afc6e188b311621f24727927d250a243c25f8d5f22ce15746c4846101d209dc0b493da90771a5441d8c04916b43c487785531fb11d164b48745191e1b046308cd12e3e3de23a2c24b12d20b943a28c4118b211f45f88d59250618d46a485b52626312a3a2c2e514821d7c3d8891b122e247c420927d0f9645ac910875f07ae22d4b1d8ccd19022dac6ac91fb0c6a33249899367193e1d145ed4969849625a45f886bb18ae245c9108c012f0a2fb2600cc57187a171c3e64bcb8b6e5f4a4b4c24b0ebe25a460086c118422d662db8d7092d31d7c1728695112625a42e8948f0e7a1cec6038a07983e3074a3b8d5892d31d7c4b487bf1ae125a64498c7d07ae25a44df92db17962d648b88c7a8497092c60d8c1917f6304442bc5b71ca5092e1258c37180a30d434a883b9a7e3092125c24b17ea290441d8c8f19a219ac7bc483b94821d7c35a87b1122e488445a8c228497092c41d88570d6a315c61c891724421f1cbc287171889215e61f8c49140e456241dc83b0d6a315c48b87c710ad315e7259159187920ee61f883b18ad215e48394710b6e222462a424b9b1a3ecc3af83d71f5e092c64e8c7f0d8227aa125c6950d6a4cec42b873d0e762d841258c9a9f670f5c3af8faf1f66456448b87c71f69092e12597da9f6b241c4448c1c9f6731fc34a86b52f6a1cec4448c7a9f5f1d7c2db81910b8e464a6c6cd8d12d22f027bcc5c51ef125de3578976987330e42ca8c3c9b1b1d7c2db81911126171c8b08d8c9f4b17d47304fa3984a301461685b72da25e12623c73d0e76311a41dc75f0d8220ea7cfd6e724663292465c8cb2d353e562db85110b8a3e5497747558d4e1d527cec5b905fd3e662db82ff87a60bfa19ec33d2b353e5e36896689f2b1f24a144f9188fa47c4bb7475588561d54a5a4f8981d2581c7b34f87a1fa3f7c2a991009f03118475b47458a1a1d127bec5a7036216ba7bcc1912cf13c7612a916691eb4ccc48247d98a1a1f623ebc73f0fad224e0c88f1c8e8b1d1447a464388c2190c44984ea9a1334246cf4d359a6a364a7bbc6cd067a590a7b8cf85208641327b7d2e720793db62d894709ecb0984a2b47b787ae53a43db4f63872e0f3a7adc7c9121e51c276cceb31db243fa680cda31a8606e468048ef91de080a6bccd79205937be1ff8dee9ea71de49754f4d82020b5cc074f41a01a413482181b11f0a14dc87f4f219e42081a79ed18711693cee2ab90f29e5b00ccacc4f2b9e32436485b8fe10026425a33cc6790d021bda794c67f0d12136278ec5b72e413c46a66925c9a6734cc85c4f0b894629ca26bc4d71f46292a760cff503be3ee2408cec11022414a783cef91fee07ac7d24f05a9524c94a1e4ef7a8e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfc5b88349079e42ca1d1c1af16b90cfe520833f186611f42889159122e48847be886b17110cfe3df86af191e2e644f997371482150c64283db066621cc1868c8b071a1d94bcc42bb803e032cb9b97d31805032e00f80770576183c2ac80cb0b6e0d5ca398c7907ce273c5b383a31982062c23e869d007e3264509833e8747062c23e869d007e326435b9471066a2414707924709be16ac25c85bd1e6607c42f740cb86ae51cc0c583e7139e1d3400d85b709c25e143e4890f1b1218ec36683e707462d2c514869d019613a466b43a38d9a0e8a31dc5b707ce273c308d47111e22dca270c5b713ea27e45af850d192218443e4890f1b124ebc2704611936211ecbd0450d8d3a16dc19a88f1121a241448789111082233492388190f9626c4337866913420b1490d86e704fa029c2308eb7042a07040b6840a8577007c3078559180a18ec2868b670b6e20cc34e8ba7053a0cbc23e878d10820aec6e2936b196e184465e450d980a5e143e4890f0b6e14344788b408a1b3014bc287c9121e17142868b528c7701dc60283bf18361714880450d88fa16dc3c6869d263a143438388b325dd183e00f860f18362f1c7ca8c0484531d24114460f803e15661e2885717f5143698e870524a9007e00f8c2289570efc880401f803e3092120c5010d4212aa00fc0770482007c5fe85590e2e301a00fcbfd0d8218ec286891b122e23343e38907003e2d8c65393130c6a194c90d8caa803f2ff431d850d122e1f1c483891b119a007cb3385bd0b362e6c60e401f8ebe241c307801f140d18ee1df8757220214342e88917294e329a120cc2500ee2ff431e83d10a1a245c3e38241079e44042e88bd110922d8a120cc1117821b0439f84f10cca143448b87c726be16c4a159717120e301c31d82408c7b30445fe9159122e1f1c483863d079e52e438b864f17ae1d545e7464f922e1f1c4248b488c7b2f048ac89170f8e241c39f942b26be5c5c3cd85b10cca18f45c08d61184109061208d6128f22ea231ec3db180e18ee35791591236479c3608241255a281a31cc84928562da2274c5c50f1a1af4274462b87b649aa0d7c5112e6e2e6472583db053a0cbc48d8917123e210491087cb080e3df433182c5037a06bcb90460f8b4e48fc4ca8baa8b4f2cf45b48b4b28ee57222a1c74b0b3616f48b7842b1249090650b8cc7193a1d248b7842b0b3609044bb85428ab324148a9850da2b23042278c75f267503363698326817b17dc44f4077a3f202f494480bd2ce201dc0668c63017a2e4427882e518c113c606680bd00ee3144278850d17e20f6c62586c30ebe12c40e283332e0a246c8f388cd18b216d466292830cde198c18096e12dba18ec7c4450d87b6312c28686c30ebe1b44b3b80b718b216d42e387b91236245c8f392210b4e19bc172830106663182278cc5109e22fc492685bd18ba21cc3078c6089e331642e385110d861d7c2fd86d107b64a3448d891923ce4a1423f84ed0b7a13c4b3b9327016e10bc93d855916ae15e43578f370bd607e47068a7321c9033605e9289019918960db900689eb413475981af2019033605e96710199117636c87652d6a1172262c74d0989135ea94824888bb1b6477082611ab50f8675d9115037e3e32144d437095e48cc99340cd817a13b405e8077019a13d41f083f108ba0a242f4445d93de087474685e30b3e271c17284d701a607d40f88a4b24664c9c22e94050b0615740c8901120263eac80785b50c7115762ae8bac89af575c26b43e18bde0a262d883e0819b13b421d86d10eca5ad406686251ab61944aba82890f0510ee368843b0c9e18aa312c0cd043a1b443b296b50bc6271c32886252aea18ac4e1825708fe59dc06995dc819b17c436887652d6a16841f88f21019a271c32886252aea37b4144877d0e9a0f2c98346258eca194412f957489eb59c427a426184c21944b34460f994a48cc6fe44f58b7a4934276859b0e960b942f5862509ea2ef45db8ba5175a3cf430746258436087436887652cee4c9c1f881f503e210ec21f8d850ca21eb43c044f58aba13d466f96a519b6338442e88cd137113d615292e109e9157666a8cc919a221cc66644f5a5d2522a1f0cc19186e2e2461183e10322331203bc0bd251202f4172807685ff0bfc27b80d52c3a3a3453b86fb09ea3a2a17fc4f71d1a29dc2cd8a19139a34a46b242e58d9613c435084f71d1a29dca32949a80ef0b9461a82e517ee0b9405e807705fd13161cb877e85ff27644ee8c0f0b720bfcb388b8a80ef306c0e296711716147c4ec8076874305eca2f42e5817a0b945f99671098a1d7c1d0870927de2e1a1d0c9fd18410b9605e83a105ca2fac3af96710a16482c48d8917119a1f1cbe0873d0e7e311c5e48b8f2b9248fc31a936716a9142e1ed8b7887430b945f5850b122e1f1c1d0450b8d6a392c5f642e585ca138c60842e5ace20b921e2c75f0b6e171c2888930874351c448385b7249a315219ec4ed0d3d0b9634a83c5132a24148a986b50ebe0f5c90440c18b36490a03bc2a507a601dc6508cd30aea493466540778b6e14440c88077074102f606094a9018202f41728c37067a2fd2274c4310bee144497786bf1f2222cc05b829b24fa3c74195433d98460644520833d18ee1b0423e866b2f5e1eda19eca4111290b9636682e5067a316c6298c430b6e) (ReplayFast.packedGroup 6 0x12bc2418f5e8c7b532c3b385aa8b6b16d460385b7181916d62dc85b5184518ee5c485b7170118e60a983988c573fdc0da8f5c8c23158c70c4047808e12d425c8f248c1f595c190822f1a36340c68f84130db50c5618a903919f1180eb028f4a8b57492c0a0450b8a163ee22d3d51919d9169625c8f228b1b117c27292af30551576b138dc7045d12ae25590468ab3511467e81550355147600990d08a1b5514a63450b9e7e06e473740139e263f5c009909289e30bec78144e9a9da22749e394e52d4d13861eb850a89573dfc0dc8eac82a3163428987670ada06846894141913a05049e3815088bb52e4a22443fa1f615547ee4429a10e3c2220cc10b00ed0cee19d900c878b439c86a83f921650f0e03e89e4874705e4a2f434f82fe55ea19dd0611f09029e1e180a686070cb437442ff8c061902065c2e301950b9603b83eb2b1d0b2e3a4865508510b162a885571fb50aee2888ea8853747e400f426d84da172c2e38c7484db31fc2e88caa842f240c1d58e64814f4e1ca5c8cee803f006c944801e8037007c1728077003e006c10b826d06762dc415d829b000a2e241ed89ad182a30cc25892091236247c42091e7119a1f2c1818b510d2e3a0cbc08a750c561b9c14180a7042a3e0214dc26d06762dc41a486d10eca0a6c5c483db216e0b142e38c18853717ec3b289db04da0cec5b883490e9a1e543b286d10bf60a6a162c6c3195a33445b5875f2412239c48d42bb842e30da14dc4ed2cee4c9caaf81f903fe10fc34f89a523b61472136c9cf0eae59ec0d783e703e6157461b89ad182a59ec0c589cf07a21d5c904891b119a09b45d28bb9176e2ec4b9086930c6e16d4ba68b9f09be1a7a136cc192cf6062cb9185b509da1a7c606421780ee006c00f821704da13dc17f8d511d1a0e8cb22426d803e01dc1a7801f00ee1174136829b078a2dfa14dc4ab057509b625884e10b6e0f1414d42178036007c1728077069e085c61285b70c222e2c1a48bbb121a2d4c61a869d10820a7416280a7006e23346f290cd0b6e1e2425881c50d72383c20c88df09be11842d28a7709ca400c4459597117e3f3c2ef80490a19085e03b89cf077e1d5cb3d81af07a207f40ff826d000a3af410b8b8b19b20b2c61a421799a6085c5d743a3acf634b41d1433b87ce03548b4833b0aed0a6e60b83db0d860ccca388e0f121a24448f388cd0f960c0cae48403080e11844d7829a85772eac5d0899523fa0aea270c4e1182a48fc5a444e189d21b443b284e089d332ac5b4875f247d138636184ab0d2a138438b879b120e1c0c904923f12362d8446685a689c3243448288e722a61ed45b142bb8ebe482c15d445d939e1d5cb3d83d107ce062c0d78c15135a117490485b7122e5c843e38d8928e232ca22ec9cf07ce06bc4d683d10eae482448b87c7120e30720d7c5fb035d0e8e365922a869f0f9c06a91690aee273c19dd14f050e5e2c79042cb8b6e12c4a38890d122223343e583332dba5724201840708c20a6e0b8828308b9085e6678ccb120e48444dc41af8da248aa00dc01b003e06bc1728c32835f006c5e2801b1832007cb388077003e006c61b8217000a1ad436e84b11846171c4ea8b891fa60f6c435830d071e06ba10bcc3718321b442fd8c230b8e440491583ce835f1d7cb8289172442246c4668215042e14442e38f7d0cc61ab47c096e0808b167c68a401b803e0b9414d834f00360f1460b401b835e16dc00f80770f2a1ad41d1801b05660f9c06a91690aee1b64196899b050e235c99a83cf0596383c19d84df138e29dc26a857b008a1e0a1d1c3c50b6e0e8c5ba8bd30eba5dfca3843a3878a50ac482915309c106be00f80770bf61b440d784e90746305a0d7c6d10eca5ad40d744e9803e0f1403b8bbf0eca1b442fd942b121a2dfc1ed88e724562d1a1a7c29b18422f041a78c1089c33054b828b7e869f1cfc35a8695003e13c4b3884aa8537007cb38801f09d20b9414d84e1186a2f1c2db9471121a233434a8c31171626e44c883332dba30b431a84df1bf6160c919826b2c7e0d3c7db429bace20a6a274c01f00ee1b443b296b5035e007c27484f7294a22b432586a32c3a5edc37f44e9803e1b4420a8077245613861e78349177642ca14dcbdd175e334c60d942b120a454c14d44ab87b62e0222ec2171d6d0e8e1e282bb122e1f1c915863917b10aee3af9705170d06be2b983e701aa15dc22e8263035e081a14dc7b5184906be0d08d1b087e390a00fc07705ce007a065d28b0899007e0658c3700ee06bc065801f053630641ab94730316290428883a28537032c60c80cb003e290403b81af07ce0acc288829b05760ee40c583a38e02300a15dca41180611f42da875f0a221e348ac8919122e48842d7818b28e60d4c3578bc513ae3034480854318550a6e00f80cb2f0e300a0d7c0cb003e01dc15d8c37035e138414d433f8b3617a214dcc192e6e290419f41af94823064288875f035e11f41d18b71069212ac5dc8b3f0d2e45648598de5122e247c47092210f960a6c2d78f7d0316101c1e88fa6895714443af81af07462dc423e83db251a245c48f92210f963df420343a388fa273cb3d83d1031622ba0d7c1af09562d7219fd7d32e6e0e8c4e7967b07a2062c47c42bb819630dc0658c190196007c19f82bb09c316d4606850101810cfe00f80cb0576)) (q (ReplayFast.packedGroup 6 0x5bc07a86e91d1106e633e86750dfa1c9438e877b0de21dfa021d05d089e005c033841b1c7653bc7128d471b66358a00bc06708361a1433a80170372010c2f184ac8087010c0dc859b1e92005c033841b0d0a19d429985a683ab1dec6dd877e837306e439285f90bf61c743bd877f039f2874280889a837317a402187250e3a17c43bf81c9037219d438e85bf0f4d072638e87250efe1dec3989829039e15b20dcc5f10e3a1c943bf867d261e0722021c01700ce106c3428675095a005c392867d0cea010c2c885e30bc21eec2148985082a34040dc86f703aa09b20dcc043002e178c21487790372537a0eac1b91c41010e02180670836005c34286750bca12a20e7d05d1a5507263bd801b030a19f433a86df2379010e2f8801708521cc4033841b0f0a1c942fc86750bf61c743bd877f143a201c14b889b2526142464189fb00865284a7f87250e3a1dec3bf829703920e5c1c489fe839333d41e7407386ee0baa00bc06708361a14370859b0b42005c09e8029039201cc07f85e72bb901ce0e486e10b36168400b871d0e4a3d2431c93c70b3e1f0479c810300e60e5c0e78ddc83931c7439286e10b36005c7a495290bf617f42c8978d0cfa178c2f087bb130a10548fa801b27ea37643888b0f161a2c5c2ca8b10802f072437084210bfe0754a7f82bd0bf617f42c8978d247653e402b859f0b42019c01e87250cfa1c7498785ef003637dcb998d1d04de535c3be84510e5e28bc1478dbd002e236c3e782ff042a46da00bd1a510de005a210c1c90dc2019c20d85e7084117fe6848821039f166c2c88067083619f433a930f2ef6105400d872b24d21efa0e4c5fb0bfa1b842c8978d0b3e1684392867d0cea1c742f185e10f76261420a81c9247647d400d8df727ea1c447f8884b1f7a09b458a8da31a42073c6ae41c98e4a1b8433e87bb082a16442f089850bc617ec2fe978d0cea1c7469a91f500364fd469d87110bfe1bdc3be88d10c5a09b40e48b148bff1b8438e91f50bc634d43bc85fe8e23386c3958d208bff537c16d85fe8df736740b48d4e8bff1ccc2fc85ff2f7e38f2370c7250cfa1cc438e930f0ef61dfc14b86e101fe06148fc8ce30ada006c8de46e18be2126c37046f58cfa19d405a810111a20b6c01094e31ec51bc62fc85fb2a32226a374c27904e636b2370c7250cfa17e42fd871d0ef617cc3bf8475100e34f22d3c5a719d6367c0db8d668dbf5974335c6fd2fe919a6051821e85a31b646a9422785a2089a330c2d7290d18e6011806d027908261ac8d948027004c104860f89c22e2a0dccda91a8e06b40dc8d872bf634122d3ccff1afa06f4674457186f20b722acc3cd1f4e0d5ca398f7289b75144a1984da8a834eec6cc41e18dda1bc20eac0670836598c21041cb83c207540e58ef0893306cc7a24489913a15049814429aa42364a1dbceb51c5a255c72081b91cad0ea624c84890cd10cee7898fd703b6401a163c02b049906a6292887a82ab472c22340a385360b1c0d481850146536c38740a385361d9c16381a9030a0ea42c8821d062a01440aa81f703de07d4a6d80a313c61c84b66833a87530a6c16386e90c7a1d9c0d4818501fe164418a81f703de15eca6d976913c61c7c39087490ada5b34a6383cb07523b445f4866a8753179437f90b321ee440c80696f90dc258da18ac7670ade19442b88055176a1e9217bccf707790b3e6a286c70f7a11ac02142b5876e068401a420985ee10a20d4c1a9040f164414d41a985360b1c0d482930c7215bc02a85f10212119c04385ed0ca21d9c3bd85710dea14649d484990912132415a41a98bda170410385ed0be20a6c3b386fb059e07fc04c81fb0cc206a4a7a8559297208241e742cf840e17b42f8829b058e18f437d82f919ca099c1e583cf055a08240a9820129b60ef439089e28413013c3b386510ade15c44f18519062a1224a2382ce840f17b42e085ed0be20a6c163863d0ece1bec103820902aa054c0fe83c329b635dc2d3976913c64bfc38d871f0e4215b436f81a10a02126430783af053108262f685f10ece19442b781a90ae20824a7a89e30a32132424c848925f25b8a103c5ed0be20a6c163863d0df60be410388ef07960f3c14783a909320baa374cd450dd21b1a380cf8b0372414a37dc5f1093617b2374c15329b5152622f92b082a3067c0a885488dbf0f2c14c433b8796381c1a7833a8db7163c2b746c58d9a3a2c42542c7858e0f1414d43c787560f1a1e2c7670b224e22163c29b058e0f1402881530b2224243c182950c4211ac6ad97828d7f1c8465843c58d6e0a6a163c29b058e1d9c2c886b70efe07bc0fb87212d9a0f2c1e2466b9ef6401c0da90e28ccb43fc75981bf1f0916ae8068f85036a43fa163d307058e5b242af42c785364c1c1e582c70b225e0c2f6849b04910b1e1639505296216f42f642c7a99616ac394947329960b1c35f82028c9b126c14c45598c9a595cbde82090ade156426584670cd50b1ea65889d0cca4f1c0a08593058e15ba0ddcf75207a06ec86546bf8b12492c2b785f1058f1db416346bd9c0642e484682fd1e1d1ade2c892e48d5b19ec6d544f186ce42aa17bc2f709e1004e8688013215919ae3b684468cd31e54b654665a996541410146618ade015467e4655895e59bc46e96768ca31c6438f85708c9f03a425c8f668c83) (ReplayFast.packedGroup 6 0x1ccc61b400d801a0782244c00d091118460068610869f00341a743a3801a0e8a1d0c00d074122c60069302915f0034785423f801a08fa16fc00d05bd227e0068df2844f0034113489b801a2c7a44ac00d1da5224e006945e90f700346e04373801a0dca439c00d141121be0068db4859300341644195801a0652177c00d05dd21ae00695b490c30034500485d801a2b0a298c00d0a612166006897a909b0034518484b801a5df206ec00d01b920fe0069250813f003404f483b801a5bb2419c00d28b1208600689da812f003404b44c7801a131a185c00d0615206e0069566824b00340924807801a5602268c00d09a104fe006813e8faf0034abc456b801a15aa3e7c00d272d1f36006945c8f830034a2d47bd801a4ee23dcc00d28691ede00694628f6b0034a0547ad801a508a04ec00d01391e9e00691da8e6f00348ab4731801a4722347c00d0d1d1cbe00687368d830f9c2bb9169139e5fba1d4c5cd20d90be62f885b10a0613f4280849b05f20ea43d281a704921cc4358c7450c79184e34a974c87530be42f8850109fa140c27685bd0f4a003424d849309be16c439887450c7a3a6412482991ca6173c1d49351162a2c34358872f24050be62f8849b0a0213f428184ed0b7a16c430987a50dbe069c36083cb20160be431e85d28d831d142e986c08c27184c3d2c0a300361d163b384c48c27003424d849309be16c43098767098a18f4124829926560ea49a886b12406260c5908b370e5f1cf482c83fd15d1184e2e986130e5e2c8458c87f7166d1cbe39788b70f92206c48787448c271d341cb877f0f061d94309863325d51e3e0c7878e8f1b48349604789841e41b23c2c00d0f2a1d2c9718d6f1a891e0655e97e3153d1d5e2ca8a868eab10c46d34425801a1d9c34a86b528e2243448888cd0f962bdc051874d06ae276c3aa851b1702599c1f39473077e06845a48cf914ea0ac431a8c1f084a522460e475587b60cccae484030c6a0e3497d42f78e9a0d5c17b47538d4252923a2d47117c65aca2e4c5c90e5d1cce619801b15fe1ad4316818f1cba325c9c1918727d914163988505193a32ac596871723fa591a282caf70a0a1754608473181761c94a38890522a65c7457a4725831e1b82374c18f0dd11b0636087248e5f063c39746c19602063c3608905248e1cbeb6385a919311c969cf8b368e3b0f6c53745ff956a2ab454b86b50bfd19d633e867514b51c6e33d86830ded1c0657a85c715ed18b631687008e33334c2e48cc0831b063438187092e351c46b4e976e8ceb19d452785c714a10ad6a5c82b48e03330c2e48cd48dfb2c9c2e38b2e8df731bc2ea8b108df34bdc77246f58d062c6c1dc46f18d6a5e8ca3846e9800e47ac2d446e18b9e385236fc18f1b351b0634a80068d7300343ca89db26051a1654485c7150d19f633a8ac10b922b2233ac5cf0baa2ae2335d22914dd195600680fb1c4d18b62e797468bff1d7c6b845fd8f5e152a2fdc3d7150117e6a38890522a6372c90545c5a3ee2a1a2d3c3d72e622a622a5cef7120a454c646854a8a0b51c448291530a09152e35a854b241115b676081cd03a63ea21e9c81107a63c1c76d8faa8a971d7c57a454383b23c1a0e5c1cb0a86152c7048ff68a9707340eb8eec8a873bbc82945338e7a5bfa297d231151914263808eb88a0b0f749e844ad9f0a43f4826900d2a2e43b2228c6b50d822a9a214c3f71f4d0b3e16792e2884313b432a42bb8b8e0aea20ac6af0a850f8e7468da487a7073477c4389868a141202bc6b900ad0bfe38f852e84c31b4c130428f8ca235b212dc1730ea508ce040883e842b154c1f141d5807628420e7c1691289072638f87a4837303bc51b40678b8a370a000c1bf0001015e1e991ec803304242398d14802f07d49b4400d802e00342f3854b00ae005e00c982900aa014400b94a112810066006801900ce1c9438e81d48033179c00c4067801a179400cc54b00ae1c74392877f001a1c9438e877b039219f49878685001a34ac82e84d30031015e2f1800c80870614a6d400d9c0a0034033841b0d0a19d402b80430372060c6f594af05b6166cb4941b98086015c006806708361c9438e8b131e7237ac403877d0a0223420c0c76113cd010e00687250e3a166c021818104b600320c0cb6d0ef9010e006859b00ae164400b867d00864c3c12d80670cfa19d437c84ed145638fc7238d430a4e53aa057c10d02b5006600b801880af00342f08043801a19f400b87250b221eec4c2801994563922006c7250e3a1dfc00687250bf217ec38e81cf0ef50036392871d0efe019c20d86850cea12a400681810e4a1c743bd85f30032010c2de9692808700342f987250e3a1dec6e6981906c6547c0dc82bd0b7a54a402b82151b7a09c46e940198cfa19d4080866a801b003497f867d0bf219d42fd8233247600644c386fd0086226a00cc0af0e62019c20d87850e6646bc00c42339b52019c93b8e3a842b26d437d41b980ce116422d8e28801b019c71d845b002e019c71d8e311a8e003468240afa3f21c74392877f015e019c20d86850cea1bd42544019802e019c01e841b0bf238eca778da91b7a351c22d816f14fa24ec558801904664aaa057c71d0e4a1dfc3bd80170cfa17e433a85fb0dfa226c227905d015e06e41b1837906ee6064033841b1c7653bc7188de71a8e))) (q (q (ReplayFast.packedGroup 6 0xfb406d43b395ca0ccc59b43b1a6c22a6c36f8c5a873f3d4c37f430d8d96136207dc0fb0e31067e07d830d1649026e085859b0b22026c001819f0f2e007c5498a850eae2a220cfc10b0b22026c001859b26b216c434a819f15262c0460d86e91849067e0cf8c0715e61c94542419f8e7a0be4b948221120a062c8a986e1033d026e04d800d0216166c2c8879701760b9c00f838995ae2af455a859515890c362ea85c716590be657b859515e9067ebc88c1081f7173c2ea8caa8137003408585a10b3616443cb85b101f64d1c0cf801f0135067e006810b01f64d1c05d82f9017616442cd934726b216c41f9819f0bfa072e88b905503a63f8a07dc00d021616842cd85910f2e16c40e5801f0136000c547409b951e03ec1e88f21152617fc270873d01aa026cb9440fb81f62a3a0e5c4e9001a042c05d81cb05f30fcc2c893590b3616c40cf83dd0a95072e006810b0b2202ec2d881cb182a0be20e5c10b07e616449ac819f9602069c03340fb8bf22a4a04dc90522a615f2006c00d115a1a1c3258765021617842c8859f0b42529437f86a308663a2cbdb82652c3a3cb203ac3f5034e0f3487281cb20163e0c82581ad1491019e408854307a5003608585a10b3e166c1c48e7d001a3544b22400d821616842cf83891cfa3a2c07d85910f2e00340338f212ece026cacb83b880cf1e5c2cd86a10b220b8c8ce832d295216842cf85e10af2001436e85b126b249c41c29651061a263434186f52b0e4e9c90f96091c565134216860100d220bc84c882106ee1d6c03a806714de067c4e9430da9520f2432d86ed0eea1dbcc0887d7061a027c092c12503490c364cf82779d4a445a03acecb04ee2c0403a8e9884ef38e471585291dbe0edc23097fc80eb2bd42e88504801b042c2c882e30b42167c1c48e7d1d16467407d94a90b36178400283c90f2e0fdc0e2801f145600344c680750ee641b430c914d2146438472a914101e605c44a682772b75019e5648aab15a62b042188066833f0c341418643228101d63cb80750e9a0f3c88040759fe2385c03a88930efa51341e182031042067c835400d8eea0e7c1d883b3033e1ed420b800c873f1dbc7b4889304050e2608585a10b3617843cb97930712178437f85910ef252a41cf838525d50ea69d3889a873f007c51592ea870b174c1c286fa81f7042c2d0859b01f635441c4ca192c8903ee08594a90b42167c2cd85910bc21e5c35086c507e20dcc74083891e425d9c07d9765280d0e261f88f0121cd0dce35083c90dfe1ab4bc987790ede34a41cf80b307120bb417589ab06e60f2a1c2c5d30e56171c2e78b0e861b1b0c1ed830c861333bcbd480348453146c13183e283c31d9c67c882082f72dec5bf97071709042e2e0810a8283463c1c293b282170504a5485f102824d1c0f0810b0ec64dc40bd8a030b7a07f4a9484930a0613f426283cb095905ee2f88141261e1a0c339937103c250e49a384ab0ec605ec2d8810b25121e4c1848a6f0b7a124c28184fd093613141e5848920b608a41d482c503fa12b21d4cabf153e2ae454c8fa515750c26233842682f717c40a0934703c2042c94480770ed65da42de84fd09365bcc0fe84d6821750e41f58e790216563c8e281a110b639ec790817b2752157a0f0c1e109d205020f0c141295216c42f8814103c20c2426f934725aa29bc1d482210f261d8c944873309fa10fc48a817b121110fe223878d00623f9a1d4ca5914aa295c35983a88613069c0f085f102824d1c96a8309251210fc28391bf238a457422583ab096e0b14527443f8be205040f092d509364dc498784ab07563a4421f8a5715b642ca21fc5f102824c3c9b883ab093612ac74886730ec64a2496a8309268e169c041807b098a124c97b96c329a61e0c80d8ef2858b22d4162843e89d31d8c8e144ab82123c12124cc8f06662e620f0c5f103c205049928885261e1a0c9b894a90ec64d1c3c985bd0a0613f424d8f05098a12242558a030d620922255c7330bae12ac124448989d212243a480810cba2712255d3512a0a416c4278ea10a1612ac56d85531649175e2eb8dd88e6729e4a49815d02be1e0c49c94d28baf4d447008ef283c34a240a0c14103c22b1c2eb85f10036028c28184fd0e89175e0f08141158e1ccc0f081410be22cbc10784ed1902175c836473383c2050466a41e18be214040f046fb8e561bea282cb0d1ce62b8a212c885063e21ca0f0c1410be216c4282849b1512140c27e8745014618f42768c2504920a640f081a726a2260c2128b2c8d63047491b8fe72419169e0f09237096d14160a085f10b6216f42768505158a2ae45578ac915421a5439e915b22b114162d8801b0a0a2cc42e987888afb1ad46e587b10b4e482a17cc8f528e1078607e932a828307840a08ad90be216c417c854f092613b428184fd09362aa42e586b10af90be655f978709da2aa20a0c5f10a0207842f882f90b7a124c276850309fa126c549854f0ece1d140a0857d0c0b172c541457da0da451c7678fa1028e15f430288a4859f1b1c9718297059d0be60f085f10b6216f42768a2b0e66114417c97d30f011cce55b8ad70fee2aaa1d4c3331c1d0be654e8595153d07862f8850109fa140c27685bd05f21e9424d81e107521ccc3b3874502823a62399c5cf0b962c5a1d4cb391926083c1d441e18b62) (ReplayFast.packedGroup 6 0x24dc4ac8d591281004e022850100861dbc2f883c9000a0114a5480430ece1dbc03487710e5214043a991f901fe014c0098d2880d31a8423f86cb23a2025c16f94ba80274efc07f87c10a020e142f4849100d2577c0094069870a3ddc034807587ee2912029c00501fe31c2021c0530a0217c40218053008a196432d85010ea60f24277808a8087014ca548005008a140435083c900ea12443e0830d0be20e1407f8043034e577c6fb883f00d234a41fb81851489010e029850100ea52a41e485f1277e001407f87c109220c341c280450cb21d4c8fc91a900da061426286bf0086004e39b968105ea10a4b9283f7257e10d4009404387921f047bb80692e4a0fdc0218435033e3caa03ac50100a617a2034c6ed05bd014e00280450cb619642d087750b2252a428080532b6e3fc48e88385073d014e00280450cb619642d08e370a021da44d48055119d009e4b18a2112cd001628080c1008a196432d86530a021d4c8fc83c900d20014a548075004e356c27783f701160e1405f805304ed02fe0bf88752cba00c4ad78e6681171f54177817902ae2284484405387ee0f2427786590cb6194c1c280532b5e26ac019921f1d36067c021882106ae59ec3b897bf070d010eb6680430d7d014e9df83c909de0e143a9844b277a0fdc4e58e67020a23ec1a386bf00a6069c1da82d501163e2c7f09111220a360426d910881170e1446781472f6631b2029c3bd033e3a6a013c0450ca647e42808069295201d4013806d0ed21414ad78e6700a6006cb2e40538a0a18e402a804f145624f4029893680eb14042f84005a9521b34683834100d2011428085f1000a0c5428281791a510016022865313823584b2280690a0217c43668d0706820bcc32c865b0ea6001435091f907921b742258075003e0e1432a965d237a4efc0b0817f017e0f341e782b3107e08b4195848d075639a472c883501163a747538ebf1d0a3b1c73a8275039d022e04580c908be13ac447888b25661f9c2c38053018903267cd81b3204902fe87d82c51d6243d478a80e30a9101d65158a911526112c03a8d5b127a02fc4a040758caa3b3c89b9141083e3cd2034c0450ca62704280875323f20f242bc85910ede1dd42f1884d23823e7c006801f0bae0e141d4899e801b47e430f80450ca618d42808753152200340348941129e24dc4ac87151aad01a64a98941129e252449e89370e7610ca029c0c91dae1494898404580d25cd4280867900a6090408086a1094a1bdc3668075051a503402282a70686271cc118782854f588c2e8859b085a00b4a02428d82021982022c5012e6a1a8437b86cd0cf2014c120810100ea1d340228729094a0a3405a82db005a588c2e8859b0b0101163bd80450ef90a3603a85012e6a19e4029824102020e0c14989c70bd101d6b9a85010cf2014c12086a1094a01c40138075281a0cfc216407580da01bc0388f4c80d35cd4280867900a6090435084a50be616842cd859f00ea01bc013966d1e9a01a203ad7350a02014c2f985a10b3e39f433c82410d4212942cd8101138e0a34a06842d005a52ea029c0750f06014c03681850215014e03a87832e6a014c4f1874d0af5014eb9a80750a02174c1a285bd0b621a8437b86cd2936498c8fc80530bf2006c92940bf8b2a250a029d73500ea14042e983450f0616f435086f70d9a19e4a4d92630ea647e436e85f1237a007c0298e7d017e1e0c919844d2a9612a401882db05ae04f415392d70af50a9eb4b83f11cbd02fe165844f145629bc3c191bd057a0a4c2d88479093e0a9c05f80db03f2022418b8e33221a4e8475c4317939e4b44b6642a7b03e0a9c4e7857a854f28ac1538f1f15562b245678e61153502fe0e287830af659ec0cf83f11d7239fc9ff8f1880a7014c02a850880eb178c2cf85a10b2215e42de85b10a021a8437b86cd2e6a526c931875323f20c5c6f181011d1e17f42fc801b070a02fc73e96092d261bd403a40bf941e25c44ce89f3017e28b22fec5e30b220b8c04d86390a12006c1c28df71af10c5e2f1949b0a021d4c2c882e30b3e16f435086f70d9a5cd493191f9289a0c5c04d806f004e014c0358639085a0d1c03482d50bae14264a78a2b0c310c5e2f185910b7a16c428086a10dee1b34b9a949b24c647e42fc801b062e1424ac393691bb22bfa284d49b0a02498c2c891f90d421bdc36685b10b7a17e400d83850bc6175c4cf93512c9e14222fccabf14de2b645548ac727c60f6c33645d780360e1442745d3ae6a1a8437b86cd0be25f9499445d18f065f942f945a78b224bea2bec5230afd152e20c84ac88ef11dc04382972eb9150e3e687dc817f12c405f843124e23cbc1718f268a8316440014529821617b2285c453268220da283c54111f9141602892f28a073f9cb5e44fd8d221e1a270c32f2d3d0a963b3882084970a9436487050e12268c12544d78782028a256c4170035094e35a86970542226419a88f31342100c373840704f611840b882528957042c2f5448983e659ea223d16b0f8e1824736443f8ece1d2c289872e886717dc3b087d91abd109e190819f90ee183a07dc19f01f62cda20bc0a30dde01da144c4ed268e0a221f6d343066a49021f1c5bd09da11fc06b84d92c3a472c33f8683112a59ba1bec0a314dd0abe157837c87a705a408788fd0a46550a1dbc203040a)) (q (ReplayFast.packedGroup 6 0x3494a6384a123d203242a788fd026a20041b1880d03360e6c1e590b28193103ca63846f08924c443de82570c8e55dc3be8f9704c208aa04fd0cb02c6010c8018113036a04c43fe88bd010316ec8664043802a431c02190bd013e3c3c4998157219602040648f7501b243342f48dd121864c442c487bf23d2531a064c157008642f400a80c88103055c00a8043217a02047ba80c98ff617a2040c4b102ae432c00a90c7013e24cc787814f008642f40248de90072058c08780c91d4603fcaef8081091e128426c90cd2fae17a434181e908ca103c70f87bd04de153c2c48eb70a0e531c2308247219e41dc00984f082af027c787814f008642f400a90c70bc6139c86690c91eea07a42a9845f1dd5027e0a78015218e37a407c81f110d6578475184b12bde0dbc7ba8163021e027c861845303ae055c86541d7837e1394b69813082af0054863809f2186114c0f880f92bde3dd4087814f0bc6069c86690c90aae37540f590b3075642e204fc1f101f257bc7ba80151bd221acaf084cf219a027c75185bd21965d240df82890ce9027e02190bd08ca005404f84a6829f010c85e80151bd2147cb198f75013e432c29190c908de053c0f8886b2bc211fc25380d6829f147cb198f75219a00548638f0f126637448618043217a147cb198f75013e432c29190c908de0054207814f0a9e575cacc414f8a3e027c02190bd298e0154b198f752196148c86490cd1e1e07a400a90c7097224cc23788fd1002201495c887f2baa5b0475190cf0cae56da04fd6331eea005486385e3219a43242a9809f1e1e07a447e880510fe584a04fd0cd2c663dd48638de910d6578475184b106de154c0b1858c8087106c04f804320ca178c7e54043813e3dd40b18015218e37a406c814f10d63a8c1b780012196178c86680432191053e00a90c701b21164787893309ca223c44588710fce107400880c303d2433206cc4b12bc23c3c25c90cc819306fc9d695d4813f4334b19851f002a431c22c822d1e1e24cc0f484b912e9005608385e70bca433486490cb02d2154c04f90bd0a42116c0a78f7503ae375400a94c4813f43342f390c90aa617948658de90482103c0648f750a4650540a7900308c6125c8678ea3092a13240df809f07a607140f480d91e1d0326120840f0bce432486685e5020e05140bf8e1f019208b429a95c32006055c3b68e1d2496118ca638649219d032686685e72192154c0b485e521963c3c10a90030b465d4c0db80c8842b0904083817f1c3e09bc20780550bca179c86490cd1bd258cc08b97790a3e125c751803701c6085423190cf1b761254ac88eff0992027c01a8d19045e0e0c1d781aa848343342f390c90aa605a42f290cb020e430c22a814f1eea075c1209633045a147c7878dd50afe12f400a98011145090608390cd0bce43242f290cb218611540a78f7503ae05142b785532006168c21b8b231572105c371422d822e07c49da41d7838a57ba0a7c5531bd2148c087954f029e532480181e9037e3c3c4358ea2811340f405f85ed0bde031404441cf881e570a044d003022640f406090cb219a168c0448ea3001602347e34089a196400c86685a3207a03040a28de901125ccc27681bd165a000c1c241bd840a080c0de8de2811343340b28de90a9e221cab6880f100220247878089101a218c0cd85d90bb612c41eb885b217206f618c831f0f5906ee1b781b7011a4fe405541578a3e432c2a790c90a4242f40ab95291f9e43342f685e92c66125c8018ea30347168c0db808d2f91055e0e2815726d23f3a0abc0bf207a58cc80181df2199053e2918eea81c3400c062c0c502ae03847ba859b2cf9038610681570bde4334070814f1f9e0474a0340e182d6055c23980c50346030405f81bb1c263f3c09a812f0aae1fd4861881f00aa0864070839683771d346f4854f026a3f3c09585610ace42e46e4872e8367432406080bf03f63c3c072825a83470d8c062814f1f9e04740ab859129e1055e10685ec829f03146df8f75017e54d47ba816b0182432c05f88010ffe1fd440e9417274a3f2c86390cd0016032624b8ea2818b031427f820d06c64c1c1e38aa52d91031627f820d260e4d4427f820d260e0eac8558171018202fc0ff81fd1e1e3f3c86680e51052207440f87ff0fea04bc7ba80c5268e0ca40a785ed096212f42a78f490b32112c86140c58fce0fc417989ed1d5e3a8a060c20d0376432c0d89003216655c40de8ea309fe0eac75740bf817e3f3c0e990cc817f071486681d7039a07647879003217204747f38099041a10440d140979bd24da43e08dce811705940b58fcf26d23dd2040c185215605e47e78187219205fc7ba808101fe3c3c04590c70bca432c866852303d2154c28388fd06ce200483b87f5017d022e0408179030e05fc0c2816101fe43247ba808b0a46419424f90ca8117117c49990ab1f9e022c83b8097017f36641b190b323660b8416340978ffa22ac6c8408b821e50841b3977480a7045c022c0932bbe273c0d540438aa6339a009c29719c5003634e8a20800b1404022865b0cb2004c00285912f0614146ad4005802652a400280450cb2196c32986350a021d4c8fc83c9003e014c2bc85a10b361dbc3ba877900d2010c4e38d5b1fe202cc683800d2cde26ac1b9882107dd014e28080690086356c2f84043929e) (q (ReplayFast.packedGroup 6 0x17bc040c04b219200f486580151f9e179c86390cd010216242b290c3096a030c0f781f503ee319ca9490031eea168c0da8aa08187012c86485e7218e433400a8fcf0102159486184b508a601342c7803d2196014406185a32006262c06b8f752bc200e4787893309ca3adc446826f257256dcaea8ea28187012c86480151f9e030ca17900281af047402884d501f24fa437c40c3809643242f390c7219a00547e780810aca430c25a803d0186035c58840c3831600547e7804b219202042b290c30ac2159c2c4854f219a179c863803d219637a46b981e328ce3c3c39780f90e9a229c7ba81b52b123a8caac93f48103012c86490cd0bce431c00a8fcf007a432c9ce90030b4602047ba81b5022204a40e281f51e1e24cc04784b9305e030a040c015297e3f3a025c0151f9e012c7ba94bf010200f42bc85e9020e00547e7804b1eea025e1679528809715e401e85ed009600f48658579002a3f3c02890cd1b76433c23180970a9e553c801811d03de3f9a04bc03d219600547e7939d200606d49ee81110b461fcc4059493038a07d40cc808f1e1d012e01e90cb00964f748018081002a010c7e74081807a15e42f6404b8af200f42f690ab01c63a8c01e90cb0a461ff4455960b219e1fe400a8fcf02f203fc040809708ea282c6bd826f211a012ca9e84972179020600a8fcf007a432c29187fd115622f4030857d0a9e4e7480181b5007a020486540e3807a432c29187fd11561fd440f88bd002a3f3c04b813500c203ac071857d207a3c3c2a781f51df643342a890c2826b00f486581bf002a3f3c09a903d008643342dd9002826b02fc10c40978af217a401ec0151f9e00f486485e30bc254dc81e90c71eea053c43c80971e1e164409a409783f6025a0a7c03d2192178c81e80151f9e54dc7ba816b0bc2431c07980bf219a0864411887f029e1594abf90c2829f055c01e90c90bc640f405f814f149d055e01e90c9002a3f3c0be854f02ba053e01e90c90bc6178486380151f9e54dc7ba81351e1e565443c903d01e602fc0b58219104621fc8668157029e12c451594391bc5055e00a8fcf007a43242f185e1218e54dc7ba81351e1e565443c903d01e602fc0b58219103e4ae4127414f893e562c85e4135a07a433400a8fcf02fa04d4acb9002828b01dc00d949f014504d60b581ad131d04a600a93bf1f9d00f600a8fcf00a215e40858179007a048e0f79236807b00f400a8fcf00a215e408585e50246400c75190c7219a00547e7817902523c3c07c81f5043d04a60f1959e824700547e780510af2042c2f290c708be37a440d8f0f200643340f1808989723e2201ec0151f9e01442bc810b0bca431c22f90cd1bd200f440d8f0f0972022480181e31f11022608e809303de069201ec0151f9e01442bc810b02f200f40fa9369246e20c201ec0151f9e01442bc810b1e1e00f44188043823a07bc9a7403d802a3f3c0288579021643342f290c70972117c9b4898b038a3e248014015828a005481e8089017e00f486385e1219a43242a980430216013c282896500ee39c48594043802a022401e90c70bc243248668553021614144a0403d8246432422f803d1e1e010c00a903d017e022408580550c72430c28f855511023752091c03d1e1e010c00a903d011237a4ac38537219a400c25c93eb0aae430c9fd884d08d200c4abb403d8086005481e80f3017e02246f4804f0246557c3e080f70216534424f9587030659ec85e90cd200600f403b8edd125609bc69290c2807b005404481230086127c85e803d009e042ca68874d1bd24fec3d3810d030603dc81e8165017e153c2c7856302965614861880504de151a091c04f008600540448ea30252048c7b74129809e010c00a903d01e6059405f8219103e4ae40558015011202348018123ab0e042a021c015207a03cc0b280bf1eea010c6e780d98432207404fc7ff2a69010e7ba8015207a03cc02190c9013e06b4aa8409f802a0224866903d017e37a4801809f0a9e155c86180d90f8203dc0ff849f0b8242e485e83fb21560624692826f003e3b7206cc015219a400c81e80f302ca02fc78784b901b20864194881c81b3005404490cd013e155c86184690a9e05146f490b301b239c41d784a3243e1ef206cc077034d027e00a8089219a40f40798165017e05146f488fd100a20243ff887f0fda218c40e8219216655fc8618469013e3c3c25c89290bbe0f6c85c812326a20eac05180770e9a184204fd55f0f8203dc6fa86af05a607fc0518491115e46ac26896fd0da62f7a021c01509be15e42f84015813e178c86480432006044c8668553002a431c22f81df3059027e00a809f0bd1032601684132bb9027e04f8f7502fe432c0219003022600548638de9219a077c2d181bb1d4603fc09490c308d2349409a80d90a9e032486590030b463c3c49985dd0a2a1ebc256821e819311a48e68d250122557caee86af0a76032209ac0ff218e37a425884b91e1e02443e0955f1bc607e41548f650c46484caee40d983be044cae888c11186200c43f814b00c60362094c1df0226114c25a85572ba22304461880310fe052c06cc05d09c9027e86580432006005486390cd03be027c86184b50aae57449eb88fc813f432c02190030226005404f8523219243340ef85a303763a8c07f818702523f2c28f81b51bd2) (ReplayFast.packedGroup 6 0x4b650d86930a1e50ac486890f119a206454980a3025a5f146358ae5076615e4b6e8015287a137cc0b40a59436338456b869926da028c4878345166d00fe8fc819317ee2f1c60786010e820cb461b8699046200fc54980a3031e2c0201fc5b30a1e08d4555812d26da265c485890f007e106c44b881908f614ac0e181c10e6215e4052820d021638d211ac47d007d08c661b832d181e08c40c58699007e11f46024231865a30145e38c0f065a30dc11886990b66289c58082350c6a51cc39083530e52249c1b542318d322d7c5138230865b30dc5e38c0f0b660cb49b9890d120a2094923834b2ce22c04618937518361724549434b93a230d2196c79510662d4a118cadf014629b20c9c1930462028c58042318326303c30087410bea29fc56b83550d2647e456c8a1b0f4224344858825119a13743ad834b14da0dbc30382310d5e2b643498a5b12aa0e6c2ba83cb14de0aa4b3882e915560cb4b54436f8c020e6c56b8ad912aa18d431b8ad3079615d487f8a6f01364cb42f19509298e5be21a5c6930f4224344208a1483270e6c0e281a7032647e41e5900c868f18d4387434590325f121a1c59129210d061f183848563145c1af872e804f0acc2b983e70da60ac4013868e867f11fc4304339831e16dc2d441238dba0cd409140bd8a22171c05e432f9b5e3d3c31540cf8db2033a195c6d10b39090635a82408653164426f830c863f0ccc09140fda22a0fe486f409d8d0619ec07e809c8313009c3dc40218042062218bc02108ed0476010811c861b00842554309804214a2157c021055d0bde010830883c300840f0410b8042042a04dc02101350066010801885eb00843a242e380420bda170c02109890b7e010895085af008432042cb80421052053c021014d0b1e0108d5a858b008421142b580420e5a155c02106710a36010887a84b700846854253804236ea127c02109e5072601081c8845700842434225804256da10ac0210c65080e01091e483af00843ac41418042348a043c0211a3101c60108d1480df0084aae406d80421882035c02124cd01560108d0280a3008467c404f8042271a023c02119e500d601088fa804f00842414025804200d2011c0870043013c02a802309aa00840eb8961125e028c013938b042a009403b83c10ea20502013c04f00aa008c26a8215004224bc036806b00de01c41128027003625844b8897300a25f8c4b34027925e08540108047004e007c4b24047925e0854010804f00aa008c26a801f12c1009e112821500061b3c010802300aa013c101897112da014434a8431008e08ac2de80268457008c02a804f0456154c1274203840624ba112c005125e00844b78203842a007a0ebc02300aa013c4674023a3f2008a028c0210555008e010895f03ae008c002892f00da01ac02a805100de01c405196572956179c2b78a1f0036273c129834b12f200520ebc005004225bc4978a330046015402896570bce17942b78a17141a16dc12d41a58c9a20aa011c0231bee0694011892f00da01ac037807101461d3450f828d0756170c00d850503ae178431c882a834b008c036806b2d21008e497806d00d6015402880230bce17942b7854b043d008e02780510406257c010c2b50042008c0e281a504490ad6036806b2b7d0aae49785b712cd0a9e1f58076851b01b403580230042013c028806f00e2069473d8a1e85131ad41c04277a28e5f2c89b425387d2094a12dc05500a23b0a129c63f13be20ea127c5a5225109063d988e914e908ae02a804f00a23f9425c8ee2844b01440278dd8842b0154028961a83af16242824047808e3cc20e3c349177600520ddc32f14d106ce31a85a68337349c20187090d4a219a0c4c74d1a321cba0b6c6af05561a3a0aed707245a110c21d825f1cb6054c7c941578886238a0a7c2e328761dea09fc56f0ca2144cba18c2e826b0f745fb41238692005208ec0d507ce15cca5c82b5087a390a070cfdd038e412a06bc5430ace4d62062c4b91e2d030e35a83d704a6486a060c1b1252d020608a808102b502fe22f94488117352cab08ac90b9a2aaa031c5531b6d012e11295b2807b0d8c051401d8ece1dfc12b8908802b00547e7801d02c2012c864816f1eea04540ad8063007a012c00a8fcf00a200748648175215636ec3634063802a3f3c00e804b219205bca948f748097007400a8fcf1bd2012c81e817102d642ac7ba8115017e0074025903d002a3f3c0b58f75022a05840ad404b8096400c00e805d007a432c00a8fcf0bce431c86685a300c607140fa8f0f0bba12e47b387af0fe2218cae8854f095a2a22031c01d002a3f3c2c8963d29263dd40b690aa809700740b080151f9e012c091903c8097012c2a780151f9e047400e8063007a37a40b8816b011606cc8558f75017f1624040c5670ac204fa025c0151f9e00f49ce80c52079007601e8081207a038406184ed026a020481e80bf007a030402590c9219a035c071801d1e1d04d6040903d017e00f406090cd219604a62d18a5081c70394774882881af00f486590cd0b46020481e80c1017e2944258804b2192035c00ec591002a3f3c01e804b2192020406190cd2196168c00e820101fa11cc0be805102b600a442d855f128e33b47db862f183d0076100801c81af12c402590c9219a00547e78f0f097a5c0486140c3807a))))) (q (q (q (ReplayFast.packedGroup 6 0x5804a0d414f803628aa0a0c53b2c65048e9598584823b0734523406b852a01aa068c6eb06a103363948375116102ce15582a90d5e416c17480b3048a008a061c21d059d02de3a587630f26016c9c0825302160a5c992934726e21f942f28195119e35140a740ab8bc202e2053c5410215009ea1589050f8e454c0134057804e45ac0068a5d00ae2a040538a6f088e23fc548938b14f5029e35a805715020f5c9048dcb0a5e029c0558a82814f015c54083d701a1015e0068a5d004e1f1c910805714de029c5419349148e0f9c54489cf2c5611f42e5899314f61c342d785b12856062c9e18a90814f015c537800d14ba009c3e380b70a5e0f44bd689cf0ae629ec053942b152102de02b8a6f046a1ad4055c22b0155015e0068a5d07b614bc02b81af1505015e9c785cb1511009e00688eb004e015c52e80b714de5b7434a93a3152102de02b8235001a2974156802711d6220c35a80c30eba2a3405586b507ce08ac5448a8308fa172c25f84c1085e02dca3f80cd0c6a0c0a061c7950d6a1ec454485cb10662a0a02bc0570185034691e8a8880af08d442386b50bf62a249f68a470a5e2a04916822b04aa015c5374027804e08d426f80c30bf64c5429740c3951218142fd93d0804f009c35a80ab948e4fb454440278d6a2a247258a8709be2a2447588d3004e5c14b158a6f150608ac06a8577151a5e7c26a4027801a297426f8a890f2a1ad43ad875d151a017c541923d07b629bc9d186af15221a54013405f888608acb1f815c801b003448b811c801b003411a80d10f8e4d0c383883d1ad6241ca1581570186048c3af8697066a1ad448d8919123e233494287cb240e24b402f80ab08164a3c2e38a8881570cd434b815701860344091875f107a1f1ca1588f1120e35ac48f87cb0d6a246c4669207125a017c26f8919250a16c49a1870727b208340b981650ab6171c2f5859b180d017e0a0805f04fa0a0c16182c108160a8c055819d2749050623081c308160e4c428885310aa46948f087d12f620b0414f823a8247003454340d1801a2a1c15e812323f2034415980c3148e0f9c15e8ac70772062c15d847d2ce22aa2068c0d1023a246c48b8841119a45ac0a04151857a048a08ec00d04690346006886522a608d2061c00d0d6a0f74061886522a61712061c3dd001a47e40618abf02ae18d46e596ff0a661cec55693131575030e8fc815715220f7435a91f7122e1f1c48d927d10821a5c19a875f0baa0a24230942b120e101c2018d6b0422084c141839310a6224418291e0801b0cd40ab86350186291c1ee800d0c6e48c448f87cb0d6a246c466920709be03443878acd0e92169c1c68409041a5e0a068c0c3148e0f740069231123e1f2c0ab86350d2e0cd496784030e720e342d3400d8186291c1ee800d02ae18d419a86b501a2083c08e8407080608341c697830b4e137c39c95f4823b1ad443388650f8e454cb67934281a30d1c0ab40c3801a055c31a8697066a0af435a86dd038a047448d8917123e21048f388cd22d61f2c1188151272a24d40618a9501a229bc14e84e106010546546811d123e1f2c48d88cd122e45ac420927d245e030c0ab87c70c6a0542118c11d122e1f1c0ab863507ae05460a88a80823b00340ab82bd0dba0904537823107ae2a0c06a822b15022a343ca857722d204743b38637050e3d1c1a8978b272639c454589390ad258fa118c00d02ae18d419a86b524624824381870f041e2ba411883ec8483055c31a800d07b614bc9ca8a8284630834194420f95524e54568400d801a29bc1ed82bd0dba0d240ab86350d6a1e2c387820f121a246cb82870326862a42107c29d0d2e0cd48f388cd0602481c25984b91bc24952006c00d148e4d2448d8841119a245c8b5891f0f9605043e381570c6a05463ca870f152221249ec8a7b150a0d5c42c4141925a030c540400d8d2e003454082a127e611f4544400d87ce0af40ab863502821c3c1e79335001a1644b5e400d87ce050415e81570c6a1c3c15983b90ae64cdc0a88a8915222a142e5800c82831d9c3ca869706ae21640a08a89150a0e9454840d187ce15cc159876d265a0b642208263004a068406882e328e60334390914f0af6169a0abc697066a0af4594824111da23ac47488c724421f1c8a9820f02ae2a04544962b1326172c23e870d0e061d742d885af26862a340c58a910da61bbc1428a7b27222a2a0abc20f0d2e0cd459488e922a623b446a82410d6a055c1ee8a47046208d6543971d151108c6541822b15022a342bb875d0c39055e1078697066a2ca4474915311d61f1c36e89b724621c0c3af9343150e16445488a8d1506055c3c883c504c208ac177828e841f1a5c19a8b29046223a48a98a6f07b65c148b18255108a1ad414e8301271e1e2c38587130976083c297423191d2454c5378dcb2e09083e9168a82838703ccb6241c183be168c0da8111011a03bc0cc93f72b6102a60898d38801f012413d8367062204bc3f187f9001e02a201fc03f159d064e51596710ce904b608581090be502e62f2810a807f2b24002803e814b4f1ca8485f0807f303c5e391f9014a00fc0968c0f23f2286c5e380a5007e143c3008741147628fc5de8ad917ca0ccc0518b39031e083cb5983d9102e2054409881923ce225c92388690b5216b4200866f071e0e44af680b90a59) (ReplayFast.packedGroup 6 0x153c00580191fbe00b40a0900d0226178c87f85e721ee44040ef80630ac643cc25a95d11182230c401887f02960174abf4063805a381c29d884c809b077c031402d805a3acc24f84970bd100b600c86510ade440487e854f001605fc7ef8e07005a147cb19900d0226077c03c880510fe020487f85e521ee201c22f80ef09ca1db4a60402d8032440487e854f1fbe00b424990ff009a4034040c1df034501360058019005a124cb1984ed027d00b688090fd001600647ef90f70bd2117c2738e1d2019002e184818300323f7c826910103a6381c036800b0a9e162409e8f49109a0434806856329f6030494b90f3100a43fc27a887d0bc2127c87b90ed096a569a005d04d00da0c2400c8fdf2202074c0b2804d0a6e17bc040800b0062045cae19599201a3d0478b84b101c5002e8808309209a01b402680810a6e14f42cc81830276002c19e9598801717bc87f80191fbe413488081d302ca00b40448eb31db2002c523881f2d624ae480695d303563c5cb33839c811300b42f787510206469c19e80b301960e749a3814f06810206184853721fe14ec298904d00da440400c8fdf21e6155c060900d022e52c404482370126021c0404089a1fe00647ef904d03a605947598ed91ad2002a040c5ef0126040cb3180250d5e0abcb99845d0aba18c2026c18300323f7c82681d31c0e04f47a4884d00620434806804121e624ac2ab81b109ea53ec87f849b100a127c87b887d2bb243b2020c7652f19006604b8041009a0474044904d220205f4075812b26b252fc786815b1f0a4034086816b01c6477478b80f301e2080487b90b321ce00644bf404181ca43f4044904d00da0204095817d009a02248268e07297e3c340ad970100823e1480680310052047c09087b70eca3e5ca61893928c200841c589888103022482680e521fa04ac075851f023a43cc09490f708a6020439141298112413403680e521fa04ac28f85e1010204a2095c04d0112413488081c5039a558c806412981ca43f4075804d0112413410c881d101652fc786825481d701340448f0d04690396044904d02e615e428f804d023a4404a5f8f852df2148c87f80e521e61154afc88a910fe124c87b80f309c90396988923304ae50043148f96818f1f0414c406d81d60844759404d823a0224826806d21ee17c4079856521e6013422980c71f0a00e40b58eb7011241340638f8502d601b42f8856521e6163c0be90f7220209bc011812902b20394b7d81d9039a363c873900d002a04ac13f90d482b3022403685f1285e08d2094c089209a031c7c2816b00da17c42b290f321ee07140728235053207f4080893e81cb114c08e80890e464132063c06d011217c42c485671c0e2132036c0890612022482680c702fa16242f090ff01ca01b4a1790ff01124134880900d039a04a2036c08902fa03942b290f30a9e020403640e5a09a06c40d2408182fa02248268e0702e205ac86a80811f09031e27680e480db071408e8089209a440410c881d10461f9c45f85d90b4640340fe81fb21ce3c5c42f80c708ae0bec881806d21650476044904d220212c40b78f8502d6047412981a501ca025c2b285e102b243cc0e28175097a086478b881d03f6202c12a415982de022412981a5023a12c4880856521e612f478b88852632022a08ec4b101124404118830902b2047401890f72b3212d4879411d82de02240d28231209a4404ab1811d201908c6044816f0962440411881fb1e2e12e425e90f721e60694233844b268e28aa118c1c5011241340b78f8502d612c48068f710222094c072821923ba2074405823104ab3e14806811101123dc488090ff0a4e168c8768199011a125c7594253811212c488090f70be212d412a4175838a05bc7c284b101124134880856504c243cc78b84b503f643dc8068f7101ca3b520b7d529012e1624a5f40e59c0e03c407580e521663acc78b8de309161274185409786120226880809721ee05bc04484b9002e3c5a044c16f26d2381c0b7898b201a045413a90fd012e43dc22f91010112153c0e281f51e2e03a47b387eb0fe221b495988632ba243fc43a8307296e14fc28f90ed0afe569c0ba90f321aa0dc42b5416f84ea43f404b90f708be44040b78f17097209f40e281ef1f1240320b7c16f1f0a381c40d825284fb05bc7c28179043e03fc129d06104a505be13a80890a9e43f404b90f708be3e14021900d02225324b7c85e902de127c759416f812e43dc021900d01de56a413a80890a9e43f404b90f708be3e140b781230fbd025e12985e5020e02240c5827d012e16aa13ec5e521fe44042d18a8881134efc9ce8275220207d4a5f90fd038a403478b808f04fa1794044427da01a3e1408890ff0b564f742d195da8113403487e8f17038a43dc22f808884eb44042f190ff0b224e7480685a304c6152c54442638b224d62130d101096212f412ad70121e5094e021900c833b435413d819c8483148c08590fe833b067483d423b84f6435211acf412a523dc2118c5e10215084e7c285e521fe1994aa642119c0e03cc07880e521ee42cc78b955f0d5e122c16684c70616378a0ced0d51c0e09d413f8283212a42cc88182c9006206720d8c1b128124032107c297220611840e1c5e721ed06be1ad8382833b5d44a0d82c906b604dc8e741958ace1f3a0abc2910c1a)) (q (ReplayFast.packedGroup 6 0x12e025854f110d019600b806303f2557c0518209118a368416d83791bde377a031d1b50f81017600b809101ee35fc3e081f904020174030d289076d017600b8d7f0f8207e47fc82011f5a0594024955f014659ec0e283f1124245fc18d8a05037a40046888fff2c72405c16b901f04e60434ae5804b100a0bc200bc0172055012e15384ac802f005c0734045899a21cc04e84c6802f005c84780f902fe5a2a020c7ff017d005e88a908f01ce0114020836306fe0de484080171fda437c13d811303ba568a020c17f01f219a201ec7670ce100b62c8831480331c9c28988068023028c008936500ed00460518077095a57acb3d82e50ab1003e07c81f52ff1002e1e1821e8003003c000806d2099000600780111e2e03a487b8061000243f400c8fdf00163e1408781631f0e5ba403c8809115615f402e4011801e018400090fd00323f7c0058f85021e381c008886b0f8240340e28f8700f220043fa93dd21fe127cb7c84368023003c030800121fa00647ef800b1f0a043c75980ef21ee3e1c109400f8032003c0008f86801f0044007802d000243f400c8fdf00163e14087982d0032071401e80411de500f600c8fdf22025ba40ef81eb01f24034c0f90e68023003c016800121fa00647ef800b1f0a058c01c80492b82000487e80191fbe002c7c28163033a5be42bf8011114500b600090fd0016117c22d90f721da125c2498664801f000487e800b1f0a003c016852321fe5be400c8fdf0926127c87b8eb308be00f4880804b201a018c3ef888f2ba6139478b84b12bc1018e00090fd00323f7c0058f8502c6048a025c10f03be56c495a8078807b002c000802d21fa09047c2402d80323f7c0058f85021e058c09887f300231ffc0a6400f800200647c3400180323f7c0058f8502c60004826806d001e0364008802d21e50046000800b2202069487b801100ca003c826806d00323f7c7c2810f02c612d42ab814b100a21fc272402d801600047b88299002211a40168987020201c411d907a805b004400a8273050209e484a9103009641ea008c001209a01b400c8fdf00163e140b180390092004478b803d034a43dc016910109723ada01ec00f0002413403680191fbe002c7c2810f02c600e402482192b76207401687ff21ee23f42f0854f220243fc2ab953f21e626648764011801e0004826806d00323f7c0058f85021e058c008802d21ee17840d2910121fe0864a9f881d21da1ffc47e854f0aae073c879402d801e0004826806d00323f7c0058f8502c6116487680d90002002c14c849f105500460078001209a01b400c8fdf00163e140b18039009256ec3e282991ee201043ff955f014607fc47e89cf0a9e01da007c02d000300647ef800b1f0a058c01c80491c0e061c2f385e321ee440487f80112dd2077c0f580f9201a439c379886b2bc211b418d8eb30cca12c400a909501de00041398eb721da114c23090f32206510cac890d520f60afc0074011802200647ef800b1f0a027c3f9401180323f7c0058f85021e058c031803d00c608742f190ff2202179c87b818700163e1429390ed08de008c00885b90b56199405181f12bbe1ea418b8e4d1e2e02cc12286ff002a180c25c82488023061c031821d00163e142f190ff0a4e43b4237802304de147c88085e721ee00647ef816300720124097801103e23c5c07484b92b3e374475990f32bbe531c1238eb7041e2622008c187043a002c7c285e321fe149c876846f004609bc28f91010bce43dc00c8fdf021e058c703900d0b460704759801121e6531c20787ab0942123c563806902aa4d1ca3e8a1b004e2b12034cac700d22b1494480271435018e0318a468023114c67d84b50aae00440a4919a80c7178c0c3800b23521992020c00b1c0e031a01ec131007a04ca016d04d00323f7c0e991008017018c005804121ee01148069633005a00642f380b90ea23e1c87f808103e62a1c03b8923028902065238b270b6e2c8a031c00b008a403400c822d2dd1011600c8fdf008a077c880404580323f7c089800b008243dc02285e700323f7c87e8f8700f1011602290fd001601040e140458016010487b804500bb179487f40459002203402290ed08b6148400c8fdf1c3a4402022c0191fbe044c02090f7092e3acc046804521fe06dc0cc85a32201011602090f70bca002a020c00b00ba178c0318f1701d2011480680191fbe017401690ff2202168c2ee84b90f5e14542a583410081018e02e800b0bc643fc8808045201a168c00c8fdf03be044c0168e070082147c29d90ed08b222e40db854b0f823aca020d0ff005a002c00c8fdf1c0e21d4a84884d180e00c43d480411e761b8a02ed0fd08be00647ef8045201a44040ef80a880a71d3c523404580a6137c2f4800b008a14e475991012c6600647ef853b21da11640dc822d1e2d01160299101022e002cb19977909be00647ef81f303e217a478b853b21da11640dc80451d65014e00585bd2c6500b600580191fbe153c016805d21fa05a403197792c661d3428f8c2f00a63acc2f290f701de08b467380c52201014e08b9779276e07cc0294063805a43b402e90fd08b600647ef81690a9e4034089910103be56f202ec5891c0e213400585e321fe58cc806802d21da153c00c8fdf0ac6440487985e703be103487b8db9096a21b446095d0805b) (q (ReplayFast.packedGroup 6 0x2be4bc889172442485c60e40d9a7162d2c5458c130ebe03445bb8af881a31ebc067d1f90035017e60e91530d6a033457c805f07ae2fbc1ed8b83248e03445ff847d2c56172c38685af03165afc06740d1a2a65c7460986b5019a2be402f83d717de0f6c5c182b307a223241158c2708fe58c202fc6b524624824613875f1826307491e8bff0456017c27c815c819f028c54540cda7da3072065c5b71839032622185912e0e13542b79455061900e60b18038818b1dcc39740b985720092054c0b901520f444e78a5d01520f444e78dc9016659041bc80c5020a001406840c5830a02a41e880b32c820f044e782b31f4e514c9488a93001a2a3a060c3cd000102fe1e58000815302cc05480b98bf62a4a059c71d152502a60c2800b07a256842bd83c329b65c0c1908323056607d40f89257077a1c84394877b005a25f42f185e714565dec521838915a900e602480392619027619080b28013116c0044097830a02e203cc0a314f501660bc8e77030e3b2476780590bca0134762405984363b3403c817f00b2291a03cc1791cee077c76740758fa64f2ca9183130d460372032c1b700b306d4735403d83c6077c773401d8146087c74995cf00de02e400e8763007a3bd43dd403d80b21e0c3a494a9268e5fca00ec0a3043e041c07c8e932b9e01bc05c965d018a0074bbc94cb0276227408c811b23aa00c4017803d04ce0d3c21f87652aee09a403a83cb079e239415683f701820b4417583850f06585c8938ecf2282233c13b8065226d01d62df8078807b00bc05192bf07e642cc01e8265231a09a419387650d161cba01ec4270676147200ec001017203143c180a32cba3a4cae7821f00de03e4083801d23f200f43a4807507960f3c156810701f23ddcbf991bb0c161f8201ec3cb079e099c425803d0efe0ab404b97931eee5c4c12883f72ca1025e3b287832fe61aa4175860d13d20274a1d80a8803b099c06280a3043e041c07c8e932b9e01bc05c965d01921e0c00e8747078a1e8c04b884b0efe575c27d84d50eca55dc07d97f3090a00cc90f96c311764e8c05f401d8172031405187830d7e16c410f810701f23a4cae7806f2cba0f2c1e7801d070a027c8f184d501f6244c067801507ee380cb6680cb03162e2c3708b80803b0f2c1e782ad0f061afc01e92e51212001400e87490086189ca268d372d99032e35e8ae081930314051821f020e17a2062c0a3043e041c07c8e932b9e01bc05c965d0bc6166c44e91f901921994b6480c48193178c33291f9014616442cd85e31d26099c1e58005148a03141d693a701f61ed44ad40c59b1617a42c883852bae12ba060c673064902fe1fa801506662de46eb8ddb07ae0eca05cc0a3001502de0c28d768153233c05440b38d7a29ba054c14704ee319204fc62d0dfa2ce204ed6772bae513204bc3851456135c03b4093812600145344093812629b404b928914bd025e0498a6d012e000c25880b6812f12c40498a6d0b2202da049c093262618d4926888914be299c6ac932f14c5024e8fc8a6b16961cec0028a6900ae1a9448b40918d363a7a044c42b22de090c2a293e10272096a043cac5001a2992042c75f0a224cfc482879f0cbe198c94140818886586a03cc6ab07ca2272038c349002a01b65378f510375005e0c2801680d30ccc0cd406581de142a031c2171cc5006638f801880c31c84066405180660caa025c68b0139007e3ca82b0802f061cbcb4011802e004472287c08023005caaf801f05b601840078063002236841fe8dde8023005c02580f70022005caaf801f01460184007804b00c601941698df5012216443b380690e6a01441c39639072a01b418e87ad0bd501b607b8de302ba09aa034c017003e028c030804b2abe003c16d874d0e5e0db416e4065aabe028c4e7874d012203dc08a81772a520dd4a5f8019032a21740eb82c5033e0974b1c4063802e0184aaf801f0146003c02582db0ae20cba030c04b040a005c07b802d0021008604380210f9e08fc028405d881e032200fc017003e37fc3e0401f802e557c02593c500ba0184031801f0f26067c7054063802e01740308de32abe012c9e286d5033e445200fcde308fe003caaf80a3284a1d349e286af012203dc0b6822709da086c93493270022387c17b801f035e04dc286405d84120172030c065002e557c02580f7001e0184344806280c3003caaf86af01460184a12874d01ee062400f87a70ece004200fc0a306b6049c28d801e80cb005caaf804b01ee19fc340805d1036018e10d80a30d5e02cc8e586db0021017603180a3002e557c02593c520a2017441640638146005caaf804b278a08341ac882d21c6017602e820480c318c4187963880bb1d34aaf80f7297e05dca94801900ba02cc6f1955b033d0176042858b03ad012e00b955f012203dc03180a303f20804b3d806107e2005c03181f92abe028c35783130632012c174882d06f63e3c824404b802e017403181f90402019406a81bd140a0c4c18d80a32abe0af46fa806900963efc7e681ad1e860ffc1bc8fd08097028c1b1804b2076415c82f903308b203d4138816702c641041bc8f608097028c1b18d1102ca012c83a90c51b2e42ea025c1ad01460d8c02593cf1ed60de41ff90788097209c3ff804a80d341c48448fc9206a426c84e827901e201240b295cb100a) (ReplayFast.packedGroup 6 0x1b40678e932b9e01bc3bc800512b602ea036d7e5002a001403640a9a6e202a206ac5890611034e2db8c2481a34a2457840b3a5c6144c3b384ed2f06291ca81809700023ca40684089887e01e603c8af7011202cc586408980f22bdc2d98e5315e101e69ba807916565eac603875d0d7627ac5234079a6ea2bec579875d0bee1ebc3c5873d0b66143c03c890d1216241493e88f7248e454c1a992312e0a0f446468ae10db20acc1de818b0b5a11ec2768089067e13f405d86a71eb102f62718a468167215c52340b181ca072a057c0f90629005e3a4874d0612005cae78e9307325e52056c1ef0059024e1538056811f3fb48a481df205502169b88589016100ae1d58000804300ac3b380208107033c02b407b8b8e0212034c08300f6165c17a4057821e015c549800526e20f443b180450e9a2a0454785410efe0e34034932514dd021e0438057800a02fc5478057004e245c53d87c7120e199c02f91711509021e5499289150501e62d9938c80e34dc42c880b080c31d8c335405194ca044c2d98092809b0874043804d01be0144052811b2d7e0ae45378071015a13dc51580db222e3cd417e8a452de2428a028c21b010e013406f946f0f2a0ab402e93c5077a01e439083530e520d7c03083a30416023c51580d301aa0094059805121b63e341b48a93150e2a2405e8a8c811f2acc16a8a44810f037c0a2404d81be05140c280df073607140549117202a021c2f2804d221e07d478d808f0c9e1fa440680af032d021e0549015222a168c08a8ac9000a2b14043802700ba01e2026c0a90bca178c7f19015221e013488940cb8e9a035a058c0fb061102b6356834d0e350296078800081131e54277407f8b360222010c795077e008203ec1052879017624489ce8063166c02e80f9020a03fc083807d00fe05fcb19821d0bc621d4a848031005e046405680a50ec61d949e4826901e60fcc065809c814b38bc05240ad8a6247541bf80b10ede1ed435c86770d160bac05640b18b0212ba02ec17f0272179c2f1859b0b3e013cb19813d02865a4c8ea88752c1e0ad42c180b1006204640d7966d047204dc525805d2b9e1dbc5158127038a45048168e51119e3e2479a413d8b36013c2cf85e30bce05fc8ea88752a1200c408c8531095e38bc11987b50b0104ee8168fef03b63cd2093c54d02fe07e46f18d0f024e064c00a83791c450176234805d0842111209cc29b2bdd04de3c98763113d01ae0358eff064104d67d881e91de10196032908e82670acc57e41318efe0b7c3bd402d843a00b2070c56d01c2402a04fd1f9013d04be8fc85b4825747e431d4129a3f21efa093d1f911c9048e8fc96cc823b47e450d411ba3f20ee208ad1f9158d044e8fc8a6a821f47e4548410da3f22e22084d1f91865040e07692c4816b0d7c0124095a3f202d416d80951f4d03ee07b8591268e130c3b58e9301f65bcc03d88d9269d03ee749950f2de503de2c881f7043a0c52040c0810b2248b49ca8153061a0a2c1274053a3f2014a052c0a510ea1d343d3406580ca3d540df8e86812347e457f401ba3f2001c00d8513017e000415283ce803747e43d7809101d2006c34240e981d61c02048d1f90f5e0244543801b15ea03a40028c1681d30f74538870316ed024604886b501ee47e43d7801b000a02ea048c75f0f62024448d891700be23343e388f12626493431a921b01ee16dc5fe8d5901d103de0028a8e81d3307c3228c20800f47e40038b5102022d22003c0e9000e13b45a14007a3f22d440038b53000a2d3cbf18b4881d300145a780f723f22d440038b53000a2d3c34a80e9168e2d249128b4301f62d343ae9783020624148a9925f2462173c1e88add01aa5c64927821d0436030426a8e8f13ed040e8fc810316a103a68fc800716a6153c0028b4f16a2042456e80e90baa1bc2084d1f90036297207dc343245a110c114400794ba02fc00380fb15b9001ea4e800681f72d240c7810916764d1c5a680fb168e16a44598e4f0eaa4a245a140fba37e03ea084d2d5017d040e4788d89271a51c45a58b4528f22d3a080c5b714b903de36e80fa800f47e45a88b4f0d2a028c1ab80fb28e60f9c0c58b490b6e001c482924701ee2d4c35a97212c5a2d1c5a1916901aa1b044e68109020a350207dcb4f063e2cea07bd1f916a24a2473c8b4316925e145a340c18b1e10e4bab81f50add02fe8fc80c0808b47e405f4033808a1092015d67b03420782010c03300560082079cc8d07aa04d205cd46f01720ef2078d1f9079d03be10a8bb3263d03ae2ea85cf182103a61ee8adc81cb03940e8906c81cb07ac0ec8fc481c7010ca17830881bb1644b39402388ea041c01140d986ee4d5c11740738d0619cc03982ec81a31d341b6872e819b323436b8d2e8127024c53040cba1c61894755405f80be0014614405f8196017c61686dd0a824c949a383091706005c199965d0029032e5458c1d01461d348fa80dd120a491c4218c2b00be30b49448bff2f0a304cb6f8b8304960b9c5f7405f819a1ad4545805f15f247e46158843031a2fbc3ca835701961cf4604843f01b1017e02f890511d22a2c06886b501ba4e2c5a58347243503766158843000e3072066cbc3019a245c3e391f9285630aa066ca8b01462be435a80cc8197032c02f89048197032cb9440d9982603646158a8b01a2)))) (q (q (ReplayFast.packedGroup 6 0x98c6ec404b80964da4028404b8096164402a80ab0bd90156bc1804b8096014611080128097012c9ac830c809701440228efb0096015402f83bb006619cc3cc80450e6203c202fc0451df6012c02a801302be0e9c0704055a7620152028c05f0bda017c3e0890300ae59ec009859b26b20d84002805100a60034039405f80260884065810a80971a0c34681330566012c269405580ce081400940538ec600bc03440239606294a00ec1790039007e009801f00a60fc40118061002a0cc4003405380260f9c05f401f805e02fa009c00500a600bc58080910026007c03c805500be5f0202ac0910e7e1cf4575401f803e014c009809115ce1cfc4b5878501d1007e3a580550d6a014c3ca80910d2a1c0c3ad875f0eba5f04a4a801f121a001c46696e115ea02241ae8ae115f61b4c146405580a618d403f807b00a901fe3ca809100f216443b380891a8a1d2c00f850280f70244a15805f920a454c57a971d15ed015657380138026014e0298aee8027000400283bf000e01540098007066a0054041869e80ab291c02f8001077e001c19a8013002a015403d80e72eda293203dd6092812185202fc07b0b62014c0488085161201fc5858e5300be2bc203fc07f0062029a03dc053010a2c1c5848053012216c403d8b0b0b7a2c149c68905248e0252042c091013600041df8007000a004e19a80130029017e04880b300f1014e029839b0089014e043809100be0214029879d120a491c57b809315ea0256bb780d0812702141cd9760810b017c5798091160201e417c405f810a001c8b880930736024457b805f120e241492391890ec6291c0c885b711960f4406687c281272c0404880bd15ed021e048873d15e6024439d805f010e02148b88006810f024439e873f0e7602140038aeb05962bb2042c2bd073602fa017c6dd005d01f636e807c802f1b7400b40838dba03ba009c6dd2cbd0016002801281031b74b24407fa37e004a038d615002501a68e0801280c31b741a440558dba453a011c005004601540038151002501564e7837c80470df4000802f077e071c086801307a229bc1ab8795132a24148a9920b24624f443af8b8516fe528c5be80130d2a1cf43cd890522a6242c3c587951702172c2878b7b004617dc3ae923111ee0f441a9806100d218dc02f87670b2224e402a85190a36068405c40698e7a242c287875d0f1617dc47b890d119a49f434a86b50c262ca430d894b01ea09cc11182592a1620e2030c3d10c2e004c15b837d0e9a273c06c800703665fc2011cb7b0a9e2e140bd922d272a0204064825f0436008a02dc35d016900be96a805b251200bc009806100d20b9c5708f5b005e29bc3c7833900e22e52034c02f17010186017810c80b700bc96a812b00c100be17980130a820ccc00a807d025a50f2010d5fb0129006e20c80ce80331cb400c4013a73e02ec0098c0b021201a4017805b151e006c0518021019d01a602d8c34805f2fcc034802f012e02ea017c01300b6328c0178c210212138c043406980b6020c05d405b817600bc009928905ce31a4042805a805f00bc5238109005e004c58e8c210b6e215c59b8085164a5e1445987c924fa243c6c49381166618d43238068805f00bc9b882e7012600bc17387af1842004c0848ab500fe3124b1b8480805f30840098109005e2ad442b8ca2805f12c46108109012e033c56b8451157a392c48b802f0f8e241c565409781860352049c085012501fe0098b1d173a50e465140699abe2cd202dc09326e1004e05d81090a3e004c02d80cf0711016e9b883eb0151004e54781090146004c38b89110f961d342c8876706121dfc106802d071a010c0fb840505c60f5c5f940138e9a16443b3804d06121dec03880690efe324410e802d0262004c00788ce809b16443b3874d009a087409880c105c100be017842b0b7a2602017d24d00fe4cbc8b793130522025c13682cb049a00bc99b805b2ca5025e165931311124cbc31a8109012e2da45b78b5b16ca0404388409780fe4c4c444932f0c6a042404b8bd517b22f845e687110b6e29ea04bc1090d3a45bc989829100fe093401781090e7e222403f932f262618d404b88d3122e4cdc02d809d198249d465c409d821202746488181191102766af915919b9025e39f948c80ff16f403f4073823a2ada036c591021501362c883088077051c0ab8ab2806b445c79a81e71fdd00c607d93708017000401d81870b22167c01a8031077e025c005821d19da01b40269453013901b601d8031077e025c2cf800b0b2201b416385830b3600fc6e5838d041a0f9c74a8a6e801700ec01883bf030e002a018c59100621ddc03685e3047a015c1ca80a100e602a407983e080e701cc16340a181420894039c58f019d01b6000806d26e201cc052805707d6573a052c03b030e015c1df839880e74dc407d87930076061c00e82a70e9a0db48d480c500e65cb201dc03b016e0ddc000403b8b22179c3bc859f0ee600ec2f18187015202941ca882100de0bfc25740a980ae01dc27483f2807700ec036c1050526013a01dc06d05e600c42f380d7015241fc7c6801504f200ec88780f51c220e343bb87730ef20e8469991191fc61184024816300724f6c0ea833706ca1d0a06bc06d26e2061c0678e932b9e540c05f806f1dea47fa036d3710062178c2f381872fca) (ReplayFast.packedGroup 5 0x7dc2c485652fae00844678015025203f200cc01d0bde17a400c8207002500660c381c50022000cae78e9328a6089400c401d89da008c013801d002600443728003008602acaf0801980321992011c01d004e004474986e5020e000c021802f0bce02acaef84970fde5f340e49673070a04bc8a4401d8612009c0558011000600bc071801d004652c200ec795002600a400e80628053000c00987c1147a4d147794023804e00443ca80030056008a013c027040e0c22013c0a30e9a179c09887670535008e0098309019602c200ecf5703b207ac0114007800a043c02b802f1526001c00040198756003200bc02b001b00d46f88f1b03d23f8a003c057001a009c53d83bf000d00460d380028013006406e4003803a004c00481df0096000c00880510f82003cc0e80f9043e016424c85e300a602bc01440118026007400481df03c63b9c02a8013003a00240ef81e31dce012c01880170011000e02595cf1d26004c00e80090022000c01e8a0b1545000e00880050012007402595cf1d26004c0ef81e30052000c2f48a0b1dcd004600880088053004c33e80eb031e3092004c04b001205e49b48e932b9e01bc74b804b00a200240bc965d00a600540148005066a4efc9a7811f0242001cb3d8a7b0ece10fc49c803f004e043a014c057009600249b48e9302f2573c0378e9680130024009801d1fde077488b4009801204ec0094009809601443e0981d1d2e012cae78075006e007402580510f8203e410f80590052540cc0e8efd2b9e01d42bc80130bd2438400a8fa1011e00cc13f80ed0a46002424a9126806f007402580510f8203e410f8059011a00a4a81981d1dfa27242bc80ab002a1e0c7d08fef0222438413f80ed006e15e48a08fa108be55a408180390a3e0af401d40298096573c74980510026451c2f3800b009e164402380f900521dbc3ba886f027500a65218070803b40b402580130082007401893bf026900760208013026a005e025805102f24efc9a7884b0b220014014811f0e9a005c022801d0246080c04540418096573c02887c101f2003cc0e9503043e05840c380110156004c02f807500810046025981d00a21f04024801100ca014a024c04b01f2087c0c385e9303a003c02887c1006215bc265806501150046009867d00c20042020d027002a3ec4743900520463d542a98049029a09fc02040618026027c07580d280a7014c02b405f9a62405202ad3bf009501468da87950f26004c0288e0d1b060f741d840518096004c02881e503c6077c6aa800f1a2d014602580131aea07ac0f68d4d001e3432025c01300961e543c983f30fb5012e18480130096)) (q (ReplayFast.packedGroup 3 0x87400585e3008a1d3400e9113221e445c01682f513c601f4007847108d624cc88394cf2215005e0058015002201b403b40158f2a005400b80130006038c00c83ab018e12da00cc0170006038c00980150161005e0058015040e042a00ac02f002a0714051805d019e007c00b876705c5005e0178015015a033a00ac003243e005c379809900b600540159334802b000c00b86f32bc200543ca883301e1005e0018043002600049a8800c802b000c0218013002e0d5c3a680030016178c3ca86f301f2540c04c82b313c20e1c0929351077e0204b3083df0f05002e00e85ef0bd2002c00c8043001e000c00d85ab00ca) (q (ReplayFast.packedGroup 2 0xc90f92f70756045c0068024801f18f41bc86b68013004403b8a770011003604c800c801700540088077002e03dc00c8015002201dc00b821d0016178c00e85930a9e01143a6802d05ea01344f18043001e01ac23588cf00362ff40c88be68037409c80e8f550352406200cc015002201dc00b8031033e) (ReplayFast.packedGroup 0 0x1c002800100164da4a948097297d0006005801d00020024007829b0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32470 : (runProg 6 (evenMask 217) (s32470,get4 s32470 0) p32470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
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
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h64 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32470 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3424,Z7339,(R u1 Z4 1)⟩,⟨Z748,Z4566,Z748,Z748⟩,⟨(R u32 (R Z1627 u30 30) 32),(R (R Z5460 u27 27) u91 91),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2560,(R (R Z6558 u30 30) u111 111),Z2560,Z2560⟩⟩,⟨⟨(R u68 Z171 68),Z3651,(R (R Z7563 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5730 u109 109),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2744 117),Z6772,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3866,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),(R u68 Z372 68)⟩,⟨Z1153,(R (R Z4965 u27 27) u91 91),Z1153,Z1153⟩,⟨(R u112 (R u102 Z2070 102) 112),(R Z6018 u111 111),(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨(R Z2911 u128 128),(R (R Z6945 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4170,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1335,(R (R (R Z5214 u27 27) u91 91) u109 109),Z1335,Z1335⟩,⟨(R (R Z2265 u48 48) u60 60),(R Z6282 u111 111),(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨(R u124 Z3102 124),(R Z7133 u30 30),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3471,(R Z7385 u111 111),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z4678,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1738 u38 38),(R (R (R Z5484 u27 27) u91 91) u109 109),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2645,(R Z6642 u111 111),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z219 65),Z3722,(R (R Z7629 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u53 Z1032 53),(R (R Z4851 u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1969 102),(R Z5767 u109 109),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z6819 u30 30),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3894 u78 78),(R (R Z7802 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1176,Z5020,Z1176,Z1176⟩,⟨Z2147,(R Z6090 u111 111),Z2147,Z2147⟩,⟨(R u121 Z2934 121),(R Z7013 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z639,(R (R Z4254 u27 27) u91 91),Z639,Z639⟩,⟨(R Z1471 u30 30),(R Z5277 u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6336,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R Z3183 u30 30),(R (R (R Z7171 u64 64) u111 111) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3531,Z7440,(R u68 (R u65 Z63 65) 68)⟩,⟨Z897,Z4732,Z897,Z897⟩,⟨Z1805,Z5540,Z1805,Z1805⟩,⟨(R Z2690 u60 60),Z6694,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z302,Z3753,(R Z7670 u111 111),Z302⟩,⟨(R Z1097 u30 30),(R Z4875 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2001,Z5813,Z2001,Z2001⟩,⟨(R u53 Z2820 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4016 u78 78),(R (R (R Z7841 u64 64) u111 111) u128 128),(R Z491 u78 78)⟩,⟨Z1218,Z5072,Z1218,Z1218⟩,⟨Z2181,Z6156,Z2181,Z2181⟩,⟨(R u57 Z2954 57),Z7047,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4346 u27 27) u91 91),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1533,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1533,Z1533⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6402,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7199 u111 111),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3596,(R Z7476 u111 111),(R u4 Z154 4)⟩,⟨Z950,(R Z4758 u78 78),Z950,Z950⟩,⟨(R u4 Z1837 4),Z5582,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z6737,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z334,Z3801,(R (R (R Z7731 u64 64) u111 111) u128 128),Z334⟩,⟨Z1119,(R (R Z4922 u27 27) u91 91),Z1119,Z1119⟩,⟨Z2036,Z5871,Z2036,Z2036⟩,⟨Z2878,(R Z6907 u30 30),Z2878,Z2878⟩⟩,⟨⟨Z546,Z4080,Z546,Z546⟩,⟨(R Z1282 u91 91),(R Z5149 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2219,Z6226,Z2219,Z2219⟩,⟨(R u57 Z3013 57),Z7078,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z719,Z4398,Z719,Z719⟩,⟨Z1568,Z5408,Z1568,Z1568⟩,⟨(R u112 Z2491 112),(R Z6481 u111 111),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3376,(R Z7262 u111 111),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3430,(R Z7358 u30 30),(R u1 Z8 1)⟩,⟨(R Z756 u111 111),Z4597,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5467 u27 27) u91 91),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2585,Z6586,Z2585,Z2585⟩⟩,⟨⟨Z175,Z3686,Z7574,Z175⟩,⟨(R u68 Z1004 68),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1952 102),Z5743,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u117 Z2749 117),Z6779,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3875,(R Z7779 u111 111),(R u68 Z379 68)⟩,⟨Z1157,(R Z4971 u109 109),Z1157,Z1157⟩,⟨(R u112 Z2076 112),Z6034,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2918 57),(R Z6972 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4190,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1339,(R (R Z5220 u27 27) u91 91),Z1339,Z1339⟩,⟨(R u112 Z2269 112),(R (R Z6292 u64 64) u128 128),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7141,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,(R Z7392 u111 111),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z4692,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1750 102),(R (R Z5495 u27 27) u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2659,Z6654,Z2659,Z2659⟩⟩,⟨⟨Z249,Z3729,Z7641,Z249⟩,⟨(R u117 Z1053 117),(R Z4857 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1973 102),(R Z5791 u109 109),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 Z2786 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z440,(R Z3985 u78 78),Z7818,Z440⟩,⟨Z1180,Z5028,Z1180,Z1180⟩,⟨Z2157,Z6102,Z2157,Z2157⟩,⟨(R u121 Z2938 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4328 u27 27) u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1475,(R Z5286 u109 109),Z1475,Z1475⟩,⟨Z2318,(R (R Z6346 u64 64) u128 128),Z2318,Z2318⟩,⟨(R Z3207 u128 128),(R Z7178 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3540,(R Z7449 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨Z905,(R Z4737 u78 78),Z905,Z905⟩,⟨Z1815,Z5547,Z1815,Z1815⟩,⟨Z2696,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2696,Z2696⟩⟩,⟨⟨Z307,Z3763,(R (R Z7681 u64 64) u128 128),Z307⟩,⟨Z1103,(R (R Z4882 u78 78) u109 109),Z1103,Z1103⟩,⟨Z2009,(R Z5826 u109 109),Z2009,Z2009⟩,⟨(R u117 Z2834 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4028 u78 78),(R (R (R Z7850 u64 64) u111 111) u128 128),(R Z514 u27 27)⟩,⟨(R Z1230 u96 96),(R (R (R Z5094 u27 27) u91 91) u109 109),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2186,(R (R Z6168 u64 64) u128 128),Z2186,Z2186⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7056,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z707,(R (R Z4353 u27 27) u91 91),Z707,Z707⟩,⟨(R Z1548 u96 96),Z5330,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2414,Z6422,Z2414,Z2414⟩,⟨Z3337,Z7223,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3618,(R (R Z7485 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R Z967 u91 91),(R Z4764 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1853 68),Z5713,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R Z6745 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3826,(R Z7743 u30 30),(R u4 Z341 4)⟩,⟨Z1124,Z4941,Z1124,Z1124⟩,⟨(R Z2055 u48 48),Z5966,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2884 u64 64),Z6917,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4098,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1304,(R Z5168 u109 109),Z1304,Z1304⟩,⟨Z2230,Z6236,Z2230,Z2230⟩,⟨(R u121 Z3036 121),Z7089,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z723,(R Z4524 u109 109),Z723,Z723⟩,⟨Z1594,(R (R Z5421 u27 27) u91 91),Z1594,Z1594⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R Z6492 u64 64) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩,⟨Z3384,(R (R Z7282 u64 64) u128 128),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3446,Z7366,(R u1 Z14 1)⟩,⟨(R u32 Z764 32),Z4617,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u65 Z1694 65),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,(R (R Z6600 u64 64) u128 128),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z202 65),Z3692,(R (R Z7587 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1959 102),Z5749,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2753,(R Z6783 u30 30),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z392 1),Z3879,(R Z7788 u111 111),(R u1 Z392 1)⟩,⟨Z1162,(R Z5004 u109 109),Z1162,Z1162⟩,⟨(R u57 Z2095 57),Z6046,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2926 57),(R Z6989 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z609,Z4210,Z609,Z609⟩,⟨(R u32 Z1406 32),Z5233,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6306,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7151 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,Z7405,(R u65 Z32 65)⟩,⟨Z864,Z4714,Z864,Z864⟩,⟨Z1782,(R (R Z5502 u27 27) u91 91),Z1782,Z1782⟩,⟨Z2663,(R (R Z6670 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u102 Z264 102),Z3737,(R (R Z7649 u30 30) u111 111),(R u102 Z264 102)⟩,⟨(R u117 Z1062 117),(R Z4862 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,Z5802,Z1977,Z1977⟩,⟨Z2806,(R (R Z6845 u30 30) u111 111),Z2806,Z2806⟩⟩,⟨⟨Z462,(R Z3993 u78 78),(R Z7824 u111 111),Z462⟩,⟨Z1186,(R Z5035 u109 109),Z1186,Z1186⟩,⟨Z2166,Z6118,Z2166,Z2166⟩,⟨(R u121 Z2942 121),(R Z7031 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z656,(R (R Z4334 u27 27) u91 91),Z656,Z656⟩,⟨Z1485,Z5301,Z1485,Z1485⟩,⟨Z2348,(R Z6362 u30 30),Z2348,Z2348⟩,⟨(R Z3232 u64 64),(R (R Z7187 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3582,Z7457,(R u68 (R u65 Z116 65) 68)⟩,⟨Z914,(R (R Z4743 u78 78) u109 109),Z914,Z914⟩,⟨(R u4 Z1822 4),Z5557,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2701 124),Z6714,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z321,Z3784,(R Z7688 u30 30),Z321⟩,⟨Z1108,(R Z4896 u78 78),Z1108,Z1108⟩,⟨Z2022,(R Z5833 u109 109),Z2022,Z2022⟩,⟨(R u117 Z2844 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z523,(R Z4033 u78 78),Z523,Z523⟩,⟨(R Z1234 u96 96),(R (R Z5100 u27 27) u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2194,Z6178,Z2194,Z2194⟩,⟨(R u121 Z2978 121),Z7064,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z711,(R (R Z4361 u27 27) u91 91),Z711,Z711⟩,⟨Z1553,(R Z5382 u109 109),Z1553,Z1553⟩,⟨Z2418,Z6442,Z2418,Z2418⟩,⟨Z3352,Z7244,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3635,Z7497,(R u68 Z163 68)⟩,⟨(R u4 Z973 4),(R Z4773 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),Z5719,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),Z6757,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3830,(R (R Z7751 u30 30) u111 111),(R u4 Z351 4)⟩,⟨Z1128,(R (R Z4955 u27 27) u91 91),Z1128,Z1128⟩,⟨(R u102 Z2060 102),Z5982,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2898,(R (R Z6931 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z563 4),Z4116,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1317,Z5188,Z1317,Z1317⟩,⟨(R Z2238 u111 111),(R Z6254 u30 30),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3087 124),(R Z7108 u30 30),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z733,Z4538,Z733,Z733⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5426 u27 27) u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),(R Z6522 u111 111),(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,⟨Z3390,(R (R Z7292 u64 64) u128 128),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,(R (R Z7376 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z780 u48 48),(R Z4644 u109 109),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1706,(R (R Z5479 u27 27) u91 91),Z1706,Z1706⟩,⟨Z2623,(R (R Z6628 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z212 65),Z3713,(R (R Z7604 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1018,(R Z4817 u78 78),Z1018,Z1018⟩,⟨(R u102 Z1964 102),Z5760,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u53 Z2758 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3883,(R (R Z7796 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1169,Z5011,Z1169,Z1169⟩,⟨(R u121 Z2123 121),Z6074,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),(R Z7006 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z621,Z4238,Z621,Z621⟩,⟨(R (R Z1441 u91 91) u96 96),Z5266,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2279 112),Z6322,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3179 u64 64),(R (R Z7162 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3506,Z7428,(R u4 (R u1 Z37 1) 4)⟩,⟨Z887,Z4719,Z887,Z887⟩,⟨Z1796,Z5532,Z1796,Z1796⟩,⟨Z2670,Z6682,Z2670,Z2670⟩⟩,⟨⟨Z289,Z3742,(R (R Z7659 u64 64) u128 128),Z289⟩,⟨(R u117 Z1069 117),(R (R Z4868 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1986,Z5807,Z1986,Z1986⟩,⟨(R u53 Z2810 53),(R Z6853 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z482,(R Z4009 u78 78),(R (R Z7832 u64 64) u128 128),Z482⟩,⟨Z1209,Z5056,Z1209,Z1209⟩,⟨Z2176,Z6142,Z2176,Z2176⟩,⟨Z2946,Z7037,Z2946,Z2946⟩⟩,⟨⟨Z663,(R (R (R Z4338 u27 27) u91 91) u109 109),Z663,Z663⟩,⟨Z1497,Z5308,Z1497,Z1497⟩,⟨Z2367,(R Z6390 u111 111),Z2367,Z2367⟩,⟨Z3237,(R Z7192 u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3591,(R (R Z7467 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R Z938 u27 27),(R Z4749 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1831 4),(R Z5564 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2709 124),(R Z6728 u111 111),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z329,Z3791,(R Z7702 u111 111),Z329⟩,⟨Z1115,(R Z4903 u78 78),Z1115,Z1115⟩,⟨(R Z2027 u111 111),Z5859,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2848 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z541,(R Z4048 u78 78),Z541,Z541⟩,⟨(R u121 Z1270 121),(R Z5140 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z6214,Z2210,Z2210⟩,⟨(R u121 Z2982 121),Z7071,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z715,(R (R Z4365 u27 27) u91 91),Z715,Z715⟩,⟨(R u32 Z1561 32),(R Z5393 u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2423 u48 48),Z6466,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3359,(R Z7250 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3642,Z7518,(R u68 Z167 68)⟩,⟨(R u4 Z982 4),(R Z4780 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1865,Z5724,Z1865,Z1865⟩,⟨(R u117 Z2740 117),Z6765,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3839,(R Z7759 u30 30),(R u68 Z365 68)⟩,⟨Z1135,(R (R Z4960 u27 27) u91 91),Z1135,Z1135⟩,⟨(R u112 Z2065 112),Z6002,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2907 u128 128),Z6937,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4124,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1326,(R (R Z5208 u27 27) u91 91),Z1326,Z1326⟩,⟨Z2242,Z6270,Z2242,Z2242⟩,⟨(R u124 Z3098 124),(R (R Z7127 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z739,Z4551,Z739,Z739⟩,⟨(R u32 Z1611 32),(R (R Z5454 u27 27) u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6542 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3417,Z7303,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3425,(R (R Z7342 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R Z753 u111 111),Z4568,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5462 u27 27) u91 91),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2576,(R Z6562 u30 30),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z172 68),Z3682,(R (R (R Z7565 u64 64) u111 111) u128 128),(R u68 Z172 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5731 u109 109),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2745 117),Z6775,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3868,(R (R (R Z7768 u30 30) u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1154,Z4968,Z1154,Z1154⟩,⟨(R u112 (R u102 Z2071 102) 112),Z6022,(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨(R u57 Z2914 57),(R Z6961 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4174,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1336,(R (R Z5216 u27 27) u91 91),Z1336,Z1336⟩,⟨(R Z2266 u60 60),(R Z6284 u111 111),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7134 u30 30) u111 111),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3472,(R (R Z7387 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),Z4686,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1743 102),(R (R (R Z5486 u27 27) u91 91) u109 109),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2646,Z6646,Z2646,Z2646⟩⟩,⟨⟨Z225,Z3725,(R (R (R Z7631 u64 64) u111 111) u128 128),Z225⟩,⟨(R u53 Z1033 53),(R Z4853 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u102 Z1970 102),Z5785,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u117 Z2783 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3934,(R Z7805 u111 111),(R u65 Z430 65)⟩,⟨Z1177,(R Z5021 u109 109),Z1177,Z1177⟩,⟨Z2149,Z6094,Z2149,Z2149⟩,⟨(R u121 Z2935 121),Z7017,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4314 u27 27) u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1472 u30 30),Z5281,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2299,(R Z6338 u111 111),Z2299,Z2299⟩,⟨Z3204,(R (R Z7172 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3534,(R Z7441 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨Z899,(R Z4734 u78 78),Z899,Z899⟩,⟨Z1808,Z5541,Z1808,Z1808⟩,⟨(R Z2692 u60 60),(R (R Z6698 u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z303,Z3754,(R (R Z7672 u64 64) u128 128),Z303⟩,⟨(R Z1098 u30 30),(R (R Z4878 u78 78) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2002,Z5816,Z2002,Z2002⟩,⟨(R u53 Z2821 53),(R Z6871 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4020 u78 78) u109 109),(R (R Z7842 u64 64) u128 128),(R Z492 u78 78)⟩,⟨Z1221,(R (R Z5091 u27 27) u91 91),Z1221,Z1221⟩,⟨Z2183,(R Z6158 u111 111),Z2183,Z2183⟩,⟨(R u57 Z2955 57),Z7049,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4349 u27 27) u91 91),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1535,(R (R Z5321 u27 27) u91 91),Z1535,Z1535⟩,⟨(R u102 Z2391 102),Z6406,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R Z3263 u111 111),Z7200,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3613,(R (R Z7478 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z956,(R Z4759 u78 78),Z956,Z956⟩,⟨(R u4 Z1838 4),Z5586,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),(R Z6738 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3803,(R Z7737 u30 30),(R u4 Z335 4)⟩,⟨Z1120,Z4926,Z1120,Z1120⟩,⟨Z2040,Z5954,Z2040,Z2040⟩,⟨(R Z2880 u64 64),Z6910,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4084,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1288,(R Z5157 u109 109),Z1288,Z1288⟩,⟨Z2223,(R (R Z6230 u64 64) u128 128),Z2223,Z2223⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7079 u111 111),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z720,Z4404,Z720,Z720⟩,⟨Z1569,Z5414,Z1569,Z1569⟩,⟨(R u112 Z2493 112),Z6486,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3378,(R (R Z7264 u64 64) u128 128),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3441,(R (R Z7359 u30 30) u111 111),(R u1 Z11 1)⟩,⟨(R Z757 u111 111),Z4600,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5469 u27 27) u91 91),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2601,Z6588,Z2601,Z2601⟩⟩,⟨⟨(R u1 Z176 1),Z3689,Z7576,(R u1 Z176 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1954 102),Z5745,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2750 117),Z6780,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z384,Z3876,(R (R Z7781 u64 64) u128 128),Z384⟩,⟨Z1158,Z4978,Z1158,Z1158⟩,⟨Z2083,Z6038,Z2083,Z2083⟩,⟨(R u57 Z2920 57),Z6975,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z599,(R (R Z4194 u27 27) u91 91),Z599,Z599⟩,⟨Z1340,(R (R Z5221 u27 27) u91 91),Z1340,Z1340⟩,⟨Z2270,Z6294,Z2270,Z2270⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7142 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,(R (R Z7394 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z4702,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1755 102),(R (R Z5497 u27 27) u91 91),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2660,Z6658,Z2660,Z2660⟩⟩,⟨⟨(R Z250 u38 38),Z3732,(R (R Z7642 u64 64) u128 128),(R Z250 u38 38)⟩,⟨(R u117 Z1056 117),(R Z4858 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1974 102),(R Z5792 u109 109),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z6839 u30 30),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨Z452,(R (R (R Z3990 u27 27) u78 78) u91 91),Z7819,Z452⟩,⟨Z1181,(R Z5031 u109 109),Z1181,Z1181⟩,⟨Z2159,Z6106,Z2159,Z2159⟩,⟨(R u121 Z2939 121),Z7023,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4329 u27 27) u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1476,(R Z5288 u109 109),Z1476,Z1476⟩,⟨Z2319,(R (R Z6348 u64 64) u128 128),Z2319,Z2319⟩,⟨(R Z3208 u128 128),Z7179,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3550,(R (R Z7450 u30 30) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨Z908,(R Z4740 u78 78),Z908,Z908⟩,⟨Z1816,Z5549,Z1816,Z1816⟩,⟨(R u124 Z2697 124),(R (R (R Z6708 u64 64) u111 111) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z315,Z3775,(R (R Z7684 u64 64) u128 128),Z315⟩,⟨Z1104,(R Z4890 u78 78),Z1104,Z1104⟩,⟨Z2010,(R Z5827 u109 109),Z2010,Z2010⟩,⟨(R u117 Z2835 117),(R Z6878 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z515,(R Z4030 u78 78),(R (R Z7851 u64 64) u128 128),Z515⟩,⟨Z1231,(R (R Z5096 u27 27) u91 91),Z1231,Z1231⟩,⟨Z2187,Z6170,Z2187,Z2187⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7057,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z708,(R (R Z4354 u27 27) u91 91),Z708,Z708⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5365 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2415,Z6426,Z2415,Z2415⟩,⟨Z3339,(R Z7228 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3619,(R Z7486 u111 111),(R u68 Z160 68)⟩,⟨(R Z968 u91 91),(R Z4766 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1854 68),Z5715,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3827,(R Z7744 u30 30),(R u4 Z345 4)⟩,⟨Z1125,Z4942,Z1125,Z1125⟩,⟨(R (R Z2056 u38 38) u48 48),Z5970,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R Z2885 u64 64),Z6920,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4102,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1310 u30 30),(R Z5170 u109 109),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2235,Z6238,Z2235,Z2235⟩,⟨(R u121 Z3037 121),Z7091,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z724,Z4529,Z724,Z724⟩,⟨Z1595,(R (R Z5422 u27 27) u91 91),Z1595,Z1595⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6506,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3385,(R Z7287 u111 111),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3451,(R Z7367 u111 111),(R u1 Z15 1)⟩,⟨(R u32 Z766 32),Z4620,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u65 Z1698 65),(R (R Z5475 u27 27) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2609,Z6602,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z206 65),Z3694,(R Z7588 u30 30),(R u65 Z206 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1961 102),Z5752,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u53 Z2754 53),Z6784,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3880,(R (R Z7790 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1163,Z5007,Z1163,Z1163⟩,⟨(R u121 Z2112 121),Z6050,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2927 57),(R Z6992 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z615,Z4220,Z615,Z615⟩,⟨(R (R Z1418 u27 27) u60 60),Z5234,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u112 Z2275 112),(R Z6310 u30 30),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7155 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3501,Z7407,(R u65 Z33 65)⟩,⟨Z879,Z4716,Z879,Z879⟩,⟨Z1787,(R (R Z5504 u27 27) u91 91),Z1787,Z1787⟩,⟨Z2665,(R (R Z6672 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u102 Z270 102),Z3738,(R (R (R Z7651 u30 30) u64 64) u128 128),(R u102 Z270 102)⟩,⟨(R u117 Z1064 117),(R Z4863 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1981,Z5803,Z1981,Z1981⟩,⟨(R u53 Z2807 53),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z464,(R Z4005 u78 78),(R Z7827 u111 111),Z464⟩,⟨(R u32 Z1191 32),Z5043,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2167,Z6122,Z2167,Z2167⟩,⟨(R u121 Z2943 121),(R (R Z7033 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z657,(R (R Z4335 u27 27) u91 91),Z657,Z657⟩,⟨Z1487,Z5302,Z1487,Z1487⟩,⟨Z2354,Z6366,Z2354,Z2354⟩,⟨(R Z3233 u64 64),Z7188,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3585,(R Z7458 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨Z915,(R Z4745 u78 78),Z915,Z915⟩,⟨(R u4 Z1825 4),Z5558,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2703 124),Z6715,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z322,Z3786,(R Z7693 u30 30),Z322⟩,⟨Z1110,(R Z4897 u78 78),Z1110,Z1110⟩,⟨(R Z2024 u111 111),(R Z5834 u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2845 117),Z6885,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z526,(R Z4044 u78 78),Z526,Z526⟩,⟨Z1235,(R (R Z5101 u27 27) u91 91),Z1235,Z1235⟩,⟨Z2196,Z6182,Z2196,Z2196⟩,⟨(R u121 Z2979 121),(R Z7065 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z712,(R (R Z4362 u27 27) u91 91),Z712,Z712⟩,⟨(R u32 Z1555 32),Z5385,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2419,(R (R Z6446 u64 64) u128 128),Z2419,Z2419⟩,⟨Z3353,(R Z7245 u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3637,(R Z7502 u30 30),(R u68 Z164 68)⟩,⟨(R u4 Z976 4),(R (R Z4776 u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),Z5720,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2737 117),Z6760,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3833,(R (R (R Z7753 u30 30) u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1129,(R (R Z4956 u27 27) u91 91),Z1129,Z1129⟩,⟨(R u112 Z2061 112),Z5986,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2901,Z6934,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z564 4),Z4118,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1319,Z5189,Z1319,Z1319⟩,⟨Z2239,(R Z6256 u30 30),Z2239,Z2239⟩,⟨(R u124 Z3088 124),Z7110,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z734,Z4548,Z734,Z734⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5427 u27 27) u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R u112 Z2506 112) u128 128),Z6526,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3412,Z7295,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R Z7380 u111 111),(R u65 Z20 65)⟩,⟨(R u112 Z791 112),(R Z4646 u109 109),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1712,(R (R Z5480 u27 27) u91 91),Z1712,Z1712⟩,⟨Z2634,Z6630,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z213 65),Z3718,Z7608,(R u65 Z213 65)⟩,⟨Z1023,(R Z4825 u78 78),Z1023,Z1023⟩,⟨(R u102 Z1965 102),(R Z5762 u109 109),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u53 Z2760 53),Z6800,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3884,Z7797,(R u65 Z422 65)⟩,⟨Z1172,(R Z5013 u109 109),Z1172,Z1172⟩,⟨(R u121 Z2125 121),Z6078,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2931 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z622,Z4246,Z622,Z622⟩,⟨Z1447,(R Z5269 u109 109),Z1447,Z1447⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6326,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7164 u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3527,Z7430,(R u4 (R u1 Z38 1) 4)⟩,⟨Z888,Z4729,Z888,Z888⟩,⟨Z1797,Z5533,Z1797,Z1797⟩,⟨Z2672,(R (R Z6686 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z290,Z3745,Z7663,Z290⟩,⟨Z1070,(R Z4870 u78 78),Z1070,Z1070⟩,⟨Z1992,Z5809,Z1992,Z1992⟩,⟨(R u53 Z2817 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4011 u78 78),(R Z7834 u111 111),(R Z487 u78 78)⟩,⟨Z1211,(R (R Z5058 u27 27) u91 91),Z1211,Z1211⟩,⟨Z2177,Z6146,Z2177,Z2177⟩,⟨(R u57 Z2951 57),Z7038,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z665,(R (R (R Z4339 u27 27) u91 91) u109 109),Z665,Z665⟩,⟨Z1498,Z5309,Z1498,Z1498⟩,⟨(R (R Z2370 u38 38) u48 48),Z6394,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7193,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3593,Z7468,(R u4 Z151 4)⟩,⟨Z940,(R Z4750 u78 78),Z940,Z940⟩,⟨(R u4 Z1833 4),(R Z5565 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2710 124),Z6733,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z330,Z3794,(R (R Z7704 u64 64) u128 128),Z330⟩,⟨Z1116,Z4904,Z1116,Z1116⟩,⟨(R Z2028 u111 111),Z5862,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2857,Z6902,Z2857,Z2857⟩⟩,⟨⟨(R Z543 u91 91),Z4054,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u121 Z1271 121),Z5144,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,Z6218,Z2212,Z2212⟩,⟨Z2999,(R Z7072 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z716,(R (R Z4366 u27 27) u91 91),Z716,Z716⟩,⟨(R u32 Z1562 32),(R Z5395 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2424 u48 48),Z6470,(R Z2424 u48 48),(R Z2424 u48 48)⟩,⟨Z3372,(R Z7252 u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3644,(R (R (R Z7530 u30 30) u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u4 Z984 4),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,(R Z5726 u109 109),Z1871,Z1871⟩,⟨(R u117 Z2741 117),Z6767,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3841,(R (R Z7760 u30 30) u111 111),(R u68 Z366 68)⟩,⟨Z1137,(R (R Z4961 u27 27) u91 91),Z1137,Z1137⟩,⟨Z2066,Z6006,Z2066,Z2066⟩,⟨Z2908,Z6940,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4130 u27 27) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1328,(R (R Z5211 u27 27) u91 91),Z1328,Z1328⟩,⟨Z2246,Z6274,Z2246,Z2246⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7128 u30 30),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z742,Z4552,Z742,Z742⟩,⟨(R u32 Z1612 32),(R (R Z5455 u27 27) u91 91),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6546 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3418,(R Z7304 u111 111),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,(R (R Z7352 u64 64) u128 128),(R u1 Z6 1)⟩,⟨(R Z754 u111 111),Z4573,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5463 u27 27) u91 91),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2581,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2581,Z2581⟩⟩,⟨⟨(R u68 Z173 68),Z3683,Z7567,(R u68 Z173 68)⟩,⟨(R u68 Z999 68),(R (R (R Z4803 u27 27) u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z5741,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2747 117),(R Z6776 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3873,(R Z7773 u111 111),(R u68 Z377 68)⟩,⟨Z1155,Z4969,Z1155,Z1155⟩,⟨(R u102 Z2072 102),(R (R Z6026 u64 64) u128 128),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2916 57),Z6964,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4182,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1337,(R (R Z5217 u27 27) u91 91),Z1337,Z1337⟩,⟨(R (R Z2267 u48 48) u60 60),Z6286,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R (R Z7136 u30 30) u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3475,(R Z7389 u111 111),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z4689,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1744 102),(R (R (R Z5487 u27 27) u91 91) u109 109),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2648,(R (R Z6650 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨Z228,Z3726,(R (R Z7632 u64 64) u128 128),Z228⟩,⟨(R u53 Z1038 53),(R Z4854 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z1971 102),Z5788,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u117 Z2784 117),Z6833,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3977 u78 78),Z7806,(R u65 Z431 65)⟩,⟨Z1178,Z5025,Z1178,Z1178⟩,⟨Z2151,(R (R Z6098 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u121 Z2936 121),Z7018,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4326 u27 27) u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1473,Z5283,Z1473,Z1473⟩,⟨Z2310,(R Z6340 u111 111),Z2310,Z2310⟩,⟨(R Z3205 u128 128),Z7173,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3536,(R (R Z7443 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z901,(R Z4735 u78 78),Z901,Z901⟩,⟨Z1813,(R Z5543 u109 109),Z1813,Z1813⟩,⟨Z2693,(R (R Z6700 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨Z304,Z3756,Z7674,Z304⟩,⟨(R Z1100 u30 30),(R (R Z4879 u78 78) u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2003,(R Z5823 u109 109),Z2003,Z2003⟩,⟨(R u53 Z2822 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z493,(R Z4025 u78 78),(R (R Z7845 u64 64) u128 128),Z493⟩,⟨Z1224,(R (R Z5092 u27 27) u91 91),Z1224,Z1224⟩,⟨Z2184,Z6162,Z2184,Z2184⟩,⟨(R u57 Z2956 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z705,(R (R Z4350 u27 27) u91 91),Z705,Z705⟩,⟨Z1544,(R (R Z5325 u27 27) u91 91),Z1544,Z1544⟩,⟨Z2412,(R Z6410 u30 30),Z2412,Z2412⟩,⟨Z3319,(R (R Z7201 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3614,(R (R Z7482 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R Z964 u91 91),(R (R Z4760 u78 78) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1848 68),Z5708,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z6739,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3806,(R (R Z7738 u30 30) u111 111),(R u4 Z339 4)⟩,⟨Z1121,Z4936,Z1121,Z1121⟩,⟨(R (R Z2052 u38 38) u48 48),Z5958,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R Z2881 u64 64),(R Z6914 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4088,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1296,Z5161,Z1296,Z1296⟩,⟨Z2224,(R (R Z6232 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7081 u64 64) u128 128),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z721,Z4513,Z721,Z721⟩,⟨Z1573,Z5417,Z1573,Z1573⟩,⟨(R u112 Z2495 112),(R (R Z6489 u64 64) u128 128),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3380,Z7272,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3443,(R (R (R Z7361 u30 30) u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z758,Z4608,Z758,Z758⟩,⟨(R u1 Z1663 1),(R (R Z5471 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R Z6592 u111 111),Z2602,Z2602⟩⟩,⟨⟨(R u1 Z180 1),Z3690,(R (R Z7577 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 Z1955 102),Z5746,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u117 Z2751 117),Z6781,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z387,Z3877,(R Z7784 u111 111),Z387⟩,⟨Z1160,Z5002,Z1160,Z1160⟩,⟨(R u57 Z2086 57),Z6040,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2921 57),Z6976,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z602,(R (R Z4196 u27 27) u91 91),Z602,Z602⟩,⟨Z1394,Z5224,Z1394,Z1394⟩,⟨(R u124 Z2271 124),Z6298,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7144 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,(R (R (R Z7396 u64 64) u111 111) u128 128),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z4704,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,(R (R Z5498 u27 27) u91 91),Z1762,Z1762⟩,⟨Z2661,(R Z6662 u111 111),Z2661,Z2661⟩⟩,⟨⟨(R Z251 u38 38),Z3733,(R Z7643 u30 30),(R Z251 u38 38)⟩,⟨(R u117 Z1058 117),(R Z4859 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1975 102),(R Z5794 u109 109),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u117 Z2788 117),(R Z6843 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z459,(R (R (R Z3991 u27 27) u78 78) u91 91),Z7821,Z459⟩,⟨Z1182,(R Z5032 u109 109),Z1182,Z1182⟩,⟨Z2161,Z6110,Z2161,Z2161⟩,⟨(R u121 Z2940 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z653,(R (R Z4330 u27 27) u91 91),Z653,Z653⟩,⟨Z1479,(R Z5290 u109 109),Z1479,Z1479⟩,⟨Z2320,Z6350,Z2320,Z2320⟩,⟨Z3209,Z7184,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3566,(R (R (R Z7452 u30 30) u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z911,(R Z4741 u78 78),Z911,Z911⟩,⟨Z1817,(R Z5551 u109 109),Z1817,Z1817⟩,⟨Z2698,(R (R Z6710 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨Z316,Z3778,(R (R (R Z7686 u64 64) u111 111) u128 128),Z316⟩,⟨Z1105,(R Z4892 u78 78),Z1105,Z1105⟩,⟨Z2013,(R Z5830 u109 109),Z2013,Z2013⟩,⟨(R u117 Z2836 117),(R (R Z6880 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4031 u78 78),(R (R (R Z7852 u64 64) u111 111) u128 128),(R Z517 u27 27)⟩,⟨(R Z1232 u96 96),(R (R Z5097 u27 27) u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2188,Z6172,Z2188,Z2188⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7058 u30 30),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z709,(R (R Z4355 u27 27) u91 91),Z709,Z709⟩,⟨(R (R Z1550 u78 78) u96 96),Z5369,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2416,Z6430,Z2416,Z2416⟩,⟨Z3341,Z7234,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3620,(R (R (R Z7487 u64 64) u111 111) u128 128),(R u68 Z161 68)⟩,⟨(R Z969 u91 91),(R Z4767 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1857 68),Z5716,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2732 53),Z6749,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3828,(R (R (R Z7747 u30 30) u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1126,Z4946,Z1126,Z1126⟩,⟨(R u112 (R u102 Z2058 102) 112),Z5974,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨Z2892,Z6923,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z560 4),Z4104,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1315,Z5182,Z1315,Z1315⟩,⟨(R Z2236 u111 111),Z6246,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3039 121),(R (R Z7094 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z725,Z4530,Z725,Z725⟩,⟨Z1599,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1599,Z1599⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6518,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3386,(R (R Z7289 u64 64) u128 128),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3454,(R (R Z7369 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u32 Z770 32),(R Z4634 u109 109),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1700 65),(R (R Z5476 u27 27) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6614,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z207 65),Z3696,(R (R (R Z7596 u30 30) u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u68 Z1015 68),(R Z4815 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1962 102),(R Z5753 u109 109),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2755 53),Z6787,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3881,(R (R Z7793 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1164,Z5008,Z1164,Z1164⟩,⟨(R u121 Z2117 121),Z6054,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2928 57),(R (R Z6998 u30 30) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z619,(R Z4224 u109 109),Z619,Z619⟩,⟨(R u124 Z1435 124),Z5259,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2276 124),(R Z6312 u30 30),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7157 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,Z7419,(R u65 Z34 65)⟩,⟨Z882,Z4717,Z882,Z882⟩,⟨Z1788,(R (R Z5505 u27 27) u91 91),Z1788,Z1788⟩,⟨Z2666,Z6674,Z2666,Z2666⟩⟩,⟨⟨(R Z275 u78 78),Z3739,Z7656,(R Z275 u78 78)⟩,⟨(R u117 Z1065 117),(R Z4864 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1982,Z5805,Z1982,Z1982⟩,⟨(R u53 Z2808 53),Z6850,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z466,(R Z4007 u78 78),(R (R Z7829 u64 64) u128 128),Z466⟩,⟨(R u32 Z1197 32),Z5047,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2173,(R Z6130 u30 30),Z2173,Z2173⟩,⟨(R u121 Z2944 121),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z659,(R (R Z4336 u27 27) u91 91),Z659,Z659⟩,⟨Z1495,Z5303,Z1495,Z1495⟩,⟨Z2355,Z6374,Z2355,Z2355⟩,⟨(R Z3234 u64 64),Z7189,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3586,(R (R Z7460 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z917,(R Z4746 u78 78),Z917,Z917⟩,⟨(R u4 Z1827 4),(R Z5560 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2706 124),Z6716,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z327,Z3787,(R (R (R Z7696 u30 30) u64 64) u128 128),Z327⟩,⟨Z1113,(R Z4899 u78 78),Z1113,Z1113⟩,⟨(R Z2025 u111 111),(R Z5837 u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2846 117),Z6895,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z532,(R Z4045 u78 78),Z532,Z532⟩,⟨(R u57 Z1242 57),Z5105,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6200,Z2198,Z2198⟩,⟨(R u121 Z2980 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z713,(R (R Z4363 u27 27) u91 91),Z713,Z713⟩,⟨(R u32 Z1556 32),Z5386,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2420,(R (R Z6448 u64 64) u128 128),Z2420,Z2420⟩,⟨Z3355,(R (R Z7247 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3639,Z7508,(R u68 Z165 68)⟩,⟨(R u4 Z978 4),(R Z4778 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),Z5721,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2738 117),(R Z6761 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3835,(R (R Z7756 u30 30) u111 111),(R u4 Z353 4)⟩,⟨Z1130,(R (R Z4957 u27 27) u91 91),Z1130,Z1130⟩,⟨Z2062,(R Z5990 u30 30),Z2062,Z2062⟩,⟨Z2904,Z6935,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z566 4),Z4120,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1320,Z5199,Z1320,Z1320⟩,⟨(R Z2240 u111 111),Z6260,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3092 124),(R (R Z7117 u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z736,Z4549,Z736,Z736⟩,⟨(R Z1603 u96 96),(R (R Z5429 u27 27) u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6530 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R Z7297 u30 30),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R (R Z7382 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u112 Z793 112),Z4676,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R Z1734 u38 38),(R (R (R Z5482 u27 27) u91 91) u109 109),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2635,Z6634,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z214 65),Z3719,Z7619,(R u65 Z214 65)⟩,⟨(R u53 Z1027 53),(R Z4849 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1966 102),(R Z5764 u109 109),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2762 53),(R Z6815 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3885,(R Z7800 u111 111),(R u65 Z424 65)⟩,⟨Z1174,Z5017,Z1174,Z1174⟩,⟨(R Z2131 u109 109),Z6082,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2932 121),Z7009,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z623,Z4248,Z623,Z623⟩,⟨(R Z1469 u30 30),Z5273,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u124 Z2282 124),Z6330,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7167 u111 111),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3528,(R (R Z7433 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z890,Z4730,Z890,Z890⟩,⟨Z1802,(R Z5534 u109 109),Z1802,Z1802⟩,⟨Z2673,(R (R Z6688 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z291,Z3749,(R (R Z7666 u64 64) u128 128),Z291⟩,⟨Z1076,(R Z4872 u78 78),Z1076,Z1076⟩,⟨Z1995,Z5810,Z1995,Z1995⟩,⟨(R u53 Z2818 53),Z6859,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4012 u78 78),(R Z7837 u111 111),(R Z488 u78 78)⟩,⟨Z1212,(R Z5065 u109 109),Z1212,Z1212⟩,⟨Z2178,Z6150,Z2178,Z2178⟩,⟨(R u57 Z2952 57),Z7042,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z667,(R (R (R Z4340 u27 27) u91 91) u109 109),Z667,Z667⟩,⟨Z1499,Z5312,Z1499,Z1499⟩,⟨(R u112 (R u102 Z2385 102) 112),(R (R Z6398 u64 64) u128 128),(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨(R Z3259 u128 128),Z7196,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3594,(R Z7471 u111 111),(R u4 Z152 4)⟩,⟨Z944,(R (R (R Z4753 u27 27) u78 78) u91 91),Z944,Z944⟩,⟨(R u4 Z1834 4),Z5575,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2715,Z6734,Z2715,Z2715⟩⟩,⟨⟨Z332,Z3797,(R (R Z7722 u64 64) u128 128),Z332⟩,⟨Z1117,(R (R Z4906 u27 27) u91 91),Z1117,Z1117⟩,⟨(R Z2029 u111 111),Z5865,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2859,Z6904,Z2859,Z2859⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4062 u27 27) u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u121 Z1279 121),Z5146,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2215,(R Z6222 u111 111),Z2215,Z2215⟩,⟨(R u57 Z3010 57),Z7073,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z717,(R (R Z4367 u27 27) u91 91),Z717,Z717⟩,⟨(R u32 Z1563 32),(R Z5396 u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2425 u48 48),Z6478,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3373,(R (R Z7254 u30 30) u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3645,(R Z7536 u111 111),(R u68 Z169 68)⟩,⟨(R u4 Z986 4),(R Z4789 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),(R Z5727 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2742 117),Z6768,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3854,(R (R (R Z7762 u30 30) u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1146,(R (R Z4962 u27 27) u91 91),Z1146,Z1146⟩,⟨(R u112 (R u102 Z2067 102) 112),Z6010,(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,⟨(R Z2909 u128 128),(R Z6943 u111 111),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4146,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1330,(R (R Z5212 u27 27) u91 91),Z1330,Z1330⟩,⟨(R (R Z2263 u48 48) u60 60),Z6278,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7129 u30 30),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z743,Z4553,Z743,Z743⟩,⟨(R u32 Z1614 32),(R (R (R Z5456 u27 27) u91 91) u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6554 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3420,(R (R Z7306 u64 64) u128 128),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3428,(R Z7353 u30 30),(R u1 Z7 1)⟩,⟨(R Z755 u111 111),Z4585,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R (R Z5465 u27 27) u91 91) u109 109),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2582,(R (R (R Z6568 u30 30) u64 64) u128 128),Z2582,Z2582⟩⟩,⟨⟨(R u68 Z174 68),Z3684,(R Z7568 u30 30),(R u68 Z174 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),Z5742,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2748 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3874,(R (R Z7775 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1156,Z4970,Z1156,Z1156⟩,⟨(R u112 Z2073 112),(R (R Z6028 u64 64) u128 128),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2917 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4186,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1338,(R (R Z5218 u27 27) u91 91),Z1338,Z1338⟩,⟨(R (R Z2268 u48 48) u60 60),(R (R Z6290 u64 64) u128 128),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3105,Z7139,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,(R (R Z7391 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z4690,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1749 102),(R (R Z5494 u27 27) u91 91),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2649,(R (R Z6652 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z242,Z3727,Z7639,Z242⟩,⟨(R u53 Z1043 53),(R Z4855 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u102 Z1972 102),(R Z5790 u109 109),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z6836 u111 111),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z436,(R Z3982 u78 78),(R (R (R Z7816 u64 64) u111 111) u128 128),Z436⟩,⟨Z1179,Z5027,Z1179,Z1179⟩,⟨Z2154,(R (R Z6100 u64 64) u128 128),Z2154,Z2154⟩,⟨(R u121 Z2937 121),(R Z7019 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4327 u27 27) u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1474,Z5284,Z1474,Z1474⟩,⟨Z2316,Z6342,Z2316,Z2316⟩,⟨(R Z3206 u128 128),Z7176,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3538,(R Z7448 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨Z903,(R (R (R Z4736 u27 27) u78 78) u91 91),Z903,Z903⟩,⟨Z1814,Z5545,Z1814,Z1814⟩,⟨(R u124 Z2694 124),(R Z6702 u111 111),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z306,Z3757,(R (R Z7677 u64 64) u128 128),Z306⟩,⟨(R Z1102 u30 30),(R (R Z4881 u78 78) u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2007,(R Z5824 u109 109),Z2007,Z2007⟩,⟨(R u117 Z2833 117),(R Z6875 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z500,(R Z4026 u78 78),(R (R (R Z7847 u64 64) u111 111) u128 128),Z500⟩,⟨(R Z1229 u96 96),(R (R Z5093 u27 27) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2185,(R (R Z6166 u64 64) u128 128),Z2185,Z2185⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7053,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z706,(R (R Z4352 u27 27) u91 91),Z706,Z706⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5326 u27 27) u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2413,Z6418,Z2413,Z2413⟩,⟨Z3331,Z7220,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3615,(R Z7483 u111 111),(R u4 Z158 4)⟩,⟨Z966,(R Z4763 u78 78),Z966,Z966⟩,⟨(R u68 Z1851 68),(R Z5709 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),Z6744,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3823,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1123,(R (R Z4937 u27 27) u91 91),Z1123,Z1123⟩,⟨(R Z2053 u38 38),Z5962,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z2883 u64 64),(R (R Z6916 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4092 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1302,Z5164,Z1302,Z1302⟩,⟨Z2225,Z6234,Z2225,Z2225⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7087,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z722,Z4520,Z722,Z722⟩,⟨Z1593,(R (R Z5420 u27 27) u91 91),Z1593,Z1593⟩,⟨(R u112 Z2498 112),(R (R Z6490 u64 64) u128 128),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3382,(R Z7275 u111 111),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3445,Z7363,(R u1 Z13 1)⟩,⟨(R u32 Z761 32),Z4616,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u65 Z1689 65),(R (R Z5472 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,(R (R Z6598 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨(R u1 Z186 1),Z3691,Z7586,(R u1 Z186 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z4809 u27 27) u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z1957 102),Z5748,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2752 117),Z6782,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3878,(R (R Z7786 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1161,Z5003,Z1161,Z1161⟩,⟨(R u57 Z2089 57),Z6042,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2922 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z603,Z4198,Z603,Z603⟩,⟨(R u32 Z1405 32),Z5225,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u112 Z2273 112),Z6302,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7148,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R (R Z7397 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z859,Z4708,Z859,Z859⟩,⟨Z1765,(R (R Z5499 u27 27) u91 91),Z1765,Z1765⟩,⟨Z2662,Z6666,Z2662,Z2662⟩⟩,⟨⟨(R Z254 u38 38),Z3735,(R Z7648 u30 30),(R Z254 u38 38)⟩,⟨(R u117 Z1059 117),(R (R Z4860 u78 78) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1976 102),(R Z5795 u109 109),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z6844 u30 30),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨Z461,(R (R (R Z3992 u27 27) u78 78) u91 91),(R (R Z7822 u64 64) u128 128),Z461⟩,⟨(R u32 Z1184 32),(R Z5034 u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2164,Z6114,Z2164,Z2164⟩,⟨(R u121 Z2941 121),(R Z7028 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z654,(R (R Z4333 u27 27) u91 91),Z654,Z654⟩,⟨Z1481,(R Z5291 u109 109),Z1481,Z1481⟩,⟨Z2321,Z6354,Z2321,Z2321⟩,⟨Z3211,(R Z7185 u111 111),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3568,Z7455,(R u68 (R u65 Z115 65) 68)⟩,⟨Z913,(R Z4742 u78 78),Z913,Z913⟩,⟨Z1818,Z5555,Z1818,Z1818⟩,⟨(R u124 Z2700 124),(R (R Z6712 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z317,Z3780,(R (R Z7687 u64 64) u128 128),Z317⟩,⟨Z1107,(R Z4893 u78 78),Z1107,Z1107⟩,⟨Z2016,(R Z5831 u109 109),Z2016,Z2016⟩,⟨(R u117 Z2843 117),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4032 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1233 u96 96),(R (R Z5098 u27 27) u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2189,Z6174,Z2189,Z2189⟩,⟨(R u121 Z2977 121),Z7059,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z710,(R (R Z4356 u27 27) u91 91),Z710,Z710⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5374 u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2417,(R Z6438 u111 111),Z2417,Z2417⟩,⟨Z3351,(R (R Z7237 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3633,(R (R Z7488 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z970,(R (R (R Z4769 u27 27) u78 78) u91 91),Z970,Z970⟩,⟨(R u68 Z1859 68),(R Z5717 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),(R Z6754 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3829,(R Z7749 u30 30),(R u4 Z347 4)⟩,⟨Z1127,(R (R Z4952 u27 27) u91 91),Z1127,Z1127⟩,⟨(R u102 Z2059 102),Z5978,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2895,(R Z6929 u111 111),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z561 4),Z4108,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1316,Z5183,Z1316,Z1316⟩,⟨(R Z2237 u111 111),Z6250,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3086 124),(R (R Z7106 u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z732,Z4532,Z732,Z732⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5425 u27 27) u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z6520,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,⟨Z3388,(R (R (R Z7291 u64 64) u111 111) u128 128),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3455,Z7373,(R u1 Z17 1)⟩,⟨(R u32 Z772 32),(R Z4636 u109 109),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u65 Z1703 65),(R (R Z5477 u27 27) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R (R Z6626 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z208 65),Z3710,(R Z7602 u111 111),(R u65 Z208 65)⟩,⟨(R u68 Z1016 68),(R Z4816 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1963 102),Z5759,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2757 53),(R Z6790 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3882,(R (R (R Z7795 u64 64) u111 111) u128 128),(R u65 Z418 65)⟩,⟨Z1165,Z5010,Z1165,Z1165⟩,⟨(R u121 Z2119 121),Z6068,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2929 57),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z620,Z4230,Z620,Z620⟩,⟨(R u124 Z1436 124),Z5264,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2278 124),Z6316,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3158,(R Z7160 u111 111),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3505,(R Z7424 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨Z885,Z4718,Z885,Z885⟩,⟨Z1790,(R (R Z5508 u27 27) u91 91),Z1790,Z1790⟩,⟨Z2667,(R Z6678 u111 111),Z2667,Z2667⟩⟩,⟨⟨Z281,Z3741,(R Z7657 u111 111),Z281⟩,⟨(R u117 Z1067 117),(R Z4867 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,Z5806,Z1984,Z1984⟩,⟨(R u53 Z2809 53),Z6852,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z476,(R Z4008 u78 78),(R (R (R Z7831 u64 64) u111 111) u128 128),Z476⟩,⟨Z1205,Z5053,Z1205,Z1205⟩,⟨Z2175,Z6138,Z2175,Z2175⟩,⟨(R u121 Z2945 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z661,(R (R (R Z4337 u27 27) u91 91) u109 109),Z661,Z661⟩,⟨Z1496,Z5305,Z1496,Z1496⟩,⟨Z2358,Z6386,Z2358,Z2358⟩,⟨(R Z3235 u64 64),Z7191,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3589,Z7464,(R u4 Z144 4)⟩,⟨Z924,(R Z4747 u78 78),Z924,Z924⟩,⟨(R u4 Z1828 4),(R Z5562 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2707 124),Z6725,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z328,Z3789,Z7701,Z328⟩,⟨Z1114,(R Z4900 u78 78),Z1114,Z1114⟩,⟨Z2026,Z5856,Z2026,Z2026⟩,⟨(R u117 Z2847 117),(R Z6898 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4046 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1268 121),Z5113,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6206,Z2207,Z2207⟩,⟨(R u121 Z2981 121),Z7070,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z714,(R (R Z4364 u27 27) u91 91),Z714,Z714⟩,⟨(R u32 Z1557 32),(R Z5391 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2421,Z6450,Z2421,Z2421⟩,⟨Z3357,(R Z7248 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3641,(R (R Z7511 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u4 Z980 4),(R Z4779 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),Z5723,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2739 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3837,(R (R (R Z7758 u30 30) u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1134,(R (R (R Z4958 u27 27) u91 91) u109 109),Z1134,Z1134⟩,⟨(R u112 Z2064 112),Z5994,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2906 u128 128),(R Z6936 u30 30),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4122,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1325,(R Z5200 u109 109),Z1325,Z1325⟩,⟨(R Z2241 u111 111),Z6266,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3094 124),Z7122,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z737,Z4550,Z737,Z737⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5430 u27 27) u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6532 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,Z7298,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,Z7384,(R u65 Z22 65)⟩,⟨(R (R Z805 u78 78) u96 96),Z4677,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1735 u38 38),(R (R (R Z5483 u27 27) u91 91) u109 109),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2639,Z6638,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z218 65),Z3721,(R (R Z7622 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u53 Z1030 53),(R Z4850 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u102 Z1968 102),(R Z5766 u109 109),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u117 Z2780 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3886,Z7801,(R u65 Z427 65)⟩,⟨Z1175,Z5019,Z1175,Z1175⟩,⟨Z2136,Z6086,Z2136,Z2136⟩,⟨(R u121 Z2933 121),Z7010,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z637,Z4250,Z637,Z637⟩,⟨(R Z1470 u30 30),Z5275,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6334,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7169 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3530,Z7438,(R u68 (R u65 Z62 65) 68)⟩,⟨Z895,Z4731,Z895,Z895⟩,⟨Z1803,Z5538,Z1803,Z1803⟩,⟨Z2678,(R Z6690 u111 111),Z2678,Z2678⟩⟩,⟨⟨Z301,Z3750,Z7667,Z301⟩,⟨Z1088,(R Z4874 u78 78),Z1088,Z1088⟩,⟨Z1998,Z5812,Z1998,Z1998⟩,⟨(R u53 Z2819 53),(R Z6866 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z490,(R Z4013 u78 78),(R (R Z7839 u64 64) u128 128),Z490⟩,⟨Z1215,Z5071,Z1215,Z1215⟩,⟨Z2180,Z6154,Z2180,Z2180⟩,⟨(R u57 Z2953 57),(R Z7043 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z670,(R (R Z4345 u27 27) u91 91),Z670,Z670⟩,⟨Z1531,(R (R Z5318 u27 27) u91 91),Z1531,Z1531⟩,⟨(R u112 Z2386 112),(R (R Z6400 u64 64) u128 128),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7198,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3595,Z7475,(R u4 Z153 4)⟩,⟨Z947,(R Z4757 u78 78),Z947,Z947⟩,⟨(R u4 Z1836 4),Z5576,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z6736,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z333,Z3799,(R (R Z7729 u64 64) u128 128),Z333⟩,⟨Z1118,Z4920,Z1118,Z1118⟩,⟨Z2030,Z5868,Z2030,Z2030⟩,⟨Z2871,Z6906,Z2871,Z2871⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4064 u27 27) u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u121 Z1280 121),Z5147,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,(R Z6224 u111 111),Z2217,Z2217⟩,⟨(R u57 Z3011 57),Z7076,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z718,(R (R Z4368 u27 27) u91 91),Z718,Z718⟩,⟨Z1567,Z5407,Z1567,Z1567⟩,⟨(R Z2426 u48 48),Z6480,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3375,(R (R (R Z7256 u30 30) u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3647,(R (R Z7538 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u4 Z987 4),(R Z4798 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5728 u109 109),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2743 117),(R Z6769 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3861,(R (R (R Z7765 u30 30) u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1151,(R (R Z4964 u27 27) u91 91),Z1151,Z1151⟩,⟨(R u102 Z2068 102),Z6014,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z2910 u128 128),Z6944,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4166,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1331,(R (R Z5213 u27 27) u91 91),Z1331,Z1331⟩,⟨(R Z2264 u48 48),Z6280,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7132 u30 30),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z745,Z4556,Z745,Z745⟩,⟨(R u32 Z1623 32),(R (R Z5458 u27 27) u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6556 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,Z7328,Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32470 ok32470)
