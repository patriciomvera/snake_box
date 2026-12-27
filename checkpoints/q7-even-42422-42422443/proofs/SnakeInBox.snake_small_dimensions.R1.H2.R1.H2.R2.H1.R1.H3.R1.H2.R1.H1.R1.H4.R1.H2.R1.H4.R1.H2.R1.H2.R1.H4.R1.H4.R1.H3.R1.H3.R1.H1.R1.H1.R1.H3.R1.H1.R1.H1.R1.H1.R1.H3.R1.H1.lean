import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s31571 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 8560136009401529499670) (lf 90117)) (node (lf 11342766245) (lf 1144027563506122780) (lf 11342766245) (lf 11342766245)) (node (lf 927853687049044106) (lf 98963563429940) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584211023) (lf 1022435872601735188) (lf 7584211023) (lf 7584211023))) (node (node (lf 7379454317793767374980) (lf 10604290168) (lf 855785095008075832) (lf 7379454317793767374980)) (node (lf 7583703081) (lf 1144030864188883028) (lf 7583703081) (lf 7583703081)) (node (lf 6107586579) (lf 15301640282) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 1044959920737026108) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 112159112298572) (lf 1153022671488221232) (lf 10403094675)) (node (lf 105015911276699) (lf 1135009369000722476) (lf 105015911276699) (lf 105015911276699)) (node (lf 977398781112287384) (lf 1135019264605683788) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293449) (lf 1153018271025725452) (lf 3293449) (lf 3293449))) (node (node (lf 1279055281468424204) (lf 139648580960284) (lf 140750642462788) (lf 1279055281468424204)) (node (lf 55531042054213) (lf 954858786567913518) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394310) (lf 7516979290) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522881) (lf 6789095454835348815892) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335431) (lf 3187075) (lf 972865490777735194) (lf 1335431)) (node (lf 11745452195) (lf 1035953265466703900) (lf 11745452195) (lf 11745452195)) (node (lf 15906480269) (lf 117660227125306) (lf 15906480269) (lf 15906480269)) (node (lf 13577312605488510992432) (lf 1130517866014703642) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 24740957921293) (lf 8926396460) (lf 936856485370658884) (lf 24740957921293)) (node (lf 33538930286629) (lf 1144040759793533030) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564368581) (lf 139653278580836) (lf 14564368581) (lf 14564368581)) (node (lf 1040507) (lf 114355853836368) (lf 1040507) (lf 1040507))) (node (node (lf 117110136283283) (lf 1026937272199315540) (lf 1153035865627951152) (lf 117110136283283)) (node (lf 68723570860077) (lf 117654187327532) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034775) (lf 8486466157483194499150) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326229) (lf 8560262104693537964044) (lf 3326229) (lf 3326229))) (node (node (lf 88521290481808) (lf 95665028186140) (lf 1153049062452035672) (lf 88521290481808)) (node (lf 8412670172896167501956) (lf 1026916380069101614) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108807751456828358694338600) (lf 138546787516512) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457357) (lf 1153011674492731412) (lf 3457357) (lf 3457357)))) (node (node (node (lf 122887) (lf 116557158711303) (lf 8560136011600552755226) (lf 122887)) (node (lf 1433647) (lf 10604118060) (lf 1433647) (lf 1433647)) (node (lf 8781587041621250719886) (lf 13691125836) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007267) (lf 17181728928) (lf 2007267) (lf 2007267))) (node (node (lf 113810124972175) (lf 12080685108) (lf 8560081973902582349860) (lf 113810124972175)) (node (lf 134702591025301) (lf 1144009971319816236) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 927843785336537146) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549821) (lf 6124958620587021942796) (lf 16980549821) (lf 16980549821))) (node (node (lf 1253401) (lf 9060614234) (lf 972878680890736696) (lf 1253401)) (node (lf 16912982196) (lf 139646433361964) (lf 16912982196) (lf 16912982196)) (node (lf 843875) (lf 1135020364117442638) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 792721504877281294) (lf 3309861) (lf 3309861))) (node (node (lf 55528357437477) (lf 737308) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 138550545711156) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 124805308317708) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227993) (lf 8560136008302017871892) (lf 3227993) (lf 3227993)))) (node (node (node (lf 598057) (lf 1294341) (lf 1044925284241702948) (lf 598057)) (node (lf 131403519221903) (lf 1294432) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901350691461298487312) (lf 14227865684) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121131109) (lf 1022424879364341808) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805715087) (lf 1106016) (lf 8560081975002093977638) (lf 10805715087)) (node (lf 12416614568) (lf 737324) (lf 12416614568) (lf 12416614568)) (node (lf 53332287348821) (lf 1144016568389992506) (lf 53332287348821) (lf 53332287348821)) (node (lf 1148555360443678910) (lf 846764700271607820) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14564139161) (lf 125352379449351) (lf 1153035866433257532) (lf 14564139161)) (node (lf 4228325425) (lf 11677925422) (lf 4228325425) (lf 4228325425)) (node (lf 9003074085041039229092) (lf 1135023662652325972) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473717) (lf 7674692289463813898254) (lf 3473717) (lf 3473717))) (node (node (lf 783718705347707014) (lf 1135009369000722460) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270277) (lf 918833288083767348) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 1022413881966198798) (lf 7584194661) (lf 7584194661)) (node (lf 3375461) (lf 882793497961725974) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548871) (lf 3506545) (lf 891795195900248086) (lf 548871)) (node (lf 11879653541) (lf 1035945568885194780) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386436) (lf 1144013269855109172) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927727) (lf 124805308399638) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812062219) (lf 139648580960263) (lf 101165807943736) (lf 1812062219)) (node (lf 11879694480) (lf 117658348290134) (lf 11879694480) (lf 11879694480)) (node (lf 14430134467) (lf 16912449626) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 1022425980218163268) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 112159112495180) (lf 7674692308155511570480) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 112157702848556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311240331416) (lf 1026932873280389196) (lf 119311240331416) (lf 119311240331416)) (node (lf 3244301) (lf 7674692288364302270476) (lf 3244301) (lf 3244301))) (node (node (lf 88521357582479) (lf 113254932512796) (lf 1153035867104346182) (lf 88521357582479)) (node (lf 97926681115941660810297348) (lf 963865985822670894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 1035953265466703962) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 846764700808478740) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3416479) (lf 6936714446720102334490) (lf 1335443)) (node (lf 12550758539) (lf 126451354222620) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 126456320278586) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 140752723329050) (lf 974965) (lf 974965))) (node (node (lf 81000834017446539126980612) (lf 139646903238700) (lf 108862389338182) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337380) (lf 1144052854421438588) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307415701) (lf 983152) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089211) (lf 140751447810128) (lf 2089211) (lf 2089211))) (node (node (lf 954862087250813060) (lf 117656670388310) (lf 1044931877553291312) (lf 954862087250813060)) (node (lf 8389107765) (lf 6443188268) (lf 8389107765) (lf 8389107765)) (node (lf 69825498701911) (lf 9371909873022863589454) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 720657313769357326) (lf 3277079) (lf 3277079))) (node (node (lf 88521290481808) (lf 98962086723612) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217785703672605851654) (lf 1135002771931398190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1049465172316979368) (lf 1035953266674679908) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3244369) (lf 7010555462912068419604) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1171591) (lf 1105948) (lf 1153025968546758682) (lf 1171591)) (node (lf 26941189316623) (lf 95668115734574) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 116562057658446) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 1022420480512458788) (lf 2023651) (lf 2023651))) (node (node (lf 113811198828687) (lf 98964972896308) (lf 8560118002699601379364) (lf 113811198828687)) (node (lf 9002857885867424759972) (lf 963869282075574316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 954865383100809274) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544902529118) (lf 6789068428839538032652) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3825410069) (lf 138547391594586) (lf 1153049060304551992) (lf 3825410069)) (node (lf 8523341871) (lf 810743597954924590) (lf 8523341871) (lf 8523341871)) (node (lf 1859747) (lf 963886874932985940) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 87970460450830) (lf 3309863) (lf 3309863))) (node (node (lf 125906229436579) (lf 917532) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 7822257255745224917044) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 1022424876948422668) (lf 1941707) (lf 1941707)) (node (lf 3391835) (lf 1153029266679037972) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1384583) (lf 102265185689658) (lf 936839992696242214) (lf 1384583)) (node (lf 7010555477762724118670) (lf 1294456) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912791199944) (lf 14228062292) (lf 114912791199944) (lf 114912791199944)) (node (lf 8389566549) (lf 140752723509296) (lf 8389566549) (lf 8389566549))) (node (node (lf 11879456909) (lf 917511) (lf 7674692302657953431590) (lf 11879456909)) (node (lf 101716906541208) (lf 917548) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287332425) (lf 7896134317226884448332) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249059068) (lf 87970326233100) (lf 17249059068) (lf 17249059068))) (node (node (lf 10404368996933625331722) (lf 138547391594616) (lf 140750105591868) (lf 10404368996933625331722)) (node (lf 175926021685296) (lf 837765194645454894) (lf 175926021685296) (lf 175926021685296)) (node (lf 57731273252903) (lf 117655261102166) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309881) (lf 1153025967741452302) (lf 3309881) (lf 3309881))) (node (node (lf 1035923583015338118) (lf 112157702848540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 927840487338524724) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 1022431474152505358) (lf 8389501029) (lf 8389501029)) (node (lf 3506533) (lf 140748227002390) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286739) (lf 3539315) (lf 1044917583902130198) (lf 286739)) (node (lf 15637815465) (lf 125351037190172) (lf 15637815465) (lf 15637815465)) (node (lf 13758980237) (lf 1035926877858742324) (lf 13758980237) (lf 13758980237)) (node (lf 17114718439) (lf 1022435872735952918) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624254603) (lf 98964972404780) (lf 936852087324147772) (lf 13624254603)) (node (lf 3959857203) (lf 10604183642) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369477) (lf 917600) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781975) (lf 1044959921273897028) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 113258623877198) (lf 1153024870511509552) (lf 7748434236364146507923)) (node (lf 4094124085) (lf 113257214492716) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844702937114) (lf 7896161339924160348238) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211535) (lf 1153024868095590412) (lf 3211535) (lf 3211535))) (node (node (lf 105014032031895) (lf 6442811420) (lf 1153049061244076102) (lf 105014032031895)) (node (lf 125908377182403) (lf 1135002771931217966) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273498665) (lf 139646433362010) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162439) (lf 936836693356052500) (lf 3162439) (lf 3162439)))) (node (node (node (lf 106501) (lf 3539325) (lf 7674638252865355120666) (lf 106501)) (node (lf 33538393350181) (lf 139646433361948) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858300559) (lf 139650460008506) (lf 114912858300559) (lf 114912858300559)) (node (lf 974947) (lf 124806919094328) (lf 974947) (lf 974947))) (node (node (lf 112159850864772) (lf 927837185984806919) (lf 140751448309840) (lf 112159850864772)) (node (lf 101716973740181) (lf 927837185984806956) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 17046683768) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050675347516) (lf 140751984681048) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1252047976952643590) (lf 117656670568534) (lf 7231970454783723536440) (lf 1252047976952643590)) (node (lf 33538661785629) (lf 139646433181740) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364451407) (lf 1144027563506221134) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244315) (lf 1153002877996924942) (lf 3244315) (lf 3244315))) (node (node (lf 2886000675) (lf 98963563118620) (lf 2886000675) (lf 2886000675)) (node (lf 118211393151171) (lf 113261777895476) (lf 118211393151171) (lf 118211393151171)) (node (lf 909421) (lf 1135032458745413732) (lf 909421) (lf 909421)) (node (lf 3424597) (lf 6936804515414115024916) (lf 3424597) (lf 3424597)))) (node (node (node (lf 204807) (lf 8926396444) (lf 1153035864151556122) (lf 204807)) (node (lf 91277957943850287122169870) (lf 954862087652933684) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418185) (lf 125358150811726) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056403) (lf 140752723410980) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 13691297868) (lf 1153024869706203172) (lf 1187857)) (node (lf 9002857885867424645268) (lf 98964099989548) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 963872581281824826) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457101795695841518534718) (lf 720658413146783756) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805780631) (lf 7516979205) (lf 855787289602146364) (lf 10805780631)) (node (lf 140200551866527) (lf 113261375242286) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304280612) (lf 116554675732564) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440941) (lf 7305658328797149446158) (lf 3440941) (lf 3440941))) (node (node (lf 8412526037914533249156) (lf 918836583665713180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 837768494254080052) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 124803965763596) (lf 1958091) (lf 1958091)) (node (lf 3539291) (lf 972858889681436692) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1384581) (lf 10604290138) (lf 846773497706807344) (lf 1384581)) (node (lf 8781505959783715618958) (lf 102265185501242) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912791167120) (lf 14362083414) (lf 114912791167120) (lf 114912791167120)) (node (lf 7852433461) (lf 1022424879901212728) (lf 7852433461) (lf 7852433461))) (node (node (lf 14027202705) (lf 16912523388) (lf 1153035864956862502) (lf 14027202705)) (node (lf 94905178124558541550665754) (lf 918836583665713196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769417) (lf 9371873843126332932172) (lf 66526963769417) (lf 66526963769417)) (node (lf 3416479) (lf 1153011673955860492) (lf 3416479) (lf 3416479))) (node (node (lf 102265185853586) (lf 1294364) (lf 1153035866567475262) (lf 102265185853586)) (node (lf 97322144410151951708749891) (lf 7896134300734210031662) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 135805726957799) (lf 117655261151318) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473723) (lf 1153035863346249742) (lf 3473723) (lf 3473723))) (node (node (lf 3825541159) (lf 963883575726948380) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 954862085102796852) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 140754333843470) (lf 8389500973) (lf 8389500973)) (node (lf 3457383) (lf 6789194535126662774806) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 828750302701617178) (lf 1204357)) (node (lf 3959791659) (lf 139646433181724) (lf 3959791659) (lf 3959791659)) (node (lf 15906513101) (lf 1144013269855240244) (lf 15906513101) (lf 15906513101)) (node (lf 17114718383) (lf 124805308432410) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476885643) (lf 6442811397) (lf 140750106132540) (lf 11476885643)) (node (lf 12550824099) (lf 139648580960352) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623764) (lf 126459138850916) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13872496543863466033208) (lf 1022435875957178438) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 83417800140907063963435012) (lf 113258758275150) (lf 1153030368069730352) (lf 83417800140907063963435012)) (node (lf 33539064504365) (lf 116555749425196) (lf 33539064504365) (lf 33539064504365)) (node (lf 1736908) (lf 9371900865823608832078) (lf 1736908) (lf 1736908)) (node (lf 3178773) (lf 1153029266142167052) (lf 3178773) (lf 3178773))) (node (node (lf 855771900802187414) (lf 138546786959388) (lf 140751447769168) (lf 855771900802187414)) (node (lf 7822338331541218279556) (lf 95665565466670) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454227529) (lf 125351842578528) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342663) (lf 140748226986004) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155205) (lf 3441023) (lf 1153022670011826202) (lf 1155205)) (node (lf 59926403915789) (lf 102265185058860) (lf 59926403915789) (lf 59926403915789)) (node (lf 113813078204559) (lf 13690945612) (lf 113813078204559) (lf 113813078204559)) (node (lf 811059) (lf 124808529707088) (lf 811059) (lf 811059))) (node (node (lf 81605370723237347941498886) (lf 95666572230702) (lf 17181179998) (lf 81605370723237347941498886)) (node (lf 103916265447589) (lf 95663954444332) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775721031) (lf 918836586081779770) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249050869) (lf 17181728862) (lf 17249050869) (lf 17249050869))) (node (node (lf 711652314142883974) (lf 8926265434) (lf 8560136028093227171896) (lf 711652314142883974)) (node (lf 139100906021045) (lf 125351842578476) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556818520) (lf 1144027563506270286) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178789) (lf 6125012664882062114830) (lf 3178789) (lf 3178789))) (node (node (lf 11476983971) (lf 13690830876) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 12080382004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 1135033558257041510) (lf 909387) (lf 909387)) (node (lf 3408215) (lf 7010609506107596963860) (lf 3408215) (lf 3408215)))) (node (node (node (lf 335889) (lf 8053293063) (lf 828752502127525924) (lf 335889)) (node (lf 105015240155303) (lf 13825720398) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192721) (lf 138552290541646) (lf 62128917192721) (lf 62128917192721)) (node (lf 1728691) (lf 828759095103651888) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 14362386518) (lf 8560262117887677497380) (lf 3288473613)) (node (lf 8120639541) (lf 13690830892) (lf 8120639541) (lf 8120639541)) (node (lf 9076770979996205891734) (lf 102262098313274) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153061709118619886) (lf 6789095450437302304780) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12416393365) (lf 1035953267547095140) (lf 1153029269363392572) (lf 12416393365)) (node (lf 139650796044446) (lf 11677728814) (lf 139650796044446) (lf 139650796044446)) (node (lf 134705812644005) (lf 1026937269984690260) (lf 134705812644005) (lf 134705812644005)) (node (lf 3359023) (lf 7674638246268285353998) (lf 3359023) (lf 3359023))) (node (node (lf 10846892702916925472774) (lf 102260621656092) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027399367) (lf 7600977391653600460852) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 1022399588314824718) (lf 2056395) (lf 2056395)) (node (lf 3440993) (lf 1153049057888632852) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1646737) (lf 126454441500774) (lf 96767761432624) (lf 1646737)) (node (lf 62125695688749) (lf 113260301647950) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 14362280022) (lf 6107603027) (lf 6107603027)) (node (lf 16443547861) (lf 1022425979681292348) (lf 16443547861) (lf 16443547861))) (node (node (lf 1812111379) (lf 1026922978548154426) (lf 7674674293757002055728) (lf 1812111379)) (node (lf 105016045559987) (lf 102260621656108) (lf 105016045559987) (lf 105016045559987)) (node (lf 103972048137830297449857048) (lf 112157702963276) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3178761) (lf 7674638245168773726220) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025429) (lf 10603937820) (lf 8560181070686570725444) (lf 33537051025429)) (node (lf 14161600707) (lf 927837188803641390) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288167) (lf 117655798153302) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375425) (lf 1153049057485979662) (lf 3375425) (lf 3375425))) (node (node (lf 7046766629) (lf 1035941170838618140) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 963869283820683316) (lf 13758980291) (lf 13758980291)) (node (lf 16980484301) (lf 1022420479438716948) (lf 16980484301) (lf 16980484301)) (node (lf 3457387) (lf 6936804516513626652694) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 1153024868766679062) (lf 155653)) (node (lf 11879653543) (lf 116555749425180) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 1144013269855060020) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 124804502634516) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 10604306552) (lf 882806692772347960) (lf 1138699)) (node (lf 7583703057) (lf 117658348109910) (lf 7583703057) (lf 7583703057)) (node (lf 14430150867) (lf 15435874394) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 140754334220348) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1026932874152804428) (lf 7010609521500759752752) (lf 12013707411)) (node (lf 105015911211163) (lf 1144016568389681196) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311374647448) (lf 1144026463994642508) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326217) (lf 6936804511016068513804) (lf 3326217) (lf 3326217))) (node (node (lf 88521357615255) (lf 98959536521244) (lf 1153049061109858372) (lf 88521357615255)) (node (lf 55531042086981) (lf 963865983809404974) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 8053850202) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 738678309751390228) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3219847) (lf 87971265757210) (lf 1204363)) (node (lf 12550791339) (lf 125351842578460) (lf 12550791339) (lf 12550791339)) (node (lf 8707800064226900869260) (lf 12482986042) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 1022435873004388378) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 42334217805837) (lf 7516553223) (lf 1044942876427747396) (lf 42334217805837)) (node (lf 33538930286613) (lf 139648580960368) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443449557) (lf 15435956326) (lf 16443449557) (lf 16443449557)) (node (lf 1007707) (lf 124808529166416) (lf 1007707) (lf 1007707))) (node (node (lf 810731505810817156) (lf 1026937269984591879) (lf 972874282844225584) (lf 810731505810817156)) (node (lf 68723570860061) (lf 117655261069356) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690034767) (lf 963883577471844430) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162391) (lf 1153040261258608652) (lf 3162391) (lf 3162391))) (node (node (lf 88521290481808) (lf 12080021532) (lf 140753058463838) (lf 88521290481808)) (node (lf 1630279) (lf 1026916380605972526) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 139646433362016) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490125) (lf 7010510426915794632724) (lf 3490125) (lf 3490125)))) (node (node (node (lf 188423) (lf 8926461959) (lf 1153024869035114522) (lf 188423)) (node (lf 26941189349415) (lf 10604183596) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071971074416656526) (lf 13691191372) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007251) (lf 17181925536) (lf 2007251) (lf 2007251))) (node (node (lf 113811198713999) (lf 954862082686615559) (lf 1153018272636338212) (lf 113811198713999)) (node (lf 103915996881045) (lf 12080021548) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 7896161328929044070458) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980484285) (lf 6493893502061884063756) (lf 16980484285) (lf 16980484285))) (node (node (lf 1677910037) (lf 8926462042) (lf 8560262128882793775160) (lf 1677910037)) (node (lf 1564735) (lf 98967723868206) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 1144027563506401358) (lf 1876195) (lf 1876195)) (node (lf 3162407) (lf 828750301896310798) (lf 3162407) (lf 3162407))) (node (node (lf 55528894341157) (lf 786460) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 139650057355316) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 1022407284762116108) (lf 1958125) (lf 1958125)) (node (lf 3277145) (lf 1153024868632461332) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760605869320014184452) (lf 1294469) (lf 140748495519780) (lf 79791760605869320014184452)) (node (lf 96218744414351) (lf 15302115428) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553901350691461164236816) (lf 125358553464916) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121131093) (lf 1022425978875985968) (lf 8121131093) (lf 8121131093))) (node (node (lf 11879456911) (lf 15301910628) (lf 1153018272770555942) (lf 11879456911)) (node (lf 12416614552) (lf 786476) (lf 12416614552) (lf 12416614552)) (node (lf 66526426882133) (lf 1026922977138868282) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249059068) (lf 882793497290637324) (lf 17249059068) (lf 17249059068))) (node (node (lf 1269787) (lf 126452763656294) (lf 972880879913992252) (lf 1269787)) (node (lf 4094107697) (lf 138550143057966) (lf 4094107697) (lf 4094107697)) (node (lf 9003056068993060733092) (lf 1144030862041284692) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522869) (lf 846754801579950094) (lf 3522869) (lf 3522869))) (node (node (lf 8486285992611741450374) (lf 1144016568389681180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 9371864822732938641460) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 1022421578547707918) (lf 8389533805) (lf 8389533805)) (node (lf 3391845) (lf 936836693490270230) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155659) (lf 3539313) (lf 936831192174034966) (lf 155659)) (node (lf 12416524453) (lf 117655261069340) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386380) (lf 8486529193584326639668) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735119) (lf 1022420479572934678) (lf 8523735119) (lf 8523735119))) (node (node (lf 9597722763) (lf 139648581034110) (lf 1044936279357980728) (lf 9597722763)) (node (lf 97318457376912) (lf 1144031963700510806) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134419) (lf 17046683738) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 1022431477776384068) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 1135019265209892940) (lf 7969840213335401267248) (lf 14161207443)) (node (lf 9224218816401005428890) (lf 954876376337989676) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909840411) (lf 1035940072535146572) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 7969840193544191967244) (lf 3260685) (lf 3260685))) (node (node (lf 105014166282391) (lf 116553870049308) (lf 972886377472131142) (lf 105014166282391)) (node (lf 97926681115943860034904068) (lf 9298122879135705120814) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1908841) (lf 125351842578522) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 855771900063236116) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3441021) (lf 7010510430214329516058) (lf 1597587)) (node (lf 837765199679471754) (lf 126451891093532) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 52232238784527) (lf 12483166266) (lf 52232238784527) (lf 52232238784527)) (node (lf 958563) (lf 124805576917028) (lf 958563) (lf 958563))) (node (node (lf 79174300680324) (lf 11678031918) (lf 140750777221190) (lf 79174300680324)) (node (lf 93091568025198314593337364) (lf 810743593928343596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 16912449648) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056379) (lf 140752723771472) (lf 2056379) (lf 2056379))) (node (node (lf 1252013892092182534) (lf 117656670437462) (lf 140749300285488) (lf 1252013892092182534)) (node (lf 4094009373) (lf 126450683035692) (lf 4094009373) (lf 4094009373)) (node (lf 69825498701903) (lf 113256140849230) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 6124985643284297842702) (lf 3293463) (lf 3293463))) (node (node (lf 10805772432) (lf 98962489376796) (lf 10805772432) (lf 10805772432)) (node (lf 98531217821732469624815622) (lf 1144009971320356910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 9298194966416557129828) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260753) (lf 7674638249566820237332) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1237127) (lf 113258757996572) (lf 8560181047596826542106) (lf 1237127)) (node (lf 34637904994319) (lf 95668115800110) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412365) (lf 117661569302606) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023635) (lf 1022424878559035428) (lf 2023635) (lf 2023635))) (node (node (lf 6420178585566483398790) (lf 98964972961844) (lf 1153022670682914852) (lf 6420178585566483398790)) (node (lf 9002857885867424759956) (lf 98962086723628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 954865383637680186) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544902529086) (lf 6936642381429482881036) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972893717) (lf 125353251864672) (lf 7231979464182001549372) (lf 5972893717)) (node (lf 69823216705583) (lf 810743598491795502) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 963886876006727764) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 140748226936846) (lf 3326247) (lf 3326247))) (node (node (lf 125906229469349) (lf 983068) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416069) (lf 7896044232040197341236) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 1022425976460066828) (lf 1941675) (lf 1941675)) (node (lf 3440987) (lf 1153030366190682132) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646727) (lf 113260301951054) (lf 1044926383753330726) (lf 1646727)) (node (lf 8781505959783715651750) (lf 16912728188) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 941365585509941392) (lf 138552693194836) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566517) (lf 140749300523056) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026940557) (lf 1106032) (lf 1153024869840420902) (lf 14026940557)) (node (lf 1531963) (lf 983084) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 927853679464792140) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105598) (lf 1044923083876270092) (lf 2105598) (lf 2105598))) (node (node (lf 102815008776339) (lf 139646433427463) (lf 1153049060572987452) (lf 102815008776339)) (node (lf 175925887434800) (lf 7600977388355065577518) (lf 175925887434800) (lf 175925887434800)) (node (lf 108203214782563847118798918) (lf 117655797973078) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359035) (lf 1153029266276384782) (lf 3359035) (lf 3359035))) (node (node (lf 1384489) (lf 112158239719452) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 7896161325630509187124) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 124804099981326) (lf 7315693645) (lf 7315693645)) (node (lf 3359079) (lf 738672808569372694) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 140747555454998) (lf 548899)) (node (lf 15637881001) (lf 7516930076) (lf 15637881001) (lf 15637881001)) (node (lf 14027432133) (lf 1035926878395613236) (lf 14027432133) (lf 14027432133)) (node (lf 16040911055) (lf 124804636852246) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403045515) (lf 1089580) (lf 972880884343177276) (lf 10403045515)) (node (lf 12550840499) (lf 138549069316186) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369429) (lf 983136) (lf 48933972369429) (lf 48933972369429)) (node (lf 66527500640313) (lf 140752723673156) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1220629) (lf 113258758094926) (lf 855780692532379696) (lf 1220629)) (node (lf 4094124077) (lf 1144027563506122796) (lf 4094124077) (lf 4094124077)) (node (lf 12765696388194831515674) (lf 954876377143345230) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 7674701295563557027852) (lf 3244303) (lf 3244303))) (node (node (lf 105014032031887) (lf 126450682658844) (lf 972891875030270032) (lf 105014032031887)) (node (lf 117111747322053) (lf 1144009971320176686) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642343) (lf 139646433427546) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211591) (lf 972865490375082004) (lf 3211591) (lf 3211591)))) (node (node (node (lf 172037) (lf 3359103) (lf 792718203121172506) (lf 172037)) (node (lf 26941055082509) (lf 139646433427484) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967751) (lf 113263388508236) (lf 131405666967751) (lf 131405666967751)) (node (lf 974931) (lf 124807187529788) (lf 974931) (lf 974931))) (node (node (lf 1171471) (lf 963865986829303854) (lf 118757993988184) (lf 1171471)) (node (lf 103915996995749) (lf 954858784151683116) (lf 103915996995749) (lf 103915996995749)) (node (lf 9002984002601856041108) (lf 139654889193596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436586065756220) (lf 140752723837016) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 118207768879251) (lf 117656670634070) (lf 7674692312553558081592) (lf 118207768879251)) (node (lf 68723570810925) (lf 7516979244) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364418639) (lf 1026933971449806926) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 6124994650483552600078) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 1135006070465789980) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 116560312827956) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 1144039658134372452) (lf 893003) (lf 893003)) (node (lf 3490133) (lf 7674674278363839266836) (lf 3490133) (lf 3490133)))) (node (node (node (lf 335879) (lf 7516422151) (lf 1153040262198132762) (lf 335879)) (node (lf 97318524510375) (lf 1144013272002838580) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192781) (lf 126457662455886) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056371) (lf 1022424878693253158) (lf 2056371) (lf 2056371))) (node (node (lf 1140973581) (lf 13825515598) (lf 7674701308757696561188) (lf 1140973581)) (node (lf 1515577) (lf 1135006070465789996) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068102) (lf 963872582355566650) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304358953199) (lf 675616916227932172) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12416393367) (lf 8926396512) (lf 8560145037491505184828) (lf 12416393367)) (node (lf 140200551768223) (lf 116559910174766) (lf 140200551768223) (lf 140200551768223)) (node (lf 130307766132933) (lf 116555749474388) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457325) (lf 747675609777618958) (lf 3457325) (lf 3457325))) (node (node (lf 1026919682161262724) (lf 927843783054671900) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047094345) (lf 837768494790950964) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 1044959917515800588) (lf 1958059) (lf 1958059)) (node (lf 3318163) (lf 8560262109091584475156) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646725) (lf 10604306522) (lf 855780696961564720) (lf 1646725)) (node (lf 8781505959233624260750) (lf 927853684028194892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912656949392) (lf 125358687682646) (lf 114912656949392) (lf 114912656949392)) (node (lf 16980549861) (lf 1044959920468590648) (lf 16980549861) (lf 16980549861))) (node (node (lf 7674638256168252850316) (lf 17046741118) (lf 140748629196838) (lf 7674638256168252850316)) (node (lf 94905178124558541550600218) (lf 927843783054671916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103971162662587912732344344) (lf 954875277631717452) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3514795) (lf 7010510422517748121612) (lf 3514795) (lf 3514795))) (node (node (lf 102265185853578) (lf 102265185058844) (lf 1153040264614051902) (lf 102265185853578)) (node (lf 13356277955) (lf 927837186790375470) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 1135024762163822678) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506491) (lf 972855591146553358) (lf 3506491) (lf 3506491))) (node (node (lf 7046766631) (lf 113255738097692) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 9371900851529957670964) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 124805308383252) (lf 7315497005) (lf 7315497005)) (node (lf 3260777) (lf 6936768487716607623190) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 846764701211131930) (lf 1335429)) (node (lf 3154468899) (lf 7516979228) (lf 3154468899) (lf 3154468899)) (node (lf 14027432077) (lf 112162668904506) (lf 14027432077) (lf 14027432077)) (node (lf 16040714415) (lf 1022424877887946778) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 8926265388) (lf 936853186835775550) (lf 13624369291)) (node (lf 12550824083) (lf 1035953269224816740) (lf 12550824083) (lf 12550824083)) (node (lf 14564368595) (lf 15301738596) (lf 14564368595) (lf 14564368595)) (node (lf 13872496543862660726840) (lf 124807858077766) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 83418980732527781374738436) (lf 113258624122958) (lf 7969930285327948841008) (lf 83418980732527781374738436)) (node (lf 33539064504349) (lf 116556286296108) (lf 33539064504349) (lf 33539064504349)) (node (lf 2064596) (lf 963883575995449422) (lf 2064596) (lf 2064596)) (node (lf 3195157) (lf 936825694615896076) (lf 3195157) (lf 3195157))) (node (node (lf 855771900802187406) (lf 139646432804892) (lf 1153049061915164752) (lf 855771900802187406)) (node (lf 8412634141899923931268) (lf 1135002771931267118) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 126451354222688) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195211) (lf 6493992585651732906004) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1220741) (lf 3473791) (lf 7010609509406131847194) (lf 1220741)) (node (lf 59927477723149) (lf 116558836432940) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405532684431) (lf 13690994764) (lf 131405532684431) (lf 131405532684431)) (node (lf 679987) (lf 124809066578008) (lf 679987) (lf 679987))) (node (node (lf 9961593105863934074886) (lf 95666438078510) (lf 140753058922600) (lf 9961593105863934074886)) (node (lf 103916265447573) (lf 1035923578652311596) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775720983) (lf 9371864826031473524794) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249050861) (lf 17181925470) (lf 17249050861) (lf 17249050861))) (node (node (lf 7895918115861830975622) (lf 125353251864666) (lf 1153024871048380472) (lf 7895918115861830975622)) (node (lf 12685099188) (lf 126451354222636) (lf 12685099188) (lf 12685099188)) (node (lf 193520556818512) (lf 1026933972792016974) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195173) (lf 6493947546356924235790) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 13825064988) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 126455917625396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 1144040757646000230) (lf 909355) (lf 909355)) (node (lf 3424599) (lf 7231970434992514236436) (lf 3424599) (lf 3424599)))) (node (node (node (lf 598033) (lf 139646903238684) (lf 846766900637040676) (lf 598033)) (node (lf 97318524477583) (lf 14228373588) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461298487368) (lf 139651802185806) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9224480056518695862450) (lf 846773493613166640) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957261) (lf 1089626) (lf 6789194543922755797030) (lf 5435957261)) (node (lf 66524279119913) (lf 13825065004) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108004270018969750) (lf 1144016568389943354) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445881521099734106302) (lf 738678309214519308) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14563877013) (lf 125353251962980) (lf 1153030368875036732) (lf 14563877013)) (node (lf 139650795946142) (lf 125356003328046) (lf 139650795946142) (lf 139650795946142)) (node (lf 128108474179749) (lf 1035944469373648980) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457327) (lf 792711606051405838) (lf 3457327) (lf 3457327))) (node (node (lf 88859811084653856798556166) (lf 1026922976333217820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 918833286070501428) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 1022401787338113038) (lf 1663147) (lf 1663147)) (node (lf 3473761) (lf 1153006177068728342) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1384601) (lf 10604290160) (lf 1044931881311469616) (lf 1384601)) (node (lf 7583703087) (lf 113260301844558) (lf 7583703087) (lf 7583703087)) (node (lf 6107619411) (lf 138552827412566) (lf 6107619411) (lf 6107619411)) (node (lf 16443547829) (lf 1022431477239513148) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422724115) (lf 102263507779642) (lf 7969822198936891752496) (lf 3422724115)) (node (lf 105016045559963) (lf 102261024309292) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311441764553) (lf 1144026463994593356) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211529) (lf 7969786150348663422988) (lf 3211529) (lf 3211529))) (node (node (lf 33537051025421) (lf 10603986972) (lf 8560226106682844512324) (lf 33537051025421)) (node (lf 8338874188302428700867) (lf 9298086850338686091310) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 1144031961552912470) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408193) (lf 720658413683654676) (lf 3408193) (lf 3408193))) (node (node (lf 3825606697) (lf 113257214492700) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 963869284357554228) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1022424877485293588) (lf 1957999) (lf 1957999)) (node (lf 3539307) (lf 828744801116946454) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 855766398881218582) (lf 90119)) (node (lf 12416524455) (lf 117653784674332) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 98963563479092) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 1044959918052671508) (lf 8523735143) (lf 8523735143))) (node (node (lf 1006739467) (lf 138549069406332) (lf 936849888300892216) (lf 1006739467)) (node (lf 97318457376912) (lf 117658348159062) (lf 97318457376912) (lf 97318457376912)) (node (lf 14295916739) (lf 917594) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 1022424880303865918) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 112159112429644) (lf 7231970450385677025328) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 112156226453548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 977398781112287384) (lf 8486529206778466173004) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178765) (lf 1153022669072302092) (lf 3178765) (lf 3178765))) (node (node (lf 88521357615247) (lf 360476) (lf 936857580453101638) (lf 88521357615247)) (node (lf 97926090784102505085681668) (lf 963865984212058158) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8781695141208057757862) (lf 138546787385434) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424579) (lf 792721505279934484) (lf 3424579) (lf 3424579)))) (node (node (node (lf 1335435) (lf 3375485) (lf 1044923084815794202) (lf 1335435)) (node (lf 11745452171) (lf 125352379449372) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 12483035194) (lf 1695823) (lf 1695823)) (node (lf 13577312605488242360368) (lf 124804905287706) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 80999653353768227677749252) (lf 8926461996) (lf 140750643003460) (lf 80999653353768227677749252)) (node (lf 31339638464533) (lf 138549069316216) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564368533) (lf 15436021862) (lf 14564368533) (lf 14564368533)) (node (lf 1007675) (lf 138002668699728) (lf 1007675) (lf 1007675))) (node (node (lf 954846693886673028) (lf 116557159006292) (lf 8560262124484747264048) (lf 954846693886673028)) (node (lf 4094074925) (lf 117655797940268) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701915) (lf 963883578008715342) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 140746884366348) (lf 3211543) (lf 3211543))) (node (node (lf 10805821592) (lf 837768490630152220) (lf 10805821592) (lf 10805821592)) (node (lf 56630687948871) (lf 1035923579323858990) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108541542600) (lf 138546787582048) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457359) (lf 6789194534027151147028) (lf 3457359) (lf 3457359)))) (node (node (node (lf 319495) (lf 98959536390151) (lf 7674701303260138422298) (lf 319495)) (node (lf 34637904994347) (lf 11678236718) (lf 34637904994347) (lf 34637904994347)) (node (lf 1071971074416623758) (lf 138552156323916) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007219) (lf 1022413883442593828) (lf 2007219) (lf 2007219))) (node (node (lf 113810124955787) (lf 1026919680013271092) (lf 6936804524210208047140) (lf 113810124955787)) (node (lf 134702322458773) (lf 837768490630152236) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 954865382027067450) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513900345131196) (lf 7010402336126691033100) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3825410071) (lf 8053800967) (lf 1153040264211398712) (lf 3825410071)) (node (lf 4228341807) (lf 810743596478529582) (lf 4228341807) (lf 4228341807)) (node (lf 1892579) (lf 1144027563506466894) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 846764700405825550) (lf 3227943) (lf 3227943))) (node (node (lf 88253503491431971867082756) (lf 15301640220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 7527109350565335220276) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 1022413881831981068) (lf 1941731) (lf 1941731)) (node (lf 3342681) (lf 855765299369590804) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1187975) (lf 1294343) (lf 828753601639153702) (lf 1187975)) (node (lf 105015105872015) (lf 15436333158) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858317001) (lf 126458065109076) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121131061) (lf 1044959919931719728) (lf 8121131061) (lf 8121131061))) (node (node (lf 14026940559) (lf 15436128358) (lf 8560118003799113007142) (lf 14026940559)) (node (lf 101716906541208) (lf 15301640236) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348809) (lf 1135009369001164858) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249059068) (lf 936836692819181580) (lf 17249059068) (lf 17249059068))) (node (node (lf 50031738724379) (lf 138547391594608) (lf 8560262131081817030716) (lf 50031738724379)) (node (lf 1441185969646010416) (lf 139649654702126) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003074083391570215076) (lf 1144030862041350228) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178809) (lf 1153024868229808142) (lf 3178809) (lf 3178809))) (node (node (lf 1035920284480454790) (lf 927853678659469340) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335817) (lf 927840485727911988) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 1022424877082640398) (lf 7584194637) (lf 7584194637)) (node (lf 3424613) (lf 87970997321750) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 1153035863883120662) (lf 286731)) (node (lf 15637749925) (lf 117655797940252) (lf 15637749925) (lf 15637749925)) (node (lf 14027432139) (lf 1026919678603984948) (lf 14027432139) (lf 14027432139)) (node (lf 8523735087) (lf 1022424877619511318) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403029131) (lf 95666437472300) (lf 140749837697080) (lf 10403029131)) (node (lf 11879645328) (lf 10603987034) (lf 11879645328) (lf 11879645328)) (node (lf 963886882651390098) (lf 15301640288) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 17114783975) (lf 1022435875822960708) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 963883578881130574) (lf 846773493277622320) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 113255738097708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696389844703002698) (lf 9371981929517390020684) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326221) (lf 846753702068322316) (lf 3326221) (lf 3326221))) (node (node (lf 105014166282383) (lf 117653515894812) (lf 1153040265150922822) (lf 105014166282383)) (node (lf 117111747289283) (lf 95663954804782) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243941) (lf 8053981274) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260741) (lf 882793497827508244) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597603) (lf 3473789) (lf 6936768489915630878746) (lf 1597603)) (node (lf 26941055131685) (lf 8053981212) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232104501263) (lf 12483231802) (lf 52232104501263) (lf 52232104501263)) (node (lf 958547) (lf 124805711134758) (lf 958547) (lf 958547))) (node (node (lf 918813498284261508) (lf 11678048302) (lf 114359947477072) (lf 918813498284261508)) (node (lf 103916265447603) (lf 11677319212) (lf 103916265447603) (lf 103916265447603)) (node (lf 14295802005) (lf 17046683760) (lf 14295802005) (lf 14295802005)) (node (lf 2072701) (lf 124809066037336) (lf 2072701) (lf 2072701))) (node (node (lf 10256777027746147745798) (lf 1026938371710943318) (lf 1153049059767681072) (lf 10256777027746147745798)) (node (lf 8389107757) (lf 7516930092) (lf 8389107757) (lf 8389107757)) (node (lf 52232909938767) (lf 113257214591054) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326231) (lf 6493920524759159963662) (lf 3326231) (lf 3326231))) (node (node (lf 2617548835) (lf 1026919677798285340) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 102266661453876) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108541313192) (lf 9371981942711529554020) (lf 128108541313192) (lf 128108541313192)) (node (lf 3375445) (lf 792714904586289172) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 125351036682245) (lf 936833391197290522) (lf 1368199)) (node (lf 34637770711055) (lf 12080889908) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434573) (lf 13825163342) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 124805576376356) (lf 2023603) (lf 2023603))) (node (node (lf 7600770206283894702214) (lf 98964099989511) (lf 7010609514903689986084) (lf 7600770206283894702214)) (node (lf 9002839869819446395028) (lf 98962489376812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 9371900854828492554298) (lf 135804250415255) (lf 135804250415255)) (node (lf 14093884496544902398014) (lf 7231790286609372577804) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5973155865) (lf 125351037239303) (lf 7674701321951836094524) (lf 5973155865)) (node (lf 105015911243935) (lf 102266258800686) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731139018789) (lf 963886876543598676) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 1153011674090078222) (lf 3375405) (lf 3375405))) (node (node (lf 810740302977712260) (lf 16912449564) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973286981) (lf 837768492777685044) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 1022431474018287628) (lf 1958115) (lf 1958115)) (node (lf 3473755) (lf 936830092662407188) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1187973) (lf 113260301967438) (lf 140748629737510) (lf 1187973)) (node (lf 8781442908838841073806) (lf 17046945918) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 941365585509941392) (lf 139652204838996) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852564565) (lf 140754334122032) (lf 7852564565) (lf 7852564565))) (node (node (lf 11879587985) (lf 1089656) (lf 855775194974240806) (lf 11879587985)) (node (lf 32439015923739) (lf 16912449580) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865737) (lf 8412643151291691417676) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105596) (lf 140748226920460) (lf 2105596) (lf 2105596))) (node (node (lf 102815008776331) (lf 10603560988) (lf 7674728344649111994430) (lf 102815008776331)) (node (lf 1597507) (lf 918829987938271278) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 1144031961552732246) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391803) (lf 1153030365788028942) (lf 3391803) (lf 3391803))) (node (node (lf 2751782949) (lf 1144026463994478620) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 954862083089530932) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 1044959917650018318) (lf 7315693613) (lf 7315693613)) (node (lf 3408231) (lf 7305658333195195957270) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 1153049058022850582) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8053800988) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 98964100481076) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 137998776385558) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 112159112134700) (lf 103364831199292) (lf 11476787339)) (node (lf 12148170915) (lf 139648580960346) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 16912449632) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872496543863466164312) (lf 140754334285892) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46731190542357) (lf 113258623926350) (lf 1153025970023153712) (lf 46731190542357)) (node (lf 4094124061) (lf 963886874261880876) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825607806998102042) (lf 954876378217087054) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260687) (lf 855760901323079692) (lf 3260687) (lf 3260687))) (node (node (lf 105014031999119) (lf 7516553244) (lf 1153040265822011472) (lf 105014031999119)) (node (lf 125907840344261) (lf 1035923578652721198) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243913) (lf 1144052852273938522) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227975) (lf 87970863104020) (lf 3227975) (lf 3227975)))) (node (node (node (lf 303109) (lf 3383707) (lf 1153018271965249562) (lf 303109)) (node (lf 33538393350157) (lf 95668115193900) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858267791) (lf 116561923440716) (lf 114912858267791) (lf 114912858267791)) (node (lf 974899) (lf 124807724400708) (lf 974899) (lf 974899))) (node (node (lf 9961448974183116652550) (lf 1026916381478387758) (lf 140751985180760) (lf 9961448974183116652550)) (node (lf 103915996995733) (lf 963865983540641836) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 7600977394952135344186) (lf 1761367) (lf 1761367)) (node (lf 1711436586065690684) (lf 140754334449752) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 118208171548823) (lf 117655797940231) (lf 7969840217733447778360) (lf 118208171548823)) (node (lf 68723570810909) (lf 138546787385388) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690018385) (lf 1035941170838765646) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375389) (lf 675618015739559950) (lf 3375389) (lf 3375389))) (node (node (lf 11476967587) (lf 1144013269854748700) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 117659824472116) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 1135033558256975974) (lf 892971) (lf 892971)) (node (lf 3539285) (lf 8560117993903508357140) (lf 3539285) (lf 3539285)))) (node (node (node (lf 598023) (lf 8053293061) (lf 140747823890458) (lf 598023)) (node (lf 105015240155307) (lf 12483543098) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843418129) (lf 13825343566) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859795) (lf 1022425978204897318) (lf 1859795) (lf 1859795))) (node (node (lf 3288473615) (lf 13825531982) (lf 1153029267752779812) (lf 3288473615)) (node (lf 3825639465) (lf 1144013269854748716) (lf 3825639465) (lf 3825639465)) (node (lf 972895731106496662) (lf 9371909862027747311674) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304358953151) (lf 1153003977374351372) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14563877015) (lf 8053850119) (lf 1153025970828460092) (lf 14563877015)) (node (lf 105015844126878) (lf 117659421818926) (lf 105015844126878) (lf 105015844126878)) (node (lf 130307766132901) (lf 116556286345300) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506477) (lf 1153012773601722382) (lf 3506477) (lf 3506477))) (node (node (lf 1026919682362613892) (lf 954865381221548060) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047159881) (lf 9297996781644673400884) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 140752723214348) (lf 1859787) (lf 1859787)) (node (lf 3375457) (lf 1153040261795479572) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1253521) (lf 10604290144) (lf 936845490254381104) (lf 1253521)) (node (lf 1450033) (lf 112160790020172) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 126458199326806) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 140752723574840) (lf 16980549845) (lf 16980549845))) (node (node (lf 1204243) (lf 17046683655) (lf 6936804530807277813808) (lf 1204243)) (node (lf 94905178115550791936065562) (lf 954865381221548076) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103972048106303450790821912) (lf 963882476483821644) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3547567) (lf 6936768482219049484300) (lf 3547567) (lf 3547567))) (node (node (lf 102264984453258) (lf 112160789856284) (lf 140750239809598) (lf 102264984453258)) (node (lf 13624713411) (lf 927837187193028654) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 1144031961552781398) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522875) (lf 1153040261392826382) (lf 3522875) (lf 3522875))) (node (node (lf 3288670245) (lf 113256140750876) (lf 3288670245) (lf 3288670245)) (node (lf 99739700883462732043010058) (lf 963869282344288308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980484325) (lf 1022407285298987028) (lf 16980484325) (lf 16980484325)) (node (lf 3359083) (lf 792716004097916950) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 855771900465889306) (lf 1138823)) (node (lf 3959808043) (lf 138546787385372) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323533) (lf 113262180548666) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 1022425977399590938) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7453250302387237781643) (lf 125353251864620) (lf 972881983854805054) (lf 7453250302387237781643)) (node (lf 837768498751226002) (lf 125354929750116) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311307530437) (lf 15301804132) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872496542763149099064) (lf 1044959921408114758) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 83418980840614172431630340) (lf 113257751363591) (lf 936845485825196080) (lf 83418980840614172431630340)) (node (lf 68723570860085) (lf 1144030862041055276) (lf 68723570860085) (lf 68723570860085)) (node (lf 2064588) (lf 963883576398102606) (lf 2064588) (lf 2064588)) (node (lf 3227925) (lf 1153035863212032012) (lf 3227925) (lf 3227925))) (node (node (lf 855771900802154638) (lf 11677319196) (lf 1044953867785846872) (lf 855771900802154638)) (node (lf 8412670170696942895236) (lf 1144009971320225838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738601) (lf 126451891093600) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391821) (lf 6936714443421567451156) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1351813) (lf 3506559) (lf 7674692296060883664922) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 117658348077100) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071971074416656582) (lf 125358016593996) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 111830139851395718072385586) (lf 15235022942) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 96216999387275) (lf 95666572296238) (lf 6789194542823244169252) (lf 96216999387275)) (node (lf 101716973625493) (lf 95665565057068) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 7822347331036307374138) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224653501) (lf 140753059471464) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 963853893275631750) (lf 126452897726554) (lf 936849883871707192) (lf 963853893275631750)) (node (lf 138551150198964) (lf 126451891093548) (lf 138551150198964) (lf 138551150198964)) (node (lf 193520556769360) (lf 1035941172046774350) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227941) (lf 7010456380421731205134) (lf 3227941) (lf 3227941))) (node (node (lf 12013887651) (lf 14227767324) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 12080513076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811051) (lf 138546787582064) (lf 811051) (lf 811051)) (node (lf 3178841) (lf 7674692292762348781588) (lf 3178841) (lf 3178841)))) (node (node (node (lf 335897) (lf 10604306476) (lf 882795697656070180) (lf 335897)) (node (lf 105015240155279) (lf 14362591318) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553310987325458780586000) (lf 117661971955796) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007157) (lf 1022420481317765168) (lf 2007157) (lf 2007157))) (node (node (lf 5436219409) (lf 1089632) (lf 6936768496512700645414) (lf 5436219409)) (node (lf 11511308765289616048152) (lf 14227767340) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1108003719927611542) (lf 102262098362426) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153061709118619838) (lf 792721504743063564) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12416458905) (lf 125351842578439) (lf 936852082894962748) (lf 12416458905)) (node (lf 4228358201) (lf 126455514972206) (lf 4228358201) (lf 4228358201)) (node (lf 134705543946405) (lf 116555749523540) (lf 134705543946405) (lf 134705543946405)) (node (lf 3391797) (lf 1153018271159943182) (lf 3391797) (lf 3391797))) (node (node (lf 10847144904496058220550) (lf 102262098051100) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012103) (lf 918833286473154612) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 124805308334094) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490145) (lf 792721505414152214) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1646745) (lf 10604118023) (lf 140749300826160) (lf 1646745)) (node (lf 3288702993) (lf 1144027565653999694) (lf 3288702993) (lf 3288702993)) (node (lf 5839151171) (lf 139652339056726) (lf 5839151171) (lf 5839151171)) (node (lf 16443416757) (lf 972880880249536572) (lf 16443416757) (lf 16443416757))) (node (node (lf 1812127763) (lf 1135009369605242938) (lf 828759094768107568) (lf 1812127763)) (node (lf 103916399648923) (lf 102262098051116) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441764505) (lf 1026932871938179148) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227913) (lf 792710506539778060) (lf 3227913) (lf 3227913))) (node (node (lf 33537050976269) (lf 125354929586204) (lf 1153035866970128452) (lf 33537050976269)) (node (lf 1613893) (lf 9371873826633658515502) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 1144031961552978006) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440961) (lf 1153003977911222292) (lf 3440961) (lf 3440961))) (node (node (lf 7046832169) (lf 113257751363612) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 9371909858729212428340) (lf 13893198019) (lf 13893198019)) (node (lf 7584211047) (lf 1022425976996937748) (lf 7584211047) (lf 7584211047)) (node (lf 3285391) (lf 1153022669743390742) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 882787996645490710) (lf 155655)) (node (lf 15637749927) (lf 1026938369496236060) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 1135006070466150452) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 140752723279892) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812045835) (lf 139648581017726) (lf 972878685319921720) (lf 1812045835)) (node (lf 11879694504) (lf 1035945572643422294) (lf 11879694504) (lf 11879694504)) (node (lf 14295916691) (lf 983130) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 1130517868430622782) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 112157702848519) (lf 7305757426680649449520) (lf 10403111059)) (node (lf 9224227824150620029082) (lf 112156629106732) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311374549144) (lf 1026932872743518284) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195149) (lf 7010609501709550452748) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282395) (lf 102258474057756) (lf 8560226107782356140102) (lf 105014166282395)) (node (lf 97926681079912863791333380) (lf 963865985285799982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076843046387410583718) (lf 139646433230938) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178821) (lf 828750302298963988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 3391869) (lf 140748227035162) (lf 1597579)) (node (lf 12550758563) (lf 1144039658134208540) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784583) (lf 125356808634426) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312604388730732592) (lf 1044959918455324698) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 81000833945388945089052676) (lf 138547391594540) (lf 936857584882286662) (lf 81000833945388945089052676)) (node (lf 33538661720085) (lf 139648580960376) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771141) (lf 139653412798566) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072827) (lf 1044959922079203408) (lf 2072827) (lf 2072827))) (node (node (lf 954862087049461892) (lf 116556286296071) (lf 1153040263674527792) (lf 954862087049461892)) (node (lf 4094074909) (lf 1144031961552699436) (lf 4094074909) (lf 4094074909)) (node (lf 53332690001999) (lf 9298122896727891165262) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227927) (lf 1153049057351761932) (lf 3227927) (lf 3227927))) (node (node (lf 10805821584) (lf 918833285130780700) (lf 10805821584) (lf 10805821584)) (node (lf 98530627489893313900199942) (lf 1035923579860729902) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108541542568) (lf 139646433427552) (lf 128108541542568) (lf 128108541542568)) (node (lf 3178833) (lf 6936768486617095995412) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 1089564) (lf 855768597904474138) (lf 581639)) (node (lf 34637904994343) (lf 927837191353778222) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071970524325265550) (lf 139651667968076) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056439) (lf 1022418281489170468) (lf 2056439) (lf 2056439))) (node (node (lf 113811198697611) (lf 1026919677798285319) (lf 7674674287159932289060) (lf 113811198697611)) (node (lf 6936804533563976614036) (lf 927840484519739436) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 8412670162993851039802) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089087) (lf 720657313635139596) (lf 2089087) (lf 2089087))) (node (node (lf 5972893719) (lf 9060679770) (lf 140749837156408) (lf 5972893719)) (node (lf 8523341883) (lf 8412526041208705155118) (lf 8523341883) (lf 8523341883)) (node (lf 1859779) (lf 963886874530332756) (lf 1859779) (lf 1859779)) (node (lf 3260711) (lf 936836692953399310) (lf 3260711) (lf 3260711))) (node (node (lf 88255274414891845003001860) (lf 15435874332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 7600896326860307644468) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 1022420478901846028) (lf 2056429) (lf 2056429)) (node (lf 3359067) (lf 1153025968144105492) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253511) (lf 1294471) (lf 891803996422455334) (lf 1253511)) (node (lf 131403384938639) (lf 1294448) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858316945) (lf 14227996756) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566565) (lf 140749300326448) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715085) (lf 1089648) (lf 1153022670817132582) (lf 10805715085)) (node (lf 12416516248) (lf 15435874348) (lf 12416516248) (lf 12416516248)) (node (lf 66526963769431) (lf 1144016568390123578) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249059068) (lf 972865489838211084) (lf 17249059068) (lf 17249059068))) (node (node (lf 10404224881745549475850) (lf 139647037456496) (lf 1153040264479834172) (lf 10404224881745549475850)) (node (lf 175926021685304) (lf 7822257252446690033710) (lf 175926021685304) (lf 175926021685304)) (node (lf 1892455) (lf 117654187360342) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 855762000834707470) (lf 3277113) (lf 3277113))) (node (node (lf 1035923583082487942) (lf 112156629106716) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638077641) (lf 927840486801653812) (lf 15638077641) (lf 15638077641)) (node (lf 7584194605) (lf 1022425976594284558) (lf 7584194605) (lf 7584194605)) (node (lf 3457381) (lf 1044923084547358742) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3424627) (lf 1153040261929697302) (lf 548875)) (node (lf 12416589993) (lf 6443188252) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082829) (lf 1026919679140855860) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 1022425977131155478) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 95666571690028) (lf 855787294031331388) (lf 11476770955)) (node (lf 1466419) (lf 10604118106) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 15435874400) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 124807723860036) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161240211) (lf 963883579015348302) (lf 8560136023695180660784) (lf 14161240211)) (node (lf 1548349) (lf 113256140750892) (lf 1548349) (lf 1548349)) (node (lf 12765696389844703002650) (lf 1144026463994773580) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162383) (lf 8560136003903971360780) (lf 3162383) (lf 3162383))) (node (node (lf 87421577519247) (lf 6040158236) (lf 140750776680518) (lf 87421577519247)) (node (lf 125907840311491) (lf 95665565417518) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 138546787516506) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342661) (lf 891800697082265620) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7010555466210603302938) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 138546787516444) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 138550948364346) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958515) (lf 124806382223408) (lf 958515) (lf 958515))) (node (node (lf 112159649513604) (lf 927837185984806917) (lf 1044949473497514064) (lf 112159649513604)) (node (lf 101716973740197) (lf 918829986595848236) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443416725) (lf 16912449656) (lf 16443416725) (lf 16443416725)) (node (lf 1711436586065756268) (lf 1044959922616074328) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1252047977019793414) (lf 1035945571099918422) (lf 7010609525898806263864) (lf 1252047977019793414)) (node (lf 8389107741) (lf 8053801004) (lf 8389107741) (lf 8389107741)) (node (lf 69825364451415) (lf 113257751461966) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 7010429358823966933006) (lf 3162395) (lf 3162395))) (node (node (lf 2885984291) (lf 1035926877187244060) (lf 2885984291) (lf 2885984291)) (node (lf 127008023060679) (lf 112162266251316) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108407095464) (lf 1144039658134306916) (lf 128108407095464) (lf 128108407095464)) (node (lf 3391829) (lf 1153018271562596372) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 125351036682247) (lf 8560226083593100328986) (lf 1630343)) (node (lf 91277957943850287122169894) (lf 837768497341087796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192783) (lf 13825212494) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056419) (lf 1044959919126413348) (lf 2056419) (lf 2056419))) (node (node (lf 7600842263877932630150) (lf 12483338298) (lf 7674692301558441803812) (lf 7600842263877932630150)) (node (lf 9002857884217955877012) (lf 98963563118636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 963872580879171642) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544365527102) (lf 1153002877862707212) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10268893333) (lf 126452897726560) (lf 7969849227131725791292) (lf 10268893333)) (node (lf 140200551866543) (lf 112161863598126) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280644) (lf 9371909876321398472788) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391789) (lf 6936723447322287325198) (lf 3391789) (lf 3391789))) (node (node (lf 1026913085091496068) (lf 17046683676) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047028805) (lf 837768493180338228) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 1022435872064864268) (lf 2056431) (lf 2056431)) (node (lf 3490139) (lf 1153035863748902932) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1253509) (lf 116558836834388) (lf 828759099197292592) (lf 1253509)) (node (lf 8781505959783715651726) (lf 102265185370170) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912791199888) (lf 14362034262) (lf 114912791199888) (lf 114912791199888)) (node (lf 7852564533) (lf 1022420481854636088) (lf 7852564533) (lf 7852564533))) (node (node (lf 14027071633) (lf 983047) (lf 1153025969352065062) (lf 14027071633)) (node (lf 94905178124558541550665770) (lf 17046683692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865689) (lf 927853681478058060) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260675) (lf 6936714439023520940044) (lf 3260675) (lf 3260675))) (node (node (lf 86871821664394) (lf 98966650126364) (lf 8560226103384309628990) (lf 86871821664394)) (node (lf 4765294659) (lf 918829989012013102) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 1035945568885276758) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440955) (lf 8560226076996030562318) (lf 3440955) (lf 3440955))) (node (node (lf 3288670247) (lf 954876376337989660) (lf 3288670247) (lf 3288670247)) (node (lf 5167996995) (lf 954862083492184116) (lf 5167996995) (lf 5167996995)) (node (lf 8389501005) (lf 140752723230734) (lf 8389501005) (lf 8389501005)) (node (lf 3424615) (lf 747680007824130070) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 792721505682587674) (lf 1138821)) (node (lf 3154485291) (lf 138546787336220) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 1135006070466281524) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 140752723296278) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624270987) (lf 112155286667271) (lf 1044938478381236284) (lf 13624270987)) (node (lf 12148170899) (lf 138549069316192) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623812) (lf 17046683744) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13872496543863466164280) (lf 1022431477910601798) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46732801187861) (lf 1026933973664432206) (lf 1153029268558086192) (lf 46732801187861)) (node (lf 8389107771) (lf 116554273030188) (lf 8389107771) (lf 8389107771)) (node (lf 16980287693) (lf 954876378753957966) (lf 16980287693) (lf 16980287693)) (node (lf 3326223) (lf 1153025967607234572) (lf 3326223) (lf 3326223))) (node (node (lf 720663361889681550) (lf 8053424156) (lf 1044949469739335760) (lf 720663361889681550)) (node (lf 125908377247941) (lf 95665028595758) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642341) (lf 1035953265466703968) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260743) (lf 1044923084413141012) (lf 3260743) (lf 3260743)))) (node (node (node (lf 565253) (lf 3408255) (lf 6936804518712649908250) (lf 565253)) (node (lf 33538124849165) (lf 1294380) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967695) (lf 117661435084876) (lf 131405666967695) (lf 131405666967695)) (node (lf 811091) (lf 124807858618438) (lf 811091) (lf 811091))) (node (node (lf 9961593089371192508422) (lf 95666438012974) (lf 127554087092318) (lf 9961593089371192508422)) (node (lf 99517816152213) (lf 95663551791148) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587207) (lf 918836585008037946) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020088513050675347516) (lf 127558583386206) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118208171532435) (lf 1144031962157006934) (lf 846777891324133432) (lf 118208171532435)) (node (lf 68723570745373) (lf 139646433230892) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585320401457315920) (lf 113257214640206) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490077) (lf 1153003977508569102) (lf 3490077) (lf 3490077))) (node (node (lf 12013838499) (lf 12482723868) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 12080332852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 1144040757645934694) (lf 909411) (lf 909411)) (node (lf 3359063) (lf 1153022669609173012) (lf 3359063) (lf 3359063)))) (node (node (node (lf 204817) (lf 8926461980) (lf 1153049058291286042) (lf 204817)) (node (lf 97318524510351) (lf 13691502668) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192777) (lf 13825409102) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859763) (lf 140752723427366) (lf 1859763) (lf 1859763))) (node (node (lf 5435957263) (lf 14228168788) (lf 1153035864822644772) (lf 5435957263)) (node (lf 3825639449) (lf 12482723884) (lf 3825639449) (lf 3825639449)) (node (lf 1108004270019068054) (lf 102261024571450) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304358887615) (lf 720660612170072076) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805780629) (lf 138547391594592) (lf 8560172059089269456956) (lf 10805780629)) (node (lf 139650796044462) (lf 11677679662) (lf 139650796044462) (lf 139650796044462)) (node (lf 134705812644037) (lf 1144030862041104468) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522861) (lf 6936768483318561112078) (lf 3522861) (lf 3522861))) (node (node (lf 1368103) (lf 963872580610506780) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 9371783757939645825076) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 1022398488803180558) (lf 1859755) (lf 1859755)) (node (lf 3408225) (lf 140747421237268) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1384593) (lf 125354929856612) (lf 972874287273410608) (lf 1384593)) (node (lf 3288719405) (lf 113260301598798) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 14362214486) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 1022424880169648188) (lf 16980549813) (lf 16980549813))) (node (node (lf 1543675923) (lf 927843786880041018) (lf 7305739412282139934768) (lf 1543675923)) (node (lf 94905178124557991190806554) (lf 963872580610506796) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048137830297584074776) (lf 963882477960216652) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3383707) (lf 7010555458514021908492) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 113260301500444) (lf 1153049060707205182) (lf 15944730714125)) (node (lf 13624729795) (lf 927837188266770478) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 1035945570093285462) (lf 135805324288199) (lf 135805324288199)) (node (lf 3350935) (lf 140747018584078) (lf 3350935) (lf 3350935))) (node (node (lf 3825541157) (lf 1026933971449659420) (lf 3825541157) (lf 3825541157)) (node (lf 13893214411) (lf 963869282746941492) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 1022418280415428628) (lf 15906676941) (lf 15906676941)) (node (lf 3391851) (lf 1153018271696814102) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 936836693758705690) (lf 1204359)) (node (lf 3154468875) (lf 139646433230876) (lf 3154468875) (lf 3154468875)) (node (lf 13758931085) (lf 116560715481146) (lf 13758931085) (lf 13758931085)) (node (lf 13577312605488510992464) (lf 1022431474957811738) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155085) (lf 125351036813319) (lf 140750240350270) (lf 1155085)) (node (lf 1482805) (lf 126454441377894) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 138553766936676) (lf 14295916693) (lf 14295916693)) (node (lf 1024123) (lf 140754334302278) (lf 1024123) (lf 1024123))) (node (node (lf 99516071190675) (lf 1144027564110495822) (lf 8560226095687728234544) (lf 99516071190675)) (node (lf 33539064438813) (lf 117653784674348) (lf 33539064438813) (lf 33539064438813)) (node (lf 16913170636) (lf 8412679181188222074958) (lf 16913170636) (lf 16913170636)) (node (lf 3277077) (lf 972854491634925580) (lf 3277077) (lf 3277077))) (node (node (lf 855771350710796430) (lf 927837185984806940) (lf 140751984640088) (lf 855771350710796430)) (node (lf 8412670172895966150788) (lf 8486529190285791756334) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642313) (lf 8053981280) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440973) (lf 7674584206371291693076) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1613957) (lf 3539327) (lf 846761398649716762) (lf 1613957)) (node (lf 90673421238059478307651596) (lf 10603937836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 936862535504150670) (lf 126457528238156) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023669) (lf 127558583844968) (lf 2023669) (lf 2023669))) (node (node (lf 96217938927759) (lf 1144009971790233646) (lf 6936768495413189017636) (lf 96217938927759)) (node (lf 134702591025317) (lf 1135002771930857516) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641372183) (lf 927843784262795322) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249050813) (lf 720654015100207116) (lf 17249050813) (lf 17249050813))) (node (node (lf 963857191877664902) (lf 8926396506) (lf 1153035866164822072) (lf 963857191877664902)) (node (lf 16912982202) (lf 138546787516460) (lf 16912982202) (lf 16912982202)) (node (lf 827491) (lf 113257751642190) (lf 827491) (lf 827491)) (node (lf 3260709) (lf 8559982882616152113166) (lf 3260709) (lf 3260709))) (node (node (lf 1351717) (lf 14362001436) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 12080578612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 1022395190134030348) (lf 614443) (lf 614443)) (node (lf 3211609) (lf 846758100114833428) (lf 3211609) (lf 3211609)))) (node (node (node (lf 598041) (lf 95668115922990) (lf 936838893184614436) (lf 598041)) (node (lf 131404458762415) (lf 1294426) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553901283135817486237712) (lf 14227816532) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389599349) (lf 1130506872374657072) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956877) (lf 786439) (lf 792724800190939174) (lf 9731956877)) (node (lf 101716906541208) (lf 14362001452) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777753) (lf 1135009369001033786) (lf 1777753) (lf 1777753)) (node (lf 1153061709118554302) (lf 828750301762093068) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14563942553) (lf 125353252028516) (lf 8560226102284798001212) (lf 14563942553)) (node (lf 4228358193) (lf 11677859886) (lf 4228358193) (lf 4228358193)) (node (lf 9003074085041039229124) (lf 116556286525524) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424565) (lf 1153022669206519822) (lf 3424565) (lf 3424565))) (node (node (lf 127005338427555) (lf 102262634922012) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 918833287546896436) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 1022408384407977998) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 828750302433181718) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646761) (lf 10604306544) (lf 846777895753318456) (lf 1646761)) (node (lf 7583703085) (lf 116558836662356) (lf 7583703085) (lf 7583703085)) (node (lf 6107586627) (lf 786522) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 1022435875286089788) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 927853682350473292) (lf 8560118009296671146032) (lf 10134659219)) (node (lf 103916399583387) (lf 102262634922028) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311374647496) (lf 112157703012428) (lf 119311374647496) (lf 119311374647496)) (node (lf 3260681) (lf 8560081960708442816524) (lf 3260681) (lf 3260681))) (node (node (lf 1279055281468424212) (lf 10604183580) (lf 1153040265016705092) (lf 1279055281468424212)) (node (lf 55531042021443) (lf 7896161322331974303790) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805189808295) (lf 126450683084890) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473729) (lf 720660612706942996) (lf 3473729) (lf 3473729))) (node (node (lf 7046897705) (lf 1135020364117164060) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 98962489688116) (lf 13893197963) (lf 13893197963)) (node (lf 8523751535) (lf 1022431474555158548) (lf 8523751535) (lf 8523751535)) (node (lf 3375473) (lf 846759199626461206) (lf 3375473) (lf 3375473)))))))
set_option maxRecDepth 524288 in
private def p31571 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ce358920f1065452e8a591528f4b201c3d2514b8a9a452a770c52f0d911f9e770817720351ade35b876a8fcb1a7c92c86b0898b131432d4761853a196a154c2a90fce201c3b047518fca206c3a84759906a1d6296cc1c31c914b269648062a5af47343bc52d5807600fc25984df0a6d1f1e3e388350faa14da387c8070fcd02de02088210e1e02da969c041016d1bf640986fd00c54ad695a8062a573018c95c81c4a5a31f9440d882aa59f132c0ce52cd8f7a1c8e4108722a59712f448747bf8f7e1c6e411871a89f30f3427c52c98e0e1bea6bac0f7025934a66ba85210a4614946944d75a59234e42968d74a59314bc2988d1c9adb34ac2998d669a6335b42938d309a3714a42958d1aa58f055409c4d739b0a14bc6b94ad3864e0cac569480f9036203c31e475d90521d723e0c8130f814b16410870e8e0f208c38352c382be4b060768080a57f03bc04052bd8e0e208c39252bb86fa125a95cc73b0df51bfe03186ff0f854ad695a86fca56f1f0495ac8130f514ace02482728e7b204c39e52b181ca02028d3d1a706c91f3e0b0808082e71a24297847b0a1e1f3c3ef8773107a0bcc2dd86d082e305cc0118170a55f46ac33485b30d5d4ab617992a50a294aae07781a9255301f423852a785360a641fc52538d52186492952a58eea1e0c3e852a38d521a3430886daa54314ec8e5d1cb0f8d1b3e3518525068e1b3a94fc0ed03511eee40d87baa53b45f42a690d6a3af1a940b291d6a5371e0c3ba529987ca13523f8c8070fe1094613b8250906720cc3b586cb8d421b2c31a82eea52f1f5c29c5295a39a2092949c47b0a421432948c0f108e64a3e03f828ca51b1f5429d528b8bce4892944c8290fad4a1e34386050d914a161d2856aa46f13fc91b52838b4e083c1745281865a49fe13b8368a4fb0f8c040472f90421cba93dc6ff00c549e610685ac8ed31f4c3b4527788f6130a93ac6ab069e1b7a939c57b0b551bde37b874ca4e317fc925526f8f921b22936c5ff0d911fe63fc85c0a4d71a3c36c46f18de2209a90ac44d0c451f263518833106e1bdc37888250f9248542d986b4a4571a8c1f885ef245549a611185dca4cf1aac111834f0c321b84326830ca4cb0324221524b8d4613fc9259236a4c71aac111834f0c320c1432686e0a4c31de41b4524b8f8e1b2437b86292495497e41a87c6a46f1a8c288850f0b7248da92ec6a10d9d1f763eb853a8de7209c414877a89ff1a7c41988370dee1bc441287c909fd140e37987dc89ff144428785b30c5a1aba26dc4ff00fa140a242c485090e00ba144c6ab06a21b82143c28900ee0a1a26ac4db0c96135292dc3ff07fa00ba92cd21b0d421a1c30286caa4af08442d5456f8a8215ba92ac5450c260ed43488588a4a70d3c36d5251840e08042b0524f8a8a15240f147f58dee1fd42e0524d8de61f3a925c8250d5d49262f792478a621a8492286af104a1bdc3e388332385491629883f30c161a84314862d0d9211bc286524390521f221fcc3fb07f200ba237c46f0f914906015816ea47f0964145523d84fe188291dc58d0ad948e63f78838a46f18cc36452358a8e152401752338d1214cc36447a1900e1e82918c621245f209c4148800a45b46943ff522b906e1bc43e488330dee2094357862d0a1948a62ff92278d421b2a912c27f0c45488e2fb85dca443150c33985f50ac1487e0648223069a09ba90ec22304dd486e90788328fdf206c3f75219842e09e412742e385c6170290bc5c10f9a201c3fc52158d46143431686b28d931a8436452138892187a908c7c7241f20d4412475b900e1d6a906c1e10c2a079237fc7fd0dfd482e1b983b885a300f410081b303a10b1e163864505a1482607681aaa40f0414081865aa40b0a4c18252038c9a19642695201878e0f4485351ff8076056404051fd8af60f748f5457d8a8a15f42ee51fb8366073a8fcc2cb0cfa155c1ce51f7809e0ddc1fb83b6a147150c2a3839aa143428485183cb215d42861e983cf214147d630983f70bb947ae02691eaa3e701341028080a3e30404091435586aa18641ac51ef801a00040fb81c4a3db04040ac8122a3d7079401683baa3d3013c1ee8080a3cf42ec30e90b0a3cb1514354868d0cb5478e08082bd024502ae01c80aa8e77208c39d51dd809a47728efc20123bd47860ae81a8a3bf01340d981e4a3bb079400d8080a3b7003c002800123b3018c1d386f90f2320843c846b78dee209435b51d785ea18ec28951d58d4e17d433986c4a3a70f9c04051d181fe049a8e7c61b088d473641a876aa39720d43ea446f8de220da234c46900f211ba8e4c44b0a75069e13b81a68edb1a843b687730de21bcc41b87cf0d9216e428851c785260b3a2afc5430abd471639388130e25470e350860b07e61b24319850c8f0320fc1b486f58dea1e028e0d1a50fa946fe2a183970ac946f633585f106661ac28ddc837237320a43b651b785220bba8dac2e1211946ce1f185aca3631a843e387c90dee1bc441288370d5e16c436447f78d421b3441b86f10f920fc42f987f70c6e14323fbc6a10c1a085c36585c1106e0b8e41487f685c30b8c03d82e0a35f139c34291ad8cca0b6434c51ab8d4611e428651a984ee18341a483650d96469e3bc91a5906a20ca0d3c32b06d106960d28075034d169e03a807b051916962d2807f0b4d) (ReplayFast.packedGroup 6 0x11e44065369876a10f29b0d3610a714d9e34686110db14d9632f91b0a6bb17c419686b0a36346c428685b30b721abc90d86c8901b19a440691b10a1a20dc9ae536389ce14e29b0c7d70faa1bc48d286af0b621b229afd1a50a1a4d762dc86c8a6b7009414e53598b160e8c2c05357a49a143a9a8c5810b0e170c30a925126a207829aad21b0d614d4e0db81cca6a306cc2b0534f85b245129a6c373076d4abe987844b255e20ba9a5c6110d1a0f6c1f48580817b089405e826ea693081c0f05347892a3f5a9a2d2430a194d0e1c2877700c54d063db8814872b17dc1ca855ea67f088c139531b8bea4c6a99ec09301954cee3788816a67300ac1dc5337842616a299ac6610b1e1a5a999c2130b594a5e270880d252d4cc63c787caa65f1bec3a481d8a65b09bc138822103c94cae26087bb0f954ca61118304a64f150c1cb84b3264b481c0915323a17642d4349908ca36f17ac8db48299052468a990d2110d61203692186f110194c7e39186eea63b19e42af531b8ce6157a98cc09301991fae1f887eaa62f186493553158c321b7a989d1cb0a714c4624b87e98f621fa2987c5ef0d5d4c362fb8679072e157a985d2110d654c2632f85ef255a4c1e90886aea52b4a5417953058bf21b12981c61724d54c062758536a5f303bc0d152af8a0614da956c47b25270fc428652858a2e0e7290cc3f30a1947e60838138a3c7198c2758694a3af038404051c389aa134c2458138a36f0e0c2a751a989ce1a528a9c2110b5935d630b86d8906b085c3cd443f8ba210fa414d1470d26467a411c37307752086271869490371a949564819807e47e2409c04925f120461f891d682e71a940b9480d8d3e4aba403c6a12351201634592848ffb14c48e147fb8d4a46da3fcc0431ae91fce35091528fd71a8c94947e382a60b7a3efc60324311f4e0ac91e285e71a94179454f8a7e153a08cc033023115ae2a0856a838f00d40e341c5806a07121c3c037070d0e1601b8384871300dc1c440a9806202a2052c0310149029e01880a6825b010c0964131808604c2097c043025d04ae021812a823b00cc08e40b5808202d205cc041017102ee02080ba83b701140ed41dd808a07720ecc04503b10e2e01b838a823700cc08d43a9808e0ea21d5c04707550e9e02383a6875b011c1d646cd8d421b322b6c5410ad91d3e414874e8f3b20a43ce47af90521eba3e2c8290fc51c0641a87008f6f20d43f547b3906a1eda00ac7fd00291e363fe878c8e8f1ff43a3473f8ffa1cfa385c7fd0e151eae3fe87f28e2b1ff438a47978ffa1eaa3cac7fd0f2d1e2e409878a8e8b204c3a2472790261c9a38ec8130e391e0e40987948ec71e0c3b147578f061d5a3d8c7df0f651e8e3ef87a28e6f1f7c39b479b900e1fe23ccc80710090dc640d83708f1f206c40c475f90361d7a3c4c81b0f611dde3bb878e8f0b1ddc3e247758eee1e623a4c7d30e911d063e9874087eb208c1fa474390461e22381c8210e8518f6408863c8e03203431e45c18ff617021fac79b07e90dc63c2837080c71c0c03146fb8e02018a37cc6fb00c51bbe37c8062802b1bbc00a46d18eea1e0c41f86d0a47717f42a0923a85df1a9417742f78d4a0bda178c6a505e10bd635282f48d5f1a7c35746b58d3e1ad2368c6a10da1144635185108a2b1a8c28a450d8d461432287c6a30a1d144e35185128aa314fc2a84377809e0dda963c04b258d49d630c9274a4d71aa4935520d809a483297fc0e9015549462a19250a417013c905521f8c36487a919c60b246548163559204a3f708048fd51ed807647b28fec20723f947c601d91f0a5fb023405541e1809a07820f1c04d03c5079602681e483d301340f443bb809e0eea1dfc04f077d0ee602783b8876f013c1db43bd809e0ef236ec6a90db91b6e35486da8dbf1aa436f46d98d521b62370c6a90dc1079e02681e6839f00f40e7430d8d560c32057c039015d02b601c80ac86f7151c1bd41278076049a092c03b0249048e01d8122819f012406745898a8a16228e8c03b23a104ee025813a827b012c09e413f809604fa065c0490195033602480cc816300e40584139809604e2094c03b025115862a185608ac7150c2b145878a8a161a2c2c5450b09160e2a285828b0315142c041cd807a07320eac03d03a9074601e81d083a700f40e9439b807e0e6a1ccc03f07310e7e01f839e873b00fc1ce43a1807e0e82182c6ab06090c1e355830686131aac184430b8d560c2a8dec69f237915962a185648d8b1a9c3624431809210c2927c04d249d428e01f90a2a5f708d41188ef0a5f3032c04a80970bb92ea689691270d26440255fcba904f609fc55f4ba9975209dc59f43798776151c1bc865aa5ef196c08892f0a5eb175c11482270cb64bce244848b005d4bc62eb85d5013a48d2218c0e508624bc21bbc37707714bc604b80cc952f17b40e1823c95272a5c2928a92a5df013c26a50ef9ed2092487752ed890612ca975c3ff018a0272974c15f03554b9e0b082dea5cb0fdc2215289803a007c0b746b78d3e1ada419c53d104f4a24413476b8d3e20ca37bc6f70ed54b8e33385e90d631a7c3584753900e1d4a970d0d11f860a9489d52df87e646aa96ec1771c314b6e80b8f8502ee3b72359c69f0d6546de10e91b6a4b33e640bb8eeca41f3e647768177204d454e23d852f0a1d)) (q (ReplayFast.packedGroup 6 0x1fc03d82110406083c21a8507217641b484690ab1aee42d2a44c8b108ae5224a4a8eed1e96525ca4d908ca7bb01ec9ee549b810a4b4c38987270e8a0a1c2d382410c3244b409f86df1fd209640a2906d03e25266095801103b1525e10785a705cd525614394918c32097436f5489916241f2972c15d035502de02083d50d2605345c486ef0a4e02da6bbc4b90d2615a46bb52998c2e4b92458c45711622ea60af9477117701e40d548b19176115c0d2912d050e2ea413d827f156a2af427388b1233d44b630c83530dbd2aee55a8abd1576139c2c991a0975344ac8938b258a6a448245dc45726ce4aac30b8d750dbe18fc32588bb06a6069251eca3d09d6139c58a4a3d9636138459248bd947a139c52148bb975209ec45d88bd28ee467c807cb550a422d5a45ec0ef00fa0f641f281a9231a467c0c58b55097e403a45dc0ef11764a6423948bb88ca03bca4084df01de2d5427384e1117a22ec5c0808102ae104c2594ba981de44b4a3b9483034a06ac8959127031601ec0ae8ff70b5a2ea425d8c78a25b01f403f83e707b20f9417381e7051644b488c91271752438c8958569097235daa42c7770e4151de0af8506a55703bc238929980fa06aa5c1cb830a42149c5b94b839706148c5b848b1956a148455b4457a6061a3c36e845711624aac077818b08e20f6494c48b1a8ee09ec98b9303116246645a8852316ad22c6a3b827b262e4c0c2278b5086cf1de41b34457a8ee4c5c981948908ae5242457c61d2345115e03d8283050209ec85890b923ce113c22b85350426081c10688af116242d4846906d20c606b4a42932ea9271c0c0ec5491a91251dc9b390b12172479c29a90b5291f0fa42d6548d82c20b9aa45c7230ff15226a3b827f050609ec98b930308d2100ca3e948908e203940758f4b1dda02140548705258a02d2a44d0b907ce0f641f290bb216a1354a09908d0d262e3c2918b78a8fb01fc03b8470a8ef1a3c36e9317260651f4a3a9477224e0f9423880ef20f951f698b828728f9521e04480b6a90b05240a28f991fd203fca20548381da0a2ca40c07b035551f6981868f0dba44ac890907d089e14d4893947d28ff039c974547d82be3c044dd81ab034a01e40c3903502ee3ebca3dc4a50a1148c62f19230a8f30f2437e547789be41f495580ef031611c41ec84d4a8eb03c4238947380fe0a2a20ec7990efd103e207841d0bb951c610993c6a8df052c07b84a7897a04b202cc05700b21a4c16e449d893a129c32d546d828603dc08d946925a551ae14b82e4a8d31c7438954678ab60e72a32c10d0cb5518e07b811aa8c306dc0e8545f841a00a490382c528bb15640e8545b84020782a2cc55b0b5d515e265813ca8ab15dc2d5545382020492a28c0f902ee046aa27c08d015951362ab85aea89702640b75449835a0772a23c08525a6029c3838710a88b04649f6812ca887021405c5441894a0492a1fc0750a0d50f62ab84a7073950ee04580df01991b2e8d291cd0d9550e63188639286f489c8ddd1bb05dd48c691886aea7d7496c9f554358416073a27fc52509fd49f601f927ca8671e3c34b53658a5e4d92a18cafb065a337aa17c68509ce1484260542d8cfa1214259542b89ce50a62909122a84f4b442a754258c6a0bbaa11c0d520e950860ac82bb05d1507e04492d2a83b035c7a044618e4e04aa22dc45b00b61182a0dc159059d506612e835aa82f01f403f82e6a81b01dca06541580ee01d4174541382a60b9aa08d2f309ad503e326865909ad503603a82e6a81701f4173482387ae208aa04c78f1071501e0d681c4a80b38141538e4ea8070c441928327130d50060718284a7ff470429d53fd85264dd61859375060d4fee2f886b4a7f3056c09453f7864e42629fad21b0d694fce270811708ee12628ebd1d704dd4fc607380b0a7df054409f53ed8e361c929f5c6130bb94fa6046816ea7cf19dc19c82930d8a172c1854cf7889633da9f2c2a51dbd4f8e1a7822324a6193418653e18cbe1aca9efc31506562bf29eec07505154f5e93d93d6a7b718345cb53d98d021b329ebc7c309e94f563ec85389af34f546a584eb1af14f5627384e11abd4f4e083813aa7a318cc2dc850ca79f33042258cb8a79b174c18653cb8cfa196a9e4c6130d220ed42c053c787d216ba337c1c30cde15429e2c5e919c54f0e33b86c4a7831a0c40753bf88920df421153ab8bde4eaa9dec5e90be22ce29ddc4790a1d2f9e30c834f0dc12f7e5ef844b17cd4ee614992f524094ede17e865aa76b4bd418553b387ee4da63099368a76319ec2af53af8c1a2e920b9c16502e54eb60a78138a75717c458453a985260c1a27fc4ff0d9920d63078834a74f08a418453a58b16160a19ac3350cd61aca9d1c70110494e8637e8712a73f01fc03d8508a73b197c987539b82aa04fa9ccc0e70845305e9cc8c17063633929ccc33506462f429cbc07700f6068a9cac07903514e4e33e82caa7230574173538f865e1ad29c6c503103d4e2e03a8472a7130a4c16553878d1e1b829c2c68f09ad4e0e0a88138a7031c6c37c537f80ea14229bec31304320bca9bdc61b0bb94de634484e10d9a470429c53778526196a9bac22306b54ad635686ec88bf4ad422f5373a49a20f436653658d024d929b8c5e90cce1aba9b7c20d0ac94db6113822909094dae04780aa901b) (ReplayFast.packedGroup 6 0x3da40228f55092a210428f88c312c2249c2a582d11e9a0a943a58f5e92c3012c29a8f4b1ee20544077808123e608047af82a51e99147e24a8009000e014402a829f0cee047438f878d070a100c28f42c5875e011c7b6892309963dd47b480451eaa474416282c10cf63d347af89351ed625347bc8955840e49ca4a6c6930a9a258249ac37307390ebe0238f6d1246132c7ba8f77096a3da40228f55075e0f741ec83d723be3de47b88f6b1e9a14d42a68927092a3cc48e8867b1299249e004805100aa13cc1c4878d0f85248e0228f55008e3db48fe8f792a7a3dd4491807d00fe0f5c09e8f6b01fe3cc424a89270d260b9c7af4923aa7a3dd40238f6d008a3d548fe8f79124604f40a98f5f0d26249c49a84e112a9248e7b4802b01fe3cc42ae867b073a3dac24a892712461a4c2a68f5f057e3d322aecf69008a3d543a58f5f0d26249c4668495054a3dac7a6855d073954f60238f6d02aa0f6c28248c7854a15344634f69808a3d540238f6d1be237bc7b4815509960f6ca9dc13d005652cc2bf83ba908701147aa80471eda37c46f7884303ca00a40dd92c1aa7204f2421cf75008a3d540238f6d009637c46f7857b0afe3de4a598693027a210c1d780809ed33d2c0a88f75008a3d540238f6d009637c46f7953d0af615fc7bc94b3027a04e41d7818b1ed254ec9c88f5f06c21a4c7ae8843258154f60228f55008e3db46f88def2a7a00ac014810903ca54e403f83baaa7b05440228f55008e3db46f88def027a04e4a9c818b03763da40f2953b840608147ae83611ebd54e626784d10cb547ae03e807b23d554de10281e4aa6b03fc0a7813caa67053c0a98f31054a3d7aa98c1b3039954be12690dcaa5b080c1088586a85f11eca1753518c9a19142af837326a154ae14c8227060954a60ab8122aa4f16249a48580aa4b1594106855e96d7114c2278b6aa05340a477781771f39548e0ad91f0a9971984a65539981de4e628e0d1c10a715486070933caa3f012c024819eaa3b03b4974551b88f61452a8cc15d05d152fea5f8814aa2f055428455158a8a1a449e55513883e12caa88c7150e65543e19c93c2a797120c9e5550da6aa1b22a85c47b2a09542623d91b18d1246c2402c5411009541e0a8813aaa0b1abc9089218a603185c14451cba3964c02a81d35d245e48f2a80c6af29ff4cec34a54fd876a4f24a7884dd0b124b1c10394fb80520782a7cd07521360d8484254f78746112421e54f58f6e2092a79c82d0f32187aa78c3b50d22134a770c6891dc153be2cb8694a9db023418451f58a8a47d29a3d181268e467a8dfc679237d5326a648550a9d71a549a0856aa9d3185c21e475fa44e16ec17744938ebe1e3c40782ab09261a62a73c69729cb1e3c40154e384fe08f2a70c6910b0148f62f3923ca9bf08340ea54dda432536e926882f0d690d9696b83648f471e8c40454d984320bbaa6bc58b04ea1882a6ad4c11075534e14991c70592056409254d18bc64e3aa67c64d06151f163e28800a86750cc41c54cd8b2e1544a648696a997165c2a754c98f8a205aa63c15f25f153168d29226a9871d5c40554c18f321882a5fd1a50d9147068e086c8a97b48b436453b98d564ee2a5dd22d0c3d52e633486aea96f11a423980e5088d04ce014802302665042a5ad207293552ce08581090cb552c604580df015552be1d387178eea1c5aa56c0d7014e1c243c18429074d52ae0ef861504d552a6252949aa94f525437754a5892a528e07b811ca943170c2e88422a93f108420885dca93b0a64113830aa90b0f0c1b7811b290a0e12a4dc15702491d2e0a9820505c9076e2b481db075a1dd43a554958e4604aa9b7c03101b61bba8ecc57709920eea55dc029004a05d245ec15d01c249f2458c7430716152c0ea47778cf61592386c7750e59111624a836f070910fe21f844488af011c021900888331844370428386920d1461840b7916202dc85c413f870a1ddc38640b79162115c9b3813f23b202dc85891e70a6a42d412cc2590b5902de22b813f1162476413f80b724ea44b414188bd21690a0e28384db00ea0584239908d0a2e0d8c19f9098816f115c09f827b23b222c49b3949b1aea18fc05b850700f616b485d8b610b262d7205bc27b05020a0c05b847304fe1064209936f0b5a2aea9b7d49526de1692a4ac27f04f62aea05bc07700ea039407594950b5a141c7a58eed217642d40428031016d526e1de847100ea141ca4d8b54a92b01dc03a82e72119476609f88b123b242c48f3853507d242d28ecc3c100fe01f409f8283050222c41f283d907be5254173908d216a42ac852949b029a011c1b7803723b1526e85a84b92155525609f827b08ae149c2918b55225a2a0a09fc8b108ae04fc293949b292a44b452e549b827e109422b9367077a526c23880f101ca44642168f5ca93704fc22788b12161525603c807f051641f26bbc0f108e504fe4588457027e35daa48c41b08e552260758470827f41f40749489216214d485a813f05162a1e03f825980f6141a09fd3670c3244b436f825920da04fc2d38506827f01f41f483db027e42ec8558fe90ad212fc543548981d239049b386a9050e186489686df04b20954836840f08e60f9c1ec83e5217642ac85a856909722a1a6bbc8b108ae4d9ca4480d108b241f477690b101a63d2ca48828b28ea))) (q (q (ReplayFast.packedGroup 6 0x18402e80f52baa442c24a811d0e321e441d595d789724432aeac1f7217e07fc8878e5d1cbe07ac01481f121ba07942bc94b30ab24f1aae9d0f502a607ac17355d181ce02aaae7c0ad1de95736085802929660abca2e55cb83ca4372ae4c48f092a0e6488255c786e60f5c1cc55c581b6101c05355c3810e029aae0c68f2af156fe1e283a6ab7b084c04055bb82be56e607081a8aacb101c25091049a17050cab28d0aab6f034c203842b288d4f4e0c193d2ab6b021406992d2ab67041c09e55b18116037c05655af897e0e9aad6c20d23d1222e8e2941e910f222c4438080ab57185c36f55a987ca141aad3c101288151e60239478ab4b006400f8080ab4706dc14e55a1802e007404042bfa40e0492157c2bf055e196aacfc07500f2141c2418508ab3b0dd41cd559b89420e62accc04706de4d0aacbc6130b0547b615d91ecab2b023c04885dcab27156c1cd559188564b4aa33c3e328cd563e12680b4ab1b0804a98558b88524b4aac4c2490169554e0199552ab0f00cc0a583d12aa556161b78569075102a604284070151560e24184dcab0300e40738080aaff0f94239557d87860dbc1d3957b870a1d0c3c955798c2e1b823fdc311068a1feaabbc65f0d611b2e1a382190d9510ee21c843b0bb9098612b82610bb955d61e080790f0e111420180acaae703e41528118aae308cc05452a980ea4aa21bbc3dd0af60ddaa2cc3e328b155be2ac82d0aadb06b402286f90df61cec3a481c504ee0762ab5c11b0f7e13caab4c6bf0dcd51060ad9440a72b057c9ca9476aacf07b40d681c6aacb4fb408d556380ea01e42825561812a095c06751d381e2474aaafc037079a49eaaaec3df082612b41cc555b812648d2723d4051d0137de1a38a549beb37d47238e6f054e37daaacc61d1c71555e2529550aaab050c685c0f70255303e3cc87cc981b16346854c0b8a8615146058c0f0b263032aa0d5411d220f2c7535553a4f61c7c08d547b82b651ea45dc07d11754a16942839aaaa3053c07f8124aa9f3274652954d8b1a32a2aa5c0ed1bf3055c0d54c1586a61b82609cc15182537d6aa58df9054237d2aa5c2a3054a3922aa4c15701ce06aaaa3ce311c660d8c717540b8a8a150c109940b0b55551620d80aca8370b84a0d82e6aa8700dc01a8e4aaa830f4c1e78e8aa57306b495c553f895a107c1cf491d857a2472a9ec159041e0b9aa9dc08b019d54ce71d8e3d0a6a38e2a48c7290259515e4b08ebca5af01f496b49618a8615144b052d780fe0ba2960c18b034149ce0ab8128a3fb04b496684f294470404093496192c2288c510c5930b2e288260ac58d182947ce069927a8abb053c2ae491d8a86152448e4d999b32365c2cb8d9a9b33163c2c98d98a3d7008c05650a38a9a38d27bac78d0e513dae324865509ad28a675e8eb30d2639d2511c5430a8a28a42c78a229ed303042214f4d8a8a15240f24f378a8615142d24f318a86152410681d09be314846b6c47b0a1d333e2a18547073a145c8514a2d8a86151c250839c945715a430e8a2892d7104c1ef839a92c3150c2a28955944a28b42c68a2a929b0564094441787be03ac20b8472928b20dc8dc82f0924f0d1c612492381d6524248ec20b03a123be3638d291ad923367188e2b054a37ca463ce9b1d5a12f470948c384260b7a420c5430a8a01f403d85a88f5701dc0d5474b894a4fe237fc3f30a21168607884708aff4b5c1b4451f8bfe1a0491344ab8a5e149466843af999e14a466b42c587ba2552028c04300a23cda02ac6ff09e5014e1e3836f092a0eac27a87950f8501466f78df1008a3d540238f6d108215fc16294b300a2210c7ba40518956152c1d780451eaa1d2c7af8def1be2011c7b688410afe0b14a59857b1ef2159c02a80530d2616843d587c300a2147c09e44ab875e01147aa874b1ebe37bc6f880471eda21042bf82c5296615ec7bc82d11e9a12ac7ba8693119a54cc15281231e6112c60dd829c895701147aa8def1be2011c7b688410afe0b14a598842858b011c7b680451eaa21042bd8f790afe0ebc1628df11bde191433c874b05a23d7c7a684b11eea12742558f6b118e3cc2420c0451eaa011c7b68df11bde21040f280290376230ca9c91eb0279230e0238f6d008a3d5442081e50052210c7ba91df1e9a0ebc16286790e963d7c2588f7907ba16aa258c679129a1a4c7b588cd09620a94798484382aa515a420c0451eaa477c7a680471eda01fc03d88411eea132c1dd802b027921060228f55040a3d7c1038f7900f60ebc34988cd054a3cc42aec0ff02450ebe16280451eaa011c7b68df11bde19f41d784cb2a723dd40dd884103ca081c102855d1ef121060238f6d075e01147aa84cb1eea3ddc2bd83b526ce3de442082051ebe1a4c48e896b0a622512420c0471eda01147aa857b1ef20ebc28f84cb1eea0b9c2aecf5f0d2623ba1d7c51f075e0b1433e80451eaa011c7b68df11bde54ea28fc1511e950146162848f008e3db40288055096a132c27a8f74875f0ebc0238f6d07b60f5c03e82c50cfa12cc241848702790ebe03e82c50cfa011c7b68df11bde03fc1d78f5f05624b021d7c2c5008e3db41ed807f00fa01e433e8842858b3da40238f6d1246132c7ba83af058a3cc428f8f6b06e624d433d85570aba3de228fc2c51e620ebc0238f6d1246132c7ba8f77096a) (ReplayFast.packedGroup 6 0x442c461959b2209230e1e0802b1cba397c1e1910723b252ccb008ff28e7f515407a80532aa60f0408d871f0e7e1c2c00f80190056397472f80a7001a021c042902d1eae041c087810d1fe6196c461910b23b2441c1e2910901ca02040b090f5054a071c2a585ae918703d402995530782046c01595872ba644248838435117b15dc1dc4557a8aa028402e90bf1f4e00cc02980f5003e00ac24785572216052c24a910507c60e6420184132212036c1e8927b0df21c7c3838119014e0a9404290f51eae22f48384557891e028402e90bf1f4e0fa42ab95171fe5155e0a180f50aae046414f82a521ea20660b088c28aaf580c38c411588260e62050c05d217e3e9c050848f022a045c83888191dea05dc8168107021e04347f98f750aae442cab2c15f0a11155e7ba8043091e00cc02980290056397472f84952b924414209839d2212152c2ab80db07a2196c37c873b2ace57f240cc023003e039c05695192216125440c551987d25172a35c4b509b5519e24a95c91033107c88240a1a0e23e9c40c927d1fe6050c02e90bf0066014c72e8e5f28ce40b4087810d28d63bd405095a501a203bc88495192216142428384a32aca128432d910509920f2cacc9106aa3303bc88480d10286010c019805301ea0f4493d871f023a13c614f82a52a3243d2050cfa700ba206493e8ff328d63bd40a18043217e00cc02980f50052057c0ae910b21ea0b1c152811d0e3e1cfc050940721ba574cafa91068143014c05080a324f6557c1e891052212104c5ee84f117c151ae01195d0a8cf008c0bb95d11de949f600f8107205a05dc8388ef502a2560240cc07907820f741f383e907c6441c884910b220a052c7ba88191fe53dd61f4910b02960f7488383c101ea51ac7ba48198066014c0118107205a05dc77a94b1015a3d5c201960680bb3e9c01980530046007c02e8ff3020e40b440c907102a25734a33927d02ee3bd4ac080e7296202b420d95e307ba3d5c2019109220a441cb03c0d72b31519e0a8802b091e519c8828495221652161f48508a4fb3e9c02e8ff32b9a515483881511032014c07a8023003e006493e9553220a034404091e907ce441c884948501b6100cae755cd9cba397c0a58149221643d4ae69605899a579aa2ac0292c0949f602e8ff320e2054440c8fa700a603d400f8e5d1cbe515493e910701a2011caa95605808e011488395f521b9206602e8ff31cba397c1e08819220e515488283cd221657ce0aa85598996141a02ece5d1cbe017488383dd28aa44142ac83cd0796442c884907128bf057c07795a48ab301748838fa70286010c01980530ab257cca2f56038e465802a2fc01928be47a2b00c0f5025557ee21a84708ab300a48858559039957e625a812cabe703d406894a6abdb01d4ac080ef1dea101c8844559abda15647d38e5f1cba01748839455220a050c021803300a6006414f8297294a0b2c38f927b01a257e48f455ed9cbe397402e910728aa44147d3814301ea00a40e8829f294a5256a4a8718a85b008c00f8019005250b2a2ac3dd0046007c00c80290056519c2ad848503a20a5c33e94550cb51e1e06d91088713050c07a802906de1254ae994a5053e07442a5838928d61e1aae9c0f50e3251ae39184a680bb017440cc3c70786442c40c910480bb3e9c0a1803300ba442ca3584bf221951ae1f4804300a603d400f8019025a1ca493d80d10102517e0af907090330fa4014802b28ce156c0e8829728d6206202ec14301ea00a4015946f0e4a1c6c02e910528ce156c24781d127270a7c08e405da8de1c9438d814300ba52942a5829f03a13dd60a1804300a6008c1f383e3221244149b795751de9014e01481eb00c2574c7f995f321ea07dc0ff90bf221e014c1ee83e907c6441c88591051eea3e9caf6829f03a2152c02e4f75abe643d40ff910f03ee42fc0f890dd03d600a472e8e5f1ee9014eaf990f503fe443c0fb90bf03e243740f580291cba397c0298f75abf6517a029d5f321ea07c486e81eb0052014c0f2405d892a0dbca378f750711014e01595f321ea07dc85f81ff221e4e4ca3391051f4e07c486e95d31fe601742b3857b220e580488595ed097a0b6c0295601805657cc87a81f7217e07fc887939328ce44140f890dd0af6441c1b7856709b6574c7f9806100ba03d425a83ab0eea1cb4096545d82be56029c9d5f328ba0a5c9c9545d803e00640148023090a57cc87a81ff221e07dc85f81f121ba07ac0e8945d0ab612cc0f295f321ea07dc85f81ff221e156c882854b091e07c486e80610ace15ec883836f07121e1c3c883ab096a51dc838546b87c600ac72f81612bce50f4973946b059e54542ad85aaabdb0dbc030805d2bda529424a854b0e3e1e341c455ff8ace0792afed0dd2bf715e40f255ed897a018402e94a5092a1c6438f87210f221e343c295ed09e557e60ae9070abef008c05555f58af60792af9c1eb272241c2af8c4bb221957be0f090dcabdb01840f5836f074e0eac1c28567089616ac1f39108abd705dcae155e987c60e72af3c1612bcb0fa428355e382ee578677a80e72bbf107c05655d5abb63bd2ae9d5d52ba5577600f801907be4afaaedc4032bb3039c05655d583fe443c0f5802903e243740f2857b220e00ac0fb90bf1cba397c2bc94b32ade19f4a33910506de0a7c2b380ff1f4e)) (q (ReplayFast.packedGroup 6 0x111622283aa8717028488582af2bae441a066c0d101a651448388f570e3206240668791084a575c1d34389a212036c06b8ef529623d5a157c0a122163e9c01582af091e125488283d72b8e519c20982e58f0e3bd2157c059020e40b40858fa701ea0abc08d945124fa3bd4a5883d905c90abe0688059003e0064157910507ae02040a89070855f41c439087850e3e1e343cb8059221a034402e910f0142442c1ea810b00460544ad283d92212036c06b85351dea3d5c27c95db031250ec1c584250b2e116a02cc0a12216042c7d380f51fe601641579105092a57c41c442af9fe6028488595f1055e41c21c4c11b29161c62157c0232bc20e2488383d700b23fcc021805d221e028488583d502163e9c019805301ea00ac2ab90f502ba569406880e10df2554c7ab8707055d155e88383d707aa014c07a802b0d2613c4ae48557082644222abc04326de1c8c09644f182361efc27a438980b23fcc021805d221e028488583d502163e9c02980f5004600ac1c4946f0e4a1c8c38d811b2bbe3bd49b7910907be104cae4447d875a1dd403144458ace15a4ae5438987aa00cc02980f5005601e406880e701c251e4aa98ef51eae1c24157d5c9010a100c05340599fe6010c02e910f0142442c1ea810b1f4e00cc029802900b2441c25e90710712441415780d101ce038407794790dde3bd47ab91090e261e442149443075a09042b495ee87130284885805d221e0f540858fa70712574c85f84f129490abe157910907df0f7c2098472855f017488780a12216042c7d3804307aa014c01195df1dea522c9b740599fe6017488780a122160f540858fa700b20f641eb9109220a1254af882ae83a30e2c14f854b0a9a074485f42afa21a14d4279948b0f7901667f9804300ba443c050910b07aa042c7d3803300a6007c00c82af096a41c41f7872b0e521cb43b4927b0f0a0344040815d21ea0164349811709e90fbe08587f91f4d0abe7f982af00560edc021805d221e028488583d502163e9c01980530046007c00c87290e5a49ec3c280d10102443425d83ef221210d47ab80d32a8a3bd21f7c3d50a6a41c427b815d0d2643d2172d10901ae3d5a157cff30142442c08580f52be204b2050c0a120e108e607595448143443411c910701423fcc02e910f070e44241e9815f02163e9c25f8427055e0f84882836f074e1dd439687f8855f109c25f804300a6007c00c958101023bd406880e126de476c7ab92c52b1508e60508ff300860174887838722120f4c0af810b00a6007c00c83db2b02020477a80d101c24dbc7ab92c5010a564488640a182be028417291068143041c816805d221e0e1c88483d302be042c7d3803300a603d400f80190056011c050910507c249f4ac080811dea034404394792aa61c2424780a708060e62050c047020e40b41e9803300a6028477a81dd82ee021c06d92c92b890286083902d0066014c05094b11eae035ca3c8713283d042e02e910f1f4e00a40a0805f0286052c0a490711fe6442c87a8107021640b40ee8ef502ee021c157910505ca441c1b7823922120e1e1f2945e85cb0f6c2ac42af821200ac72e8e5f07c20abca59849d073a19ec17242af899a141a11cce5d1cbe101cae287090f160e1c1c2854b0a9a123c85f81d1055e133426d41dd9f4e052c885907100be050402e910f0046007c014958107b60f841f29107220a44241b780a12bb607743c98743070e152c2a681cf217d07761b79585075257fc86e40a1884e443202ecfa7003e08e402e814b20e25464885405d84725154050805d217e3e9c019805301ea007c00c81dd22160fa41f780810a0e034406f80eb096a3d5c88484450ff23fcc08384cb205a441c04483c52742562a222c7250e36046c247850887df05540b08ff321ea0a9407a8371a92a04620eec23901423e9c02980f500560dc408d87190e3e1c0c3c683ef0806107c88283cd088a0e2c1c291070a96004c1ee82c50b5643742b381dc87df3e9c0509455047200ac1b891eb00a603d406880eb2b0e44221b8c48f092a44141f1841f073108e67d380a128aa3bd42ab823908fa442c0a588bd01ea046c38f863f00a61e7c39f95a52216052c06d80d320e244247ab815106e20fbc88348bd80a603d41e083e70f0e554a3cfc0f50296046c38f945500a6034439fd55f289a441223ec0f500560fa4a1e910508fa3fcc0a1811b0e321c8c0a1960088fb0fa4a2a805301ea007c00c81550102034423e955307861564883447d820e40b4043801907d2007c0aa808100be052483890f528be57b407095e722123d5c25a84cb220e0dbca5642399f4e397472f82390286052c0a48ff3221643d4b0294b284733bd42ab80a11f4e03d400f80190056046c11c80d101b6034c83891091eae0f9ca2f8081221605441f79107086a22f41b843efaba63fca1b8c01f003200ac21a8133076d08e677a8557014203d47d3811b0e3e1c2c38c872328aa017485f803300a6008c00f8019005200ac72d8e5d1cbe554c1e0873f0806230cac383cd078e44248829107073212147ba94b30cb63fcc086902d2bea021c86e80a5035a08e400a83ef08121e7c1b8847d02593dd672e8e5f0c9a15dc1dd83b92a72109421a8ff31eae0214a3648c39f4e017485f80a11dea155c39f840328aa03d402995530782046c38c87230056) (q (ReplayFast.packedGroup 6 0x53362f094ccabbf0fc428955ddab2a02b2aedc2110515575e1fb9264abab03a4058499b93360cac1938ad4aba7180c31055cf902e1d741555241804e49025d5c34d2a1926d680b817b1db9266e4da832513352d0634284e30d312b065d58ac11681566eacd8cb0ab9b013c1d9802e894f0c9425355458bce085c2c995448f6f1edc3ff4bab84fe09dc5d555cb8b2636b2ae4c2e502dd56fe23c8512ab5f012c024819cab530f74ac5559b85b22f0aaccc3612215565e078828c958309ec5605593a4064b1c26e5591809a4acaac5d5250b5a157a8d9c5e7047d15862b091b30ac956262c994a4ab0b539434a557585ce0b32ab9c2732ae3038c146556b8aca54940e652658c364992ab0c223069a0c322e0c3f10b821e6c94d87cd10214d16770847b0a5e4d1441b555f811a02baaa2d23d2a771fd43ff551986260c544c555178526545c08091c7286a0b2aa8bc29329a6073c03d820b024a0b2aa6bc61504d6535c2c1550d84464812a6ac27b29a90306060843e827703fc09d54ed8b2e1d0aa73c68118d153762f486670aa11d0e3018742a9b300f4038803b00de0b9c163541ba8360b22a1fc02f009e50faa4ed4ad293950cea19851ea9ab17fc2f0851f0b2e53529bbc8250b764ddaa65c3dd076d52b6012802902dd1e06306827b0f024972a52d4e70c415256057808f29d94d569aa922686330a4418c94d8a7d715149f553b58d564ed2993c679264d37de6fb8a6ca91f148ca6e41db8792076a9bcc52926f14bd635592f486f3013c1bc478d8bc61e323a1c5e30e851b2e18986ca89f31a0427c44ab811256221d7c4ab075d04ce0378132a75b03fc9d654398426523a12cc3e904b116de2db9438a52f148494b543f8c2250fa3e1c04b0f85522e0a4957280b3035c02c547981b255c2a37c0d72b2102a606b80a8a88f034ca23546d828e529299ac683266949f6074927ca8cf057cad4542d824250b2a2cc20d28b151961f19592a80f07b4a0354638bc2532a402c6071009517e10481cea847035ca11541d81ba50729d5c5e327554ef62f193bc8ff3050c3fc47d380761f4aa2dc15728a55156071956080a30104028493587ae24d2a26c0df2a7528b61f08a2c88331a3420c534d87ae4d32905c3d7241547ee01e91faa887186c0648272a87f1a34a934365862209ec1b248c3852e230aa1ec14b2ad50d961a283650ff54ec694d88310d654dde8e682eea6df059428852c98a62144295fc5b10b6a50da3e7c20f0f9d161630a8584a4fb082414651eb841207328edc3e711790b060ac812905820afa8ecc3d101ba1bba8e9c0eb0161158e33c85628b0f1a442c351bf8086051c37e518b839a4ec40e7478b80fe01e414640b9801e02e21c2c5c90885002601b878b0dfa00241c2510781d24bf2882c5d30bb6111a86ec0ef03553fce075841b289d3dd60de822a9ee703bc9744e5f8422474a04dc09b0132177272dc0ef08e5342e92881e491870a5401748bd842216ba409c02d039d1f8e0d9945a8f87054495f47bf8d564dda36dc61906a61b6a3d5c295052e496a3cfc26101c6204a3cbc3ed08111e3613f935d0f0f48bc311474384f6188239fc6a90c321b6432485dc8e434b1439192d3001604aa138c079287d09a613885d304d10e762a385430739156607093188aaf039c97e44f98cbe5432278cf73232610a48c544a7838642fa22dc0f71a1511161e5836f084e56ba1c5c14328c50e2693d87c309ed0dd61cc95c706ea10f21c3c3b72b2e0eea172c10f28c9014e0299070855f16940e8c5f7237d014e029810b80f61eaa082c36f2b7d033601b83cb24f5014e0299070814312d4283405d87b6020202cc0892b15014e02c81050206007c0158e5d1cbe055c02e910901425694ac08ef500a60f4c1e583d1078a443c882910b220e50f48ec865a80a7040481680ff1fe603847ab8087006203440218053019a441cac587130dfa051ca3d910a819b040481680ff1fe600c4021805301ea00aca3d910b028e1bbc9628723283e04b421284b5076d028603c8df900b1017602c815701fe3fcc07a801f003200a41c380ef2bba442c0409105028e0f041f383d9221e441c25e836f094e1ca43ca844480b3014c07a8023003e00647d3803300ba443c08580a122160f5402c8107205a0334838815103a2442407795dd010244141ec8495220e011cacc9553080605dcae741d180b241c40a880a122163e9c0e88495220a0abc0238041220e3d5c1eb80e12b490abe7d380f500460164083902d20e2028488581d1092a4414af1810b00ba443c1ea8053019a00cc93d871f02320a7c01481cd217e0a943f190f483a341c40668059020e40b402e910f0142442c1ea810b1f4e00cc02980f5004600a4157927d02ee01e477a95d92962577c2018f57220a010493d86f90e3e1d0c0e8811c855f01648388151019a017488780a122160f540858fa700a603d4011801f0032554c08d804700820014004871f220e3d5c385878d01c202041eb91052b8a57541c240cd80b202848858fa7019a1254882907101a2008c0a895dd2bbe0b92066c2af220e034402c805d221e028488583d502163e9c07a801f00320334040927d02a643d434995d709e103361c482af220e0164083902d00ba443c050910b07aa042c7d3802300520f7c882836f019a3bd4aba87910716) (ReplayFast.packedGroup 6 0x2b0c13f832b2b0a573c5d88a4d17761a349809654ab9f1afc87a53bf976e0dae275866305b2045c193836b157318cc31d95cf0d311f7e0b2967686d713ac33182d9022e0c9c24c87b50f121ec437a87d9103e0dac29e47afac2a2d0a3aac9c113921bb44d187550f5e26dc3bec6bf24c51d563768287133a09ec16c82e10d7e43d4192898482ff014c0bf473584fe09ec55c417f93861bb4b2c82e1091e1afc5dc8117064e3ec4939907e80a759d40bf8735190a1cd4029866309d6270457095851906587410c827f062a0da43bf877d0ef61d4c3c491b923664df417781770c761262029c73509d6123c37689c100a61d5c6114053850e308c5ab8ae106720a4c13d832b00a6442cb4190708e6b13ac37685f90cc61d543ef89c9062a0594b3b85212c4e11e462a8c7707ee57041a196390e6a1eb43ea8181092e14f404f93be8fbf13ac37687551392589c3ef87571855589e29193132cad1f7e3ef833918551f7e14384eb091e1f7c5748c2b14ce2d7c62a835104ee570426d910a8fbf0cac57447558fbe1d52b0ac315068a09ec930d63924c10dc607b814306e11f7e27591cb0cc61ebc0b296770a42585412086192c5a5614b1387deac5b59cc56f561582ca11e4b0a87df06860d145a895c116a95856b0a8aac8f5f13ac33187af12e226141a995850832271a3d7c4eb23961bb4331848f050e26ec4c2899d07ee179c13f83132b0a271c35f910b09b64da4224966486d70dac30e869c80a719dc02982ca8eab13ac3aa86ed0bf2198c3d787572577295456b83532b0a58b23d7c6ed050e1ebc16986bf239613ac33b8663091e596c9c492baacb711e4247811309321e243ec85390a42014cb2d8ad680a709fc195907100a6526ab2dcadb146e596c56f47af89d61ebc35f82930cc6123c95dcb4d15ae09ec195958520e2442c614934b2ac91ebe27586772cba1afc23c87af184e4aec3be8b4d15ae09ec195836aacbb11e427591cb0cee0ce43d7965d04fe0cac83890f522165a0e0af940d035559762758adb146e2b941a892bb2b821f6456f85210a7123861a995788eaf0ce4b2e4755a39613ac33189852b0a26dc4dd89c70d1a4c044b8417facea1d5c63f8c912d06270c0b2831508f20bac37686770bf21aa446e88e12d0e1864571827f0d7e05fc3268657052e0a541fc85dd044a05d481682550dc105fe10c85e702ca0c5416982c9059606fc08994e30eaa1cdc0bf56898b4e4822b41c4790dda270c35f968715c65a0c13f8315091e2984b3584db226a525c885568796b2585613d9614ad07138c638966b14c159be04d96088eaf32444e19683184a0b4c37686bf0cee0a4cb37938905920a1c0df8ae316b2179c13f832b042e180c02994e328821d5c885880b0d2648f2b42c17d1dad5a0e4e18c250dda1afc149966f050e2b8c13f832b21ea41c4b40d40d25c959fe14390708c6b18d434c567d937e25c4b3dd66b133959e6974815f00f21422b3bd313277559d62478518ace728dcb358aaca397113c29191cb2cad59c60af81a885530b6415447e9a9ca1fa2b02d48507d25812b37c34f26511fa613d95d28f5f198c2cb85e10f5e1a7416982c90fd20b2a3d7c81d102e1c3c3d78551093206fc08982ce87430f841d0566d889210fab35c68f182959a63cc87daab0b17f42c986832b09599e33996618bea1592b08c27b2cc10e0e27586632c22165c1c1870f0c66207434a566584f6180c31196639012140c29e436585b20d92b30c6030c45597e01f803d0ac91fa608981bf09321fa42a842a9864a0aa2b2ec34f2a19596e1a895c0a6231a3c26943838cc60e0c9889610acb30b645dc56578a464b7a60ac61918294aee33187890f1e1a7434c858b0c664aec2af565585b22eb29e0c5412781594e27188212c8b591424b5651ab2a02bab27d1cd2c9d0e261ea8388ac9f16f431c82eea9af077ca6b564d861a0c241498340ac9717dc21156498c36110ab23c6ad0dc959162c5837d0abd590e111834d061159061499560ac7f052424c563d8a5a4b7ab1dc60f0f35518e0b295fc89231a542489462ac73473492f84792c6f0594b095635809a013c2c4474783b21d1c39455ed8bfa57b2b19c07f03c52926574827716bd2906520827714912d265a48277159d58c633d87beac5f17f42c986830ad958b620c8c28ac570cbc4c256298bc652e2b13c34308321b843478c74ac4b03e408c56238b261a0c34b562186a21062b0fc593187d58761a18418ac2b059418a83452c2a1dec1b44761805600b43b04797889a1e5ab0dc16505e70d1410e82f2ac33181c3fa5617805a0e3cab548218cc62082ac2d5852479585692191b92c27144c2df82f29683198c5a056118706518ab07c023024958360c381a0ac170d8c84b48218d0a208231ac635055558261728174ac0f01f4b02c07b0b5d0aa62f381c30b2e53342a886350551580e2f085970c3d5806226861ea74b518c3e2c7c50c3d1f7e13f83130afe4df23adc6030eb61e643ef93a52479093e3ad8799049e18849d2c1d7274957fe308868d0b05124e331849287330f841cc55fd88f20fcc28955f584fe0da2af8c3150626266211fc0a30be608fa7d4cfa9205e05dc77b55ef8be61e6a0acc15928a514561f98514a42b180490a55ed8b261882af1c32505b243d26dcc5971b71578622487990c45))))) (q (q (q (ReplayFast.packedGroup 6 0x1aba2bfd37d062609dc2bf57118c1614c4364570f8cee19ec64f4b7d8c02180c5be4db18b2616346d853618cd213ac3409360ae1b0f6c1dd521584f64852b85c0ed051956f61f395bcae130fc49a2570785b2199434b566d8a6e0e8cb36570589ce46b2b81c5292e031a2493656ff86921e02b7ec44f0bc614dc41386aeadf71bc49b856f98d021b22b7bc52510194706340852523815a56064861b01de03b4b4a56f58de21ad2b79c4a12941094e10181b904a6078295cc1ed25715266393874529315bc604280b4addf0f8401f804901c61f3ab76d1271f5e125488b56eba14a42d424a8f98add3055c8f856e7899210fab72c0e90519432e35f90caadc71484271881f2dc3140c29c56df815e557c114830aadbb008c03a81228e6714d48994015802a1ccc0b3537b84464deab6dc47b0a5a486237fc1650a461bfab6cd08d269b1afc83f4585a69a1612b6bc0f72aa54aee35192baac2f17dcb0b55f1862e57c2a6ac34929a912ae06a84aaaa131494a84413380ce04cab18c5432c6115be343856ea36f1a3c36e466f8cd24c3a336c66d236d17b62f6866ea94f0114a53556d806a55b2b6ac07708e55b4e03b85ae901f163c6d745bd8f961f44407929b0b7a0bd2b68c20d058d5b3e0dc81e8a77714840b293baaca71e243c79652a6774cec9b8565f8bea597ab66c5972d912c4e0518b128def1bdc177446b80ea11aa99dc58f26754dfe03c937ead9703248e754e58b2e53bca7296c98c02113c30f56c78bfa187a99dd33b23c5480e354868f0cb6137490181552d8b52cc09c56458bea19cc27586630f121e3cb2256c386fa162c98d5645ac8a478aa22c0f728895b0610e82eea42b179490a56038c02113cb0156a98d225aa26aecd530a4a35726a8c6eb23a9351e6a884e71a8d5afe1b9839aad7b18dc94956bb889e188ab5cc4530bca188ab5bc5ff0c3d472629591c8a3fb051c8fe54ef8cc253ba676c44f08a633b25ecc45317b15ad60298d5cad5f186cb5756b389ce14dab58c525252520162c98804ad5f032413656ad89d6014ab55c2eb06755aa61da84dcad4f1a4430a8582ad4b05ec776568ba5e60fe4b45802ead471a4426b56538cc6594a9aad2bf26a9538630a94e0ad43486c9b853a58b2e4e92a69c5e30d5d512e2eb85d30d560dac34782e528954e8e14982cf0202534a9acc53f27464dc2248c4910a3d10be1f6861f26b210bab4fc077017e4cb2a6bc22129ad1b4609a948485ef1b4417b415382a604f2b49c21d2d255a7619c92050b96543aaf7c3ed2bdd5a6e2c9856a9dc31a0493647f38fe611bc77053b98cee0ce49dc4a97813605d23a8c5e104f219bc3a88a96aca711dcb2954378696183410e9436ad33179c2f28b068923165c29f86810d42198c41d88390e1e1e3c248880ead2f032430d9695a4ca176c13747e1a39a1f82b49c60f07da1fd2b1dc3f32c755a46064819cad1757341c7837a8ebf46948e6875e8adf18142b74a858a5e2a12983d68b0f954b7e98392dea52b4a543594d978b2e365ab47c6ed25455a2e34284e308ee1eec3c784c126b220825eed68b17b95a3635f9132ad1730142268be4ad0f1a3c32d5683a38a4b4ab2ec6bf1e4516de16c86810b6d549e159865a829f1bb436e413b829e04eaa18c3b50d22184ca934b358692595250eca1d166a0cbc4c85269819209a2029c0532ce9337e39a8b3304ee2e5a5e7c20f27212ae6197831519bd1d8e93494308927039c97240539572014c5dc83271385040e3b18bce80a759743408493157259641708053091e2ee44e18ae3022e201c5ac8a6104460d343758fb7024e288c081830c943b0cb41958a1c9573124c0298ab92ce717e4b32c6eb2a1d124e612965d1572124c648463d8d4218f2b2ec053192d596e297880cacab18349135637904a469428f561d8bfe178c9aa4a6f865e1aca4d5d61d14dd1dbe35f8fa08b6f0c944034493868e124c28f8837107e490c8dc86f50b6e2ffc23c89ab0ec658da2dbd1b92486014c37585f90cee1b1418785b708f2584c0b295f5132116deafa8b2889270d1c34086a105b20a4418885b709261dbcb2a463d8b6e18f4407929b2cab20e43af45b78b7a16dab13c6bf20352da61a48b68980f06740cc8093019d1d563aa8c07064a2cd2b0ec3471531586654c8a8d0a6229e2b0ad16722b212547e155cf8be20cb49aa547387c21422244c4d709aa12241dc53bfa89a065a5cec34517394aee2a083f32c3149a618b831316692b0e354861924d11ed62c987b184f648c231ac07928e5014e02987b10f6a18d41709659184a49d4143873522012ae6247851a8c6b014c6c08cdd08f22ccc50d8c05022e0b64247863509c635c43479253172e0a1c13b9101129a3eba3dac7b100a60bac3b182e12cb20cec89d47b18f6a014c3d88c950bf2543c61247b5891e1ab428d47b180a6298464889c318fe11e489696868f5f0d4436e476386220c544d54755865e0ca44d5436b8d1e0a220bfc3f70845014e331967500a605fc275875506d64efc60082d9022e0c9c55c863486d713ac23c836b177a18d633182d9022e0c9c24c87b50f621d8c40f863486d71bb43d7836b09d62b0c95d81652cee2934290966b17694aee33192ba958713acb1385f90d52198c1118ac3176256148fa8bba8f5f0dac27596270dda0a1c33182e10f5e) (ReplayFast.packedGroup 6 0x166e6a096571b1d11f66da856d1a810bb60c086770f6a1a1c23182ed08fa014c6c6882d0f324ceca8094ed1945153e1a8814e88fb153c23e81810b360bb423186870f6a19dc65585e10b2e180c31086ed10024c0c6178c5924863224a3189cc8a9f0bb433b854f04f632aa2a7c59b08fa060417687b50cee17a4376827b260630ac62a854f1909166e2cd87b526e220b43cc818105da1a1c33b863f0dda53b43d78a668b37060431f8d890f5e367a23ecc770f6a1a1ca0482ed0c0611f2176cd8905da31dc0c0931716bd0bb617681810cee1bb463d931716c50bb60c082ed0cee1bb4637931716ad0bb633b86ed0f6a118c9b8882524be20ac23c869f0d0e17840c0865d0c7e35d42cd8c150f5e4d9c5a88b5d169a57f495d82ed2781166e0c08d5f1489153e10e8c6287030e042cd854e8b3b48bcb64450b8dda02da231c4630cfa307c8d581810d0e1ed433e863f0a16305452d450b8bd20c5cabb850b18cd08b629f81af0ffe08b22b6c685074a181c9b0450b8b2e20b43cc874316a513be9ae86f32501118e231850b09de06043da867d0c7e17a434f853f1406354c19792e3105a29fc9808d1507e620d458c450b8cfa19dc6b084ef8cee19f463584630d0e180c3da847d8b2e19743d844638cfa2d4c0c0863f17cd06060c0867d1b4a31b21fac685235108b630092de835f1a94b4941818da2369433b8aa90f6a4dc494b86870ada18cc2318c450f6a17a49b4865d105a1c3c2a7838129ba00d4415878f10421e243688da50cf619dc31f81810bf6180427786e300a65ab434e83f50b3a08b455081af076a4f242c482070b5e11941f49195231a116423e422d8c02369462d41af9b4a31f20c0c687105a1e649b487b50bd20604310861f01ba1c3ca6e81f50ada18cc32e854f070200d4415878f104a1e2434f86d11b4a14fc14f84ef11121bec3a081af0fea0fcc28541af83ea08b40d781c483031a1c2b6863326d220ac3c7882f0e6e140c3c4882d0f321c3c4128da50f6a0a7c32e84ef11ea17a4310861f01ba53740fa854f070200d433686fd0f52117427581810d3913be277963f0d39142e6d28c8a87eb369447a41818bd2188430f80dd29ba07d42a7837f070200d4336869f0a7e033437e86fb0df21c7c38487a90e820d8c22e923d038a47bc29c8499002206bca3c81190fea060428583f48adb4da432e868710561e3cb56869488c71b446d284630bfa2a8a231c65d0f6a1a1c415878f26d220b438785e90d06153c34a84ef26760e043cc866d0da23694231861f1545118e343868326d220b43f8856d10561e3c32e87b50e1e4cd42ce94dd1b4a0a7c23180dd246232b2231c045006a1bf4ab687a92462118a622c7b50bd24da432e882d0e1e153c1c094dd10561e3c3cc87f10cda3694343829f1a1e311468686830bfa48ec34a86210c3e07b427780dd2ad94cee341933aa84b06d411552d18bd2509c9b8466da5a219b2368cda5195a50943da94e70bd24da46d286870cfa197432180532d5a52e441694f50f325b2465386d118b550966d2942518f9539e33b8da5196550966d2867719661ed4343936910425bec40b53698d0e1ed42cb92979b4a32b22acc1850ab1311633e8c3514ae1ed461c8c4526e2209492f86870cfa190c029965718661b4494b8c36988b19dc6225213a42649929b0c58f29d536966d293611b7b19dc6444da59b7a36949b48686a81319dc63d53618d0e36f46d2936126d3149402953618cba1ed43438c850bd2165c9b8935f8bfe1a04416882b104a1e643c791a50c421a5c1b0851ea5a34b4433752df8b2e58026decda50cfa36f42928c609b4b1a1c6d287b525be5a8477052dfa5be19f4633459d8b3a07dca6e52df8d0e36949b080529b4b46ac34387b50cee5ab46d28caaa35719dc33e8c6aa297497c9af446f88de5c426dec67d18bd36b61d8843c9b4b1a04770940929dd367e33b8a6a9b3b059429292369b1b17a4a5c45bba4ba1b342dd94248873176c21c82729a7f09d41374b99843a58ea552d14b21992a7e321863f09b91a1e3438c869487163454f46879952290c343852519251a1e5cc87b5154a4dc4343882c954b290c5cc87b50cfa4dc441291a529ce49b2343ca4317321ed43cc8d8d154a11245cc8a430f6a4dc4412925f23560fac40686871a7e32949b48c789b1b290c5cc85ff101a1a1c3da85e90cba4b7c69f861f0b16315c63c93c9194934fe344965a973319dc6574aa58bd2491c62b4a7b8bfe4972521cd3f14862e6453d86770c7e292e3768d7494872e645488b99154a34fc5218a4b1abf186433b863f0dda1b62521c7b50bd2318c10b8a42954b2e6433b8aa49a7f2a9c5cccb991961318e34f853f2c7620b49b84b998f6a19dc33e865d0c7e1bb46318d75173234fc6af8dbd1b3e148c23c8d838bd254125ccc63f0db61ed433b865d016e36945cc860304f648c42c693671b39318e3768d8d016e360a3dac67b193a19f433d8c630f6a014c3408dacadef20ac35746d1a79253c436896a89b1319dc37647b59b121ed433b95018dda4d9aa7ec61329f9362633d8ca08f6b362433d970f1932182432e87b51935362602995011b121a0c33d8ca11b5b5c3cb7b867b19013626b87867b1b5a1a04b7b8d88aa0319ec33b863f16b6053c1a98a62a9eb1a0c2f185932a014df62f1962f29ea)) (q (ReplayFast.packedGroup 6 0x3a3202dc27d00b607c48dd80451c96550c0d6932e80b707c42a185450782495c3b28e0d00be016c1e08e912a820f240788e8908e2109421a8de50176526438947e18b1e3a423b2c5430a8a0f043b292571d211d961e0937307921d169648e8884fb07c43a28e4b035a1d94730949304f91d9606a83611c6a379439cce85031a069213ec73904fa1d943a28e4b00ae07c471a87e11bca034c6e492ff00460b7414f82a52a5237ea3f0c0490e7209f43b287451c96015c0f885d70cae1f4c742835d05ba39dc14f82a51bf64ddc186833a8fa70974143427d84fa1d168dd8e6101aa03646f294b11b9109f60eb82d91c964da4a03827d1cc21d1474580db1b9207b406b8de48e8b150c2a291db1d22163c2cb8ca283db022c97f409f813e07b43a281871c690de61bc8e888e8b03d470d80f901fa37ec706803b00964bc20f6c5cd0bae07b4139940904dd07b66f28e85194e02140698ccf0e261d1400885450a9207a472987e11c1a03f407b8e1b1bf607640f881ed1ce21f4c72547e19bca3a1465380f5013e012c3f08e1b25e203e401d8dfa8fc3012c74286490b9a1b8440788ab0fc20d1c5a64db3994e15142a383b91d1210b45a84ca78a8a1524120824d194d333e2a28549016a563c1208ca783d2394a4cdc58f2a99203e40785431942266c6598db30b162bbc3338545194e48e4656499b8d7e36cc2a18ca1199e195c2a4864115de1bcc1648bc313364b626d9c545194e150c6508db30b1e32c26d9d64719661afc6678e730cae1904740899b06c636cc164480f8a8615142d2880ea81315142a4936184060792959d361009a17342eb834d25664d8632b9360a6ef00ec2a48547012604040174db785f60cf26d9d1bb1cc9333ea0b8db3199e36da6ddd3771c6d36dea0586e7101f3af46dd85430a8a32a44078db692d7150c2a3896aa6ef38b42b48e3ea6e70f3c1ea8e8ca6d3392cab38e52a6cb15142a49536a6c31f84ab04db38a92150ca1a8db29d27083cacb4db38dd636ca4a6c2bb1299394675e8e930a9a3942851d0a31c7d36cea0585431d7a3a4c728854d1b6636ba3f0c16b02da48d22f6c0ef25c90c662f687e106314d7e1f4935984221d0a9aace2f046238ca99ac5430a8a084c99a533baa260e6a73dcdc71cee101c73d533587c616aa98fcdc11c5e08cc71552dda5ba37ca983c07100da0a12971c791074d4b7e1be84b2a59315142a384cb07754b0607692c0a57f12a48f752bb82a20682851d0a31c554ac60628442a52f3a5c74484071b954a067288e690466375293bc207249d48ee32486550cae193c320818b030e4bda8c6c5430a8a01e48c652398bfa540a6ddc5451b7548be101828ca3df0f841ce4dbb9b66165c2c68dba9b67150c2a295cb1b65475e30e8e68a377150c2a4945ea36338fcaac8e2ea357041caad51a98b9a175c8eb924ea31b01dc2d44751842e1d428c4c3e5256115be94392390add418e8318eed046641f2885c05319253da62f895769b7b448486b82331e390e162e183849b6b0f3c98f48b784ee09fc45b437587c60dd234cd6ad0d31369e23d93649b4b3dc421691889b3f197ca7a4d8fa332463c2148f769b1b185c1fb84469b134a1c6144d7d9e3a41440bb8fce9ac3145c2844d5f8c165be26a9c06700d6141a6a0c6110d1a58d2698c65f0bc617fc3408d311a820d741af94a49a8334c432f85e30bfe1a0428f943310760d8ca604d318bc6197c9af9576830309ec0c096108f030c9c3c04d0d8fd63364b818cda98d700f4ad643b787b6210c265802b076d318e63185290a5e3602631cd710a4a35a2128c21704a1316619685f106924fd4b2a4c458096013c26e4b998c9a564a548c6bf0dd929fe25c84bd2025292e215944680bb013c02e4a359522149455348f5a4be48da444d41525c920d641b87f5a3720d1c18c43a98d46523c31b963a8173018c37e87750e2602e41d447418c1a1d023f4c3392a19145623d85148f6b0fdcb2447b184ea09a231ec4770d1218f2258c5450d220ed430996a90cb61624a5984b08f530ffc06284468def179c37b94e28ef31a94358882d104a593c5cc476b904a1ad235bc6b705e91d0e2a285430b551d063b587410c5e46ea3a0d2270c521daa39bc5e30d611c3e926883d0fa24a6c2ddc3470b751bce10681ce89df183494084ef0ef218a4a6246db81f60b3c165820b27211b4630b86ed0dbd1a1e23d852f236119f61f992c88cf70d4437546778dd61b1433a85188cdb4dcc28846078c7618cc3168317068e4afc9aa93770d611306b568da709c235f224cc1990126067224bc4671ed111f66948d3088c703ec038803d007601bcaba441d81f60b2416082ce870309fc51a437f88a61794b0842ed8d7e442a0c0c41d06d103ee32e87b50d0e0bb4231868508ee138c23e86a3030217a49b89359105a20ac412870f0f121eec3c7925f0702125c24c86990d2a58f41bf80fb0292163c260852100a51306260927707521c3409541818302367a23ec7b50d0e118c1768dbd0cba17a40c096f709c61a143c794ef151d06060c086770c7e292c23e82ed08c61a1c3da80531b1a20bc28184e30a72166e2908527189911f6343846300a61a1c176868508c6138c0c087b50cee197431f86ed1aea1b6c3038d4108fa363c2cd85230c224c1a303c5e10b2e5394a7787e916f5) (ReplayFast.packedGroup 6 0x4afc7198e3b12d62684256894d240238e42208e37073e57a47188429080638fc0a6869306e11c2e0e280070fc21c2c5e7c4ad073a01e46fc48ef9d7a475c755470b800e02cc4d0870b194e17544b585cd088223bc5e74d1b80ce06aa477c00712d628b468d81771b9e37344778dd09a37001c4b58a2d1bfe380c70088ef885223ba653c9a1145a192432a84d2979f372c0bb8dfc934325ac4c8c5cd0baa1514463470b800e25ac70f80b31c3a10a438548ef897214d468e470b9c3a1754003896b0b9a110470f8a2d1c46192432a88ef09a61c2c71248ef8a6a3892463c44324151f86003873981ce107c05841c5838a1ce23b3cd1b11dd071605980070b9a17542a2896b0886482c25581c51d4610a474d44ab800e28b42a2920b0caa1924269873b0e8a150c68f8d211a3a12ac0038a2d0caa19242a2920b09a6150c68f896b0a8e1d9c1f192851a4e1ef633392d08ecf3adc75385351d5d1d967558eb90a6a3aca3a2c8c70e8a12e425d8e0e8e8b3a6425f8e108e7705449e947398166001c32485cd0baa19542a28e3d12d6110c71c920b085638dc5168e3b2a66134c385c4b91a3917b607381a28b2316948d844ab8b1e349222fc6550a86151c32083e3267657a21b8c5430a8a34f469d858d0b22117a0f6c6bf0a39071e0c181a2838b10ac2168e96835b54440b4413b8a8615146cc41198156108a05dd60f0155004614f855c800f00440038dfb1c6a02960ab90dc813f01249bb408388361462008ce35013e3a2c74780071bf619242e685d50caa15142a38157035601e407080111bca110c70d842b0772020c74484dd1c1a12fc68e409f9d163a3c0038dfb0a6a38d40528e8c81073a2c74780071bf600ec2e685d5009646ac0c18de5088610ac53c4011800e37ec7458e8f0076058c0528e8d017600443de92c50e46027c706804b01fe046491a808b010651bc6f2409f81fa027c096411982ae00ec02580ff25e2032e0c495b88177001c6fd8147029a3834738855d123a0aec7258e77017637240bd8237132102ee00395491bf502962ea85c5094a52a428c802308464e6405540119d163a3c0038dfb07a2016c04f801101fe383202dc4f32d5a13da008ce8f000e37ec01d85cd0baa15142a384b5013e12e47068e89009604ec1df92b12469001e71a805b1cc202ec73880a5000e3724073805b1cc202ec73881490a8a15240d281870316063470d8e0d1bca3a3c07c809f025a1ca40d5871500f607942558e52800f004400381771c3638d406581870349032e05d805b1cc239c4052c3611d09017e2e685d70a8a15247a69397030e061413781e880b702ec73885450a9238d402d93611ca5004605d8e7103f607dc73091bb1c95001e02f80bb1ce205240038e0d01ee029408c81ed0021029605d8e710a86152414f8370802303dc0218e8b017639c40a480330a8a151c38c871f0e4649ec1e083c51d1257e41dd400780be3a2c05d8e710292044c01986570a8a190405281ad0ece1c7c06580071bca010437c873b038a392c16682a5023200440e389af05ba3cdc3f041c580be3a2c0038de50b9a175c2a185492376398437991fb1d22394c136861d04922682003c1ad0e3e012c05d8e710292150c2a480071c9600f48d58e1b01f2046414f81d2800f06b438f85ed1cc2017c74580cb014a012c05d8e71029200cc152948b0232386c003801123561be401c873b1b9208cc0e245ed809602ec73881492376392c152948b0232386c07a87652355032e05d8e7101a2037406b80db1cc237946e48e3500b6022c0c48e5304b6032a0d6c05f03da06b2168c20304b6493a0d6c03300be3a2c05280bb1ce2052493d80451ca602ec7388543035a0b4472582a5108906b608986570a8a19048ef82cc814b0f041e883c50e8a3a3202fc0bb1ce2052408980330cae19045e7805f1c3603e4052829f059a04648dd871f1cc217b46f2804101aa49ec71a80ef0356057c0a881ac8bdb02ec08986570c82029416691bb1cc239c41b087391c69029671a80bb1ce2029402d94091ca502966538e4b00be386c07c80bb1ce205242f681190e3e1c2c7308ccf1b9208cc0524ccf8836474a653c5430a92074a052c08701b202922f6c0bb1ce2150c2a48371854a074c725405f817639c402f829f054a392c79885ec80bf02ec08986570c82017c16689a280bf38d47f98dc91b6602ec7388149199e37941b881871d0a329c02f43719c6a39cc1b88e0c9ce703bc95d4ccf817600f47388149009246ac6674db3817639c406c80d31cc2379402d81851ca6096ca904ccf9d1e383404f9444979f150c2a281eb03fe3a441f385a88bdb258474840bb9c6a17b405d476580de063c09c437987ca142205dce3525ca0de49b280bb1d0a17342eb826b0baa01e40708de51d1e110c6d940bb822602ec036806501ce038491d81a4817705749b28e5306f239840f781ed008a02ec019960d0342386c0c5818d1c1a37940a193a109550de65e78e3484fb46fc38941ed9d16037406b80db1cc237940f68dc881770f0405d41ad8782192432b864f0a8a190474683c71ed60de205dc5430a8a4cdcaa0409f896a15142a384bb097e3a34b868e8880bf379404f96f128d2046202dc05b1e6e3a44349805e80b7016c74885430a8a553a02dc0ed00b60904aed405b80b6053471a805faa3a))) (q (q (ReplayFast.packedGroup 6 0xf5c2cb80391e4200f486c803b1fa601bc03886ed05ce1afc8a194d922ca0a9411b8890858b235c3c782c50b2e4ad41eb445791f2099447e43d791c60dde13288f0858b198c1fa88d92cd6218a139c6830b26478a133c8f30c320d3c111806f00da01c4039841923ba09ac036807105190996339965e817f013402485db0ba209ca04ac0450082115c7f78f35012a02fc1338ed304ca17dc8fd82c51fd640443b28ff50466228c44f857d0a9a402c20a900684cb010479a845704ca402c072846c84cb0994808857d06ed099613282671da602fc04a80411e6a01147f782070aa615548038feb080e225c11994011fe90dde1338ed31146241c051885284cb099c76980451fde115c8fd82c51fd640442be895d120e153413296bf200d099e02094b11e6909961ec83d72016101c80340bf9fca010479a80e1008a3fbc132900504b63fd41b092e51ff5025e1eb96be812b010479a80451fde115c70a8e13012a0394805809704c6099c05f80c30bba0ddc808857d10f9025e0208f35012a039480580df1da6038c7fa8077008a3fbc22b81e70fc615ec7f59011046615f4451409580823cd40228fef08ae385470987e1012a10ec0dc809703c115f63de861d1fe9025e22b80451fde025c2bd90111c2a010479a87e1012a10d480582031fea1874474409788ae01147f787e11c2a010479a80951c265b3c21d4095819e009c0128095012e15f4b1983b88fc3010479a80451fde115c70a8e1304c6096c133843b1fea17741bb90110fc223a2463c16b053655823f0c0411e6a115c30e900b07b257ea3dec0451fde010479a825b0ecb080ca00446d87b210d42364749806201048f947478d4e1aac19e473d854a3f0237dc52523451be620d851c8de70f9c9ac44ab86de0e9a22fc747025511760f581fd03f2150c2a481cf1c890f8e8e29554873f0f4422e92b709e50e76034874285a312f473c409f9ab6163c6ac401180a62fba003c011013e1d9400386490b9a150c2a388bb250a1b9c0d2818d0dc107062a28c0b129a266c2cb8c10813f001c0e08011013e0b442a185470fc20704003801112d637a45e78dd70b9a17542a28dbf02ee376c6f584430956482c2138de685a325ac5168bcf1bae00fc32a85430a8e190445d8991073a0e6c6f3848f2a260b441cf815108b637621cfcde91bda15140d5807700ca03b48d48de11456377a04fc0070a86151caf484ad013d0e4e07e91fc813f001c0e08011013e28b41f193591bc2150c2a3858b007e17342eb845f250a0b446f1826f24ee377c1238b630f7a2d6a168c1a50316061c91d89771a35027e00880e1108206aa008c1c1000e377400883e326b24cd44b580070382377404f801107c61d0c7188e391be60524103820d1c5a38ac46682d1145a38ea168c0451c5e03746f9803309be0f4422f86f32571027e2a38543002212b4af4401192d638fc4cf8e2b03f200d4024803f0a8a152471c83d30df24afc71d82d11c5e268406e809f0e7a46fc70480ff246a022c98f95371c5a0044a03409f813e386438485430a8e12b4a9f839f1b82100c043947885a31be471c85430a8e0b4406d953f1b810b464cf82d101c61be40248e2d008a38fc71c83d31c5607e401a83930df61d247168e3f03f2150c25689351b7651221c9d2bf1c7605340a38e311c12083c8ff88c707265542463c5430a8e12b41cf46f99c7e38e41e98df3118e370406d89f10df205240a58e312dde38ea37cc99f1c560b4471680451c7e07e401a803f0a86151c37c87070e3627dc70c95eb13de51424fbc2d11c5a01242a48547012646ac0178e0901ea529a4f8c8c71c7e267c2a1854523624c7c59c899b167527be2478403073d26867188e3f0d2626824cfce3f133e38c44b58a2d1c761a4c8dd89a1a36232a24cfc5430a9250d2463c41f2b611bce2a185490de64c7a3b2c007118e3cdc5168764929b15146098c0a8ecb3af43b281c58276324a0e0c1c5129a07024c4c5e12749253600388c70a8a10949058543129925de32486550cae193c320806501ce4bda4a6c5a512c23a9c2148e9c918f25ac0034371884a14acb0c41c1838a07041b8484b8b9a17542214371800e25ac05980070b9a17542a288c70baa173405984410a86001c1b883e30a8a16ac05985cd0bae08441038e631caa09b4124899e86e302cc2e685d51322110474e85430a8a0dc20e0c1c50166001c2e685d50a8615141d181c11e6e25ac2208ea706e327e41b889f68e73050cb6b41c18746071405985cd0baa112422081c1000e150c2a389f70e72162c1f192850f7a27fa39cc54513f2150c4fb83711c7d0706003873903811f8620f88bb0735070600381c50baa0e8c2e680b3089211040e08a2d0c921954269873b0fc11c2e256945a8383001c1d185d50b9a02cc2248441109600fc978894d0e16192432a80f501ae010451681c109a63ab44f989f10a5e25dc407923b0dc107060038a2d091e26242a189f70746192432a854909a627c425c8e032b0e07ac0e081cf1c991c2e32486550a86151c1cf91ef13de100c26989f10e16138c4fe494d8746192432a92bf01fe13643f0c74513e11c2ea238dce86e3163c4fe41c5800e071438587e106e11e9e22e94870f4d1f862a18547083e0e6c03c80b086e3386402080b30b9a17542a185471b8200c496e80d302f6) (ReplayFast.packedGroup 6 0x44e41538fb4845f08bc42d806f00da06ac20281c3117e22a4983827706561afc838445785b24d32202c22f1152070c037806d007200f498381ab20c50c6e35185c0845f101447686810e8220fc37a8349045e115c18d94d911420c3c93f4457845e23b439c8405114216dc32e88c8845f23b439c8265080a08bca6a876f08ae22742db865d11891dbe20288ed29aa0d243408741107e1bd439c826506ca2314a6c889d061e57d23a0cb350809197619c94d886371a0420288fb1192197418d88508e7b05dc81a4739845e23c2350c2a7054a3c0a337c0fb238d197614894368a0b0a8439e422f845e19bc28286a11125141632e86690cce141449046a191ce101413c82170cde178c2ff8039007e0d249ae832d0f1a573c3f2882d089219fc47294a1049d19be202834911ce1a8446888ed2c6e19ba350c22f11ad10160e188aa848b0d2c39c422f91ba08bc41291a511ce236c43188ec845f08bc47394d326e2197c01e890903a2257a117c8e70bc61ab4363806d007200f4039840308e6237422986e321ae3c74117882d273a1ad411b88a4845f01b403988e7080611cc01c88dd08a61ab436386e31e3a00fc8be8405007a435c75485ff045e178c35081c30f321e6c30f86230b1615342b1895f116a091428f422f88a6178c0e1803d007e20ec41b87990de2187c311822f0b16158c45a827911391ce610e87408bd749b490d94d28b3b20ec3cc96b68a97229c132889c8a0b00f401f85f70ac912462ff862087af17fc91e426780861ce2117c667261d070e473807100de0b9c13381c311da224c32f935d104a1ab4363806d0bfe09fc372828d0d96440446788530a09070e44988f107ae08bc038806f09220a7c17481c3007a152c16c83252189152e01e82d9219508be24881c3045e00ec01e8925064a152c42b81170edd1246476849129b22302248c49111820ce44674491845e5aac46b826708c60a3c1a3849111cd152e492803b007a3e7408b885687eb23142cb88c8845f08bc2ce88d0845f0fd4117854b0bd61f84117854b0b3a099c363806d00e201cc2d784730dd600e401f8f272306101c8cd48538526118a2f5c8dd0bd6099c292806f00da00e40d5884701463ba22f5c267045e0fd429288a10bd617fc2cb845329763b822efc2d921190fd6117859d04ce1b1c64983f51212152c036803d007e01c40398ca90b5e11cc3718453253a466a1fac59d1212099c6498675128614941f88ca90bfe114c9a2893309064b543eb87d524864694b58863324d908be429859d04ce1b1c350806d007200f401f807307ea324c4af890904ca19e42b286e30bbe32a4239822f11490fd6429859d04ce1b1c0368039007a00fc03983f51296240413286790aca1b8c4ab85c912a611cc32f889b0bfe48c413a8dbd089a2454932887487eb099c34088530b3a1b1c0368039007a00fc039886b04ca19e42b286e30bbe11cc1fa890b112a241432f935d0bfe48c4415882504ea1e3c8d28dbd0d2a14d477043f58d4200e401e803f10de0fd44b2822f8bfe114c78e90d722fa3aa430f8405045e54ea1fac681007600fc32f939d105620943c7925f0d2a0fd426f84b308ea120cb58892890df229c450939d0bfe114ca79486b90a61674133890312b617fc2f284530c3e1ffc8d2893b10c714947704853807a00fc2c5856311c51bee2958d5e8b3b099c36385170dce145c47882670b3a1bec01e81d110a6218c01e81d10fc1218e13388630bd2491c469486384ce245c92385e312b5214e37d858b007a07443f08da710a624b44ad93c90b262562429c58b0b2e163c49893c919451f8649f859712751bee2c58517007a0744649895f12d2199c37d899b12c64f24499950912851bee28b8969007a07444af891b0bd2491c4a1459d80e201cc01e81d10b5e099c01d80391e4e3f642ce8c9312be32a42f085ff0a2e25a44a188570a4a05dc925459d807a01c403981d10b5e00ec7ec80391e4e145c133859d12a625944ad865f0bd21abc49f8851104a14940bb88f48b3b145c133859d12ae1bec4a4459d9a62099a236c2d92949099e133846d11e515ee3ea853888db11b42bd88e110c515ee037803b007e01cc31f857a88db00f43f088f110d6120c23689331236250cb6d924d105e4dc44af81d10a3911b63f088f110d6120c325803d08da245448689110a424c2447f81d110a511b6435864b0b3a305423688748b3b1f84478865f10d6120c01e859d125624e4437930903a224022cec7e111e221c44358475007e197c325803d10a6158c2b2858b0bbe1abca82859d127d21ae43887e111e201bc01d803f00e612cc26f85072cd6220443588750cbe11b4b7e887a90e31f84478863f0cf2214a437c92b127224544a5847b1b05214e60a888110d621d443b85e926e220b43cc96cd10f51f86431867500de00ec01f80732cd6141c259864b18291ef695087ea8ecb4a84b6d457d88f6523a2bdc64b0d1e141c2594555a0b20a9c83f455391da141616c88c088db148c438426784ce23ca1bbc2d922750b1606491052885099e13382c50032005c0ba42c5858a0ddc896886e86ef0ddc896888086ef01bc03993170a0a00ec01c88d909c6414c7ea8f2302ee211a162c8ed11ce235c02988d700e201cc162882b2c5211b41bb85ae88db235c162882b2c5201bc039850909d6)) (q (ReplayFast.packedGroup 6 0x2c7a593cb310a422c9a4d0c45313412d8e66a852119b52a66071808093ef25ac4fb8a989677156ca6f4b39aa3e067c0cc80e101012a560de822b053b008c14e4a8da4aa06e4a184a8b809a081c0404a8585ca196c9ad817495074c1428c4a7782fa3e52515c52f1641286e2e485c30092013c22349ff93fe14942948bf493ff2ffc2978bf693f33024601852117f927de5428a8c93e32e5c2268b7493df114c22589fa93cf286c4f3844d13e926862268b0e933f08dc4c8c54d15c90ba617493cf19b90ba61748cb7089e32d24bbd03520a2187482b45f3863e17ca4b5c96b152a1484545496b8a52149454149698b96170cac8496592ca2e74670496596d20d2c5ac496382ca19f23b3cd290ecd0e8625083a092bf0594488437186e2149453b495dab4256940ba495b80f614023b3c76708fa361a2f9c2190be60c6a479d1b9248605949b7850f0b7e23ca4acc5b30c5a14324abd3bd271d254e41e85032391253622993fe9297114c29d4949852a073a4a1c51709b524fe29d88270d691a56296844f0ec912de34287ef0f1e4f042b584b70d2924ee14d816b060d24e6080816e8d33198c34c4935ad5a59da338c78927a918f633882910c7924ce03e938a9263083410982cc925b179422996c6925717cc91245ef8bde536c3f549298c0a17fc9d749258062036493d4921828e13dc966822492371a0429286c8882317242e884112b2a576209fd5c5080e04fa48bc0fd02d1245613f827716dd2446485852526ad117e35a86b30b6218a4937400d8a4a242c366925d249a4f42005c1ef29321c4c05a800b001a117a486c2090591242e292883d14f64f6465442f18c760bc23bcc3450ef1216e0b2885a8ef30c5c3bc4909862a4982483c165120b0c54b134903a38a56d2480c675096515e62bc91de91ff09e4ae948fd824600a40e648fb8bee1aac2ee82292c2e00ba47cc5e327ea5c0a47ac58d0ad523ce31d82f491e31ad490896da91db4a6c41886b491d3079c0f4807f005a0ee200bc0172311239e00b91aa91cb005c95948e3802e48ea02ec01700b9237600b968a91b7005c9dc48d9802e573246bc017287d1f0e00b87c28f57005c3d548c3802e230a3e7c0170f9d234e00b8e5e91a3005c9b648cf802e4faa466c0172769232e00b94109193005c97948c5802e4bd2460c017258522fe00b92a6916f005c92d43f9802e0fe2242c017090922d600b92349157005c8f4402f802e00ba040c017010122a63558170914f3c4411990d0914b1aa4b4348a3826a0672450c2712afd04ae0a2812a8f030d243c0489f8a42542a2a7c68f0a9d01ce1e88072835305740d4489d8cb22e622b6c6610ad9226e0298c608aff0d142bf48978d564dea0e3c151038d0dc63638370892f0fdc24b44398c3610e244ac65f26f912ae1e184aa813b0ffc04e426581f60992449c32d1ed101c61ed8070912317fc5be488d81a65bc2440c0fb27111efe07d87be859303ec16442cf81f60b3a165c0fb05950256021809490fb0c7cafa487b81f6545a43bc1f52ad921d634894fc90e35ab46a3486f81f64e8a154c66505511e5e33094cc83b707cc0ed403b8bca1e5a007c01707d20844961400983064eb2002c40700121c240538005001e00ea435c0fb2add218e0a180f7097e1d04a4840738a6a01ca194c32f0651216e191929485df16d417748578ce24fca429c6e9217113c625e84f090a34024214900a908f013c02490ad1e9210a48544843867e0d0417e82cd81f60b320d4d41503511f9607d84af23a11f8607284708f4b10941b896190a462a523c6c0172b791dbe7828f270d263c8a194c329065a260a3a0c7150f2a4b4c00783a68e7312a40ad94728cbb1aac14995148b8301e403b85ac8b6f032430d834d267d16ae00b861b0d220ed42c496cb0f52077c92d92f3026e13721e9c3cb07a645e22a9c03300623b1a2a5c5e10d0a139ca72442f8c021e643d2844d085d141622987eb0a42497c3ea96b2894f009c015817488c7427c1b0908c87eb03ec14b82ce844b051c096409d844a031c04e42e988a6113465f42658672471a117c773253649344188513045b16cc35a41c39e864194124906e80e7052c25d805b259a1fe2038c4cb108600ac1dd406d8cd24c84adf403b806e101c1e59342802f070c455801700da233a00bc01700760c5c1a288ed0cbe118c14793b12d8101beb7a880080db214c01d4017802e23c201ec5db084500ee473803b038609ec455403b80e201bc17481c300da0a2c00b85530dda440201cc47b0a25006e27391448033444478082372185005e00b82650d5a070c037806d00e201cca6c85af05160ba400c88a50a96223444888a105b209ec2cb90fe8033099400b94d9007a070c0368071051622dc00c895f094e232a00cc01700e201cc13285af038601b414594d9116e006403782e92bc60fd200cc039007a430477f8237221d005e35f822f26ce005c132807100e616aa00bc22f003601b419c8019002e01cc0ba822d0c2e11c40e1930700de01b40d58847007622dc8f388a0845b006c11784630c9a1b6201fc5e10459006e35f806f00da06ac0e1930700e20ba413286ad007200f401f8073003616ac2a9914920de416476f9083046615342a5401b80e2070c00d81e1045e099403986110d1a16bc2c1403b807600e496d44058a0a) (q (ReplayFast.packedGroup 6 0x9fc6fe4e25a17e43d41528fa6955709fc13d8aaa9ab3356498e4dfb84f627c26f2ccef19252da61ae90f88ad300bc242837a817359a4311404180822eec8578b69210a429c7a38dab1bf641a40198149079215a405c45558aaa3e0c7c382a11f112d2e5a58de51f7a0a948674db982aa56ca6d8ce251f2136ae8568f47085a429a5a5cde505460a847cf4b479b6236e46d54ad1968e09e4572859715a12d1e5a385971695389684282a520bd384e6fa8bd91c71383e33587369bcb431c7d982a722650106023804500823d426f1c2092ae60a1a6e2c3e924f1165698d83e91c79158e019803700623b321e9c1cd28c238ba133c59507a6461c1e1917a800b123c2b180051c26421471282669b3336647bd81451f0d29d65398a7497b32f742278bd89b5351f4acb4a9d8b4e2a7255ec1f51bc516462a28590955f383c06e80d91dc92a76138928f0a0d2a6e180865a948710fc1ed8e36916b001c6e28e5d1cca267c72247358e6a1d8655b827b04fe2abc55a85051579167eb2c8c928b331d8454e859315350f4e1e283d28b2b16642cf85951b511d862cb8a428223044445a40df8a8e1d82045c0df01163794a1d4e4b9fba18747f340578086015a373c61d2c161b9a1c0c27b070138f62d685a5041a598271dd075210a0d8c8484e378c2e38d6221843f07fa0eea22ac04308a9380e20c861926592eee5dd8f909bf737ec7014e31ab821a3c20c920b09b937ee06e8dfa83eb07f40fa81fb1c5a43226f1ce2d1bc538be2a4865a9c5b07aca9881ee9bc707dc0ff90c097773e1430e8f968dcf41bc30e908a84cf42841338fe288b315a45dd4455808e01147f64057808a01047994005800a389484581f920b1001622490a1000a015c22a8458800b112485086e71c2636646f18267000a3f8222ccedb20ba036c002445581b6116422a8eeb1dc6153467e4e2583ee07fc8304e23809a080c0404e21a7ca3b6a2aac55505460a9482d413f827e3e341b78f8e9c3f036c7764e019c02365e6cb8c92827f3e447638f8d1e5202141e5813e9b3305240a18fde9b0736646c14e1d9cda39a432d4a9980922a6270dc04d0101384e7c890a11f0e3dec7638f971f1a051470941f3a11a42940f99027216205240ee4e1581a6036c7ac4e1383fe0012708c209041e0b1a707cedd01b641d2706cf4101a63b72539c453089e29ca704c6d50331380ea11941d1eb1365e2c98d969c0333bc2cb8cec8c4f082410782cc8c4b189c2d886249bff0d146164ab784fe09ec55b4dfd84f62af2558c27f04f62ac25b6c27b155d2dae84c83632119235e35486110136235a4f8cb6b13e22db26fdc0d51e8d37b62d68d41010137ae354813d0daa52ca59ec5970b1a2cf26f4c23315c9264611989909bcf035406c8ebe9bcb3054067488f84fe09ec4474de39da23b8c1e782669bc3039465a4ddf848e092c7954ddd81d611ca6edc15502791b9e7cb82671fcd0d2e1a586e71c8527fe20195ea93f327fc4fc4dd98a0e142425a848f1baf1fe49f6838a9b9b0f6caf9434b8dce0d2c6e686a90bb2173c75d85350ece3ad4221815f1ba303840d54dcd86961a9c6e686e70a3a146c2018ebb091e12d429a8eb50996128474f8e95084e55f2373c6a70d521b9a6e7c5250a5631326e6c6510c8e135c9748c318bb2171c353851b0a3a25ae250939886973a946e6896b1b9e0614710818d1d0e3a9435485d924ca0d2c6188c8b02ca273a618cea506961aa43558c3086971aac2928c2306962d5a6e7cea50bb2173c2218dcd9b9a148c29586a9191537367528dcd0a4a31326e6c6a918b525ae75286a90ca2191c2ec85cf12d6373c26b815f2b7237326e7c1512b723a9435485d90b9e37362218dcb86e21e9453e41dd879607726e4c5c50baa108a6dfc42900b21c5c2554dbd9dce05ec8104db381f60adc32d41f3808e011483341ef9b6607cc0fe81ef21c907ce6d990db03e643fa6d9c1f103fe07ec8704dada1ce07bc8804d9983e607fc8324d83a0d607c48454d5fa74e00ba339c6730bea56a498d491188f22442677cca908a6113c6774d59872200ba18cc59706312696a0189a50626260a6a3c17902f63b1a3f3c7e71f11002e124800a90c710b44314d3d9d863cb40bb8f3a9a770f1421388629a533c8c203917e914f363c21584271ed9006600c92fb114d1cf639e8f0099ab185c6d647c78a46139c3e396da8def27240df8d1f19aa0a3c4c2821906261bda693c6a5043a180ca9d96109a433964a9d4d1f852626da1c6c38d005d183e2f882170d3e0fcc3078d1f0f361f3441692190c5a4d7268fc6370c56541266ac293136e19344b88cd5194d336e2d283dd2416562a66ac345182a267265ac3df08e5329e1a389ce982711ec99596da92a7254c37d4ab384fe2aca608c8e5112d1e862f287990f421024b61861e8f1b0574077878c981703eca934c098d7e409a5fbc48309f612ca5f7c10127d12f3e351845307e2188c40092432d7a0b8a00bc049002d2e760da81cc872703f41e8839312435ab44904813829605347c3409981260264137455b8ab6204ca32400180861c8496980010ddd2e661f3847096fb156c8fd450182be140222fc32f2296209422f4a95952a177214ec02505392dbe0dd81e496d33d1c834824920e929c60b28a7094571b1c5938a2b16512c9e59385250a52) (ReplayFast.packedGroup 6 0x1b7c4a14a47883611a2453c8a7148e09ec83e48a7914e42c24a1c0b714f11b7e4538da51b1d07a6002912d0dbe1a6c0f446df82c22a1c17341e9800a09642d4813f0dbe001412c81e912860cfa0f4d12d06a207a4510495581ae03747ae46df827e56c412c813f032e09c4a274259a8fe04fa0f4d5ab289904fe4aa939b09b6001412c8955153a4d9c0fc848f225a055409e802903d201c46dc8a870a0e0f941f094a10dbe504c0ca813e953b519c0c596f30dbd255626d8259153a2554002936703f22b169868ac4953b4e544aac005225a1a6c54e800526ce09640fc84db091e4c344aa901508b63f6254eca9d175200149b3825903f207bc1f280e509b611c428b95ab06a2064c19f87e6953b2ea45a38005225a4d9c543948d03ce36640054259953a228412c4b3d967a2b9212cc00526ce09646c14b6b81b2036c89046dd96d61b726d8c0d91c29360e0028ba903dd351e4508a4296df255485d47af86a21ebc5b5c6df0c9a4f323c3c5e30f0e1cda5a3cde71c192abe2e68aae8883083c97342a18542389204bc0972b3a1102562c59921752abe24d865a801741f47a58fe9001641b24f0c16d053200ba214c66b113d0abe8278f3f0852412a0fcc3e903f216b410682ae92ff18748be42a3abe2261c19689e0837306e40f042a185463e941508f9a92fb05dc0bc8f1092eb1924a4f413fa41e04fa4b9d0151fee1874806496f8c3a45da4b6d40306562b124b5c5d10b8625aa498d12121e244fc8068f710dcf03545a3469d82b657922d4cb6b20f907ce7808f270c3a3c7209fc5631dda360c0f9813e87773ebc7ec861d1f9d07760fb81dc870f08349a9431986820cfcb1887bf0526151447789310b510aceb26833e83df479c83e41ed8946126c2508dc90cb504461599352800b136c252800480831efc34e400589b607bc26d8111000a0104376867502e24904a568271150e523425086bf0d76498c440933d03c255ac21f8a43278e0f6c3468386800b136c37686e70dda2a1c33a8111034a010439a800507d209642d785f50936128435f91e50aca1f9c1dd4005800a0d0c02087350dda2a1c08881a512da128435f931b0fce07b418c496d80821cd43768a8702220694933948d0d7e145c3f389751ca5001602087350dda2a7408881a5155e2a1c33a861708321b8412c939b291a193425086bf0a2e16543f382cb03aa001218cc97312fe25b44b7831912f921de211851c87771bdc9a9411189b604440f7c6e70dd906de8388edd02fa3e12088c4a51a0a01040888ba9036e36e425184a10ac61bb435f86bb153a2a1c557948d10ee0f6c1dd8b6f0326032420c81e70ce609640f74b6f8c2e1aa404d8db9148606743468e4a90ef01040888db917521bb4543948d036e2a7455786bf0942158c251843f0326032420c81e704b216540f7c1ef1292075443b4111822201040dbd4b10e6a3dcc07581b68e6b52c430b844325320ffc057411189b6129437681110dcf145c450411180822a1ca4686ed0cea2a745d4849b0942145c54886bb0fce551c08881551bd6579420c86e726362552088d5470c2e1aa40cb81990092032436a83510e6a196c08887ab134a41c2088c19700920314088865b1eea17720dbd2fd0156008c0db4b47828a002a020c04109b500f62e5803c96030a4cb6f4041808209c468280b0836f376c0cb40419a0a12945488b010c221a349a58545114206dc0d2804101f61aa424d85070dda2a743df81611b623972580ca87291a2a442508a87008203ec4a485950dd9235e8ef8b6f059906de68284a5036d164618a832f06562c02180c49902ea06620dbca9100822ea454388a101f61bb454e84a10d76523416382cb1102252472e864d0cae06dc14b8595094e305446b41eda91a2522020c4a51a0a397c02086d50dae2ea40f68a8711421aa454e8e5d168e1bb433a85910936527418081cd1c26196a5a3c6ed0daa1b5c35483510b2319d46d885430b21010654392e7114207b45d4841904b21bb45a38a87153a09c44508e5d2632380c20c81e7077a09640204b47968e05546a395b30fcd2d1e33a8a9d083209c426f8c07182a19fc25085951c762f647008405168d01060f78a73008139763f38e5c9cc70d84838494992920b2a1c6c3f9071a15a26afd52b1276357a4a4c949058d398617d833e9ca70a1c71d4e4b8d520b94729966e8223195c32a8110957b230c1654a75aa6a0662373d4f90dce41ea153c6850d0631d2151ce25054e0a8c85e4a7394e629d42268a7892b70a5416641f987d2256c2d641f5957a07d485e81f921fd38be60583d29b631aecb374d4793ca39625ddcf9102fa3b923f3c7e71a8e5a147bf4b479c0237947178cec90672d1c6cb85e310661ad243bcd9917764284725907520be36c443b90689c973664725804324f61ca4aaa48bf917e0cf21ddc5470a8a17541dd8617296e53a272fc16125ae141a4bac97508a625ea72ec9e51c753966842909b06ba424272ac20316dd34ce772817b203d33f617282fb152d33b66768d3319da113467e4e5386a205ba726c08d020205d2682c5170dd928861a8819c93cf165c2c98d0493cb279c4f7844f13c925565108954877b0f6c1de469d82b64c9234dd3dd0c6a141a037c06f0c4518a634d86290d393916ad9819c9c730844ab84e2f8bc21984a6494ee9bfb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x390201ec00b108246340d58e40801707bc25084830946002c0af80cd28fe06ac03b8c310b824f1c348865b007a147436181110ac900f62518c310cb601947b984a10a2e25ac01e85f703a2177460588be855b114c4bd41f5a1de091c1258f5481e703cc81841ef801603340af948482c33f1c78b81772091050639e8fae81e73be40bb8faa80172a440a080cd001603cc25184a12abe0584348855282c3050400580f30906128c500808d1c865822079d37f25f9002e0a080cd07d251ec00584a3094203cc1f48e3d2872371442140f38016128c06684a1166e13f4241814107d21a4450081610a3a1a9c36182e52cde05d430a8613012611a407995a104260d5c52141618a2e0cfa005c519028207d445480cd07d2521403d85ad0d2205540b0960528f617dc28d86c103de024c04d8575001507d628c80cd07d2521403d85ad26ce1a440aa80672c0a4dfc0a085f70a361a9c36082e503ea17dc24c817511ba0bfc8fa94ab180d07d634882fb148d050654880cd0282108418c84a10906128c1f48923055a161c28e86a70d8638f42b2869103ea196a2c3c7a514e50c6621084a10906128c06683e90282248ca3d83188843146406683e9290a01ec2d68141055a52c4491937f0842146c3538d830ae6185430988a68b030dc475d43198a2e0c642a9c5a50bee01c2228cc9300a633ca156c0cd07d251ec0a08923055a128c24184a108a256c428e8cfd0d4e1b0c32d81f50aca16bc03b80b088a3128424184a307d2145c210807106331a4418c42ad87d24dfca42851900f6055421085ad0a361a9c6c186150c264efa0a0c0cd07d251ec156814109fa07ce8138f991fd249646ec4141855a03341f4947b290a05840a084b520fa3e648468eed1fd21fe40fd804303e61ca420189251266114485842ad819a0fa4a3d84cd02aa3734a428deb091e0ab483e902721563e648468eed214a496407c8047029207ec06c83c32aa50ab6a38881905720ab43bb85c7279507d6106811083e712d483e8eed01b207ca005cd99001507ce7cc8eed204e379c7f441ef915257220ddc371217103360668f73019a2a440fa81bb0aa61474353846927921094abf80e501a201dc250848309460f9449184b503e613346e68e2f0e2e418c59e41bb83ea12842518a91019a0f94a3d8923061e12d4986851712ee51f44bc81ef0d2237342c085870b9e06ec5574979819a0c3c54881f5261a145c224883389be20ca4bbc44909be4f24419c8332175154e250931b0a3907ce06683e5124651ec54881f5094207ca0fac0cd15220f949bf8473082614240aa956528f6248c0f9c4b503df154c7f440cd92f212946d280cd15220eec0f781830316062455a947f12ee46dc4578db503e503366d28979152225cc70a848f094a0eec0a180f7096a1fe4392871b023a0a7c391872909fa13ec6ec8043006612840f981ef02ee25dc0c28db103ea03344bf4da5952238024bcc5191c4a2a447069557077605546f588af03e65284935897903de060c0c5818912ee2ad46da49799c1a13340aa8deb29422a4493581f32aae0eec45784c71c5a128c6d2897702ee25e2716d37f2ce207ba712d47f152207ba706ca911c1a3856a3f81ee9c2752c497e819e9c1b2a444b98043096a07cc0188e0d091e128425283bb02861fe45b5897f0e4a1ca4391871b1a720a7c06681f583d64b9c0fa40cd819a1bba706ca9126fe4ba40f74e01834a07ba6f5c4a128e536d60bb89f48e831fe43a087288e2f3c9c8c891831ef212ac042871725a5154e2a980431dda3e6485d907d214a050c3fc81fd01b236d2066c0cd079e466a6f3c7f9257a57aa6edc3f729d12aa6967843e95272a4c5544a958ca62a520ddc1bb24193036073967094fb1094201848f096a4c349e4859918191e969e385a5040e49521b8c7a52c320dc453e48e3831a238a4f0c16b13c136e6101923e91ff179c47f44ef869213ba69cc143294533561fe8cd49a07055c2f6455b841a156a208c5d9082126060a892c091cf0124473424f8c06093a3b2c5210ec925ee69c844d1a0525e64bc89810a4a25ea4b7c96f22e129ce53990b09b4b28040b84d8f887e29e4221804f0f55360eaca80aa9a8f42acabe90a49a130674ad78107005d33f62668196981b4644abe9182968f27d48cc4b37a6ce49ac2e18070964f173c2ec8446956b10fc265819e953b03bc23847378cbe1cda44dc89b1925240e48187f894f310fc42584c4943f1a3c37541f59c5a07d2507c4cd0339280635593b693eb27d45078a010a4a27ca507c5230a5628624faca1f13ea14c45074a4799fa18541ab400ba0fa3d2c06a800a9487118c83e497fa30625fc88b49178112245a4f3c2491de527467e48fcb1fae3df425f84aa915f4664457912a8f8b45d48a38361225515463e28550934f28ac5938b36928727441b289a68e7f42241b19094815b279c056469ba45248b4248425984f609fc55a41e9a97a188a09fc5e10bce2b92056cc0d1a11001626d84a5000901c61f4958b0b490016002936703d202b4ad5939b00e206546c68d46815b00140f4873f0d36001409f81e926ce055409e8023015a001409f8259148e07ba39fd12d27350ef61f4915283f34c5412a873e815b07e42e080ac83d304fc002936703d252c4521841b114107a609f8a4703d250ec0029367077a) (ReplayFast.packedGroup 6 0x499413a95e092b31d5464a897712b214bc63f4927a2ce400c25d916888c331fc297926f08c10ebe1d7892722163312405c80b0dea21f2217c5e5085d0ebe493898d19c20ebc668868919ba17fc36488372486145c4bc4927992e0c5463f8c71124e05ca2dec6a50b7914565c68b8516ea059428a498d992e2634649427184e2001464849b192f6483a4d0c65f29fe4f824c6cc95131a31fa360d02502f23e5a138cba90dd609c4543828d0d8126366d38c7085e70bcc5ac497f851e06ea020c6ab008125ee35f87e692f3334465b92ad19ad25de2ff93da92b31a244ac88370de225bc60291bd166525be707926f17fd2566b808c90928b0d1c4a2925c90332e3462c8b288fe71a242ff87f30d9220646c249258a5a34da48bc6bf11bb237484a46c1a17241f44d3827f0d81237653b8ee8917f39140cd47778cb21dda454c31519b9229e125824d21bd22768198efd02ee3eb205ed20d01791c7e38f9102908740ec7dc81771e0d210645b856890673c0c7d88177206d077689c915f200241048ab8f0f1f8205140ee48198bc64fd23fec96f22291f4e17c8fa889d734442758d248f9f07c40fd90e28f4b190432a92df000d1e7e003837d1b911e4616c8a688eef23441864747a21245341b091328e83345c2738d108e7f195c8dd82ce8d433b2c3508eee8e7b332c2738cc28e431c8427584e117f51c865f584e717e10d76849909d06ba421a386c70d21691c7e55290cd1bd23c1a03dc07b2b2d1c5e8b790d3229a3c4c4cf916c8e1f106c1a5949e8e1b42e429a90b0887310e48478e6320fd1b8e48b9511283d1b066318da28d2f46f46b946078dc645a2230d7091a01000e58389a11665000639080010dde1c4c0018460881f03ac20791d28b9f21c46aa45c7932e139c4c6440fa6d6103a2d7c70d0449168625e87408b3b56345ce94428b232774517832113290d664f283588b0f305c4d88a2f063a27722c0c59d14f50c6603c96d2855b0ab418c433395fa0ccc5e8457597e613845fe45538aa613ac2708b888aa72e042738b7e898f1774aca942483bf077c13644c18d0252fc34b44a38d1231c224cc4c11a9e139c2708d6488d70ab46d142a38b220a8a22ac73f20f110ee03e846a887310e41af835d20dd10e6840836320e50ebe1d78ce08843411c7e281771e290246a5880af23a6024422143bda0aa3c940bb8fd686b327bc4f443559f2a3ba40bb90228633343c2258d4285fb3c6c7e6817720990be617c82fd048e092c76042fd93ce3b1217cc2f902ee0bf4123824b1e710bf679e824920550be66ef8fa304923cba159d6e714f1099e627853118fd097616c8bb084af0124027843e84ab0d448db422d8d6a256435941ed8c0e0d1c292800d0e1e20dc28686f1045906ee1a296c082234914359882524be038e8d287fc818f23cc1a38837001900f62928a8e8017002c01e951d018e038c20a84fb0d7e0a1c8dd86490cae494ca3d833b292e0b32071c5cd0dda49aa063c6eb1c8100f6005951d037607b428b95d50d7e00f435384fb090619d436184a1022209549e484a5263642c470f856309fa123c21284b505fa186c159804901c6097412b825b15320324063843b0f9e378c0f5826705f205bc8fc80f51b32115493d86ef0e3e1e444e8811d1c4242942038d46856710fc26482b285fb0a1c00542f9a41e2dba159c61b14f210fc6c78443076a395419d82f9087109560dd81ed0942002c35384fb090619d436181112636145c35f951d007a42c46f28ced0b2e42ea088c211077a22f434885650222196a0f6c415001506ee005851b09fa13ec12a8a990412012407187cf0376569c42141bb801609540dd828704ae0aca0ddc1bb0dda4c0c00581ed283209560dd851b0dda002c0f68421007a10fc1da83bd158a14720f9c3b1005d07b60dd803d001654742638499155106ee0f6800b2a3a1bb40f981bb05f60d549358358837746dc0dd41f38a3a07b4005951d0a361bb427e84fb007a07cc07496e5050e388c10896a7158907ce12a926b09fa13ec25284a3063207ca0f6c00b0a3613f427d81ed0092038c54c87cf04120bf419f884302d6510217ec00b03da51543e982b283db002c2a9803d0a361474883951d090607b407d8e61141e280419f41ed8e8e0cf46db82fd141e07b22a9c00b2a3a066c263c00b067e0d34143442182be4a7a20ac5a726fe4a3c2844319899a1604b6242ad855a25ec2278cf084ab5284250851a81e3178c938403d80160f946bb803d0b4e0f946b040cd84aa097c2ee403d8842002c1f285a10632570437480cd1aee0fdc078830f007a10d421b8553077a169c28495830c8e1e7c20a8a7c807b0f942d095c1298e35dc1fb84c7089200f22a9c69124aa54b412d828a807b00f4374827500de2a4c85c44c7876a184c223442180160f942d08319019a108424cc0c9050d10867b9819c8633002c18c86e90daa0a1c5f3833e86333dcc00583e50b4203c46dc92551aee112428d800b077a4c34187883280df178c03740cd80160f946bb85a1098e13340aa84cb019a1a9c0f7865b296622741fb84cb2d960a1a0f7c6750a11033600583e50b420334ae086e900160f946bb85a109963dcc2128403096a104c28d848f1a8d0336265800b07ca35dc2d083f7050e09748e7403d8bfe17f4550400b9522002c01e88ef1ee6)) (q (ReplayFast.packedGroup 6 0x31bc61b80e30bca114c625921f04ea02e22bac5f90662093c3c08c6f01c62d542308c4a86630cc423ec5290d12321423d914b0faa4d8c65443318d125c0c41c878f2e0a11f41988c4288fb17e4b81883d0a0614a43c08671049e14ec22785170bfe317c9a283eb16a6239444b8c48849f093c63e824f08fa2fe46698d6918c60c9c063447d849e17fc23e8bcb13f22fd418a88f3106e1b3a23ec24f08fa3082071c44f0a761f5c3ea924301c511f619385ff049e0a44637852502ca2512154c93321b9093e12782a908fa30645eb8be313f2300c18a845311e61f7223ec24f055218ac1278cad049e0aa423e8521191511f61938c4708a614ec3eb88f319150aa6127851705522f5c5f9857513f21f7c60142a988fa0fdc2f086cc849f1bac154824f0f110aa629485170fea19c419d863d15ea47546648cc70552332a3fdd705271a4d8a315cb6319ce32ec3158453251902e605c853a88fb11f43388d571ac61a5468c47f58d121fd45e68bc908f613842bdd14b0af51fd60b983470f5b4de45f647898f1205cc5e8833117891e26600833117b51b365b186711999178619382910bc2215c27086710f5a1e2429091cd0fb214f422487fb24ca2e4a2f0cd570bc22c72338c85709c219c231ec32702e60d1c3668a7b0c7a20dc3fa8b16849f14a4127833118561b363448173068e2cb441a86cc866314a44a69702849f14a4344824f161232e41988cf8849f5c0c41f86f5183605cc1a3824e90372c7c0518cf49033206467484531a4520662278cf6902305dc829480b8a4e113cb59480588d245723a0c4e10e811f1e22787c68fe709e403747738a4212da2f5c6810cbe17aa3b6c4e70ed7458c35f919e8d6f1adc73e474d8d7e3c7235bc6bf1d610cc61988219052205943b682f48cfb59747854639a33e3c7c7e886bf02fa458a318c65f29fd18ae8d2925f1a1a32ea304d12b21e6451c7bb86e72025178610c816505ea4a946f845158a2a2cc22a8c5e10aa117ce1b091508b9702bcb6e80b08b7b2454584456b84ee2c8a28ac0a319f5080e1a680c9243e16dc2d382032e1622fa25bc4b7176d144e19793e088df11bc33e44b785b2321a251c5f111e109be30a826e88db165c572445f843208fc3a6925f239a20421d7d3412c4505ce18a834702e50c6e405923c849f21f4582422182ca0fc418d862b049d077e11081de85e7192c25942c586922d32153c6890a5e11ec22f42718bfa164cb17856b03ae0e8c162424f8c6e18c431c85bd0a25085e18a961a8073270c001c3af0072093c1a8827100064c0420c864d0c96085c90f85b724ce169c10195b32e165a4210bcc9300a6337c14382170672481449d952b060e172c114816318c2337c28b8c9118e21fcc40c96990c4220049218c7f08f6577c61d42179926014c170965921fa31c463090fb097612e47f890f72a6a208c480400399260ebc01c824f06a20a9cb4e92a3225a014c001851718c1000e0018d711b022e5c69b8d9b166633fc35186092db6150410b95ef0f99000e234828719be1fccb4c846d1cd6399c89084b713e2000c34282170ed6128a153c3af0072093c3be8c9300a6318417983af00720a9c12744b78fe61a8c6b78d1d170a12dc59044a3961e34d45f285e7094512de1f985412a8911b66b38d811afe1a142c9846c854f0d4435d86bf0a2e24eca958c7f0a2a0a9c9028cdf045232443f996991032188440092430d6d0a9e64887f319260d4463f9659054e54ac49d8289096e193431783050452337cb4c88192949145664985d30bf64814182828f096f32443518c8f0d6e2ee425b87ca85e70ebcb10824f984a32441278c8f0a8217f463f80391926014c6308ae30be610ba127cc71075e00e4346824f11c231fc23d8c2518fe0c540b282f30ee64934aef8c9300a63184217c5171875093e1d780390d1a184421783531926093c63f852d189d10be20c83ae849f014c2178c7f08f63094179824f0ee6493428a446d9b0234ac5948bff0c02179c13f866508d910be4548315198a32fc28b8979196e10bc3e6424f82ca0d1410e961b10361dc42d983f31a6e09ec12746b798e25b6c62742f182ca0bc4b0942f398fe059417940399922325435b8c93075e00e41a886d110092066649858b0b26365c4a78d58900b178c32f8a1d10091ade1d7803906a25a3a01ccc95075e00e41a98ab919221b44649968f10311ac6358882524be0594288850f0b7e18ec35b48198bc6197c402c6b1105a1fc44024039875e2ae46128c911926197c2f186b1105a20943cc925f239a00e463f863b02ca2d64b0983430832323c40c8894900b31c44028c4e9033091caf64805900a323a01ccc7f02ca206435b8b850b7e00e240cc21d0d6e059463f47f38c0617f45ca44b78cca164c25b8c70875f0ebc4e147a7aa5621ea1d7c3af192d1dae1f992172db51a5e06b87a6875f0ebc63844a385b21994ac443af875e3242230c3f718210ebe44d83af0a2e17fc61d970918fd0ebe6388689075e36846318b330be20cdc6c0847b22961daa1d7c3af08c20a4c50e84a32ac2058c28e87f3069a088c3b3921f07ee510c93282032b2d128e2ff8a1d192a1a2440c852f24dd11866388755075e1a244ac8c91094617fc23044a3894632542ff85e30d2e1b2490d896e8d2f17fc3b389f914561a5c1fb921f105a) (ReplayFast.packedGroup 6 0x7be25b8335022e07bc7df4203906644d489b8ff91f62106c039968c817301041a8818703161bb445d800105c21a3c35484830cea560c26b80df28fe0ee42a2866b0d7e0c9c2e782d510650106000868f0dc2174c1708203017201040c186bf06110b5625b81ef85b2324c2918c568083000420c810b117659aca41868f0dc21734354848902be3dcc974947f0a12567c0f78b392b0625ac7188041140219cc1e982a1169637946fd82d90b7a0c9c78184072261080e05c86bf11760004b35810b29060b843478203030615742a994030035080e34784190912057c28481ef0d1e1b842e686a90906560c26b8a8502be0f6c59c40b980021a3c0a740018072000410180b9016e2ef2101c2d50006000437682d70a2e080a16bc2e10e42136c84382d721650b5637683310407000400182d5062a02e41b3832b0406151a1b3cbd317962f345e2850517a10cc605c82d5062a0004198835117590cc619881850172000c376800105aa145c390927317520cac1b39299083618e4565852115910d9e00182d5065600042a343318172000c16a831506560c3c00085472af219341838bac85ab1bb435f82d485af1dcc5da42d58006000416b83670dda000c000888917520b545da84b70a42458c2738be1066232a21b3c6ed00060004230851711122ea41b385bb02a2062c0d580ed0c7916ee2dd8bb485af0b5c5da45dfaa5e3d5a2e7d03f1f7e05dc786455381ce022c0d58151033d151e5678ac9158e1a5456544af97b22f7a230c5170e4211821dfc25d17d10b460748173a6d6527a00dc8330c560d8442140018172006c1708001007202dc0b985df195105ce05b912d26ce061c0c2810b2b56079c654948305b21f1488081f51705006e37686bf0dda05cc001800100360c9c84a851709b6288c8498f89022e173c2908d4d05b20b8483f41739522000439d800311122ea400d83270dda145c93982d10a8e16ec0b942d1a26e3ec42dd811718b9000600d80b905c2000401c80b705a21ebc19e851709b6154a168c00100724fdc05c800105c2006c05b8ba905a212bc1a883be8aa732a46bc934e895f02dc36e83bf99520cf416c85171af24512168c0b7064e0ddc654400185c20c9c0018001152241fc16b8172800302e41df835100021afc19e4001877e062c0c680b90daa2ea4170801b064e1aa40009273014a055c94c812305a212bc9034001877e062c0c680b906a20d4c5d482e100360c9c37685170aa6109494c800102e6106c4194553864e1b3c89b91351f6216ec5c18d79022e330c1b28d4c877f0efc35f8340877f2ea4170801b064e02e468283bf0c2e186436794830aa643d21dfc7330172106417083270ce205440d580e701da5a7c1df467181721b84324801b05c21ccc28d85f90d52067c33880c90d9919c636786708e6715740ab8dd1033d1b3e16c8ca902e612dc34a8c568d0f3edc81c81771e0919c6939888917520c9c168851b0bf21a1c419454785b205cc3388c68877f2ea4a4185530c550b462a385451cde382c73f83bf05a205ca366cba9064e520c2a9862b0d0f5654ae845538d0e35e413d85528d0f44d41b0914e8cd7055c992463d81de558c3a38535226a56648a7462b9f4e3bd40bb902c8037006c00145f399f2112c69645e185b2450219ac2d918d102562ba86bf212a14d4849401b812a006c2f0846910320cd44448173227d178600d80950a3a0c9c23488190aea22240b9968c8aeb1afc848401b8172006c04a851d064e15d444482d505b212dc677876518ad15d635f82d6866b11a440c90b0812b147419380b905c202540b982d5016e31da16ad34d17520aa435f91370e6644d204ac0b90a3a0c9c04a801b85c202dc19a8ca917520b6400d4095884a080c35f82d717520b54000c2e1290615d40c6818b0b76443489b91631ec602540008ffe8b770b8429084b7226a12ec7fc457585c215d4290910d0be644da2bac2e1096e44bc2ba913485af0b8484a877320fd0b56470835301925a5434681ab117624cc71b400185ae0b5427280d5000115d62738dff171d080e170861706a24c043268203050e1afc1838305087206142ed910508860f6472d4539956e321219ac2e121721dcc84642a7887643720b9c2d918f102e60b98bc302e631f405c803902e60a9c2908d95066a20ac3c791af1b250a9e01c8173054e0cd4417850326c632c2153c173017232ca0b9c0b902e614e45e082a7176d14e60b98bb489df0c541978bd482e700e40b985250a5231ba0b9c0b906820c9c01c81730aea0cd4335882524be14e46378adf246e13bc0b1964316a914e634385388aeb02e463d80b900721a243fd8cae82e70c9c0b98335104a46948e685bb18460a9c6104173991231ec0b98c2e8a7323e464240b98172000a23ec0651a35118626d909286cf1c8426d876a818f0c54063424f8d020b6414883470ebe0d9a05cc0b9178602e465680b918fa02e41278c8b188e0cc629084530f79093e05c824f0a4219c428b8c6c849f322c05cc0b9176a11f405c89f90bfe093c1989709175e5c0c41e85030a72138428b8bb286635c0c41d87990bfe2d141a4827b2d722f6c28b87ac849f5c0c41e85030bfe02e44fc824f176e1a54b84936317c217e42308be884eb17e423040b9866231dc19880b90a4a31ba05cc24f06621e042ba8b550bfe))) (q (q (ReplayFast.packedGroup 6 0x1cca2cac033006e3f22150c62b054113be277801b00024c0c39044ef803642e4846825d896e167c291825c8117451c0458fd682c31a1c1b0816086635a94813407189de0cc4000801b067a0954038813524121c82277c00100360cc4038813524121652038c3410dba0cc40008071290654741a696432a564ca40b684ee80e301c419886dd00360004a4193170c0d1c8685c8563211916562ca9303211a158c42945958036000439a8255211a1c843aa859510a51cd6038872180364262373c01b077a158c343446b926218244aa846b060b40e47fe87211ebd08ce119818702da54ac18284ef8c9a13ba119c4d5009e08ca198c01b00021b74198966b26ce4c0c8db82550316063419e86e686630d04198472181fa10aca0f87130e4e08943fc91450e963eda198c3310036181e303856322751b9e03890031eca44ec88891690dce0974875842d11d2456a36ec01b00021b7412a833d00e2426236ec01b0dba566c2cf84b70e2f149485c46dd80364232367cff30d8101b61f9806c8d9b05e481346c1a1323bb40be8f988d43120c1ec83df09a618fc5fb4671a2ea45cc29a91708cd714ac2928d2e8c7b14d431cc61d234116ee2dd91208c571514348866a8b9f333c38645cb83ea4454871824d1eb916ee88c8f5d222e36fc81a43c39b26148c6a240758b96145c03a4233a99e16ea093c0e9024d037e06f8232825304a40bd817d1f0104a676481791db1049e16895dc80eb04a409380752bed0eae1b783c32af60eaa2ddc4d7099219644664595ab3614ac12e4563896e566c292859e873f101c1cf40df8906037a2a9c5531dbd0a862ae874b2a524ce426a428385420a0c5b2455382f6406226cc48309b10b5612382d480af424c02b909486cf0d9c16b45479bfa32a20f9c25703e610fa298c53503b913be26a804f1195132631f864309ad0cd619a8bb288df12dcacd846f04b911ae23584b6898b0ba41a38132895f1324262446b84ba14c4acd425d84ba315a230c41b1bba08e420b85191266008c0918bf688af05ec7744405811a02acaaf851726fd100629a907687131a4c1c442ad855a405a08bc11721210e8640983a0877f41140bd8f128037006c37543a1a10e05247c9436791ba025429a8ee702fa3e4a1aecad5159a1494565426784ce325a198c32915a50b5e5dd857485ab092c7a742c5a07a3ef40bb8f08855b05e47c242a59a6615d2150c347058904ce156846a822f407c0bc8f908117045c19a4071864e13ba00dc6ed0002022c347930105c2185c00d966b0d521afc35d86b900e259bc143954680e3022c00086ed00e2146434780df003625ec20d873480e30004354868f01164c0424186ed0cea12c409995c1003608cc15086bb03222a1426b81c1145a01c471f429d8d82425a099c00100361bb409986bf0d1e037c14e41338dda19d4000848301160b8434793010d521afc11981330543145c0458617003602444bd41038b26165c5cf40b98a46183a045c01b011602e437682e100220a841a88103269a0efc25b86bf0a464252150c08b01721bb400d80012cd60a8409a86bf00220b8421c863528ea142472c8bbd06ba113c29a83bf211100460088c9281731bb4170808b00360004b3586bf0a2e02e42348e5285431064b35868f180e01e49bf848881171bb435f80010d1e022c06f801b053b0b84193907f066a045c7c4408b8002120c347808b046715743a584d681171bb435f86750002120c170868f0d5208cc1a8808b02672a1455d854303a637d2045c6ed0a2e11a435f800105c2006cb35868f12f6022c1438327026508ce37682e10036145c23486bf064e396422b8de483bb0f4402a413388aa38ec83f8f4505b210ac62b40df8252049c9fc813280af14d4848401b800259ac34786a9003657049808187031a062c17080df0dda520c02b92730d7e146494c841b02e607bc315417395562d2202bc8bb0216520c24186752d52135c0f385ad02be3dcca3f884b00ae19ac35f8deb0b2a0f4c0f785630c5640a40ee8ad11691037e000801b2b82061c170818b031a1a3c980966b0dda520c08588bb02e649ccb3c84d509ae0ed432186550b5a037a101c5f905520e1206fc6170d521afc35d851925320fdc20d84130bba157c5ce80de82e722ec085948305c21a3c35484830cea5aa426b85ad02be3dcca3f884b0cd61afc6f5859507a6037ea0182a10d4220cc8148233080a0a94572854d1f7502e62578bdc80830f64238401b8082006c1a886ed017200040c5967902061a3c26b865524e659aca4186d7030e0b8435486bf0a32037c07381728207040c18a8bc717a22f4c5e491cb1799037e2e788330c5612dc1df852319bd02e637688bb000259ac00d86d703160d4434786a9090619d4ac180df077215148f2829d0d76145c2008a9480370b84000966b0d1e106437086ed290622ec05c92732cf212240c185530d7e174c184801b03df0c544b640b98dda000420c810b117616b4b3594830d1e0b8402081ef030604dc3e185530cea1a3c37085cd090622942e986a90d7e145c18480df2b460ee49109311074202e20f7c68f0dc2173433a8483114a042c45d85ad29060b84ac184891c6219cc7b992e928fe25aca3086bf01732ef45558bd90e8e2da438b40418082061c0c582e10dda02e493996790d7e0c9c0f782030a31) (ReplayFast.packedGroup 6 0x191e00096508c8b00047254641800259ba315c001181518760008a968823000420845dd800223ea2ebc00111491076000841c8bab0004901409b8002026a2e6c00115850b0600082c08b8b00043df454980025652130c00104c10b9600082e4857f000415f4545800254e22a1c001279514b600094b2893b0004a5a44938002527a237c00109391176000920688a300042ee44418002196a1e9c1632c810f3e2db922f243d0a1607d829305090ebe1499375293a21ea1cec3230d610ae61a4899c853b000435486d5153509f61c881ce849f0f5413e4203aa56080a11bcce7248e3302118c3af03db1a0c0e940df8c8a193406f92ec83bf14bc4df41d38bfa5a6a0e2c69129ae2364a7040af8162575403b80ae824f0d1c4db411780021f9c08b829d024e187415640bdabaa483a057d5b1015e02c41348025017907062ff860b13f5066e188824e82ef0f94350413b862e07b205dc1ef134902b630a81de80bf17945e740459a12066a008c64712e9001e2968c128003001c23e8000800f00041ce804f009a012c32486550a8a31146a987451b7624ba000c001000e552c00087812376004479b80070cae0114164807507a50116000953d000d004600080072a961dca000c007008a02940088007008a017c05d85c50c821b1409d86490b9a195c2a185490216069437581cf051202b49c894030592000411b405f800e011402f80110d7e02943b5810b284104ee3738044813f01fcb6a40458022390435f809f199e011204fc05f1e6e54cc0e28e3e80bf001c32486550c5651ec1ed955709b900460038781014a004436e40459e6e001c3a583d28023001caa48780800f001cb448010800f00442a18007008a195c2a1854901ce155c97282cb03a637d437381c11cca3a047278e051c4e08c40bc8788808b3cdc3a188b50eca1d1c32b8743059e1d543c440078022011435f805f1e6e001a02fc6bf0926333ca3f876a808b004432485cd013e3cdc00395690dc20692003c007006e19242e686550cae190436c94570572203c75c8e1d1c0e3af46ea8e75079e11740e280d902ee052429585291c52017c72b80450dfa49ec38987292b6a1fe46f788e71c2d027e32485cd0a86151424986f91e6e1bb436c88ef0ed6203c6548ca309be181475e813b2382163c6c540118c9e175c228877308de46ec39f875f0e7e46ec2a185451d2611043d29533013e391c0084451800e0df432485cd0baa19542a2935f0de64d643d295330f3e0f7464980531ab61144269843d252e35241d28d128baf193c2a1854928be1dcc32b82cf220e1cd42eb86570616269471947898a862b942a28983132e264c2c794048f031bb4720464f8ee63cdc3a187731e6e193a3b9ca911c811d7e6fa823792c2260c7408e4f046e374a05dc15701ce4fc428b80ba8c9f001c1be85430c9d1d0e32b85430a921d7c0e946e79176042c3a142b985721b9a3afc75f059515360c493ac815b1e7c003837d0a86151473d854d1d0202b4683476b8a8615142d288ef145232a22a6c0071c9215347404747846208d46e146e7800e0df42a186e68c9f38ac851935515c90f4e00385430e8d0ae632486550c9e150c320820b05720f4a3b2c0070a86371c72489911d011d7e003837d0b8a1524105918a8eab01c40d2474b923a551a3a3ce2b1c6637044cf8e3e8dc3238c37047418a5214ac4874495892a047239ace331c3205e46f9445f863e117a239c06b00ca11ca04fcc9300a6027a092c01f00ce0492373ce5125022b921cec06b07391b76003837d0baa171443b46cd9e4620447ea41e18fc6256c0f0438187022902336c3f10cd9194e9f68d388c7350944ad822a8c57129426d44eb8e8213aa304cdf7213d0436329810d152d181e3e78dac8bbf3b547ed81771ef9167e4da90708ac71e44526455394d2139c52e44ef96c22d542738b588993154c83f446f9b8238cc0be8df288d70f64a444461a1321b347cc433189c231e2186cca91af25ad2156c2ad20e10c16005800485e736f484942d586624262153c07d11f90a8631f82f283ab2e7491181d4825304a44194285918a0c3212ecd5d1ac5080e6af816d005d048e16a85de811718e48ca407185c2000200dc61507710006277801b0002022c9818425096a01c40c196e9030a155c09185630db9048e7eb8f772026240c792407189de11f445d810b00360004045930300e21a9c09192732cf21b9c07394b12ba24fc49b59581040600948fa96e5026a07943048563199e3edc7fe914500e644fa091c001011613bc085801b260601c435384b50a2e19d49f886e70aba055c05286070c56048c90481ab031a00a406881e50c1224c42b18304811713bc142818300020a9c00d8557030a058c03882a1096a022c955846a8117167c25b833504ba022c49a8bbe854f006c00084ef050a061c8db8557030a060c0b18071054212d428b82a708c211ae8a38fb71ffa3d7c782913f0ff210ac04280d72d0511862cf959b04ba11bc8cc868119dd0a16000801b00e213bc150847d1176042c14291b70dce039cac081351c250a16277801b00e2000415087352cf2042c25a818b031a1324541833b04aa0d3437380e72ba20a1401281e108c211aa39ac51727e20ef412e8686854322ec35392730cea0a82399c535227d1b767db8f051ffa240c7af4607add2)) (q (ReplayFast.packedGroup 6 0xb8c20c83511136056c26d827306861a3430b85f90d520fdc228821508061094143822b018a023c94c8449034e2d7c6428c7715d20c3413b9428834f226c26d81a7155a28f456f8ae104f650a20d3c89b09b609fc0d384ef16aa50a45ab41a78bce09fc44d84db0c061d6cb08877f10021ffc0d3874f0eb20944a2391b31df60c4c198873c84e70b8c9b3815b0c2e17e435483f708a200b401481bd0a2e09ca1bccc2b16be15fc57442738d521a3435c848d0881056e30b82e30bf21aa41fb8451151a0b8c30b84970d52056c2fc83f726d611420adc19502b6226a0cac51705c5056eae083430c2e0dac1fb815b2532111c22483a3032a0de44e489c7139609ec1394379883a30ac6548c8506f2319a20ec27b083a30b4643890918d110761398c2918ca320c1bcc3152d5a58e43ea853c84e7164c0f687b70c4906565af8b4d16c22d745ab899d16a609cc18a96391029064e4ce89b713960d944d1415b8c2e0b8c2fc86a907ee1144981825706d61a3cae080c5032a06340c9841d086a137454f84d50cb223249cf948d06f206d40ad856112f60b3405d89c5139226744e389851346266c3a8441d85c64c0c12b861706d61a3c2fc86a907ee114466a86bf083a01c44d189c9133a26dc1b289ca883b230ca12841c8d8b137c314462189be2682198d6ad0662324a171c62105c632ac1f182e318560b8c3628345043a3214654865f10b62722362c2e316bd1886376912c85df0da43bf877b0f3246e417786208b7703ec461844084af012402782571b1a11ca298c45307e2349a285c54704990b8e28582e28a0359ac01c42e38dda4c0c01c427184e21fbc40180c905c657b410a8d3e897717dcac542e38a8217f42c982710fda1fbc171880307d6484a25cc1010c39125619b86c487c70d4436843a79046104c6ed438b896e46d21b7c1fb03fe188204ec54901390c6692a93c906322a2a15ac2770165093614380b283c312c492a93c9052a4d220a0c735099a4e6a098c6ed24e904be1a386d882572afc059d07d00ba0692053d4af283d017602e907c810b104c28c4073856a110202ed12b0e8e3fdc3aa8073224e057c042903501fa029c7ae804901c2005c02e8081224244641f084bf222e11143ba872d0261029e042903500e6449c0af87471fee1d5405384b5097e446402783db00ba517428080d10072148429386e3094a0502053c0b3010a01cc89380a707ca0f841ed85ba814f1d1c7fb8085206a01cc893815f0eaa029c0408f7301a24484215941f0e261c9c3fc8494814f02143a38ff7206a03f40278065223210b405387290eca4b9488040a78e2a1e54ada8059095612e4780408580e6449c3af81851eba0214890842b12aa01cc893815f0e8e3fdc3aa814301ee34ec88c804f07b60174a2e8f012b6a1c4c38e8727025a04ac25a91012ac650542479392810b061c88a81851eba01cc893815f0eaa03bc1f28e1b0102438c134824d115901ce3a38ff709760e2c81a8185030e3d74097815702ba3ebc3fc80730e4a1ca489087070e2a02143a28f00810b3ebc88a8ff70eaa021406995b5111a0f8c212824121c610ec20180a703c201c2097c8bb08fa0e2c81a87471fee12ec0a380430eaa0dbc09781ab2b02516c05280d11e02123c89080310a610e2e3a38ff709760e4c89087471fee03f411287250e3603bc0b184df117602941d38faf07160fbcb764393897614d41c9412f80c21d1c7fb84bb028e0dbc097872d0f0a0294592805a86df061c88a81851eba1d1c7fb84bb09be1d547d780f700e64484077836f0102386c38790e304d20934459476b853e194a3b2c7471fee051409684bf22551d7ead38fae8eab042c83e44b9a242105c88b4495a8f63eba1d3c92302810dbe7d783c107ca0f7c1ec9127222e5bb488c814b06de10b425c83a70f261c6c08d84950e970a7c038474781963d740a881a503561d1c7d78183206a44ac06880e701de3c040a09121085656dc525941f222e100c28c8713091e128438e912702965142065c15101951d1e004903501fe0544a54949b095a449c9d69117031244ac1e68f5d0356029407391211e0210ac20385350d2d06b60d692d2820f041c0c193828e8b01f44914633842622aa2dfc8511e6916e6309925508a249440dc42f782ca257c48586330c7649349b785bf0b720bda194c32b064a0ca44d943e387c6563a3a1c3e90102084cb68473f813605ba39ac52d258d0b4616895d48ca7194c3fc46318c62224a387c04b25dd175e24186750bad1be62238de108791bce1a8807100061a3c46d46e78c2e0dac01c46e186461f2236ec52b01c51b6618995f48b3b1674ac6820924d115ee32f86812c39031e29280c688f311e4286c5250af50c5e18b930b0a1917ce2f98453089e33aa2decdfb19be16f42258b1104ee2dda297c659093e0b2a1d2c32b147909b61d28aa28207040c4cd8ba50b2e2e9a081cba302062e82049c09304d90e96544852f151d001e1d280068d9f03eca0d46c58c061fca358c91516da16f2350c2e71101196e13d8ab28caf2d445aa943116b9117e13f845e8cab0c3c9e180ba88171794205451fa34e147a205c0a312561e8c205410d8d9e1182000c0010219075600081d4895f000425742d180020b42327c0010e1d19260008db2881f000420744c78002131a066c0010199) (q (ReplayFast.packedGroup 6 0x13c024804b089e064c2df40218092013c026843f00422352032c049009e013421f801d040e24dc293891e8043013402780490dd21b7a00fc04f009a012421f86df11a9007623e804d1092019c032804f003e0074024804b00d201ac0108d411bda04940ba819710fe220c43c887310d2164c0b282af03290496010847d0092012c510886680431bac026804f003e00740108049024a07cc387800b0dbe2462092c47d03ea2124033806500d201ac092895d08c107d609281f500ce01a435041f5809a2124027801f003a0084024807103e61b7c4364125809e007c025944109a901360338065035601342398221003e0074ad7816f024902fe375969c809b019c032806900d602fc026887f12ba07d2026c0bf009a007c00e817503eb0884a8f404d80ca01ac23880bf04ae0884224884900ce01340248069110a221c43485e30bfe0c8c122806f0f62217a05fc06500d611c4224884903ea02fc1f1887f110a217c24a885c83eb0194110804d009201a4374828d04d202cc0fa888f11710886424806700ca013c034806b068608840b1822b08e211cc1fb823100e25b2c12b895d05f60a2c11c86e900ba146c086849f0b8a056455f8cdf0a7219fc27f423980ca01a40358471044208c4033884912ba286c12b966500e108c694482208457088403380652c19088623e8220824b212400e82390a2e0492110c0490096065c433421d809e012c8548fe52166211c965420790921d040f4c00314c10786604901a824b04944d841bd8bfe07a20d9d19f14fe463a05fc34f017e25a42e641a78d961ffc1eb41958092013c21f886c832713c48c2418180ce0194034806b1bda148c0c98941128e113c2c981808327350449e4181809e01248c3842d1edd055630096ba81870fcc317863b0a460c5a060c5232431005e9e483e924aa081c34886132c6a0604b5481550102005c21f80c1018621d200bc1812d5205549e494850d22184cb1a83e924aa081c0408467002e4f1ca5b8b270cf20ff41ff84410a5a16ec0178299096106069e48483290a120c24586432792495434886132c6a056c21e93b306ea172445b81b30aca581a0adc6510c864f2492a86132c0e24cc1fb85f7088e114413185b882b30a1c56080b282a709dc4ca411f8ad62e1a08bd11f224a14d489440c584f62672051c6bf016d023e41186f880030004470966b019218fc33f868d011e031408b80a313963294575827f062617f42f38219015e310c3da8d8d08ca11241d188230c4612ec4018c9d0fde23d2057c23f29865ae2051c617000259ac1a988e10d1a023c00282e3022e1a94062867f023e179c1388c75138e0c4c2738153015e30fc051867c82a7031400088e10d1a59ac30b912d011e045c35283530cfe047c2f3827118ea139c1718313000a18fc06487b51b1a11944118e3d09761afc64c859722c9047e30b80012cd60d4c470868d011e0b8c08b86a50cfe032457382710bca04fc56c8d8d104619ca08bc2e300020d4c08f811702a5047e4e5811f1859054e4c28ad7023f1fa40384117811e179c000808f05c659ac00288e10d1a19fc1a9861704a21d5c6118c290d4609c2062c5010001023e6488001019259ac19882e30eae32a463b8c2b190a14840478c411b1a2ba41d189c9062650bc47987b8811f139c29087eb0f96497c3dd87d52cda50ba000c00100e2272400080710c2e064c1b5827280030314000808f0dce30ec5ac8c25138631fc2f28603062a0874110408f818a00040478b611886321c4e5860308a60fc42058aea811f023c06280fb0002185c3548117169e30e44dc860304f6047cae0868f06d6150c241834318360a3c0f083152c3e0bba08fc005186e139c2909123290642ca08bc0c508a6045c08f83f10a0a2d544df860308162b7a08fc4530bca2d5c637961109ce598a08bc257011e031407d8617084a1aa425a95c10d1e0dac2a1848306860a3c14a829703c2047c2c985fd022e2d5c61189c104f60c54177411f88a617944e3865718520c540c0411787e2114c2f28593125a200c40087ef0f3a07b420483a306fa1ea442040c5800231046548c85018a31dc01c84e70fd6148498940c58c2e0dac0d3408f8a320006171815b032a136c01c8287000232a46338c77061a321429096e3233e448c5a086bf06c6458a000c2e306f2056c0ca803901f6023c2fc8617092e1aa405b811f25ca505c35f83a72b160314000953502b2382416040c586a254ac43d93a880030de407d82e3023e505c2fc808f02b61aa430b83f7092e065401c80b725ca4ccc35f83a72b160b4c1438451018a131c20d82cf1bb600041d18117137a271c4e586630461031616980c5037e054c0db88dd04f6403a0a9c9c7139627143418796818b0b3c1fa81bd0002054c11580c5032d047e171815b007202dc35f8617092e0b8c2fc86a907ee11441bc936b032a0a1c0ad803909b603ec04783a708461194ac5848d08aa403c13d841d013613bca29811f0c3a0d443d344ef910218e2246c10b014a252220ec45520e2100471d841b136a26fc29089c086f30654047815b00e20b841988005137a271c4ce89a3137e272c2c9827b09c60b6487d91430c6a454a198c071139109ce002825185c201c401c89c1134626fc4e5852109ce1782047c2e30a2e023a0d3cc2b190a27240b28378811f) (ReplayFast.packedGroup 6 0x164c2cb858b061e0c94101824d03be25c2101c6c70dd5077e1a688c717564ca410189ad135e17d49a841c5838a0a8c093857b1399071613f86c70dca02cc0ef81c506520d0494182152275077e1a189cd065a15ea0e2c6c70dca093411185930b16179c2ff964d2a1a0c3c4e689c709f2224c4b8882d118e05b43cc89c1038a077a19acd31139a26dc2f3827f0d021a6c1a187e90bce09fc340849110061e3cb8389a2851324ec10140c192e2282c2f283ed089e0cd43468611182a0a244ce89d72c22349c40086372486030450243359412282c3008a0d0b26113c2f2861f1012140c50283098a4614ea17dc701102a1a6214dc6e902b1066600b94f0819f067c0cc80e1019d08ee243829b088108564e582d91345017e4e089850a4a1fda02ec2ef05f6017402f8071275219ec9f3405f86de0174b21851727520c2410a85d3138608ec5608a31143227b419a889113ea017a11dc9c3292a0a1c4ce800106d611a417089c913ca0314002911b1df244241a2823b0b8d017602e833906610dbe1a889ce80bb01741b786bf27c50dbe19c836980e2273a02ec33900e20314143805c868b180c4e089a3139626ec35182d907e63484311433580e20c5e00089ce80bb1afc02e42fb85de0bec0388317130a0bec038833504fe1afc28b805d1372169c4e192912412114c858433585f60cc218bc2fb00e22724b2182fb00e226741a482fb00e20bbc28b89c3062e20ec3cc837f13710c6e1ea93d6862f00344e042fb8d8e1bac9f342ef8582319a167c4030a310b0628c8403003d0abe37580b2852b0ce46a8403d851e00f46c0428f8a4a2982132d667095a0992145c03914c10a1632f84e70a4e4aba126c27f049909e60388a6284e726a416c8a1482f340740bc8f8a843f169488e919704f6040a10dd657181e055200ac5e508a65844400924304f6180c1f8805f2526144410d821f08fe120400a4263884a148c4024253a10e421429a9088839713846b540e398c636442908d7a803f038c00f89bd00e22a0419a82e100e231840d280b7269a0c9c528412f8cb6093200fc0e3137a04bc00f8293067231843758c5f0eae196c143827104c61a3c36a8005060e54ac437887b039609cca2d825284e759fc1d2907684e3174c36b920484c7196c63082632cfe0cac58d8a3b00020dac58587c71629098e14481a4803f307c097951918c2317c3758165037a007c0d281712c4d06f622786ff0a464a82097cc61016e31b2071cc350bf21b1c2ff8c610dd631a40de950f0caa317c292891b107a20fc28186f5025e031c07196ff0a7642e465e8b670892575c0d2412f931604bc4ea41bd84c631a434086c70dd631842f3827f0166169c20a920918be14940de84490e19098e4c580711475069e2ff81a684af0fc422987a084a74e4444042518a72093200bc3b5002d091613d80b284871fac99891ae803b00742dd423f803a1d0a11cc01d0de5080e00e820284630074142422b803a1e32110c01d0eed087600e8abc840f00744f041f5803a15a20f9c01d071907b600e85dc83d300742d5400f803a003a0ecc01d11b5074e00e87aa83630074ac04195803a234a0c9c01d11a1060600e88ce82b700744664125803a2302057c01d07f1020600e8484805f0074017406b803a0202034c6a90d1e150c28d406794d2019c52d806914ba138c23b868500ca29ac530806b14ae0e0c2298a632c8a1f6429e406b94c201ac534806714b601a452e84e3000a019453586a907ee17e48fa8a3704fe02bc2c595ff04a6069483b40af8bf2208440e88170f32490c47f8a450b9a29544b893bb14bd01ae534806714b601a452e84e30cc601aa034ca6900ce296c33196ad00d201ae5329585146d01a634783b52cea005c6ed931102b6470a033ca6900ca29ac33a8a6100ce297424185d507460ed453285fd0b2607b43f78803247a28da033c06514d6297c282851714ad01963568a6b0d3e218443286172a022994534804f8cbe178c357882b0f1e20b43cc87f10a8217f42c988951b3e1a0caf69623009e0dbc30f814d07d647643cd8703048606c40ec404f8bfa164c0e994f70c3d013600f86ec80430d145a8401f803e10641a1835106a6184434680011562008456d804d0efe0da2026c75b16a1008618a832b15e5007e00f802100020134b3581e91896315c60e84e715b60c542fe827f043202bcac28c330cc6145c624404d8042000400f85fd18ae2d4460e8adb0b260d1418d404b821622ec2d64049a0f2100483a40218002314a00fc01d00e203ec1a8875706720a4c3798307240a0004a258005003e0a1c0108ada803f0a1c5bc8b8316e22ac400f402184f2312c626942b18ad007e2739122803b01ac0258049009e019c424804d003a10fc0108065003e141c23e81e9012a087418a818111ee28844364065803a0194024804f009a10fc49b8207003a0124027804d087e243c23e884680cb0124027804d087e019448f8049009e013421f801d040e01a400e812480d300746a940658326259c424801d03d201940344193a46620dc92181932db625020c9c53300d30074424806700d607a428380688043007442481e911d60084024804f009a10fc00e8193121e113c23e8daa83270124027804d087e064c29085271225064e00e8005024b0124027804d087e11f410e4069809a))))) (q (q (q (ReplayFast.packedGroup 6 0x11c03f83db07ca456c8b09169088a1dd4396812d028a0b9c89d4047808e4262009d099002612a41f0804782ae1422009d0990012400c8b3916909aa0dccaae870b22c20e4c821400980124262007c43f189d00268b4805922c2011c004842b0a9a3d92004c047275a3a0c0238009208603fc007916700b245841e891690a6a004c25a81891eca035ca0f87130f061f04a4d87e52a5212b4247915909e604140a6915b22760ac42a24047801e459c02c916107a245a429a8fc3008e020c7b2842b010e060c821897d0d2e100c9f84083808e3f0ca588082810f011c7e181510342039c041c97d0471011e0078013096a459c02c916107a245a429a8fc3020e410c07c943d2c2a123c0238f11083e571c0438970808f003c00984b522ce01648b083d122d214d47e18107208603e4a1e9615091e052c01980db0106570c20195c722b6011c0438231227606fc0ef838921a251648b54087a2d201648b0915b084e062421f89ba8107041c821808700263f0c07c87090e0a1cbc041818b02ce45548db8ca68107003c8b3805922c20f4400984b522d214d47e1814b0f8213dc08390430e3a5894118837680b3004c007916701de022482180b51ce604dca4d8fc300c6052c07c8c61014e046c38e805901063c42060c3df022902d60528013091e0224821800f22ce3f0c0bb814b01f202d408d89c30e3a030206ac43522b501668b4818900b10306044904302a245a497c892303123c4402cc0591ec902d6491897c811303bc0e34013a7de1cec821800f22ce45a40c48f652a6a3f0c009916101de018c04480a7999e25f2044cfc301f2459c0a5808902361c6439781f080c70fbcb0a405981121c4c39895b50a4605a2009c5350071003e0a880f500b2003c09b92f8801f01641f287c3020e410c07a84cd099612d40a89169027206240c58f6522aa07fc00794a91f85003e7b2808901de0f948ad8113001e02cc12580d5016a004c38983c90e3a45ac115823f041a44ec038948b21a1003e8ad820f001e384471180c12a5a45ac87592e108b1004e0198f65011207ac02392d3014e1c4c00986fd029244ec109820f040a45ac09181db21d50166083904301ea132c8ad84b522d245841e28063031204dc7b280d700b236fc053871122b20db438394a928fe12847e18f1113fe0e62031d16901ea132c8ad9161084e0f140838047099a12d40a88e83258e05049d6810901f63f0c019813d130202cc06e81ad22b212ac3ba81a9227604940a48062835b0f842378508827b45a48aa91b7060e26ac6e595bb087d03d60a8813d27361cec82181f71e22021c07f8fc312fa03d48b481891eca034c0d641ffa2d2109421683b722b506b64e189bf0a4e14840d641f781ce05440d541f182d2270c29089be824b44ec0f881fb03fe07dc0ef90eb222245ac868812522b108e608390428463504c03b91e083bf44ec0fb81df21a1085e1b080b2841302bcb2541dfa27607c40ff90eb16fa45aa0dfcfc3006a06fc89d92e1058e07dca458845270106be1ed9564832b0f1c1e6915b06e64562092c86b06fa082474180ed001e459c0ca8fc32c2a049489d815d0c66456c2bc852d200612f43b582de832b003c8b380ed0412055c07f810118d60654801904329f6456c8b0825b097a36fc7b2412585a6008c015821d2b19037e092807d01bd05fe0d28354824b0e5c2fb930d0cf2549409283e708ce01aa092c3970bee05fca58930d01be0f7421f40df872e19e425d40c184120492016c02d04f9029e21680a68147189c146406d8076298201fc48309ae137427d83b8807700ecb358b58807732444e1803b007e287411c8c24807f270c038803b007e01343478c25047217141a88c95090608c463f85e318c2058c036403f84aa309201dc9c3007600fc3b88799113600046279215085d00fe10b8c7e8077325417189c30bc60c8c47689c3064601c434786a912fe150c6308669189e1de463f4015880614744dd81df08060c4c0d78469138600541c189bd035e26ec0ef80a30626270c2018469002a152c06089c3002a165c30086610aa206fcb0188030f1e2024281898906fa00ec33a868f0bae120c97680df09ae347c9d6803f2cf500ee26f84a50c5214dc1698523058e09ca00ac9c3007614144e185230bca095c426884f140e3a844b8966b133a14c400a42579386180412b87db0612270a01dc4032cea270c1f6860118be284433a85f50f421f6c40e880b12e228142eb966b133a4854400879d00760df4b33855f0dee162c06f82730d8906be18989bb07da18040ef89c3035e28943d087db061228520d7c601035e1e6419441af93861f3429f885910aa17944b883350ffe0d14b35899d142a06bc2918014868b28343f58a14866b1804194c92b132d0c4e1898a33064b069c4cb4313814635444dd89c3062626ec4e196030ffe469437d89ce8627254c51340a38d7e077c2018469168e028c4e1423d82c60172101c52113e5077e22689ba838b14944e041a79396179c13f8681038a069c34d8349066a26720e2c597038a08f41878313040647540ef89da847b165c4e281c50b161a042f3827f0bfe48840df81df024e489c41d8753047a08644db41df838a164c2cb858b0d0209fc36381df138a271c14a922126360854ac6851f100e0d0c4b8899d0b3a5a9c2c241df838a) (ReplayFast.packedGroup 6 0x172082c0a50db503fe0e786ce81fb04041fa820b059503e64538f53048e3d6a016c02d06f503de2ed8229044e07d207ac20504020b22076c20f1219039602c89c881bb069c4e440db867e002201bc127139d00d615c89ce806700c401980371d9e165420f80db006600d401b8fa100623b3c2ca8951082e156c1dd40db806200cc01b8ecf01ea165201bc031006a036c77880370586002444c832b138500de01a803101b63bc401b8f1901ca2cec39c876f1925036e06e80e501b600d401b80ed21aa03d620f95d481db03ec074910705860adc9b595d500120c2c982876281cb00d401b80dd057a4354256889a81b7037401a80371926014c63080db095a435206dc0db058655242d440db806200d40598ef101b63c1206ec9c300e2298206dc2c306c6002206bc6530e96375a06ac01904fe010a069cb1319e1034641488af195103368a28733228d02e605c8d2d0a42348a05cc5270a4635a205ac0dd01b23c72053d58d014d025604a898f0a2e285c4e18a150cbe4d7441687990be2031450c8a13131e09fc0aa80b513e5025604a80c5139d025605c85170dda04c404a40b98a2e273406289cf01a203344e189850be20c8405c89bf0a42034c9f084e72dc220ba069c9bf138615f44fe40b992e2086419085f12cd6267406980b913f9034eb35899d27c220b41d489ba81a30334062898713c6274c4ef89c30a4617c432f889f0c1e59f2066c0c5062e25c2062c0c5138627044e585250bd62722062c517145e145c0d3899881831a2423d914b104a1ad42d885b32689005e1da801709a902d6000897081530a1c09540a78b12532c2c140a1819a0a1a04ec03b14c1025614380b3133a03140a9408fa1d244241248f60811343b488982491ecd021e12c811e80cb000403240858caa0a8a041c179211d011e02385908027190c009407f81360272033c00100cd01ae29282f6807700ec01c40638d5608ea030c0950e19016e05781ec80b300544dc4047808e0c8c18f8b3e808f2bf419b8ce4808729c454740199472059451f40138c96120c15f4009a132010c0048f6501a63c4406b8ccf22c10026a5880430032002480180131f863c4406d9161124e06940c2904312fa375c24780852c29010e00c916700b2010c02d91608087010c7b280590032459c004900300263f0c07b8143008e01848ad8927044a426439287290e5a03bc031846b0e361e146eb86531e2201ac27a829f0e920b6c03891e1227501860218f650032459c004900300263f0c1e3886322d1011e0218f650032459c004900300263f0c212804700c216848ad4061884a010c7b2801922ce002480180131f8603dc1ec8927044a1ca438a95b512463c42023c0590032459c0098fc30012400c27284e9008e375a021c0590032459c8b4853522c2010c1e083c701aa1f82021c01922ce01648b4853522c2039484c8009124e400c0098fc3028600cc021807f091e58541ef8413018201843f095c706da1bbc21292e322b501fe00c916700b245a429a916100fe10c484c8009124e020c2128435086e456c26a8087075a12ac2b391590826023a043c0190012249c8b3900300263f0c07b85ae8107004c7e1800920061564a1d904312fa375a03fc01922ce01648b4853522c2039484c8009124e400c0098fc301ee050c0198043044a1c94394871b00d649ec03091592c2a51b43a5811a80c30f7c030406b8032459c004900300263f0c07b814309d2011c08d406183d6077c0ae806a80b300640048927138600648b380092006004c7e180f7008e47f44e180470032459c004900300263f0c07b8920808f00648b380092006004c7e180f7028601841e883cd07aa06548b0915922d60434115913b025a1cac39287690e36011c9708d3909da0b72023c41328c90066004900300263f0c07b814300b20064821807f2132011c08d8c0d12f9011e8b48009200642640af80131f861c6439180470ff101fe004900322d201640098fc32132057c03f8071008e375a03fc15f0012400c8b4805900263f0c14f8653008f12d425f915b07b6141a00cd16900b2011c8b080131f86002480180192132057c0c28f6501ae34ec8ad83db00fe01c414f80a10ca501fe0098fc30012400c0239161003245a484c81851eca035c69d915b07b6057c6ec4019a13256ec8b48059008e4584004900300263f0c07b81431eca035c69d842b22b642640af85ed2ce23c449cb80ed2b6a06bc389871109421c743839159023a02a41e58407053e22c400c4059891e011c004900300263f0c02c83e107b6456c03f946b0ff101fe8ac91610012400c3948795088a45a202cc48f2aca4262023cf732131004e84c80592132011c009904301a203847b2807f22ce002480180fd22d2249c215888b044901fe023807928f5011e6fc90988027040484c80132952459c023803900b714d48b44047a1320404a548009124e42640ab81a301c23d94a2d84ad22b2340c788800920060404a549167028e123c03f9168802742640d2909900b6004c023945b0aae3c4424780092006459c0a39159096a06148b48f6500b201fe069853508560e7a02dc01322b2011c8b383cd0012400c0a384b5208603f4112872d0f0a016c023916722d2426429a8058808f12940234059814a4582023c01322b212d484c81570012400ca2d904301fa)) (q (ReplayFast.packedGroup 6 0x5408680ba802b005402c94b100e2069435390b906e20d740d3861b081e1ed404841a78342093401e410d802a49d408641a38d4e12e209bc05902ca04dc81f419b83a60aca084c68108f6139c28640dd830e0ef202cc98502120bbc02c80dd139d01664e4851712e2000402c410992e2068c0cd89c3138226ec0008109139d068e0cd89c11386472c4e4419b9382270c65485e7064a09fc519821b03350686375815882970a1c0a5419b94d200044fe414988ba568c220413390e2072c62f4129834a0b843758720824704a40a48123058a0d8c0794123889e112c62040c785d217cc09980c7024505ce0b980150a8d06560ab955128b62ce20bdc6bf05da14d4886416b86560c54581415f8b1a16020a6ca53002a2a9a086c28702e602ca072c381036d029e08082970046087407e83f5282e4ccc8c5405f853e10e48f58554806f0a1c2a382ae806b053452940218042307200ac17b006a000414f8071137600d40bd803b002a0b6414f807105c2029c02f91af0a4e205c9218037006a05ec01d829f00e20b6417080a700be46bc40f85031016284a053c03b2cd6029c29189c0814f267421289c9089e09ec89e947521f9017e0bd829f00e226fa01bc3f32cae08f4a8d4015806e0a7c0bd8071032a277400a89bf235e207c281805f1016274a02fc17b000200d200ac037053e05ec03889dd032a00d400a800113a50056b358b4d00e2109400a851713b2472c4ea4037853e05ec0388037138501760e89617014d00de01b805d02f600d4b56831105b20a44352829f00e219941b2899d2cd600144df868508ee1adc17d4037806e017614f833102f500de01a817b00020c44332829105b20a7c0bd8071006a0d944ce966b137e46bc40b875d055620543d984e70d0a043401b847b02bd00de22d84c2806b0a7c0bd8071138606840e2829f02f601c40d089c30d0200d4b838815234a00dc1758b35133a1bec10a866509824a1c02e805f137500de01b81c527b100d60d0819b053e05ec03881a1006a1814306899d00ba070402fc1e9138d017614f817b00e226dc14f817b00e20684306899d0c16270c4e089bf1376090c13a89b8806b0a7c0bd8071138606840d3803509ce26fa01ac29f02f601c40d089c3034e5ab42c580e5006a30a42c989dc806b05ac0bd805d05de0a7c03881a11386069c26f81a30746162c4e186811382271c292858f0ade27140eb930d0b6e26e44ce803500bd069e34091ad102a27048d2891a834701c410a82e1138607140d3416b85de05ec02e816b053e01c410a82e11386068434089f50d9220e43c791ad09be068c14f817b00e227d402e821505c2069e26a81832111068e33a920b25da145ca9491f10876094a072c29f02f601c410a81a10d021a9c9e4869113ea1b2441c878f235a1a6426f80e500ba0bbc33a84830882134c1d9820681cb4f2414f817b00e2275428b80e483430a7c1b4817a832b0a7c0bd807113850626273808682f725c414f82e1034a0b6419396d882f31bac004415f82f212dc1708971034a0c9c9a6838a802b057c00a894281770cec05d800882f301c44e04169850e09120b3c31506562bfa0afc01513d5057656b94d517562ab20a6c347149d04d6596846d165d001e3458006823f42e405b8a3481b70a8c06d40978d661ad4316862f0b6a08bc17a4085869601c445d810b003a057404280010dd5021621f83b5069601c445d810b003a02141c29303012e04d40ac819f1252053204bc24100965a041fb85d10bb6042c45d970b27e25abc05980d1243e477c19f9221012e057c3a6919523363dc408f900c82bf18f429a8d29188105761c2801700e2499422185fb0c2e1bac09a819f029b520c37580b30096042cb40835703ce24c4068950f0a6a0a6c2a391c10a7104d6a4180b30096042c0c3968103ce24c406885cb0c7a2d7a00ec43f076203ec26781350a8a13440c1801d0362074c0a6408582ba0e141fb929908861bac2e98009046602120aec38502a7147428c867709064e120a6c4430ba64baa0a5c087016503e60338a58811303e404441499376013462a4143809a2dda039c0fb00e5025628e80950a35049638682f3054a14d409241418cf6058c1a8834300e22eac07d9305050e0564059850b0d0214e466f86b10a4a19b2016c1a500e200b49f381872d3900b60d2867b00590416819910d02f63bf2016c1a500e20a4c085952b01fe06940389205052604149d485db1276155ca958289027a064c2e2810b0d7609941c8918b005a15dc025413d90f614641c782088273173c907413782ca1afc82a412d8016136a095c1b508a1049e6f896530f95049602b84572045048e1ac89c2823f07f401880d9049e223208ed1d5039d046e881902f02f63bda08acc930cd60f0a089c2671b9e322c2918c5a821b149c101407f8c3601fa084c6812d5a11e2078d363104e144a006cc9b191a003465080f100ce31442278b5b0c062b9494588090a0614ec2918c8081e3298c0068ca1193a000460a966b18a21a34639800509ce149c64e8c990b4a164c8ce400d991a271408491a514c601c40068343068e0d246138b5b2a1a5904640833902c614940788c9e801b00346404109904a534464f87d519021494063894b184e30f457282790d8e0ce428b8c8d190214941d7832b17565bfc5ad4107891e) (q (ReplayFast.packedGroup 6 0xd400c8015006242e40b880fb0d4e1494294825100ea42c40638eed24ca03240cd881a80eb22840058c84806300d400a80610dd61b0c00c84a7157603ec03a85172abe0284386803108d247b416181a3095a159430d86130b4a068401b82510a4a20a2050c517012301645718c3b18fe324422f8c2480631bac85c8517091e005407d870d1dda11a49488031055e036403b84b525da120c0bb839b196a37840cc8d0b0b8250340288607074242ec85a9323063501de4d3827f01c501d603086eb11361464386841300ea01dc85c96eb04b901de03a8ca900c21bac44d8035002a1c3428c84130d86006407d91ed0586514c2b29607264501d644d803500c21bac361801902e2058c03a80770202068caa883010c360d0c0d08251122204ba03bc6eb11361c3428c84132dd60b0203ac6eb11361c3428c8413059e4aa4a2996eb003d018601a801902e2027400086bf225a01d4386846908264aa428b945300c25bac0974075806a00640b886bf225a0c14030c28716be0ad457440578a46050a01ac01902e200d4030809d000201dc02b82870b4e1e2c6d486192cd6141c00c80590d76068c1b3405780ee016400c817100c2000404e803500ae06dc35d81012882068c36b8049060211a428b955080af01dc02c801902e20184000809d006a129c55d801501f61a9c02b85f90a2e01d404880050132186430e864103461a341b38413014d026629c8547010e1f1c558409180b20274b35804d0a72151c8e5865a80eb018400c817100ea59ac524407580be018404e84db1af2424a02bc07700b200640b880610002027401a809100be015c05c80990c3201d40ba8101122d026623485bd0ae9015e000846900b259ac02b85bd2b4e0b5a048c059003205c4030800108d201dc04e80912cd601342de85390a4642b2048c059003205c4030800108d2027403b8035000a1d8430c807502ea04041b3407780b200640b880610002027401a801501f64c1423486c12b4e1c3203ac3530131018600c8059002a1bac84c805f23aa05c40b3816b062a0cac0ae800c806b129c00a8e4d011a4bf4a06821c80330064143803500ea186403080e90105018600c803500b201d404e80610f16169c00a80fb0d4e51ec03b8517057e19340769597024901de01a8059003201843c5947b00ea02746bb812480eb005407d80590dd64c14aea82d480c3005402c87e71c225b9201ac019006a1e2c00a80fb00b2027444d8c930dd6145c05e947b0d8612b416182bb216a15948468693117a42ea01ac01900b200d435f8139082a145c05e4035803200d43c582870d7e51ec361870d03f21034948403580321e2c14386a70dd651ec361870d2522103428b8261014255440cb8608803300641578019016600d400a80fb00b21a9c35f859f055a0184002868f08ba5102030c09d199e012201ac03500bf4f7c02c4035803241c400c86bf0165006600c8059006a4f7c0f08165190900d66158019806a09fc00c805f14720164482902680bf09fc813805f00ea2b8202fc27f15c6409c13d8091169a589c1af86bb203a01dc1a98b02803309ec13f80350d4e2b8c00c840f00be02445a6861b0c322bcc36e8b0280bf005402c80eb23a61a9c207844904fe03ec0b285390c36186430a948917322c345988b2b072a14ac1a3813f02be2b9200cc03500b209fc00c8ae304f652c402f86bb00c202445a6807716060004b358af30d2a2bda03bc6a70dba2bcc30d8083092e191a030c05904fe0c540b2857500c214e202fd0b104fe09ec02f8b4d15f6113c2298af30f6a2bc202fc27f00b20594128805f00c3113c2298b0d0f6a2c1201ac03500b2018416a80ab204e0594570403580c200d402c807705aa02ae00a8059241e0b0c83140778122005402c8afd15f609ec5a6920f05aa0aec23183530e2e2c0a030c07715ae00d403b8277169a1bac02c806112f5024657c827f19b101de02c897b006a1bac03a80610a7101d6483805880c359ac1a98a7480bf2ca413f8d80806b00d402c80d5181100d602c80d51dae406c11a8059062a28e200ac05900e2069400a805f006a01840f7833b203603542cf4061806a017c03086eb24ce0b8403a406180b201c40d2807721720534147838a806b0a1c02c8071034a4a0c03086eb211a00d485c406180b2017c00a8071034a499c19d85630991017e02c807102e2017c04880610efa0a1a030c09100be0164038809d295a05c40d280ab044618645f3834f24c64874135868f0d1a0c3c35e81e5150e17342188060815705cc04886bf00be0164038809d002a06940db8a232a4647c428b89330091024602f805900e205c403bd275021a142a02fc05900e204a201ac6eb00b201c40d2838b051e566a00ac0150dd6016402f8071011a05bcaaf80150d4e027401a864f0da61ae4172403580b2017c97e807700e252b4a0a8035039a2fbc88394b1034a0bfc11181b90aaa158c0e18b4280bf0b8400a805f0dd5020e35380b1015617e42a4405f80be00d4933807580b201c40d28563070241ba02fc03500b201c40d286a7050e49f4aea92ff2dca17e41fd8549042201fc2e6861524420dc45338599216d00d602c8071034a1a9c0f7833b02e201d480d80d5055a0a1c97f96e505a20094107825f0c32017c01a8082802b016403881a5002a32a408f8c92802b) (ReplayFast.packedGroup 6 0x4c19c8293003600649f393a9061614640c981070b8a1b549fe401980361464010801d002a004c02c833902820d6c0098015067201640108141003a007c4fb801d00321bac85c401f8026005419c805900420504a4e8303003a006c14986a70a86287c14a8677003e03fc2e1893901da03d40494021803a005405f8012803b005400980590672006c58080190526146493185d7050e027400e800108d200840db95a70091008600d84690032021c29c85bd0a4242b200ec01500260ce400e8059003608a493182871602006449c80e4803b004c00a83390d4e481400e802104e21aec04d40218026005419c920506a2527400d80190526475400f95a7013a03fc04f870c803f00540098339110219bc105811c803b004c00a833906a2527400d8519052603ec040816f053a04041fa80fd0239006e00a8013067203ec35385f9260a007c138801d0036026c90286d50c89006e00e8013002a0ce402c801f24c60a1c28b8019044e08a443d801b004206dc0809453127200bc00092a9027900860098227002a0ce428b801d10f60c0c00f80fb25fa107c03c84190975006e00e8163002a03ec0098339003e0274931801b0bf2145c17780870a72049c2a3401d8036005400983390a2e007c26d9263050e027400c93a9003a0d4466783810091007e00a967300250076143801b0026005419c851705de006402c859f05e6021c2708cde8037005400985f90672145c07d930505261a9c50f85c502b6043c00d949d0e7e21ec138829480370054009829301f60ce40ad81d90282016200cc01500260ce401680588027007c00d8019002600740d2968100621a3c0c5801501f61a9c35f85172cf21274a0782ca803f006400e801300361b5c01a8059034a5a040188001013a061c0c5801f02165c2c45d86bf0d76054ca3d81228037006400980311176069400e818b00021a3c9b384892cf2145cb35810b03ce5a040c6801f2e1602cc2de8930802700741ab86eb00b200640d2801d031a062c018801f02165c2c35396810042135400d803702ae004cb51804b01a2044c3da80850121006e00c81a5003a063400f88bb27e2574401a87b5004e006a01bc021003201640d2801d2d020634375805102165c2c1578187031600c425a801f016a35f42ef83bd0d9a1a1c0a283d10a6a07ec649805300660152010c0590032069400e80150dd606340c38031003e22ec07d86a728fe51ec1de81130336499200ec021003a00c400c81a5000259ac8db803f004e129c067402180420064085970b055d008600e8031003e016400c810b2e16069401080012d2e005c66f8ac10a72149401b819f1576078c0448b4d050601aa01bc019050600da010c01d006200640d28015004252c4070818503564b949748157281e0b2c35f8044804300c4010804d236e044a026c019034a00740cf84a7007d008600c81a5003a067c2538021007f0074018801911761bac3478419091200fcb3c40218032042cb8596810f890076018801f0032042cb8588bb034a005435381510306032c00e81b105ce00848db82af008a065428b811322ea13148cc404582c20162010c0590032042c45d8151036200c40d2801f0d4e032c00a801d03065c2c375809d2cd610640f380450042013402b853905f2148c5a681bd00be04da02bc0f31a7a10ac44e404d8062016400c81a50dd659ac085801f0d4e032c45d8015003a011401093870b8610640f3804b0d1e02740a881b103065c2c07d8195002601cc32485170ac251ec0268105022e148c09a81030be60cac047404d803e0064085970b0a7216f42918263043e017a022c0590032069401886eb270e170cb35810b0832079c025868f013a22ec0a881b1003e1a9c0658015003a060cb8580fb008a065400980730c92145c08d85610b7a12b41df871e808b0164085970b034a10847d487d300ae14e201bc059034a52c407081851bf2108201ac0e7010500c60188019117651dc085970b034a005401a86eb006e011402f8ca9009a18641a98c1508325a7c32681ab02ae1afc36d404d8032069401c810b2e1601340bd876d010d013600c81a50072007c085970b2326062488e4045806200d4375803700b200640d28039003e042cb85804d089e447404c801f00b20064085970b034a18641a98e0308325a7ca5881850356055c17e403780b200640d2803901720134291852718dd00d60188019117651dc0d28039003e042cb85803526ce44b4025968101a202e404c80b2806b00c400c88bb28ee069401c801f0ece46648cf80c70a2e0c3409984990dba13aa018c0590032069401c801f02165c2c45d80150d4e000415786eb00ee00c4064861b24ca0e143da8e35006a176c28c80ad0242060201ad2652d2e104406e40318dd600dc0d082510212021a00fc01902165c2c45d81a505522a747b980a50806000415786eb0a2e104c44d803100ee467c9a3801f061900c600a80fb055222ec54e841301de4b941fb85f902161f0c0528f730d4e005ca0784d509760b34219812b039d006600c8031080a00d4050889a806b01843758031006a42e4022812d195a1494642404580c21bac02c8035003200c4ad390b90d8605c42538abb0d4e123c28b807502b2029c29185211dda3e6406980d700fe03247f481910089029e02c85151dd901d603086eb00b2)))) (q (q (ReplayFast.packedGroup 6 0x113c55b806e80230004018801100ba2962008c5e3089e148c49f4007800a2674024800500ae0114000869500aa01dc0294005803e0174003807f0009001e003828a800b0004301805314d2296432f844f04f60012003c001016e01b2002c0310f0d00060028a67000e59ac5af800514ce001c008830f0002321401f805f1856324462a80c30a4606ec94d80828023007c042803e800f008c633800514ce32a40038071002228c4038803f0906021c6428825234a5c444e18c850a4a4a1c651819918a9001e00389c8802332a43408cac800f0014003802909fa13ec64880251946006c00880348037321401f831900360c8c00e80211a8500960128cac800f001400380298cba328c01f80311952321401f93e1104a4694656860512363242003c0051392120c6488c85007e32b4197800729e2008200dc03f278a006a010cc85007e044469b8021198100966488c85007e149494388370dc248ac3789371004900761f985230646059400e936e804b338c0088c1a8037321411b803e800b299c01f8039001a00a41a88005190a000403c8031005600dc01286b5104a497c00d816304421714642803f1346282c21489fa804b00fc01293bc806f008c501402b807e00c41a880050002321401180710b8a00ac6a58d1509462c62015c475190a00fc11081630a1e4934417938f004a255a014c039190a038c01f802b146235ec03880310bde00a42f4866726e20e744128ce724be37c41e981a0805700e464280e3007e31dc01880c08053008c6b18d0f002236ba012c0112755008e247804c803714446b683f31a450046986803d004600ac00885d10bb2074410681cd173a00dc2fb80790052004c24980710e7e05fa008c01103a24c341068023039a00941cb86790bee12ec2e083e702310046986802b007a008c33c96172996074410681cd00520e1c01b83970806123c01f8567008e32a43b380591d76463c8c083ab002215c42208013093601c40d99507217100462018397008e4c3433c961729961d9c8c78567091e46041d586851fae07441068b9d0b16006c00882a11e4a137c009817d134100ae1fb802303a24c3410680df0c2600aa01bc05b261a074410680430b5a184c1fb8023005700fc0ea86ab0d5200ac01b405b807a008c0e8930d041a0e5c33c8403091e585ca658079008616b42b3804700b2463c8c083ab2a6a1a740d940478d1a184400d404383a24c341068023054d00ae199831d06422b3a011c00d0d5600f498685f70086168c011857723ee15cc2e2819308a1008e021803d195207440e4930d0b160e5c2fb8679007e011c02d802b00460484a1695e70439016e01f86790bee07441cb930d0b1600f40e48ca90086011c14986ab015e03dc0f98451061618442b8808d02da1714104826d093e004c297822b11b9011e355830f003e011c05780f708a2184430a815904a2369c040404780c650b433f8620808700f498680df00f2012c00f90b8807b0744986820d072e17dc33c803d00860a4c0e4865d01be16b46e28cdb17ee0f9ca1680f703e60b0c104808d0615010e01e848303a24c3410683970cf2010c259855d008e1a442d683dd09a9011e1cb84830cf2010c259855d0d564c3499380630882136403e8299097615cc02d40438d56120c0e8930d041a19e46e2869126a6110201ec04700ca00f401bc03702f100f698681d10cf20e5c023803d00c2371201ec483096600f4354868f029100f637589c9066205c4021803d20a9011e04a81d1261a08341cb86790b5a2fdc15b82c300d2011c0bc4095812a074424186910c56011c0308178812b1aa4049c059003101de347807700e102461f3870c811f4c8c08a405d800a0d4402e403d807a2a8a044c0f72409021e01893e0810b00c4004400780621494003813b106e3622041c7d1106208b203fc0051ae900c6196962a804305946ce801da422025a006c01f0031001e92186f104590016347828b000a001c0068083003e467a006c07f00a602140434007803a01fc34784e7139600c419b8021104a497c64384e72db6315c0008552800b1a3c0028a67003a1a3c26d800509be01fc346867f0002020c01f80071906321c6268631050a15b42c5800d1871001e2f8800718ae314c31893090b16163c619800da61a0032003c47b000e541432f8ca4810f25c40788a68810b01fc2908a5f010701fc000859a8103007c0a5407f8d1e009c00f8075049a31da03cc0b91b0224946b840778b8a120c026401380260252034c01300d101d6009813080e7004c64a406b80262872032c0130b0d011e009804680c3004ca80405f8026153a02ec013029d016600986e880af004c5c8405580262e2a029c01314d50136009851a8093004c5cd404580262dea01fc013195500de009833c806b004c28e4031802632ba017c013068100b60a381dc804f2b8c00ec01d15c2004c577852515da009c56f802d15ba2bac32f802f15b6492437d8ad9106e1bc453780c4805f004c2418aed03322b9c943883724561bc456c937101be2b92016c01315de1494576880d0d022baa013c01315de2bb45708da715d500760098aed15d2019400e4021a7f64f84575401d95b60084120801c80432b8434a962c803b007400fc0130dd9007657481691559006e33c805c8033004c06d401580261ba40544013802a) (ReplayFast.packedGroup 4 0x42c3b7970b16d602cc01289730502022c016913e801f003400481870dd619c4b40810b019a5c2c10b400d834a0026008800d00e20a4c0039561001a01c4002801b006a1bac0148003000e00bc14980fb0d5600240ce88a3001e51f46d4802680130014375806b0012002c44d865d0906063c26a80050dd601ac00480fb0036324c44d8007005e482c25991ed148638e4991400f831e151436f800e8053004400680050dd642e40068071000a006c01a8015005e543414995610dd6013401580fb0ece1974005802925da16948f6808e805f0f3c30d8496802b0014375801504a2068428585250bd500ae25084130e1900a625d85f70aca4c746e28090804f02cc1738462804b000405983610ff9008e04e8c250002324c03986eb0066008c4d5896518fe325c01c83230e6e209492f869f12c6313c46f861b03d2013c647402386461cdc41291cd24be0bc42bd8d86804300bc051826f11ad007e00f80b6803b1bac36f8ab10165006e0038011003e0d3400c4011800200440028a6d00a600c42f185ff14d213e41478a5e8023295401380110002014c0188a6127f617c413f882d0f32055407c401185d6024a003c027000e0002002c00500ce0002002c0750009001e00f824c800b0014003801100762912008c001000a00445b980310c02)) (q (ReplayFast.packedGroup 2 0x61c0778293001e03dc0449681014a042cacb8015004209a2007c0ef00820f3c00a40038006002e049800d00e259040034003801a01c407d8009030a024c355829300062ea4a8e82b3095e002c5d5801c8007002404985570dd600340c28051030e060c038800f1136324c0198003091e12d432e804b2d02) (q (ReplayFast.packedGroup 1 0x6140c38183000603bc0389481014a5a0445d81ab153a005c46b807b04d2001a007c6eb0032000c0049467001a01c40268035082650b401c800b030a) (ReplayFast.packedGroup 0 0x980010006001400f80228007003c00680090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31571 : (runProg 6 (evenMask 217) (s31571,get4 s31571 0) p31571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h27 h32 h46 h64 h78 h86 h91 h96 h109 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31571 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,Z7255,(R u1 Z4 1)⟩,⟨(R u68 Z999 68),(R Z4858 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1919 u109 109),(R (R Z5393 u109 109) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2809 53),Z6150,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4110 u15 15) u124 124),(R Z7435 u16 16),(R u68 Z174 68)⟩,⟨(R u32 Z1200 32),(R Z5020 u15 15),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2102 57),(R (R (R Z5482 u27 27) u91 91) u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3000 57),Z6562,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4486 u112 112),(R Z7642 u64 64),(R u65 Z418 65)⟩,⟨Z1485,(R Z5113 u86 86),Z1485,Z1485⟩,⟨(R Z2290 u112 112),(R Z5691 u112 112),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3357,(R Z6828 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4750 u15 15) u78 78),(R (R Z7816 u64 64) u111 111),(R (R Z676 u16 16) u46 46)⟩,⟨Z1726,(R Z5274 u124 124),Z1726,Z1726⟩,⟨Z2660,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2660,Z2660⟩,⟨Z3619,Z7057,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R Z7302 u16 16),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),(R Z4889 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u110 Z1970 110),(R (R Z5422 u27 27) u91 91),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R Z2881 u64 64),Z6272,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z242,(R (R Z4174 u86 86) u120 120),(R Z7462 u16 16),Z242⟩,⟨Z1299,(R Z5050 u15 15),Z1299,Z1299⟩,⟨(R u110 Z2173 110),(R (R Z5498 u27 27) u91 91),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6661 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z476,Z4566,(R Z7677 u64 64),Z476⟩,⟨Z1509,(R (R Z5158 u86 86) u112 112),Z1509,Z1509⟩,⟨Z2402,Z5720,Z2402,Z2402⟩,⟨Z3420,Z6876,Z3420,Z3420⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4780 u78 78) u120 120),(R Z7848 u64 64),(R (R Z805 u78 78) u96 96)⟩,⟨Z1764,(R Z5299 u120 120),Z1764,Z1764⟩,⟨Z2690,(R (R Z5848 u112 112) u120 120),Z2690,Z2690⟩,⟨Z3675,(R Z7094 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3935,Z7360,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,(R (R (R Z4917 u15 15) u86 86) u120 120),Z1129,Z1129⟩,⟨Z2026,(R (R (R Z5450 u27 27) u91 91) u120 120),Z2026,Z2026⟩,⟨(R u121 Z2932 121),(R (R Z6346 u16 16) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z316,(R (R Z4254 u27 27) u91 91),Z7510,Z316⟩,⟨Z1330,(R Z5072 u86 86),Z1330,Z1330⟩,⟨Z2210,(R Z5538 u120 120),Z2210,Z2210⟩,⟨(R u110 Z3203 110),Z6718,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z546,(R (R Z4636 u109 109) u120 120),(R Z7724 u111 111),Z546⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z5189 u86 86) u120 120),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5748 u120 120),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,(R Z6934 u16 16),Z3495,Z3495⟩⟩,⟨⟨Z877,(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),Z877,Z877⟩,⟨Z1818,(R (R Z5325 u27 27) u91 91),Z1818,Z1818⟩,⟨(R u53 Z2736 53),(R Z5970 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3727,Z7135,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4061 u15 15) u27 27) u91 91),(R Z7409 u16 16),(R u4 Z157 4)⟩,⟨Z1165,(R (R (R (R Z4959 u15 15) u27 27) u91 91) u112 112),Z1165,Z1165⟩,⟨Z2054,(R (R (R Z5466 u27 27) u91 91) u112 112),Z2054,Z2054⟩,⟨(R u57 Z2948 57),Z6462,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4344 u27 27) u91 91) u112 112),Z7576,(R u68 Z365 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R (R Z5094 u27 27) u86 86) u91 91) u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2243,(R Z5571 u112 112),Z2243,Z2243⟩,⟨(R Z3263 u111 111),(R Z6783 u16 16),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4683 u124 124),(R Z7758 u64 64),(R u68 Z592 68)⟩,⟨(R u32 Z1611 32),(R (R (R Z5219 u27 27) u91 91) u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2608,(R Z5784 u120 120),Z2608,Z2608⟩,⟨Z3568,Z6995,Z3568,Z3568⟩⟩,⟨⟨(R Z964 u91 91),(R Z4824 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1859 68),(R Z5360 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),Z6054,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3775,(R Z7194 u16 16),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3831,(R Z7275 u111 111),(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),(R Z4871 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1945 u46 46),(R Z5402 u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2819 53),(R Z6174 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4119 u15 15),(R (R Z7441 u16 16) u111 111),(R u1 Z186 1)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z5025 u15 15) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2123 121),(R (R (R Z5486 u27 27) u91 91) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3011 57),Z6602,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4502 u124 124),Z7646,(R u65 Z427 65)⟩,⟨Z1497,(R (R Z5134 u86 86) u120 120),Z1497,Z1497⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5695 u124 124),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3375,Z6842,Z3375,Z3375⟩⟩,⟨⟨Z736,(R (R Z4757 u78 78) u86 86),(R Z7822 u64 64),Z736⟩,⟨Z1736,(R Z5282 u124 124),Z1736,Z1736⟩,⟨Z2665,(R Z5823 u109 109),Z2665,Z2665⟩,⟨Z3633,(R Z7072 u16 16),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,Z7310,(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R (R Z4894 u78 78) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,(R (R Z5426 u27 27) u91 91),Z1984,Z1984⟩,⟨(R u57 Z2914 57),(R Z6290 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z251,(R Z4186 u86 86),(R (R Z7471 u16 16) u111 111),Z251⟩,⟨Z1310,(R Z5056 u15 15),Z1310,Z1310⟩,⟨Z2177,(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),Z2177,Z2177⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6669 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4590 u109 109),(R Z7685 u111 111),(R Z492 u78 78)⟩,⟨(R u32 Z1513 32),(R (R (R Z5165 u86 86) u109 109) u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2407,Z5724,Z2407,Z2407⟩,⟨Z3427,(R Z6886 u16 16),Z3427,Z3427⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4791 u78 78) u109 109),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1788,(R Z5308 u120 120),Z1788,Z1788⟩,⟨(R Z2715 u120 120),(R Z5854 u124 124),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3691,Z7109,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z3992 u27 27) u78 78) u91 91),(R Z7369 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1135,(R (R Z4933 u15 15) u120 120),Z1135,Z1135⟩,⟨Z2030,(R (R Z5454 u27 27) u91 91),Z2030,Z2030⟩,⟨(R u121 Z2936 121),Z6362,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z327,(R Z4298 u120 120),Z7520,Z327⟩,⟨Z1336,(R Z5079 u86 86),Z1336,Z1336⟩,⟨Z2223,(R Z5547 u120 120),Z2223,Z2223⟩,⟨(R Z3232 u64 64),Z6737,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4642 u109 109),(R Z7732 u64 64),(R u4 Z560 4)⟩,⟨(R u32 Z1562 32),(R Z5204 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5754 u112 112),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,(R (R Z6943 u16 16) u111 111),Z3505,Z3505⟩⟩,⟨⟨Z899,(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),Z899,Z899⟩,⟨(R u4 Z1828 4),Z5330,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),Z5998,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3735,(R Z7151 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4068 u15 15),(R Z7417 u16 16),(R u68 Z162 68)⟩,⟨Z1176,(R (R (R (R Z4963 u15 15) u27 27) u91 91) u124 124),Z1176,Z1176⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R (R Z5470 u27 27) u91 91) u124 124),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2952 57),(R Z6490 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4355 u27 27) u91 91) u120 120),Z7591,(R u68 Z372 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R (R Z5098 u27 27) u86 86) u91 91) u120 120),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2253,Z5654,Z2253,Z2253⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z6790 u16 16) u111 111),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4722 u124 124),(R (R Z7767 u64 64) u111 111),(R Z621 u15 15)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5228 u112 112),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2623,(R (R Z5792 u109 109) u120 120),Z2623,Z2623⟩,⟨Z3586,(R Z7008 u64 64),Z3586,Z3586⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4845 u78 78) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1864 68),(R Z5370 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),Z6078,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3782,(R (R Z7201 u16 16) u64 64),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R Z7290 u111 111),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R (R Z4877 u78 78) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u110 Z1959 110),(R Z5408 u120 120),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u117 Z2843 117),Z6214,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4126 u86 86),(R Z7447 u16 16),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5033 u15 15) u109 109) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2138,(R (R (R (R Z5490 u27 27) u91 91) u112 112) u120 120),Z2138,Z2138⟩,⟨(R u121 Z3039 121),Z6622,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z436,(R Z4522 u109 109),(R Z7651 u64 64),Z436⟩,⟨(R u32 Z1501 32),(R (R Z5144 u86 86) u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2319 u46 46),Z5708,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3384,(R Z6847 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z743,(R (R (R Z4761 u78 78) u86 86) u112 112),(R Z7832 u64 64),Z743⟩,⟨Z1746,(R Z5290 u109 109),Z1746,Z1746⟩,⟨Z2670,(R (R Z5834 u109 109) u120 120),Z2670,Z2670⟩,⟨Z3642,(R Z7076 u16 16),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3879,Z7337,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,(R (R Z4900 u78 78) u120 120),Z1087,Z1087⟩,⟨Z2007,(R (R Z5430 u27 27) u91 91),Z2007,Z2007⟩,⟨(R u57 Z2920 57),(R Z6306 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4211,(R (R Z7478 u16 16) u64 64),(R (R Z280 u78 78) u86 86)⟩,⟨Z1317,(R Z5062 u86 86),Z1317,Z1317⟩,⟨Z2182,(R (R (R Z5507 u27 27) u91 91) u124 124),Z2182,Z2182⟩,⟨(R Z3180 u64 64),(R Z6685 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4606 u120 120),Z7689,(R (R Z519 u15 15) u27 27)⟩,⟨Z1517,(R (R Z5171 u86 86) u109 109),Z1517,Z1517⟩,⟨Z2415,(R Z5731 u109 109),Z2415,Z2415⟩,⟨Z3445,(R Z6900 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4795 u78 78) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1802,(R (R Z5316 u27 27) u91 91),Z1802,Z1802⟩,⟨(R u53 Z2721 53),(R Z5860 u124 124),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3710,Z7118,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4034 u78 78) u120 120),(R Z7387 u64 64),(R u4 Z145 4)⟩,⟨Z1153,(R Z4942 u15 15),Z1153,Z1153⟩,⟨Z2042,(R (R Z5458 u27 27) u91 91),Z2042,Z2042⟩,⟨(R u121 Z2940 121),(R Z6398 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z334,(R (R Z4322 u27 27) u91 91),(R Z7530 u64 64),Z334⟩,⟨Z1340,(R (R Z5085 u86 86) u124 124),Z1340,Z1340⟩,⟨Z2235,(R Z5552 u112 112),Z2235,Z2235⟩,⟨Z3237,(R Z6749 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4657 u112 112) u120 120),(R Z7738 u111 111),(R u68 Z577 68)⟩,⟨Z1595,(R (R Z5211 u27 27) u91 91),Z1595,Z1595⟩,⟨Z2582,(R (R Z5761 u109 109) u112 112),Z2582,Z2582⟩,⟨Z3530,Z6964,Z3530,Z3530⟩⟩,⟨⟨Z914,(R Z4814 u78 78),Z914,Z914⟩,⟨(R u4 Z1836 4),(R Z5336 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z6018 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3741,(R Z7164 u111 111),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4090 u15 15) u109 109),(R Z7424 u16 16),(R u68 Z166 68)⟩,⟨Z1180,(R (R Z4975 u15 15) u120 120),Z1180,Z1180⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R (R Z5474 u27 27) u91 91) u112 112),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2956 57),Z6502,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4362 u27 27) u91 91),(R Z7622 u64 64),(R u68 Z379 68)⟩,⟨Z1470,(R Z5103 u86 86),Z1470,Z1470⟩,⟨Z2259,Z5662,Z2259,Z2259⟩,⟨Z3331,(R Z6805 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R (R Z4736 u15 15) u27 27) u78 78) u91 91),(R Z7786 u64 64),(R (R Z648 u78 78) u109 109)⟩,⟨Z1680,Z5259,Z1680,Z1680⟩,⟨Z2644,(R (R Z5798 u112 112) u120 120),Z2644,Z2644⟩,⟨Z3594,(R Z7026 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z978 4),(R Z4850 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),(R Z5379 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),(R Z6100 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3789,Z7227,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R Z7296 u16 16),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R (R Z4882 u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u110 Z1964 110),(R Z5414 u120 120),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u117 Z2847 117),(R Z6234 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4161 u86 86) u112 112),(R (R Z7452 u16 16) u64 64),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R (R Z5041 u15 15) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2159 u46 46),(R (R Z5494 u27 27) u91 91),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3075 u64 64),Z6634,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z461,(R Z4540 u120 120),(R Z7672 u64 64),Z461⟩,⟨Z1505,(R (R Z5153 u86 86) u120 120),Z1505,Z1505⟩,⟨(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),Z5716,(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112)⟩,⟨Z3412,(R Z6862 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4766 u78 78) u86 86),(R (R Z7841 u64 64) u111 111),(R Z754 u111 111)⟩,⟨Z1760,(R (R Z5295 u112 112) u124 124),Z1760,Z1760⟩,⟨Z2678,(R (R Z5839 u112 112) u120 120),Z2678,Z2678⟩,⟨Z3651,(R (R Z7081 u16 16) u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3883,(R Z7352 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1095,(R (R Z4907 u15 15) u86 86),Z1095,Z1095⟩,⟨Z2016,(R (R (R Z5446 u27 27) u91 91) u109 109),Z2016,Z2016⟩,⟨(R u57 Z2927 57),(R Z6326 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z304,(R Z4240 u120 120),(R (R (R Z7487 u16 16) u64 64) u111 111),Z304⟩,⟨Z1325,(R (R Z5066 u86 86) u112 112),Z1325,Z1325⟩,⟨Z2194,(R Z5528 u120 120),Z2194,Z2194⟩,⟨(R u110 Z3196 110),(R (R Z6706 u64 64) u111 111),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4622 u109 109) u112 112),Z7695,(R Z540 u91 91)⟩,⟨Z1533,(R (R Z5179 u86 86) u120 120),Z1533,Z1533⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5737 u112 112),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3488,Z6919,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,(R (R (R Z5320 u27 27) u91 91) u112 112),Z1814,Z1814⟩,⟨(R u53 Z2728 53),(R Z5866 u124 124),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3718,Z7128,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4039 u78 78) u124 124),(R Z7400 u16 16),(R u4 Z153 4)⟩,⟨Z1160,(R (R (R Z4955 u15 15) u27 27) u91 91),Z1160,Z1160⟩,⟨Z2050,(R (R Z5462 u27 27) u91 91),Z2050,Z2050⟩,⟨(R u121 Z2944 121),Z6449,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4334 u27 27) u91 91),Z7559,(R u4 Z346 4)⟩,⟨(R u32 Z1407 32),(R (R (R Z5090 u27 27) u86 86) u91 91),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2239,(R (R Z5562 u109 109) u120 120),Z2239,Z2239⟩,⟨(R Z3258 u111 111),Z6768,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u68 Z586 68),Z4674,(R Z7747 u64 64),(R u68 Z586 68)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R (R Z5215 u27 27) u91 91) u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2601,(R Z5768 u112 112),Z2601,Z2601⟩,⟨Z3536,Z6976,Z3536,Z3536⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4818 u78 78) u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1851 68),Z5352,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),Z6034,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3760,(R Z7172 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4104 u15 15),(R (R Z7431 u16 16) u111 111),(R u68 Z170 68)⟩,⟨Z1186,(R (R Z5005 u15 15) u112 112),Z1186,Z1186⟩,⟨(R u57 Z2089 57),(R (R (R Z5478 u27 27) u91 91) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2980 121),Z6542,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4398,Z7637,(R u1 Z392 1)⟩,⟨Z1474,(R (R Z5107 u86 86) u109 109),Z1474,Z1474⟩,⟨Z2268,(R (R Z5683 u109 109) u120 120),Z2268,Z2268⟩,⟨Z3351,Z6823,Z3351,Z3351⟩⟩,⟨⟨Z658,(R (R (R Z4743 u15 15) u78 78) u109 109),Z7801,Z658⟩,⟨(R u65 Z1700 65),(R Z5265 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2648,(R (R Z5811 u120 120) u124 124),Z2648,Z2648⟩,⟨Z3614,(R Z7036 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u4 Z986 4),(R Z4854 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),(R Z5386 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2787 117),Z6130,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3806,Z7238,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R Z7256 u64 64),(R u1 Z5 1)⟩,⟨(R u68 Z1002 68),(R (R Z4864 u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,(R Z5396 u109 109),Z1924,Z1924⟩,⟨(R u53 Z2810 53),(R Z6158 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z175,(R (R Z4112 u15 15) u124 124),(R Z7436 u16 16),Z175⟩,⟨(R u32 Z1202 32),(R (R Z5021 u15 15) u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2112 121),(R (R (R Z5483 u27 27) u91 91) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3001 57),(R Z6568 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4490,Z7643,(R u65 Z421 65)⟩,⟨Z1487,(R Z5114 u86 86),Z1487,Z1487⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5692 u112 112),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3359,Z6829,Z3359,Z3359⟩⟩,⟨⟨Z732,(R (R Z4752 u78 78) u86 86),(R Z7817 u64 64),Z732⟩,⟨Z1729,(R Z5277 u109 109),Z1729,Z1729⟩,⟨Z2661,(R (R (R Z5820 u109 109) u112 112) u124 124),Z2661,Z2661⟩,⟨Z3620,(R Z7068 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R (R Z7304 u16 16) u111 111),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R (R Z4890 u78 78) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1973,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1973,Z1973⟩,⟨(R Z2883 u64 64),Z6274,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z248,(R (R Z4175 u86 86) u120 120),(R Z7466 u16 16),Z248⟩,⟨Z1300,(R (R Z5053 u15 15) u120 120),Z1300,Z1300⟩,⟨(R u110 Z2174 110),(R (R (R Z5499 u27 27) u91 91) u120 120),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6662 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4567,(R Z7679 u111 111),(R Z487 u78 78)⟩,⟨Z1510,(R (R Z5161 u86 86) u120 120),Z1510,Z1510⟩,⟨Z2403,(R Z5721 u120 120),Z2403,Z2403⟩,⟨Z3422,(R Z6877 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R (R Z4784 u27 27) u78 78) u91 91),(R (R Z7852 u64 64) u111 111),(R (R Z806 u78 78) u112 112)⟩,⟨Z1765,(R Z5300 u124 124),Z1765,Z1765⟩,⟨Z2695,(R (R Z5849 u112 112) u120 120),Z2695,Z2695⟩,⟨Z3677,Z7098,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3963 u124 124),(R Z7361 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1130,(R (R (R Z4918 u15 15) u86 86) u124 124),Z1130,Z1130⟩,⟨(R Z2027 u111 111),(R (R (R Z5451 u27 27) u91 91) u124 124),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2933 121),(R (R Z6348 u16 16) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z317,Z4275,(R Z7511 u64 64),Z317⟩,⟨Z1331,(R (R (R Z5073 u27 27) u86 86) u91 91),Z1331,Z1331⟩,⟨Z2212,Z5542,Z2212,Z2212⟩,⟨(R u110 Z3204 110),Z6719,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4638 u109 109) u124 124),Z7725,(R u4 Z548 4)⟩,⟨Z1553,(R (R Z5193 u27 27) u91 91),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5749 u120 120),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3498,(R Z6935 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z882,(R (R (R (R Z4806 u27 27) u78 78) u91 91) u112 112),Z882,Z882⟩,⟨(R u4 Z1822 4),(R (R Z5326 u27 27) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z5974,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3729,(R Z7136 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4062 u15 15) u27 27) u91 91),(R (R Z7410 u16 16) u64 64),(R u4 Z158 4)⟩,⟨Z1167,(R (R (R Z4960 u15 15) u27 27) u91 91),Z1167,Z1167⟩,⟨Z2056,(R (R Z5467 u27 27) u91 91),Z2056,Z2056⟩,⟨(R u57 Z2949 57),Z6466,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4346 u27 27) u91 91),(R Z7577 u64 64),(R u68 Z366 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R (R Z5095 u27 27) u86 86) u91 91) u112 112),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2245,(R Z5573 u120 120),Z2245,Z2245⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z6785 u16 16),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z599,(R Z4698 u124 124),(R Z7760 u111 111),Z599⟩,⟨(R u32 Z1617 32),(R (R Z5220 u27 27) u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2610,(R Z5785 u120 120),Z2610,Z2610⟩,⟨Z3570,(R Z6998 u111 111),Z3570,Z3570⟩⟩,⟨⟨Z966,(R Z4825 u78 78),Z966,Z966⟩,⟨(R u68 Z1860 68),Z5362,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),Z6066,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3776,(R Z7196 u16 16),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R Z7280 u111 111),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R (R Z4872 u78 78) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1948 u46 46),Z5403,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2820 53),Z6194,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4120 u15 15),(R Z7442 u16 16),(R u65 Z202 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5028 u15 15),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2125 121),(R (R (R Z5487 u27 27) u91 91) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),Z6606,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4506,Z7647,(R u65 Z428 65)⟩,⟨Z1498,(R Z5138 u86 86),Z1498,Z1498⟩,⟨Z2310,(R Z5699 u124 124),Z2310,Z2310⟩,⟨Z3376,Z6843,Z3376,Z3376⟩⟩,⟨⟨Z737,(R (R Z4758 u78 78) u86 86),(R Z7824 u111 111),Z737⟩,⟨Z1738,Z5283,Z1738,Z1738⟩,⟨Z2666,(R (R Z5824 u109 109) u120 120),Z2666,Z2666⟩,⟨Z3635,(R Z7073 u16 16),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,Z7323,(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),(R (R Z4895 u78 78) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1986,(R (R (R Z5427 u27 27) u91 91) u120 120),Z1986,Z1986⟩,⟨(R u57 Z2916 57),(R Z6294 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4194 u27 27) u91 91),(R (R Z7473 u16 16) u64 64),(R (R Z275 u78 78) u86 86)⟩,⟨Z1311,(R Z5057 u86 86),Z1311,Z1311⟩,⟨Z2178,(R (R (R Z5504 u27 27) u91 91) u120 120),Z2178,Z2178⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6670 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4594 u112 112),(R (R Z7686 u64 64) u111 111),(R (R Z514 u15 15) u27 27)⟩,⟨(R u32 Z1514 32),(R (R Z5167 u86 86) u109 109),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2409,(R (R Z5725 u109 109) u112 112),Z2409,Z2409⟩,⟨Z3428,Z6888,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4792 u78 78) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1789,(R Z5309 u120 120),Z1789,Z1789⟩,⟨(R Z2716 u124 124),Z5855,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3692,Z7112,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4008 u78 78),Z7381,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1137,(R (R Z4934 u15 15) u124 124),Z1137,Z1137⟩,⟨Z2032,(R (R Z5455 u27 27) u91 91),Z2032,Z2032⟩,⟨(R u121 Z2937 121),Z6370,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z328,(R Z4302 u124 124),(R Z7521 u64 64),Z328⟩,⟨Z1337,(R (R Z5080 u86 86) u109 109),Z1337,Z1337⟩,⟨Z2224,(R Z5548 u124 124),Z2224,Z2224⟩,⟨(R Z3233 u64 64),Z6738,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4650 u112 112),Z7733,(R u4 Z561 4)⟩,⟨Z1568,(R Z5205 u124 124),Z1568,Z1568⟩,⟨Z2560,(R Z5757 u120 120),Z2560,Z2560⟩,⟨Z3506,(R (R Z6945 u16 16) u64 64),Z3506,Z3506⟩⟩,⟨⟨Z905,(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),Z905,Z905⟩,⟨(R u4 Z1831 4),Z5331,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),Z6002,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3737,(R Z7157 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4078 u15 15),(R Z7421 u16 16),(R u68 Z163 68)⟩,⟨Z1177,(R (R (R Z4964 u15 15) u27 27) u91 91),Z1177,Z1177⟩,⟨(R Z2078 u112 112),(R (R Z5471 u27 27) u91 91),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2953 57),(R Z6491 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4356 u27 27) u91 91) u120 120),(R Z7596 u64 64),(R u68 Z373 68)⟩,⟨Z1447,(R (R (R (R Z5099 u27 27) u86 86) u91 91) u124 124),Z1447,Z1447⟩,⟨Z2254,(R Z5655 u109 109),Z2254,Z2254⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R Z6791 u16 16),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z637,(R Z4727 u124 124),(R Z7768 u64 64),Z637⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5247,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2634,(R (R Z5793 u109 109) u124 124),Z2634,Z2634⟩,⟨Z3589,(R Z7015 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z970,(R (R Z4846 u78 78) u124 124),Z970,Z970⟩,⟨Z1871,Z5373,Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R Z6090 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3784,(R Z7212 u111 111),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R (R Z7291 u64 64) u111 111),(R u1 Z17 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u110 Z1961 110),(R Z5409 u124 124),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u117 Z2844 117),(R Z6222 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4130 u27 27) u86 86) u91 91),(R Z7448 u16 16),(R u65 Z212 65)⟩,⟨(R u121 Z1268 121),(R (R Z5034 u15 15) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2140,(R (R (R (R Z5491 u27 27) u91 91) u112 112) u124 124),Z2140,Z2140⟩,⟨Z3072,(R Z6626 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z440,(R Z4524 u109 109),(R Z7657 u111 111),Z440⟩,⟨(R u32 Z1502 32),(R Z5147 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2320 u46 46),(R Z5710 u112 112),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3385,Z6850,Z3385,Z3385⟩⟩,⟨⟨Z745,(R (R Z4763 u78 78) u86 86),(R Z7834 u111 111),Z745⟩,⟨Z1749,(R Z5291 u109 109),Z1749,Z1749⟩,⟨Z2671,(R (R Z5836 u109 109) u124 124),Z2671,Z2671⟩,⟨Z3644,(R Z7077 u16 16),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3880,(R Z7340 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R (R Z4902 u78 78) u124 124),Z1088,Z1088⟩,⟨Z2009,(R (R Z5443 u27 27) u91 91),Z2009,Z2009⟩,⟨(R u57 Z2921 57),(R Z6310 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z281,Z4220,(R (R Z7480 u16 16) u111 111),Z281⟩,⟨Z1319,(R Z5063 u86 86),Z1319,Z1319⟩,⟨Z2186,(R (R Z5508 u27 27) u91 91),Z2186,Z2186⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6686 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z523,(R Z4610 u124 124),Z7691,Z523⟩,⟨Z1518,(R (R (R Z5174 u86 86) u112 112) u120 120),Z1518,Z1518⟩,⟨Z2418,(R Z5732 u112 112),Z2418,Z2418⟩,⟨Z3446,Z6904,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),(R Z4797 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R (R Z5317 u27 27) u91 91),Z1805,Z1805⟩,⟨(R u53 Z2724 53),(R Z5861 u124 124),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3713,Z7122,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4035 u78 78) u120 120),(R Z7391 u64 64),(R u4 Z146 4)⟩,⟨Z1156,(R Z4951 u15 15),Z1156,Z1156⟩,⟨Z2044,(R (R Z5459 u27 27) u91 91),Z2044,Z2044⟩,⟨(R u121 Z2941 121),Z6418,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4326 u27 27) u91 91),Z7533,(R u4 Z335 4)⟩,⟨Z1394,(R Z5086 u86 86),Z1394,Z1394⟩,⟨(R Z2236 u111 111),(R Z5555 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3242,(R Z6761 u111 111),Z3242,Z3242⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4658 u112 112) u120 120),Z7739,(R u68 Z580 68)⟩,⟨Z1599,(R (R Z5212 u27 27) u91 91),Z1599,Z1599⟩,⟨Z2598,(R (R Z5764 u109 109) u120 120),Z2598,Z2598⟩,⟨Z3531,(R Z6968 u111 111),Z3531,Z3531⟩⟩,⟨⟨(R Z915 u86 86),(R Z4815 u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1837 4),(R Z5337 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),Z6022,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3756,Z7165,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4092 u15 15) u109 109),(R Z7425 u16 16),(R u68 Z167 68)⟩,⟨Z1181,(R Z4991 u15 15),Z1181,Z1181⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5475 u27 27) u91 91),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2977 121),Z6526,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z384,(R (R Z4366 u27 27) u91 91),(R (R Z7631 u64 64) u111 111),Z384⟩,⟨Z1471,(R Z5104 u86 86),Z1471,Z1471⟩,⟨Z2264,(R Z5665 u112 112),Z2264,Z2264⟩,⟨Z3337,Z6809,Z3337,Z3337⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4737 u15 15) u78 78),(R Z7790 u64 64),(R (R Z649 u78 78) u109 109)⟩,⟨(R u65 Z1689 65),(R Z5260 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,(R Z5800 u112 112),Z2645,Z2645⟩,⟨Z3595,(R Z7028 u111 111),Z3595,Z3595⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4851 u78 78) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z5381,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),(R Z6110 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3797,Z7228,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R Z7297 u16 16),(R u65 Z22 65)⟩,⟨(R u53 Z1036 53),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u110 Z1965 110),(R (R Z5419 u27 27) u91 91),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u117 Z2848 117),Z6262,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4162 u86 86) u112 112),(R Z7455 u16 16),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),(R Z5042 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2163 110),(R (R (R Z5495 u27 27) u91 91) u120 120),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R Z3077 u64 64),(R Z6642 u111 111),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z462,(R Z4542 u124 124),Z7673,Z462⟩,⟨Z1506,(R (R Z5154 u86 86) u124 124),Z1506,Z1506⟩,⟨(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),(R Z5717 u109 109),(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112)⟩,⟨Z3413,(R Z6871 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4767 u78 78) u86 86),(R Z7842 u64 64),(R Z755 u111 111)⟩,⟨Z1761,(R Z5296 u112 112),Z1761,Z1761⟩,⟨Z2680,(R (R Z5843 u112 112) u120 120),Z2680,Z2680⟩,⟨Z3663,Z7083,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3884,Z7353,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1096,(R (R Z4911 u15 15) u86 86),Z1096,Z1096⟩,⟨Z2022,(R (R (R Z5447 u27 27) u91 91) u112 112),Z2022,Z2022⟩,⟨(R u57 Z2928 57),(R Z6330 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4242 u124 124),(R (R Z7488 u16 16) u64 64),(R Z306 u15 15)⟩,⟨Z1326,(R Z5068 u86 86),Z1326,Z1326⟩,⟨Z2196,Z5531,Z2196,Z2196⟩,⟨(R u110 Z3198 110),(R (R Z6708 u64 64) u111 111),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z541,(R Z4626 u109 109),(R Z7696 u64 64),Z541⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5183 u86 86) u120 120),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5740 u124 124),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3489,Z6920,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,(R (R Z5322 u27 27) u91 91),Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R Z5867 u124 124),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3719,Z7129,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4046 u78 78),(R Z7401 u16 16),(R u4 Z154 4)⟩,⟨Z1161,(R (R (R Z4956 u15 15) u27 27) u91 91),Z1161,Z1161⟩,⟨Z2051,(R (R Z5463 u27 27) u91 91),Z2051,Z2051⟩,⟨(R u121 Z2945 121),Z6453,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4338 u27 27) u91 91) u109 109),Z7567,(R u4 Z347 4)⟩,⟨Z1409,(R (R (R Z5091 u27 27) u86 86) u91 91),Z1409,Z1409⟩,⟨(R Z2240 u111 111),(R Z5565 u109 109),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3259,(R Z6779 u16 16),Z3259,Z3259⟩⟩,⟨⟨(R u68 Z587 68),(R Z4678 u120 120),(R Z7753 u64 64),(R u68 Z587 68)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5216 u27 27) u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2602,(R Z5769 u112 112),Z2602,Z2602⟩,⟨Z3540,(R Z6979 u111 111),Z3540,Z3540⟩⟩,⟨⟨Z940,(R Z4820 u78 78),Z940,Z940⟩,⟨(R u68 Z1853 68),(R Z5355 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),Z6038,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3761,(R Z7187 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4106 u15 15) u120 120),(R Z7432 u16 16),(R u68 Z171 68)⟩,⟨(R u32 Z1191 32),(R (R Z5009 u15 15) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2095 57),(R (R Z5479 u27 27) u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2981 121),Z6546,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4406 u120 120),Z7638,(R u1 Z395 1)⟩,⟨Z1476,(R (R Z5108 u86 86) u112 112),Z1476,Z1476⟩,⟨Z2270,(R Z5686 u109 109),Z2270,Z2270⟩,⟨Z3352,Z6824,Z3352,Z3352⟩⟩,⟨⟨Z660,(R (R (R Z4744 u15 15) u78 78) u112 112),Z7806,Z660⟩,⟨Z1706,Z5266,Z1706,Z1706⟩,⟨Z2649,(R Z5813 u120 120),Z2649,Z2649⟩,⟨Z3615,(R Z7038 u16 16),Z3615,Z3615⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4855 u78 78) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),(R Z5387 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,Z6138,Z2806,Z2806⟩,⟨Z3809,(R Z7245 u111 111),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R Z7262 u111 111),(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),(R (R Z4868 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,(R (R Z5399 u112 112) u120 120),Z1931,Z1931⟩,⟨(R u53 Z2817 53),Z6162,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4116 u15 15),(R Z7438 u16 16),(R u1 Z176 1)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5022 u15 15) u112 112),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 Z2117 121),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3002 57),Z6570,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4498 u120 120),Z7644,(R u65 Z422 65)⟩,⟨Z1495,(R (R Z5130 u86 86) u109 109),Z1495,Z1495⟩,⟨(R Z2292 u124 124),Z5693,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3372,(R Z6838 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z733,(R (R (R (R Z4753 u27 27) u78 78) u86 86) u91 91),(R Z7820 u111 111),Z733⟩,⟨Z1734,(R Z5278 u112 112),Z1734,Z1734⟩,⟨Z2662,(R (R Z5821 u109 109) u112 112),Z2662,Z2662⟩,⟨Z3625,(R Z7070 u16 16),Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R Z7305 u16 16),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),(R (R Z4891 u78 78) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,(R (R (R Z5424 u27 27) u91 91) u112 112),Z1977,Z1977⟩,⟨(R Z2884 u64 64),(R Z6282 u111 111),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z249,(R (R Z4178 u86 86) u124 124),(R (R Z7467 u16 16) u64 64),Z249⟩,⟨Z1302,(R (R Z5054 u15 15) u124 124),Z1302,Z1302⟩,⟨(R u110 Z2175 110),(R (R (R Z5500 u27 27) u91 91) u124 124),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6664 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4578 u124 124),Z7680,(R Z488 u78 78)⟩,⟨(R u32 Z1511 32),(R (R Z5162 u86 86) u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2404,(R Z5722 u124 124),Z2404,Z2404⟩,⟨Z3424,(R (R Z6882 u64 64) u111 111),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4785 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1782,(R Z5303 u120 120),Z1782,Z1782⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z5850 u112 112) u124 124),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3684,Z7107,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3987 u78 78),Z7364,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1131,(R (R (R Z4922 u15 15) u27 27) u91 91),Z1131,Z1131⟩,⟨(R Z2028 u111 111),(R (R Z5452 u27 27) u91 91),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2934 121),Z6354,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z322,Z4290,Z7512,Z322⟩,⟨Z1334,(R Z5074 u86 86),Z1334,Z1334⟩,⟨Z2217,(R Z5544 u112 112),Z2217,Z2217⟩,⟨Z3206,Z6722,Z3206,Z3206⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4639 u109 109) u124 124),(R Z7726 u64 64),(R u4 Z554 4)⟩,⟨(R u32 Z1555 32),(R Z5200 u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5751 u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,(R Z6936 u16 16),Z3501,Z3501⟩⟩,⟨⟨Z885,(R (R (R Z4807 u27 27) u78 78) u91 91),Z885,Z885⟩,⟨(R u4 Z1825 4),Z5328,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),Z5982,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3732,(R Z7142 u111 111),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4063 u15 15) u27 27) u91 91),(R Z7412 u16 16),(R u68 Z160 68)⟩,⟨Z1172,(R (R (R Z4961 u15 15) u27 27) u91 91),Z1172,Z1172⟩,⟨Z2057,(R (R Z5468 u27 27) u91 91),Z2057,Z2057⟩,⟨(R u57 Z2950 57),Z6486,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4350 u27 27) u91 91),Z7586,(R u68 Z367 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5096 u27 27) u86 86) u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2247,(R Z5582 u120 120),Z2247,Z2247⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z6787 u16 16),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z609,(R Z4714 u120 120),Z7761,Z609⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5221 u27 27) u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2611,(R Z5787 u124 124),Z2611,Z2611⟩,⟨Z3581,(R Z7000 u64 64),Z3581,Z3581⟩⟩,⟨⟨(R Z967 u91 91),(R Z4838 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1862 68),(R Z5366 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),Z6070,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3778,(R (R Z7199 u16 16) u111 111),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R Z7282 u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),(R (R Z4873 u78 78) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u110 Z1952 110),(R Z5404 u120 120),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u53 Z2821 53),Z6202,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4122 u86 86),(R (R Z7443 u16 16) u64 64),(R u65 Z206 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z5029 u15 15) u109 109) u112 112),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R Z2131 u109 109),(R (R (R Z5488 u27 27) u91 91) u112 112),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3036 121),Z6610,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4518,(R Z7649 u111 111),(R u65 Z430 65)⟩,⟨Z1499,(R (R Z5140 u86 86) u109 109),Z1499,Z1499⟩,⟨(R Z2316 u46 46),Z5701,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3380,(R Z6845 u111 111),Z3380,Z3380⟩⟩,⟨⟨Z739,(R (R Z4759 u78 78) u86 86),(R Z7826 u64 64),Z739⟩,⟨Z1743,(R (R Z5285 u109 109) u112 112),Z1743,Z1743⟩,⟨Z2667,(R (R (R Z5832 u109 109) u120 120) u124 124),Z2667,Z2667⟩,⟨Z3637,(R Z7074 u16 16),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,Z7333,(R u65 Z33 65)⟩,⟨Z1077,(R (R (R Z4898 u78 78) u120 120) u124 124),Z1077,Z1077⟩,⟨Z1995,(R (R (R Z5428 u27 27) u91 91) u124 124),Z1995,Z1995⟩,⟨(R u57 Z2917 57),(R Z6298 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4196 u27 27) u91 91),(R (R Z7476 u16 16) u111 111),(R Z276 u78 78)⟩,⟨Z1315,(R (R (R Z5058 u27 27) u86 86) u91 91),Z1315,Z1315⟩,⟨(R u110 Z2180 110),(R (R (R Z5505 u27 27) u91 91) u120 120),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3158,(R Z6678 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R Z515 u15 15),Z4598,(R Z7687 u64 64),(R Z515 u15 15)⟩,⟨(R u32 Z1515 32),(R (R (R Z5168 u86 86) u109 109) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2412,(R (R Z5728 u109 109) u120 120),Z2412,Z2412⟩,⟨Z3430,Z6889,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z814 1),(R Z4793 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R (R Z5313 u27 27) u91 91),Z1790,Z1790⟩,⟨(R (R Z2717 u120 120) u124 124),Z5856,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3707,(R Z7115 u111 111),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4025 u78 78),(R Z7385 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1146,(R (R (R Z4937 u15 15) u27 27) u91 91),Z1146,Z1146⟩,⟨Z2033,(R (R (R Z5456 u27 27) u91 91) u109 109),Z2033,Z2033⟩,⟨(R u121 Z2938 121),(R Z6390 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z329,(R Z4303 u124 124),Z7522,Z329⟩,⟨Z1338,(R (R Z5081 u86 86) u112 112),Z1338,Z1338⟩,⟨Z2225,Z5550,Z2225,Z2225⟩,⟨(R Z3234 u64 64),Z6740,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4651 u112 112),Z7735,(R u4 Z566 4)⟩,⟨Z1593,(R (R Z5208 u27 27) u91 91),Z1593,Z1593⟩,⟨Z2576,(R Z5758 u124 124),Z2576,Z2576⟩,⟨Z3527,(R Z6958 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R Z911 u86 86),(R (R (R Z4811 u27 27) u78 78) u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1833 4),(R Z5332 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z6006,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3738,(R Z7160 u111 111),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4080 u15 15),(R (R Z7422 u16 16) u64 64),(R u68 Z164 68)⟩,⟨Z1178,(R (R (R Z4965 u15 15) u27 27) u91 91),Z1178,Z1178⟩,⟨(R Z2079 u120 120),(R (R Z5472 u27 27) u91 91),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2954 57),(R Z6492 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4358 u27 27) u91 91) u124 124),(R Z7602 u111 111),(R u68 Z377 68)⟩,⟨Z1464,(R (R (R Z5100 u27 27) u86 86) u91 91),Z1464,Z1464⟩,⟨Z2256,Z5657,Z2256,Z2256⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R Z6792 u16 16) u64 64),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z639,(R (R (R Z4733 u15 15) u78 78) u86 86),Z7770,Z639⟩,⟨Z1659,(R Z5251 u112 112),Z1659,Z1659⟩,⟨Z2635,(R Z5795 u109 109),Z2635,Z2635⟩,⟨Z3591,(R Z7021 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z973 4),(R Z4848 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),(R Z5374 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),Z6094,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3786,Z7220,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R Z7292 u64 64),(R u1 Z18 1)⟩,⟨Z1023,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1023,Z1023⟩,⟨Z1962,(R (R Z5412 u120 120) u124 124),Z1962,Z1962⟩,⟨(R u117 Z2845 117),(R Z6224 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4142 u86 86),(R (R Z7450 u16 16) u111 111),(R u65 Z213 65)⟩,⟨(R u121 Z1270 121),(R (R Z5035 u15 15) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,(R (R (R Z5492 u27 27) u91 91) u112 112),Z2151,Z2151⟩,⟨(R Z3073 u64 64),(R Z6628 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z453,(R Z4526 u112 112),(R Z7659 u64 64),Z453⟩,⟨(R u32 Z1503 32),(R Z5148 u86 86),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2321,(R Z5713 u120 120),Z2321,Z2321⟩,⟨Z3386,(R Z6853 u111 111),Z3386,Z3386⟩⟩,⟨⟨Z748,(R (R (R Z4764 u78 78) u86 86) u120 120),(R Z7836 u64 64),Z748⟩,⟨Z1750,(R Z5293 u112 112),Z1750,Z1750⟩,⟨Z2672,(R Z5837 u109 109),Z2672,Z2672⟩,⟨Z3645,(R (R Z7079 u16 16) u111 111),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3881,(R Z7342 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,(R (R Z4904 u15 15) u86 86),Z1090,Z1090⟩,⟨Z2010,(R (R Z5444 u27 27) u91 91),Z2010,Z2010⟩,⟨(R u57 Z2922 57),(R Z6318 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4230,(R (R Z7482 u16 16) u64 64),(R Z302 u15 15)⟩,⟨Z1320,(R Z5064 u86 86),Z1320,Z1320⟩,⟨Z2189,Z5521,Z2189,Z2189⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6688 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z526,(R Z4611 u124 124),Z7692,Z526⟩,⟨Z1519,(R (R Z5176 u86 86) u112 112),Z1519,Z1519⟩,⟨Z2459,(R Z5733 u112 112),Z2459,Z2459⟩,⟨Z3451,(R Z6914 u111 111),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z843 65),(R Z4798 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R (R Z5318 u27 27) u91 91),Z1808,Z1808⟩,⟨(R u53 Z2725 53),(R Z5864 u120 120),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3715,Z7126,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4037 u78 78) u124 124),(R (R Z7396 u64 64) u111 111),(R u4 Z147 4)⟩,⟨Z1157,(R (R (R Z4952 u15 15) u27 27) u91 91),Z1157,Z1157⟩,⟨Z2046,(R (R (R Z5460 u27 27) u91 91) u120 120),Z2046,Z2046⟩,⟨(R u121 Z2942 121),Z6422,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4328 u27 27) u91 91),(R Z7545 u64 64),(R u4 Z340 4)⟩,⟨(R u32 Z1405 32),(R Z5087 u86 86),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2237 u111 111),Z5558,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3244,(R Z6763 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4663 u112 112) u124 124),(R Z7740 u64 64),(R u68 Z581 68)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5213 u27 27) u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2599,(R (R Z5765 u109 109) u124 124),Z2599,Z2599⟩,⟨Z3533,(R Z6970 u64 64),Z3533,Z3533⟩⟩,⟨⟨(R Z916 u86 86),(R Z4816 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1838 4),Z5338,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R Z6026 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3758,(R Z7166 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4094 u15 15) u112 112),(R Z7428 u16 16),(R u68 Z168 68)⟩,⟨Z1182,(R (R Z4995 u15 15) u112 112),Z1182,Z1182⟩,⟨Z2083,(R (R Z5476 u27 27) u91 91),Z2083,Z2083⟩,⟨(R u121 Z2978 121),(R Z6530 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z387,(R (R Z4367 u27 27) u91 91),Z7633,Z387⟩,⟨Z1472,(R Z5105 u86 86),Z1472,Z1472⟩,⟨Z2266,(R Z5672 u109 109),Z2266,Z2266⟩,⟨Z3339,Z6819,Z3339,Z3339⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4739 u15 15) u78 78),(R (R Z7795 u64 64) u111 111),(R (R Z650 u78 78) u109 109)⟩,⟨(R u65 Z1692 65),(R Z5261 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,(R Z5801 u112 112),Z2646,Z2646⟩,⟨Z3596,(R Z7030 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4852 u78 78) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1893,(R Z5382 u109 109),Z1893,Z1893⟩,⟨(R u117 Z2784 117),Z6114,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3801,(R Z7235 u111 111),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R Z7298 u16 16),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R (R Z4887 u78 78) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1966,(R (R Z5420 u27 27) u91 91),Z1966,Z1966⟩,⟨Z2878,Z6266,Z2878,Z2878⟩⟩,⟨⟨Z225,(R Z4166 u86 86),(R Z7456 u16 16),Z225⟩,⟨(R Z1282 u91 91),(R (R Z5044 u15 15) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2164,(R (R (R Z5496 u27 27) u91 91) u124 124),Z2164,Z2164⟩,⟨(R Z3078 u64 64),Z6646,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z464,(R Z4543 u124 124),(R Z7675 u111 111),Z464⟩,⟨Z1507,(R Z5156 u86 86),Z1507,Z1507⟩,⟨(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),(R Z5718 u112 112),(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112)⟩,⟨Z3415,(R Z6873 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R Z756 u111 111),(R (R (R Z4769 u27 27) u78 78) u91 91),(R Z7846 u111 111),(R Z756 u111 111)⟩,⟨Z1762,(R Z5297 u112 112),Z1762,Z1762⟩,⟨Z2681,(R (R Z5844 u112 112) u124 124),Z2681,Z2681⟩,⟨Z3672,Z7085,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3885,Z7356,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,(R (R Z4912 u15 15) u86 86),Z1098,Z1098⟩,⟨(R Z2024 u111 111),(R (R Z5448 u27 27) u91 91),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2929 57),(R (R Z6338 u16 16) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z310,(R Z4244 u124 124),Z7501,Z310⟩,⟨Z1328,(R (R Z5070 u86 86) u124 124),Z1328,Z1328⟩,⟨Z2198,Z5532,Z2198,Z2198⟩,⟨Z3199,(R Z6710 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z543 u91 91),(R Z4632 u109 109),(R Z7720 u111 111),(R Z543 u91 91)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5184 u86 86) u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5744 u124 124),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3491,Z6923,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4803 u27 27) u78 78) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,(R (R (R Z5323 u27 27) u91 91) u120 120),Z1816,Z1816⟩,⟨(R u53 Z2732 53),(R (R Z5869 u120 120) u124 124),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3725,Z7131,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4052 u15 15) u86 86),(R Z7403 u16 16),(R u4 Z155 4)⟩,⟨Z1163,(R (R (R Z4957 u15 15) u27 27) u91 91),Z1163,Z1163⟩,⟨Z2052,(R (R Z5464 u27 27) u91 91),Z2052,Z2052⟩,⟨Z2946,Z6454,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4342 u27 27) u91 91) u112 112),Z7568,(R u4 Z353 4)⟩,⟨(R Z1418 u27 27),(R (R (R Z5092 u27 27) u86 86) u91 91),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2241 u111 111),(R (R Z5568 u112 112) u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3260 u111 111),(R Z6781 u16 16),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4679 u120 120),(R Z7756 u111 111),(R u68 Z589 68)⟩,⟨(R u32 Z1607 32),(R (R Z5217 u27 27) u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2606,(R (R Z5770 u112 112) u120 120),Z2606,Z2606⟩,⟨Z3564,(R Z6981 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4822 u78 78) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1854 68),(R Z5356 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),(R Z6042 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3762,(R Z7190 u16 16),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4107 u15 15) u120 120),(R (R Z7433 u16 16) u64 64),(R u68 Z172 68)⟩,⟨(R u32 Z1196 32),(R Z5011 u15 15),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2097 57),(R (R Z5480 u27 27) u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2982 121),Z6549,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4414,(R Z7640 u111 111),(R u1 Z398 1)⟩,⟨Z1479,(R (R Z5111 u86 86) u120 120),Z1479,Z1479⟩,⟨Z2272,(R Z5687 u112 112),Z2272,Z2272⟩,⟨Z3353,(R Z6826 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z669,(R (R Z4745 u15 15) u78 78),(R Z7807 u64 64),Z669⟩,⟨Z1712,Z5267,Z1712,Z1712⟩,⟨Z2658,(R Z5815 u124 124),Z2658,Z2658⟩,⟨Z3616,(R Z7052 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4856 u78 78) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),Z5389,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2807 53),Z6142,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3823,(R Z7247 u64 64),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R Z7269 u111 111),(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),(R Z4870 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,(R Z5401 u112 112),Z1937,Z1937⟩,⟨(R u53 Z2818 53),(R Z6166 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4118 u15 15),(R Z7439 u16 16),(R u1 Z180 1)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5024 u15 15),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2119 121),(R (R (R (R Z5485 u27 27) u91 91) u109 109) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3010 57),Z6580,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4499 u120 120),Z7645,(R u65 Z424 65)⟩,⟨Z1496,(R (R Z5131 u86 86) u112 112),Z1496,Z1496⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5694 u120 120),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3373,Z6839,Z3373,Z3373⟩⟩,⟨⟨Z734,(R (R Z4754 u78 78) u86 86),Z7821,Z734⟩,⟨Z1735,(R Z5281 u120 120),Z1735,Z1735⟩,⟨Z2663,(R (R Z5822 u109 109) u112 112),Z2663,Z2663⟩,⟨Z3632,(R Z7071 u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R (R Z7306 u16 16) u64 64),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R Z4893 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1982,(R (R Z5425 u27 27) u91 91),Z1982,Z1982⟩,⟨(R Z2885 u64 64),Z6286,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z250,(R Z4182 u86 86),(R Z7468 u16 16),Z250⟩,⟨Z1305,(R (R Z5055 u15 15) u124 124),Z1305,Z1305⟩,⟨Z2176,(R (R Z5502 u27 27) u91 91),Z2176,Z2176⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6666,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4579 u124 124),(R Z7681 u64 64),(R Z491 u78 78)⟩,⟨(R u32 Z1512 32),(R Z5164 u86 86),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2406,Z5723,Z2406,Z2406⟩,⟨Z3425,(R Z6883 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4787 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1787,(R Z5304 u124 124),Z1787,Z1787⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R Z5851 u112 112) u124 124),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3689,Z7108,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z3990 u27 27) u78 78) u91 91),(R Z7367 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1134,(R Z4926 u15 15),Z1134,Z1134⟩,⟨(R Z2029 u111 111),(R (R Z5453 u27 27) u91 91),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2935 121),Z6358,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z323,Z4291,Z7516,Z323⟩,⟨Z1335,(R Z5077 u86 86),Z1335,Z1335⟩,⟨Z2219,Z5545,Z2219,Z2219⟩,⟨Z3211,(R Z6733 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4640 u109 109) u124 124),(R (R Z7731 u64 64) u111 111),(R u4 Z555 4)⟩,⟨(R u32 Z1557 32),Z5202,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5753 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3503,(R Z6940 u16 16),Z3503,Z3503⟩⟩,⟨⟨Z888,(R (R (R Z4808 u27 27) u78 78) u91 91),Z888,Z888⟩,⟨(R u4 Z1827 4),Z5329,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),Z5990,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3733,(R Z7144 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4064 u15 15) u27 27) u91 91),(R Z7416 u16 16),(R u68 Z161 68)⟩,⟨Z1174,(R (R (R (R Z4962 u15 15) u27 27) u91 91) u120 120),Z1174,Z1174⟩,⟨Z2060,(R (R (R Z5469 u27 27) u91 91) u120 120),Z2060,Z2060⟩,⟨(R u57 Z2951 57),(R Z6489 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4354 u27 27) u91 91) u120 120),(R Z7587 u64 64),(R u68 Z371 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z5097 u27 27) u86 86) u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2248,(R Z5583 u120 120),Z2248,Z2248⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z6788 u16 16),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4720 u120 120),(R Z7762 u64 64),(R Z620 u15 15)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5225,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2613,(R (R Z5789 u109 109) u112 112),Z2613,Z2613⟩,⟨Z3585,(R Z7006 u111 111),Z3585,Z3585⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4842 u78 78) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1863 68),(R Z5369 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2757 53),Z6074,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3780,(R Z7200 u16 16),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R Z7286 u64 64),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1954,(R Z5405 u124 124),Z1954,Z1954⟩,⟨(R u53 Z2822 53),Z6206,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4124 u86 86),(R Z7444 u16 16),(R u65 Z207 65)⟩,⟨Z1235,(R (R (R Z5032 u15 15) u109 109) u120 120),Z1235,Z1235⟩,⟨Z2136,(R (R (R Z5489 u27 27) u91 91) u112 112),Z2136,Z2136⟩,⟨(R u121 Z3037 121),(R Z6618 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4520,Z7650,(R u65 Z431 65)⟩,⟨Z1500,(R (R Z5141 u86 86) u112 112),Z1500,Z1500⟩,⟨(R Z2318 u46 46),(R Z5704 u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3382,Z6846,Z3382,Z3382⟩⟩,⟨⟨Z742,(R (R (R Z4760 u78 78) u86 86) u109 109),(R (R Z7831 u64 64) u111 111),Z742⟩,⟨Z1744,(R (R Z5289 u109 109) u124 124),Z1744,Z1744⟩,⟨Z2668,(R (R Z5833 u109 109) u120 120),Z2668,Z2668⟩,⟨Z3641,(R Z7075 u16 16),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,Z7334,(R u65 Z34 65)⟩,⟨Z1082,(R (R Z4899 u78 78) u120 120),Z1082,Z1082⟩,⟨Z1998,(R (R Z5429 u27 27) u91 91),Z1998,Z1998⟩,⟨(R u57 Z2918 57),(R Z6302 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4209,(R Z7477 u16 16),(R (R Z279 u78 78) u86 86)⟩,⟨Z1316,(R Z5061 u86 86),Z1316,Z1316⟩,⟨(R u110 Z2181 110),(R (R (R Z5506 u27 27) u91 91) u124 124),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6682,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4604,Z7688,(R (R Z518 u15 15) u27 27)⟩,⟨(R u32 Z1516 32),(R (R (R Z5169 u86 86) u109 109) u124 124),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2413,(R (R Z5729 u109 109) u124 124),Z2413,Z2413⟩,⟨Z3441,Z6892,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z817 1),(R Z4794 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1799,(R (R Z5315 u27 27) u91 91),Z1799,Z1799⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z5859 u120 120),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3708,(R Z7117 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4027 u78 78),Z7386,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1151,(R Z4938 u15 15),Z1151,Z1151⟩,⟨Z2038,(R (R (R Z5457 u27 27) u91 91) u112 112),Z2038,Z2038⟩,⟨(R u121 Z2939 121),Z6394,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z330,(R (R Z4314 u27 27) u91 91),Z7525,Z330⟩,⟨Z1339,(R (R Z5084 u86 86) u120 120),Z1339,Z1339⟩,⟨Z2230,(R Z5551 u109 109),Z2230,Z2230⟩,⟨(R Z3235 u64 64),(R Z6747 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4656 u112 112),Z7736,(R u68 Z574 68)⟩,⟨Z1594,(R (R Z5210 u27 27) u91 91),Z1594,Z1594⟩,⟨Z2581,Z5760,Z2581,Z2581⟩,⟨Z3528,Z6961,Z3528,Z3528⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z4812 u27 27) u78 78) u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1834 4),(R Z5333 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),Z6010,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3739,(R Z7162 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4082 u15 15),(R Z7423 u16 16),(R u68 Z165 68)⟩,⟨Z1179,(R (R Z4972 u15 15) u112 112),Z1179,Z1179⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R (R Z5473 u27 27) u91 91) u109 109),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z2955 57),Z6494,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4359 u27 27) u91 91) u124 124),(R Z7604 u64 64),(R u68 Z378 68)⟩,⟨Z1469,(R (R (R Z5101 u27 27) u86 86) u91 91),Z1469,Z1469⟩,⟨Z2258,(R Z5660 u124 124),Z2258,Z2258⟩,⟨Z3323,Z6796,Z3323,Z3323⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4735 u15 15) u78 78),Z7785,(R (R Z647 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),(R Z5254 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,(R Z5797 u112 112),Z2639,Z2639⟩,⟨Z3593,Z7025,Z3593,Z3593⟩⟩,⟨⟨(R u4 Z976 4),(R Z4849 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1877 53),(R Z5375 u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2761 53),(R Z6098 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3787,(R Z7224 u111 111),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R Z7295 u16 16),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R (R Z4881 u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,(R Z5413 u120 120),Z1963,Z1963⟩,⟨(R u117 Z2846 117),(R Z6230 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4143 u86 86),(R Z7451 u16 16),(R u65 Z214 65)⟩,⟨(R u121 Z1271 121),(R (R Z5040 u15 15) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2157 u46 46),(R (R (R Z5493 u27 27) u91 91) u112 112),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3074 u64 64),Z6630,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z459,Z4530,(R Z7666 u64 64),Z459⟩,⟨(R u32 Z1504 32),(R (R Z5149 u86 86) u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u110 Z2391 110),(R Z5714 u124 124),(R u110 Z2391 110),(R u110 Z2391 110)⟩,⟨Z3390,(R Z6855 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R Z753 u111 111),(R (R (R Z4765 u78 78) u86 86) u124 124),(R Z7840 u111 111),(R Z753 u111 111)⟩,⟨Z1755,(R (R Z5294 u112 112) u120 120),Z1755,Z1755⟩,⟨Z2677,(R Z5838 u112 112),Z2677,Z2677⟩,⟨Z3647,(R Z7080 u16 16),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3882,Z7343,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R (R (R (R Z4906 u15 15) u27 27) u86 86) u91 91),Z1093,Z1093⟩,⟨Z2013,(R (R Z5445 u27 27) u91 91),Z2013,Z2013⟩,⟨(R u57 Z2926 57),(R Z6322 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4238 u120 120),(R (R Z7486 u16 16) u111 111),(R Z303 u15 15)⟩,⟨Z1322,(R (R Z5065 u86 86) u109 109),Z1322,Z1322⟩,⟨Z2191,(R Z5525 u112 112),Z2191,Z2191⟩,⟨(R Z3183 u46 46),(R Z6702 u111 111),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z532,Z4620,(R Z7694 u111 111),Z532⟩,⟨Z1520,(R (R Z5177 u86 86) u112 112),Z1520,Z1520⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5734 u112 112) u120 120),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3456,(R Z6916 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1813,Z1813⟩,⟨(R u53 Z2726 53),(R Z5865 u120 120),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3716,(R Z7127 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4038 u78 78) u124 124),(R Z7397 u64 64),(R u4 Z152 4)⟩,⟨Z1158,(R (R (R Z4954 u15 15) u27 27) u91 91),Z1158,Z1158⟩,⟨Z2047,(R (R (R Z5461 u27 27) u91 91) u124 124),Z2047,Z2047⟩,⟨(R u121 Z2943 121),(R Z6446 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4330 u27 27) u91 91),(R Z7556 u64 64),(R u4 Z341 4)⟩,⟨(R u32 Z1406 32),(R (R (R Z5088 u27 27) u86 86) u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2238 u111 111),(R (R Z5559 u109 109) u112 112),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3246,(R Z6764 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z583 68),(R Z4666 u112 112),Z7746,(R u68 Z583 68)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5214 u27 27) u91 91) u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2600,(R Z5767 u109 109),Z2600,Z2600⟩,⟨Z3534,Z6972,Z3534,Z3534⟩⟩,⟨⟨Z917,(R Z4817 u78 78),Z917,Z917⟩,⟨(R u68 Z1848 68),Z5339,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),Z6030,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3759,(R (R Z7171 u64 64) u111 111),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4098 u15 15),(R Z7429 u16 16),(R u68 Z169 68)⟩,⟨(R u32 Z1184 32),(R (R Z5004 u15 15) u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2086 57),(R (R (R Z5477 u27 27) u91 91) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2979 121),Z6538,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4380,Z7636,(R u1 Z389 1)⟩,⟨Z1473,(R Z5106 u86 86),Z1473,Z1473⟩,⟨Z2267,(R Z5676 u120 120),Z2267,Z2267⟩,⟨Z3341,Z6820,Z3341,Z3341⟩⟩,⟨⟨Z657,(R (R Z4740 u15 15) u78 78),(R Z7796 u64 64),Z657⟩,⟨(R u65 Z1698 65),(R Z5264 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,(R Z5808 u124 124),Z2647,Z2647⟩,⟨Z3613,(R (R Z7035 u64 64) u111 111),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z984 4),(R Z4853 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1900 117),(R Z5383 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2785 117),Z6126,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3803,(R Z7237 u64 64),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R Z7301 u16 16),(R u65 Z25 65)⟩,⟨(R u53 Z1039 53),(R (R Z4888 u78 78) u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u110 Z1968 110),(R (R Z5421 u27 27) u91 91),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z2880 u64 64),Z6270,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z228,(R Z4167 u86 86),(R (R Z7460 u16 16) u64 64),Z228⟩,⟨Z1288,(R (R Z5048 u15 15) u124 124),Z1288,Z1288⟩,⟨(R u110 Z2169 110),(R (R Z5497 u27 27) u91 91),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6652 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z469,Z4552,Z7676,Z469⟩,⟨Z1508,(R (R Z5157 u86 86) u109 109),Z1508,Z1508⟩,⟨(R (R u110 (R Z2400 u78 78) 110) u112 112),Z5719,(R (R u110 (R Z2400 u78 78) 110) u112 112),(R (R u110 (R Z2400 u78 78) 110) u112 112)⟩,⟨Z3417,(R Z6875 u111 111),Z3417,Z3417⟩⟩,⟨⟨(R Z757 u111 111),(R Z4773 u78 78),(R (R Z7847 u64 64) u111 111),(R Z757 u111 111)⟩,⟨Z1763,Z5298,Z1763,Z1763⟩,⟨Z2683,(R (R (R Z5847 u112 112) u120 120) u124 124),Z2683,Z2683⟩,⟨Z3674,Z7089,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3886,(R Z7359 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1100,(R (R (R Z4913 u15 15) u86 86) u109 109),Z1100,Z1100⟩,⟨(R Z2025 u111 111),(R (R Z5449 u27 27) u91 91),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2930 121),(R Z6342 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z315,Z4250,Z7502,Z315⟩,⟨Z1329,(R Z5071 u86 86),Z1329,Z1329⟩,⟨Z2207,(R Z5535 u112 112),Z2207,Z2207⟩,⟨(R u110 Z3200 110),(R Z6716 u16 16),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4634 u109 109) u120 120),(R Z7722 u64 64),(R Z544 u91 91)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5188 u86 86) u120 120),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5747 u120 120) u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3493,Z6930,Z3493,Z3493⟩⟩,⟨⟨Z864,(R (R (R Z4804 u27 27) u78 78) u91 91),Z864,Z864⟩,⟨Z1817,(R (R (R Z5324 u27 27) u91 91) u124 124),Z1817,Z1817⟩,⟨(R u53 Z2735 53),Z5954,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3726,(R Z7134 u111 111),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4056 u15 15),(R Z7405 u16 16),(R u4 Z156 4)⟩,⟨Z1164,(R (R (R (R Z4958 u15 15) u27 27) u91 91) u109 109),Z1164,Z1164⟩,⟨Z2053,(R (R (R Z5465 u27 27) u91 91) u109 109),Z2053,Z2053⟩,⟨(R u57 Z2947 57),Z6456,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4343 u27 27) u91 91) u112 112),(R Z7575 u111 111),(R u68 Z361 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5093 u27 27) u86 86) u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2242,(R Z5570 u112 112),Z2242,Z2242⟩,⟨(R Z3261 u111 111),(R Z6782 u16 16),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4682 u124 124),Z7757,(R u68 Z590 68)⟩,⟨(R u32 Z1608 32),(R (R (R Z5218 u27 27) u91 91) u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2607,(R (R Z5783 u120 120) u124 124),Z2607,Z2607⟩,⟨Z3566,(R Z6991 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z956,(R (R Z4823 u78 78) u124 124),Z956,Z956⟩,⟨(R u68 Z1857 68),(R Z5359 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,Z6050,Z2753,Z2753⟩,⟨Z3763,(R Z7191 u16 16),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4108 u15 15) u120 120),(R Z7434 u16 16),(R u68 Z173 68)⟩,⟨(R u32 Z1197 32),(R (R Z5017 u15 15) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2100 57),(R (R (R (R Z5481 u27 27) u91 91) u109 109) u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2999,Z6550,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z415 65),Z4470,Z7641,(R u65 Z415 65)⟩,⟨Z1481,(R (R Z5112 u86 86) u124 124),Z1481,Z1481⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R Z5689 u112 112) u120 120),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3355,Z6827,Z3355,Z3355⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R (R Z4748 u15 15) u78 78) u124 124),(R Z7811 u64 64),(R (R Z675 u16 16) u46 46)⟩,⟨Z1720,Z5268,Z1720,Z1720⟩,⟨Z2659,(R (R Z5818 u109 109) u112 112),Z2659,Z2659⟩,⟨Z3617,(R Z7053 u16 16),Z3617,Z3617⟩⟩,⟨⟨(R u4 Z990 4),(R Z4857 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),(R (R Z5390 u109 109) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2808 53),Z6146,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3826,(R Z7254 u111 111),Z3826,Z3826⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31571 ok31571)
