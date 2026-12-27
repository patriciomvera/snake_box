import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s14417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 882798996190953514) (lf 57349) (lf 57349)) (lf 11216124835161333661736) (lf 16175194347) (lf 954862088323760168)) (node (node (lf 11476885643) (lf 11140530214) (lf 11476885643) (lf 11476885643)) (lf 138551351550132) (lf 139105067245757) (lf 17047388286)) (node (node (lf 157234323775510) (lf 13154877508) (lf 157234323775510) (lf 157234323775510)) (lf 132506252353743) (lf 3195205) (lf 9127264264)) (node (lf 1044928033423917192) (lf 7315693605) (lf 139653010448510) (lf 792721504877281294))) (node (node (node (lf 1597587) (lf 11946688562) (lf 1597587) (lf 1597587)) (lf 133052988022946) (lf 62129856716849) (lf 98967589650476)) (node (node (lf 5435940877) (lf 801737494453698608) (lf 5435940877) (lf 5435940877)) (lf 140200686117023) (lf 9408965512754617893054) (lf 116009483894820)) (node (lf 352291) (lf 729111) (lf 3195245) (lf 103364831576076)) (node (lf 59926672416781) (lf 16040927463) (lf 954862087250018328) (lf 90169885884436))) (node (node (node (lf 10000375941) (lf 1099005863165591656) (lf 10000375941) (lf 10000375941)) (lf 103915996995749) (lf 1675403390463279156) (lf 105565196386356)) (node (node (lf 117110136283269) (lf 8707800048277673082928) (lf 117110136283269) (lf 117110136283269)) (lf 106115624206496) (lf 3359007) (lf 1004407182319927344)) (node (lf 10847144904496058220550) (lf 14564368585) (lf 3408255) (lf 765688906225369100)) (node (lf 8707709976289488486564) (lf 16175145129) (lf 1144037460855996440) (lf 1098959680723943444))) (node (node (node (lf 92919001325703) (lf 801730897383931940) (lf 92919001325703) (lf 92919001325703)) (lf 4362543157) (lf 1040503) (lf 16913006656)) (node (node (lf 10330573028832560988180) (lf 8707908135768241799218) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 128106595147913) (lf 3244331) (lf 720657313366704136)) (node (lf 31339370061833) (lf 123709958062288) (lf 1080958479508570156) (lf 855760899175546892)) (node (lf 12819193999) (lf 1941613) (lf 9371756724247253647390) (lf 1062939682751217700)))) (node (node (node (node (lf 1106053) (lf 11409817642) (lf 1106053) (lf 1106053)) (lf 12953460905) (lf 16175194319) (lf 1008911880922071080)) (node (node (lf 94567463469188) (lf 7010555475006696325162) (lf 94567463469188) (lf 94567463469188)) (lf 532543) (lf 139105000128700) (lf 16913399920)) (node (node (lf 8191210140077751713934) (lf 15973449838) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 131956429430990) (lf 3342661) (lf 720657313635139596)) (node (lf 10994736873683535806474) (lf 16443580645) (lf 9371657641756916432920) (lf 765699907515662356))) (node (node (node (lf 1409359877) (lf 127554087092280) (lf 1409359877) (lf 1409359877)) (lf 1482805) (lf 62129454063665) (lf 109962706092076)) (node (node (lf 5436219401) (lf 8781451916583824146480) (lf 5436219401) (lf 5436219401)) (lf 35738356228145) (lf 3285391) (lf 1004396186398179364)) (node (lf 1466531) (lf 2023641) (lf 3285391) (lf 1098966279404814348)) (node (lf 103915460059301) (lf 1908841) (lf 1008911879848329240) (lf 6567833605142233874452))) (node (node (node (lf 13221666949) (lf 6494019616045590200356) (lf 13221666949) (lf 13221666949)) (lf 134702859460773) (lf 16443662549) (lf 14228553780)) (node (node (lf 954862087049461892) (lf 8781695110963702595632) (lf 954862087049461892) (lf 954862087049461892)) (lf 1630403) (lf 3490079) (lf 14161428530)) (node (lf 31338833174565) (lf 1843417) (lf 123156242300952) (lf 93467883945996)) (node (lf 8707709976289488437388) (lf 7449976939) (lf 6641584558137745408030) (lf 104463537258516))) (node (node (node (lf 900803497552822404) (lf 9002812838871671652388) (lf 900803497552822404) (lf 900803497552822404)) (lf 4362543129) (lf 16577896681) (lf 138553499058240)) (node (node (lf 88520954929289) (lf 134152364916786) (lf 88520954929289) (lf 88520954929289)) (lf 128107132035209) (lf 3244337) (lf 792721504474628104)) (node (lf 97318121824421) (lf 942183) (lf 12886237248) (lf 1062952875548573708)) (node (lf 16040386703) (lf 132507057873069) (lf 14228373534) (lf 765703206855852070)))) (node (node (node (node (lf 1597573) (lf 1044931881311469616) (lf 1597573) (lf 1597573)) (lf 132503030833321) (lf 17114718439) (lf 139649252048936)) (node (node (lf 94567463469188) (lf 7010564482205951082538) (lf 94567463469188) (lf 94567463469188)) (lf 8523358271) (lf 210015244697662) (lf 16913268948)) (node (node (lf 123708011454617) (lf 130855037943876) (lf 123708011454617) (lf 123708011454617)) (lf 1728707) (lf 3514795) (lf 8707529812508821061644)) (node (lf 26941055131685) (lf 15906676933) (lf 9371702677753190219800) (lf 1044923084413141012))) (node (node (node (lf 4630618117) (lf 129754989854828) (lf 4630618117) (lf 4630618117)) (lf 29140480991253) (lf 132506789224625) (lf 16912842796)) (node (node (lf 12013707411) (lf 1062946276330897456) (lf 12013707411) (lf 12013707411)) (lf 175926223028272) (lf 3211529) (lf 1062972118612672548)) (node (lf 88255274414894044026257412) (lf 1827015) (lf 3309941) (lf 6567779557548658819084)) (node (lf 130304812884139) (lf 13282160193960348811304) (lf 14228324376) (lf 8781442893991406600212))) (node (node (node (lf 2617368583) (lf 8707628904894762926116) (lf 2617368583) (lf 2617368583)) (lf 1098981675319574676) (lf 16980549845) (lf 123159530864692)) (node (node (lf 253975) (lf 103366038847538) (lf 253975) (lf 253975)) (lf 125908377215173) (lf 3309861) (lf 1826872)) (node (lf 57727649128487) (lf 2056395) (lf 774708756708950046) (lf 7010555458514021908492)) (node (lf 12819243175) (lf 16846266603) (lf 954857689606094878) (lf 8781713109969049321492))) (node (node (node (lf 2885787659) (lf 11006312484) (lf 2885787659) (lf 2885787659)) (lf 4228276267) (lf 135256306680024) (lf 1144052856703139904)) (node (node (lf 972865490711134356) (lf 13959299128) (lf 972865490711134356) (lf 972865490711134356)) (lf 131405666967695) (lf 3391803) (lf 1098966279136378888)) (node (lf 128104984289447) (lf 1990885) (lf 138551552901184) (lf 114358605185036)) (node (lf 3288703017) (lf 1135039063399416036) (lf 123159530684446) (lf 1044926383753330726)))) (node (node (node (node (lf 1204363) (lf 936846589766008882) (lf 1204363) (lf 1204363)) (lf 1466419) (lf 62129856946257) (lf 138553498861608)) (node (node (lf 13892837519) (lf 11408965674) (lf 13892837519) (lf 13892837519)) (lf 8523341855) (lf 1148555360443678942) (lf 950349690724188172)) (node (node (lf 123158188531870) (lf 8781713156148537688168) (lf 123158188531870) (lf 123158188531870)) (lf 972894631594852500) (lf 3228009) (lf 765699906978791436)) (node (lf 59926403964965) (lf 15369543845) (lf 1008900884731887640) (lf 6493992585651732906004))) (node (node (node (lf 9463472261) (lf 12751994942) (lf 9463472261) (lf 9463472261)) (lf 64325255864357) (lf 7852679219) (lf 138552693588012)) (node (node (lf 10182836929063844724740) (lf 12617908272) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 106115691323553) (lf 3293461) (lf 14161362986)) (node (lf 8412526040113757855906) (lf 2023575) (lf 3219847) (lf 8707601870102859120652)) (node (lf 130304007577741) (lf 15638257833) (lf 138552693424152) (lf 8707664924895688933396))) (node (node (node (lf 2751668233) (lf 846773497975144484) (lf 2751668233) (lf 2751668233)) (lf 4228325415) (lf 16443416757) (lf 1144037462735044660)) (node (node (lf 1253401) (lf 855787295239290930) (lf 1253401) (lf 1253401)) (lf 5302198343) (lf 3227943) (lf 6051162634893771505672)) (node (lf 31339370061861) (lf 1843423) (lf 138549405138974) (lf 846774595876175884)) (node (lf 16040583345) (lf 16040943819) (lf 7084360459103108497438) (lf 765702107344224292))) (node (node (node (lf 11476770955) (lf 104464611000356) (lf 11476770955) (lf 11476770955)) (lf 139101174472885) (lf 16980599027) (lf 15034073166)) (node (node (lf 86871821664394) (lf 15838576696) (lf 86871821664394) (lf 86871821664394)) (lf 1712209) (lf 3440961) (lf 765686707202113544)) (node (lf 128104447385737) (lf 7047258181) (lf 2064579) (lf 846758103335731214)) (node (lf 4362477609) (lf 1135039063399366828) (lf 1144037461258649630) (lf 792727003643379754))))) (node (node (node (node (node (lf 90117) (lf 1044928582776586282) (lf 90117) (lf 90117)) (lf 11879686313) (lf 140203907735783) (lf 1008905283852206120)) (node (node (lf 13624500363) (lf 12617826342) (lf 13624500363) (lf 13624500363)) (lf 138551351550124) (lf 139105067180221) (lf 16107962480)) (node (node (lf 105014166282383) (lf 13960183888) (lf 105014166282383) (lf 105014166282383)) (lf 132506252353737) (lf 3227973) (lf 12617580552)) (node (lf 1044931881915957384) (lf 7852564549) (lf 6346391613663047041048) (lf 12617629710))) (node (node (node (lf 7158066364012550996100) (lf 12617777208) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1089970077883973778) (lf 62129722695761) (lf 1008905284120641580)) (node (node (lf 3288457225) (lf 7010564485504485965872) (lf 3288457225) (lf 3288457225)) (lf 17114325151) (lf 3162371) (lf 122606553661476)) (node (lf 1351843) (lf 974871) (lf 3244397) (lf 882793497290637324)) (node (lf 59926403915789) (lf 16577798375) (lf 1008905282778464280) (lf 7010510426915794632724))) (node (node (node (lf 11074117765) (lf 15570567272) (lf 11074117765) (lf 11074117765)) (lf 134702322573477) (lf 1675403390463279156) (lf 1008911881727377460)) (node (node (lf 810731505810817156) (lf 8781587024572645507120) (lf 810731505810817156) (lf 810731505810817156)) (lf 106115489988768) (lf 3408159) (lf 14161412144)) (node (lf 1035920284480454790) (lf 1777877) (lf 3506559) (lf 846770197829599244)) (node (lf 8707655931444491223180) (lf 15638012073) (lf 1135039057694162968) (lf 9932570644))) (node (node (node (lf 92919001325701) (lf 846774597486788644) (lf 92919001325701) (lf 92919001325701)) (lf 3825639465) (lf 2023667) (lf 123159530963008)) (node (node (lf 10330573028832560988168) (lf 8781695112063214223410) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 128107132035269) (lf 3326251) (lf 738678308946083848)) (node (lf 57728186064937) (lf 123709958062240) (lf 1080971124496269356) (lf 1062926485121597452)) (node (lf 16040419471) (lf 13429734148749317144620) (lf 8855301933377975222302) (lf 1071946882005975076)))) (node (node (node (node (lf 1138821) (lf 801737501433020464) (lf 1138821) (lf 1138821)) (lf 16174686377) (lf 140203773485263) (lf 8855301938875533361192)) (node (node (lf 9463480452) (lf 8707655929791062081578) (lf 9463480452) (lf 9463480452)) (lf 4362592287) (lf 139105000063164) (lf 17047715966)) (node (node (lf 106113677910169) (lf 16376103028) (lf 106113677910169) (lf 106113677910169)) (lf 1080987069898670280) (lf 3457359) (lf 6272559594774731063308)) (node (lf 15772000427) (lf 15638241477) (lf 6641584554839210524696) (lf 792721505279934484))) (node (node (node (lf 2483101701) (lf 129753110380600) (lf 2483101701) (lf 2483101701)) (lf 31339638579237) (lf 132507192107241) (lf 954873083708637228)) (node (node (lf 1225023082331226120) (lf 97868346441776) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 1441187619047669808) (lf 3318163) (lf 950356289404665892)) (node (lf 29140078370853) (lf 1777815) (lf 3342703) (lf 10738565132)) (node (lf 95119232770189) (lf 13282160193960349040680) (lf 8855301930079440338968) (lf 792714902036152340))) (node (node (node (lf 13221798021) (lf 6567806592340562624548) (lf 13221798021) (lf 13221798021)) (lf 134702322458773) (lf 16443662517) (lf 15033860148)) (node (node (lf 954862087250813060) (lf 8781713125362212110384) (lf 954862087250813060) (lf 954862087250813060)) (lf 1613893) (lf 3178789) (lf 14966734898)) (node (lf 57727112241189) (lf 15101272217) (lf 138549405089816) (lf 6567833600744187363340)) (node (lf 11879669927) (lf 7315742763) (lf 1134999475677626398) (lf 114359142055956))) (node (node (node (lf 900812293645844612) (lf 97867541135396) (lf 900812293645844612) (lf 900812293645844612)) (lf 3825541145) (lf 135256306680024) (lf 1144037463540351040)) (node (node (lf 88520954912905) (lf 1540152) (lf 88520954912905) (lf 88520954912905)) (lf 8560262138234951729288) (lf 3375413) (lf 87970057486344)) (node (lf 92919941079177) (lf 106994141370981130044981282) (lf 13087801408) (lf 12617613324)) (node (lf 16040583311) (lf 139104127639725) (lf 16912728094) (lf 792724804620124198)))) (node (node (node (node (lf 1138823) (lf 1062946279820984368) (lf 1138823) (lf 1138823)) (lf 132504104607917) (lf 17114718415) (lf 123159530766376)) (node (node (lf 11543879812) (lf 8707664936990316838954) (lf 11543879812) (lf 11543879812)) (lf 69823350956063) (lf 210015244632126) (lf 139653010849918)) (node (node (lf 105563922088088) (lf 8707908152260916215888) (lf 105563922088088) (lf 105563922088088)) (lf 1728659) (lf 3195235) (lf 81373255860236)) (node (lf 26941055131661) (lf 15906676901) (lf 7379472332187444281368) (lf 1062937482922655764))) (node (node (node (lf 2483200005) (lf 1540256) (lf 2483200005) (lf 2483200005)) (lf 64324987412517) (lf 1085498367919587504) (lf 139649520484396)) (node (node (lf 12013723795) (lf 1071953475719856176) (lf 12013723795) (lf 12013723795)) (lf 1441187619047669808) (lf 3293449) (lf 14966620196)) (node (lf 99517413531813) (lf 2023647) (lf 3252619) (lf 738667308461096972)) (node (lf 130303739125901) (lf 13282160193960214593576) (lf 15033630744) (lf 96766955749396))) (node (node (node (lf 9597689991) (lf 93469494558756) (lf 9597689991) (lf 9597689991)) (lf 1098981675319459988) (lf 16980549813) (lf 1144030865665278004)) (node (node (lf 10268893331) (lf 1062947375842525234) (lf 10268893331) (lf 10268893331)) (lf 1026930679425286276) (lf 3326245) (lf 1728700)) (node (lf 31338833174537) (lf 1663131) (lf 878296495940796446) (lf 8707655913298387664908)) (node (lf 11879637135) (lf 15906726091) (lf 1008900885134540830) (lf 129752305074196))) (node (node (node (lf 2885804043) (lf 1062952877159186468) (lf 2885804043) (lf 2885804043)) (lf 21072691250) (lf 16510681304) (lf 14228717640)) (node (node (lf 972861642219094152) (lf 1062977062656868408) (lf 972861642219094152) (lf 972861642219094152)) (lf 8781650092566125297806) (lf 3350935) (lf 10738532360)) (node (lf 128104447402121) (lf 1990891) (lf 1736867) (lf 129751768203276)) (node (lf 4362477613) (lf 1080994218402152620) (lf 138552693473310) (lf 1062940782262845478)))) (node (node (node (node (lf 1335435) (lf 1044932980823097394) (lf 1335435) (lf 1335435)) (lf 434227) (lf 62129856946225) (lf 1144037461929738280)) (node (node (lf 927828394254614662) (lf 12617859114) (lf 927828394254614662) (lf 927828394254614662)) (lf 8523341855) (lf 1148555360443547838) (lf 1004392886252634124)) (node (node (lf 123158188531864) (lf 134156257230956) (lf 123158188531864) (lf 123158188531864)) (lf 1098997070630109332) (lf 3309929) (lf 792721504743063564)) (node (lf 59926403964941) (lf 7449944167) (lf 9371720692151699734552) (lf 6567779561946705330196))) (node (node (node (lf 10000343173) (lf 1062957274937262148) (lf 10000343173) (lf 10000343173)) (lf 64325255864341) (lf 16443662515) (lf 1144030865128407084)) (node (node (lf 117108257235091) (lf 8707718983484380266544) (lf 117108257235091) (lf 117108257235091)) (lf 106115557105825) (lf 3375385) (lf 1004400585250062384)) (node (lf 8412490009117514285188) (lf 9076798002143725928598) (lf 3416479) (lf 90169349013516)) (node (lf 103915460010125) (lf 16175145189) (lf 1144030863786229784) (lf 9002812830075578630164))) (node (node (node (lf 4899151881) (lf 7010555471708161441828) (lf 4899151881) (lf 4899151881)) (lf 4228276263) (lf 139104664461525) (lf 1144052855897833524)) (node (node (lf 31337759285257) (lf 12617924658) (lf 31337759285257) (lf 31337759285257)) (lf 13893181639) (lf 3309863) (lf 630578718380752904)) (node (lf 26940786647049) (lf 1827023) (lf 116559776604204) (lf 7010564465713276665868)) (node (lf 12819194023) (lf 16040943787) (lf 954862087652671518) (lf 792723705108496420))) (node (node (node (lf 13624254603) (lf 114360215797796) (lf 13624254603) (lf 13624254603)) (lf 139101174472877) (lf 16980599019) (lf 1835220)) (node (node (lf 19059081228) (lf 16375513144) (lf 19059081228) (lf 19059081228)) (lf 7583965263) (lf 3522881) (lf 7010555456314998652936)) (node (lf 128104984289417) (lf 7047258149) (lf 15034122435) (lf 738678309348737038)) (node (lf 62126769446953) (lf 69826572574799) (lf 1144052854421438494) (lf 801734202898137130))))) (node (node (node (node (node (lf 90119) (lf 1062942981286101034) (lf 90119) (lf 90119)) (lf 12953460909) (lf 16175194343) (lf 9371756729744811786280)) (node (node (lf 1155085) (lf 6567833617236861780010) (lf 1155085) (lf 1155085)) (lf 138551150149804) (lf 139104664527037) (lf 2064608)) (node (node (lf 8191210140627843104918) (lf 15570796648) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 123159329751240) (lf 3260741) (lf 104462731952136)) (node (lf 1044931881915941000) (lf 6778560549) (lf 6641539518842936737816) (lf 738678309751390228))) (node (node (node (lf 1089541) (lf 104464342564920) (lf 1089541) (lf 1089541)) (lf 1089970077883973778) (lf 62129722695729) (lf 9371756731943835041836)) (node (node (lf 5436219407) (lf 8560090987698906873904) (lf 5436219407) (lf 5436219407)) (lf 139650863194270) (lf 3187075) (lf 122607358967856)) (node (lf 1368227) (lf 1540295949652901910) (lf 3342701) (lf 1044923083876270092)) (node (lf 97318390292645) (lf 15638257863) (lf 1135006072344838168) (lf 6494019607249497178132))) (node (node (node (lf 13221601413) (lf 15839002732) (lf 13221601413) (lf 13221601413)) (lf 134702322573461) (lf 204517015322676) (lf 1135012671293751348)) (node (node (lf 954846693886673028) (lf 114361021104176) (lf 954846693886673028) (lf 954846693886673028)) (lf 565315) (lf 3440927) (lf 14966718512)) (node (lf 1384489) (lf 14564368537) (lf 3539327) (lf 7010528436916257636364)) (node (lf 8707709976289488486540) (lf 8855486620552901755048) (lf 9372026936926361485336) (lf 12617678868))) (node (node (node (lf 110512261243017) (lf 7010564478907416199204) (lf 110512261243017) (lf 110512261243017)) (lf 3825639449) (lf 2089207) (lf 1144030866470584384)) (node (node (lf 10330573028832560971784) (lf 8781713126461723738162) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 114912455598217) (lf 3178801) (lf 747685508200841224)) (node (lf 57727649128457) (lf 843877) (lf 123157383241780) (lf 9395699724)) (node (lf 12819161231) (lf 13429734148749317144620) (lf 1135012669817356318) (lf 1098968479770247204)))) (node (node (node (node (lf 1204357) (lf 96767761121328) (lf 1204357) (lf 1204357)) (lf 16174817457) (lf 17114718443) (lf 14228455464)) (node (node (lf 94567463469188) (lf 96768432144426) (lf 94567463469188) (lf 94567463469188)) (lf 8523358271) (lf 139104597409980) (lf 138553499172942)) (node (node (lf 123705863954585) (lf 129755123646526) (lf 123705863954585) (lf 123705863954585)) (lf 131956429430984) (lf 3359063) (lf 6493920523659648335884)) (node (lf 1053936882281627786) (lf 15638241445) (lf 7379454317788934766616) (lf 801728704534691860))) (node (node (node (lf 4630585349) (lf 134151156957240) (lf 4630585349) (lf 4630585349)) (lf 31339638579221) (lf 132507192107217) (lf 113261241024556)) (node (node (lf 3422724115) (lf 855780690384846896) (lf 3422724115) (lf 3422724115)) (lf 1441187619047669808) (lf 3350935) (lf 1004399484933111844)) (node (lf 88255274378863047984037892) (lf 1728711) (lf 3482023) (lf 6272631652368769122316)) (node (lf 130303739125925) (lf 108807456308923179341512744) (lf 1135012669414703128) (lf 8560081965106489327636))) (node (node (node (lf 1006706695) (lf 765702100364902436) (lf 1006706695) (lf 1006706695)) (lf 846776247694688404) (lf 139104664576213) (lf 16912908340)) (node (node (lf 2080579607) (lf 129754184122416) (lf 2080579607) (lf 2080579607)) (lf 11953940559313576148996) (lf 3195173) (lf 129757338239032)) (node (lf 31339370061863) (lf 14564270233) (lf 138551552573464) (lf 792710503989641228)) (node (lf 11879669903) (lf 7449960491) (lf 6641602572536254922782) (lf 8707908119275567382548))) (node (node (node (lf 900812294652502150) (lf 1062939679261130788) (lf 900812294652502150) (lf 900812294652502150)) (lf 35737953542185) (lf 16510779624) (lf 1135039060378517568)) (node (node (lf 119307817394313) (lf 1062953972912341048) (lf 119307817394313) (lf 119307817394313)) (lf 1695823) (lf 3408183) (lf 1044923083607834632)) (node (lf 128104447402149) (lf 1892581) (lf 1080969474624847936) (lf 8707718963693170966540)) (node (lf 855780697633505422) (lf 132507057823917) (lf 139648580960286) (lf 801732003874881574)))) (node (node (node (node (lf 1335431) (lf 1098975076840013872) (lf 1335431) (lf 1335431)) (lf 132504104607913) (lf 1974385) (lf 1144030864859971624)) (node (node (lf 5301854223) (lf 97867943788586) (lf 5301854223) (lf 5301854223)) (lf 516127) (lf 140204578889967) (lf 138554573062256)) (node (node (lf 123156108132504) (lf 8781695128555888640080) (lf 123156108132504) (lf 123156108132504)) (lf 134704470204565) (lf 3178857) (lf 738678309214519308)) (node (lf 59926672416811) (lf 16443547845) (lf 94568200896536) (lf 1098966279941685268))) (node (node (node (lf 4630683653) (lf 936853186835775550) (lf 4630683653) (lf 4630683653)) (lf 64324987412501) (lf 1085498367919390896) (lf 123159530799148)) (node (node (lf 1220629) (lf 11811618864) (lf 1220629) (lf 1220629)) (lf 106115691421873) (lf 3326217) (lf 122606955462698)) (node (lf 125905692598437) (lf 2023623) (lf 3449251) (lf 846766899294666764)) (node (lf 103915728511141) (lf 16175145191) (lf 16912678936) (lf 801722101290909716))) (node (node (node (lf 11208302727) (lf 6567833613938326896676) (lf 11208302727) (lf 11208302727)) (lf 4228325427) (lf 16443547861) (lf 1080987067951743028)) (node (node (lf 10671562903) (lf 1098976173398360114) (lf 10671562903) (lf 10671562903)) (lf 8412670170696942895236) (lf 3162407) (lf 1827004)) (node (lf 57728185999399) (lf 2056347) (lf 810737553727979550) (lf 9002803818478277361676)) (node (lf 16040468647) (lf 15906726059) (lf 1135001674700914718) (lf 134150351650836))) (node (node (node (lf 9597722763) (lf 12617809956) (lf 9597722763) (lf 9597722763)) (lf 21072691242) (lf 16376463576) (lf 15034024008)) (node (node (lf 972865490711134344) (lf 1071984262045827128) (lf 972865490711134344) (lf 972865490711134344)) (lf 8781650092566125265038) (lf 3375425) (lf 90169080578056)) (node (lf 97318121808009) (lf 8929278100447367282850) (lf 1736899) (lf 130851279847436)) (node (lf 62126769446957) (lf 1135039063399415980) (lf 1144030864188882974) (lf 1098969579281874982)))) (node (node (node (node (lf 1597579) (lf 1062947379332612146) (lf 1597579) (lf 1597579)) (lf 133602810945683) (lf 62129856913489) (lf 1144052855092527144)) (node (node (lf 1006739465) (lf 104465013653546) (lf 1006739465) (lf 1006739465)) (lf 12953575583) (lf 1148555359906676926) (lf 116007872430092)) (node (lf 303139) (lf 9002984002601856041108) (lf 3342697) (lf 801728703997820940)) (node (lf 26941055082509) (lf 7047274535) (lf 7084360455804573614104) (lf 738671706507608084))) (node (node (node (lf 11074084997) (lf 13154648132) (lf 11074084997) (lf 11074084997)) (lf 64324987297813) (lf 16577880243) (lf 1144037462198173740)) (node (node (lf 117108257235077) (lf 104465416306736) (lf 117108257235077) (lf 117108257235077)) (lf 106115624304816) (lf 3424537) (lf 122607358115888)) (node (lf 8412526037914533249156) (lf 5973286937) (lf 3359103) (lf 6494019602851450667020)) (node (lf 130303739076749) (lf 15638241449) (lf 1080987066072694808) (lf 97866467393556))) (node (node (node (lf 4899282953) (lf 8707655926492527198244) (lf 4899282953) (lf 4899282953)) (lf 11437512784544570687526) (lf 139104664330421) (lf 14228652096)) (node (node (lf 10330428896601853558792) (lf 8707718984583891894322) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1646665) (lf 3326247) (lf 76974940848136)) (node (lf 57727649128485) (lf 2089183) (lf 116561320181804) (lf 8707664920497642422284)) (node (lf 11476983951) (lf 16846250155) (lf 1008905283181117470) (lf 90170691354660))) (node (node (node (lf 10403045515) (lf 129753378816036) (lf 10403045515) (lf 10403045515)) (lf 139100905971885) (lf 17114816755) (lf 16107864176)) (node (node (lf 1302559) (lf 936853188714823742) (lf 1302559) (lf 1302559)) (lf 7583965257) (lf 3547567) (lf 96766150443016)) (node (lf 792726454291169416) (lf 7852630117) (lf 16913268899) (lf 747685508603494414)) (node (lf 7583703081) (lf 13503521126143666995278) (lf 6641602578033813061672) (lf 93469226237994))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1098971778305130538) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16174686381) (lf 17114734831) (lf 105564391079976)) (node (node (lf 368653) (lf 792726996664057898) (lf 368653) (lf 368653)) (lf 1564735) (lf 139105000128748) (lf 17047486590)) (node (node (lf 8191210140627843072142) (lf 15839232108) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 131955422773448) (lf 3293509) (lf 114358336749576)) (node (lf 1400875) (lf 15906709733) (lf 1008893188150378520) (lf 747685509006147604))) (node (node (node (lf 872488965) (lf 114359947362360) (lf 872488965) (lf 872488965)) (lf 133052920774802) (lf 62129722499121) (lf 105564659515436)) (node (node (lf 3288440841) (lf 8707664940288851722288) (lf 3288440841) (lf 3288440841)) (lf 1581121) (lf 3252619) (lf 129757338665068)) (node (lf 1400995) (lf 1777863) (lf 3162479) (lf 1062937482385784844)) (node (lf 97318390292621) (lf 15638257831) (lf 954868684319883288) (lf 8707628896098669903892))) (node (node (node (lf 11074183301) (lf 16375873652) (lf 11074183301) (lf 11074183301)) (lf 103915996881045) (lf 16980549875) (lf 109963242962996)) (node (node (lf 954862087250813074) (lf 8707908134668730171440) (lf 954862087250813074) (lf 954862087250813074)) (lf 1614019) (lf 3473695) (lf 1062972119552196658)) (node (lf 26940786663461) (lf 15101272265) (lf 810737553325326360) (lf 8707628891700623392780)) (node (lf 8707709974640019669132) (lf 1925227) (lf 1144052854018785304) (lf 8707718968091217477652))) (node (node (node (lf 756688309476966532) (lf 8707664933691781955620) (lf 756688309476966532) (lf 756688309476966532)) (lf 4362543145) (lf 2023655) (lf 1080987068757049408)) (node (node (lf 88520954929301) (lf 129754318340146) (lf 88520954929301) (lf 88520954929301)) (lf 128106595131529) (lf 3211569) (lf 765699906710355976)) (node (lf 57728185999369) (lf 876647) (lf 1144013272338382900) (lf 855787292689154060)) (node (lf 16040583335) (lf 139104396091627) (lf 9371810767442782191646) (lf 11007164452)))) (node (node (node (node (lf 1335429) (lf 882802294725836848) (lf 1335429) (lf 1335429)) (lf 106114751766697) (lf 140203773452495) (lf 16912810024)) (node (node (lf 11543879818) (lf 846774597889441834) (lf 11543879818) (lf 11543879818)) (lf 4362592287) (lf 2089087) (lf 131956429455472)) (node (node (lf 123708011454623) (lf 134153170223166) (lf 123708011454623) (lf 123708011454623)) (lf 1745107) (lf 3318163) (lf 666609714423037964)) (node (lf 1417261) (lf 16443613413) (lf 1008898685708599320) (lf 87970862792724))) (node (node (node (lf 2483134469) (lf 1310776) (lf 2483134469) (lf 2483134469)) (lf 64325255864371) (lf 132507192074449) (lf 131952938975276)) (node (node (lf 10403094675) (lf 1044931877552980016) (lf 10403094675) (lf 10403094675)) (lf 175926223028280) (lf 3178761) (lf 1062965521542905892)) (node (lf 88255274414891845003001860) (lf 2023635) (lf 3277173) (lf 6493992581253686394892)) (node (lf 103915460059277) (lf 13282128667113555558440) (lf 9371810764144247308312) (lf 8707655917696434176020))) (node (node (node (lf 2617319431) (lf 7010528450110397169700) (lf 2617319431) (lf 2617319431)) (lf 1098981675319574692) (lf 16980549861) (lf 139650057355316)) (node (node (lf 204823) (lf 134152230699056) (lf 204823) (lf 204823)) (lf 1459221259480481796) (lf 3227941) (lf 1728568)) (node (lf 26940786663433) (lf 1777817) (lf 1144021517937393688) (lf 846773496364531724)) (node (lf 16040468651) (lf 16040960235) (lf 94568603549726) (lf 8781695095570539806740))) (node (node (node (lf 900812294652502148) (lf 1098968476816965668) (lf 900812294652502148) (lf 900812294652502148)) (lf 31339638497305) (lf 16510779608) (lf 9372026958916594040896)) (node (node (lf 720660063086346376) (lf 12751192120) (lf 720660063086346376) (lf 720660063086346376)) (lf 1504262754050629646) (lf 3359035) (lf 1062937482117349384)) (node (lf 97318121824393) (lf 1925349) (lf 138551351337024) (lf 104463000387596)) (node (lf 1450033) (lf 139104127590573) (lf 1135020366398865438) (lf 91270202982438)))) (node (node (node (node (lf 1597575) (lf 11812470832) (lf 1597575) (lf 1597575)) (lf 1080969475564863656) (lf 62129856946281) (lf 1080987067146436648)) (node (node (lf 10671480967) (lf 1062942977796014122) (lf 10671480967) (lf 10671480967)) (lf 1040447) (lf 140204578824383) (lf 139654889996414)) (node (node (lf 1008911880453079192) (lf 8781713142954398154832) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1098997070630109380) (lf 3211625) (lf 747685508469276684)) (node (lf 24741897609229) (lf 16443547813) (lf 954857689203441688) (lf 10738630676))) (node (node (node (lf 4630814725) (lf 1098982773421408318) (lf 4630814725) (lf 4630814725)) (lf 31339638464533) (lf 1085497268139327664) (lf 1080980470345105452)) (node (node (lf 3556974613) (lf 1062952877964492848) (lf 3556974613) (lf 3556974613)) (lf 106115691421857) (lf 3457297) (lf 1004407181917274154)) (node (lf 6641602578041397330052) (lf 1630359) (lf 3187075) (lf 7010501415318493364236)) (node (lf 97318390243469) (lf 15638257865) (lf 123159530635288) (lf 7010564470111323176980))) (node (node (node (lf 1122313) (lf 792723698129174564) (lf 1122313) (lf 1122313)) (lf 3825623079) (lf 16443547829) (lf 138553498959924)) (node (node (lf 711652314142883974) (lf 11945836594) (lf 711652314142883974) (lf 711652314142883974)) (lf 1026937276495052932) (lf 3211559) (lf 720652915320127496)) (node (lf 57727112241161) (lf 1126021966727823514) (lf 123156242350110) (lf 96766418878476)) (node (lf 12819243151) (lf 16846282987) (lf 9371720695450234617886) (lf 747687708834709540))) (node (node (node (lf 10403029131) (lf 8707718976887310499876) (lf 10403029131) (lf 10403029131)) (lf 106115557138605) (lf 17114833147) (lf 14228766798)) (node (node (lf 972865490711117960) (lf 1071986461069115448) (lf 972865490711117960) (lf 972865490711117960)) (lf 8781650092016033906830) (lf 3408193) (lf 7010510420318724866056)) (node (lf 128104984289445) (lf 7315726437) (lf 2064547) (lf 134149814779916)) (node (lf 7583703085) (lf 1135037413930598572) (lf 138553498779678) (lf 11141382182)))) (node (node (node (node (lf 1335443) (lf 1098976176351641650) (lf 1335443) (lf 1335443)) (lf 98968060313746) (lf 62129856913457) (lf 7084360466799689891884)) (node (node (lf 3288457229) (lf 129753781469226) (lf 3288457229) (lf 3288457229)) (lf 17114341567) (lf 1148553160883421374) (lf 122604942196748)) (node (lf 319523) (lf 974937) (lf 3178861) (lf 87970325921804)) (node (lf 59926672416805) (lf 7449927719) (lf 98966247473176) (lf 9002749779680795328532))) (node (node (node (lf 13221568645) (lf 1062977066146562152) (lf 13221568645) (lf 13221568645)) (lf 11363446580124630417428) (lf 16846315699) (lf 9372026947921477763116)) (node (node (lf 117110136316053) (lf 8560226095687728234544) (lf 117110136316053) (lf 117110136316053)) (lf 106115624304800) (lf 3375389) (lf 950363986791481392)) (node (lf 8412526040113556504708) (lf 15101272277) (lf 3383707) (lf 6567806579146423091212)) (node (lf 6936768500368374268044) (lf 16175145161) (lf 138553498730520) (lf 1062930883168108564))) (node (node (node (lf 79791760605869319544422404) (lf 96768029491236) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 11437512784544570687510) (lf 9298262528114529304756) (lf 15033958464)) (node (node (lf 10330573011789929414664) (lf 104465550524466) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 57729259970569) (lf 3162411) (lf 720654014831771656)) (node (lf 31338833158153) (lf 1826975) (lf 123156846370860) (lf 97865930522636)) (node (lf 16040419495) (lf 15772246187) (lf 1135006072747491358) (lf 936838893184614436))) (node (node (node (lf 11476787339) (lf 134151425392676) (lf 11476787339) (lf 11476787339)) (lf 105565801316524) (lf 17114816747) (lf 2064596)) (node (node (lf 157232243326990) (lf 12752224318) (lf 157232243326990) (lf 157232243326990)) (lf 123709085573321) (lf 3178821) (lf 7010564463514253410312)) (node (lf 1044931881915957412) (lf 7315693637) (lf 16913268931) (lf 765699907113009166)) (node (lf 7583834161) (lf 140203907735787) (lf 94569274638376) (lf 103365502828586))))))
set_option maxRecDepth 524288 in
private def p14417 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13de29c8500899b14e426644f38a72148225bc52d096d13c6279852a89df13cc28e44ed89e61422259c50f0965001e29b800689d714dc293436b8a260daa261c12912e50d8e1ae8362898300d429444bd824214ca112c1290449090e121892e827f048c09f413d824604f216ac2c705a90d8609389288273048c09c413b824604ea09bc123026d050e092814286b70d641b04319861e0c6218ec30f06390b4e16382d2831b049c0c642f386b60bca17bc35b05ed12861ae84a089330d7424c449d86ba1272113c129044d088e0948222843f04a410f422182520882083c35f020d04161af810489370d7424d449f86ba127a190c477128106ce09381b28107049c041431b875211b212ec46f08da2614231898082130d7c084423f8a1a130a0fdc38d07890766232846f08e6112c4a740dd847e03720a3c0cd0201038e091897e81bb037423b894106ba119424c81d90c4e17fc0a380e303f622e2071c0e301ba15842b1847706ba119424c840d0822252c23740dd847e17fc31382670c4e0c6c2ff80e3128618fc2cd81fb01ba0a2415540dd89f214d425e805904ba037218dc6270bfe099c31380e30bfe0c6c31f863d03f60c5c2fe85d68637250c313426d88f611e41ba425d816a0c6a071c0e3047f0d0c1a4863481c7100c071414792a611ba071c0e306060efc31385ff133e09b431e8623051a263c2308965043613c4277853b0a7e13dc27684eb055609740a3823e84db09b42ff431b863618ea071c4c10c66189c14686270bfe099c0fc8321055613e429a84bd0b2a18a4067833d01c5130631385ff04ce18cc2ff8627051a26440fc82ab09ea14fc26089250b9d264631385ff051a0c5c0fc82ab09ea14fc277899112ca188a4c8c9910c6926961ac8362880711dc1ae84650805268e1a7846e93430a5c230849092cb0a5c4b2499f88a611b24cec34513210c5e1af834b021a0d8a168c31705a20fca4cdc35902260d8a2fec28f12ed09b613685fc92ef25dc156499986860c6a215c42b0919265e13381fb05652656091824e8b2711942374251849e164c128499384ce0aca4c8c45d12a90a6e14d89228b27011c09d432180b201742c940e580f613f206ec0e5064203724c7c0b5063618d2070c0e112f613e218dc30f063525261958948930b119c1da846a8637114418d4955861e26124a2c2af128a2552264c2990992040229ec53d0561263612f8273131713b4286c53b09e113f601c808c864b14fc286832486070d64181834706c113ee27e84fa8a1714b4285498980b6038a4c3c45d0911261605f831a81ef0a6c07b892293030eec4c083749307016c06f498187ce11ec243497f871a04e24bec269128525ee29a84bc92bf119c231837492b3249407bc0f712bd250e148895912c114f64a1853c855b13d415642a186ba0a840828355093525e623f847d06e912e618784b892ef14fc260892492eb0c3c18d461f861e0c5a215c3cf0856187a4b9c0b1043d25c628880e080df0d741518407093d01b6036800900dd0a2e066828b12aa130429f84f504d20aba4a7c3bb129d25be260853f09ea0ac24b6c8db10ea08ac475496b8436236a4b4c44908aa259e206841106e9100e203849887ff11941ae8447089e11dc24c83ff08060dd24aec35912b9259610d827292c714fc29e496188c20a44248495f88c20a6c248495d86860d8a4adc49112b314f429f84f5055d255e068821b052a09cc278853b098604024aac28b020125461a7895092a70a0c229827e92a3042c06a80f0929f11941ae83b506ea11fc1ff8498929b0c3c22a83b306e9252e223844f06e9252619c846e928f0a3c49282af128b13044a1c53f09e925061ae8465093524fe2328459127b0d0c237412d806e04b249dc041012124e603c80888c3f0e1c1f941b387aa01e40d9818c812712141c783f6811f023c00580928bfb187c13385fc92430ce4079424582520912299c3cd0a6109160588245044914c60398188859f0b14167452f9262132a283c50f0a0d146626a84ca859b0b1416644e7899a139c10044758252248216bc04905ad11b6236832908e9128e2998518800f128c0034529858a0e0c16745258246011c123813e895712ac29845058a0a14a429743e387c608042738520895310e4220c505095214bc220451f8246010c0dd8136894b0f2c09084a489bf137c29b84fe89cf14e427344a580e212921fcc12307f112961f2851f094a137c0c444ad895a149226ac53709a91366091804b073204f2253c4a709b124de1f883d387a20f4c1ab49358402135429b84e4925f048c4974933858e012c1cc82d289730d0c18e44ab895612e2498c53709bd140e29985028a47048c02583990275133e29181318a66133a019c381006604c2041c3df01060632112c43b044924be1cb843b044a003409f43f9843e08840068371027d0fd61fa836f07f124b60908051028124ae29f84c08a87013c1ce814087b30d641a4836285eb0d6c17a43d780f2069c04442d7858e0c541ca82d687670f641eb8356869b0d3407943b1869a03d21b2c3b306ca0ec217ac2db05e91446260853f0975132624880f7899214442a140ef81ee0cac0774929810206321f7c3eb07de0dd2493c335065201941754925851e248e068810080f701dc03d8356924302c4111491f823a04b248ec0410115) (q (ReplayFast.packedGroup 6 0x289614780d1020101760fc805c8f770c3c3dd48ab845222aa1dbc3b708d5288e13089428e6b068439a4a2188ce11ca1ddc3bb08d92536094894c943f13dc28b4a1d801e007c06142d580920b5250dc1f5056128660d18812942f13c426e4a15808e04da509c45d09f127560a789d494230e441c7861e941f0f844fb819b0342221a11fc23f04e925be020808a820325bc0804409881210ca49cc1ab127128361a382ff06b513e619f8974856713e41594a0b8406189a504c19110e9281e2168498937f26fc1274533867e25d4299831892ff0dc44bf4a0587aa0632501c133037d14c6171853091ef0f541f8482b91ee20aa352c397036e1a9247bc79301b61bba479c8b111e6107c47b47b984561ee21f4c38f072212e2179c3e906e90b6e17982f705b60c32500c20505792536091824c85a30d0416844c9819a13220f9c1f903e617fa188c18d06de04fa164c2c906220cea194c329129927fe029803900d527ee129824d0876089a4e5c1931395019e01d8066937709dc4dd49c386ba27fa1cac27913f50b561ca82d4820b035408249b780f2270a4dac03d136904b61a48592823b047409645018062140218cc33f06310e961a589b68543043c150424b84960e92245c48b07b1124e1fd849293ff0c44164834f08ca0cea4fec29f064127ee229848c93f30cfc30f491584ee0b0a489c465139d1f0648988bf083624523cfc79b0f8208ac3cf43b182ea04ea175c2eb076127de3a68763032a1d024fac1770d4d27ce1a1831893e3114c4f7c34f0b250f46099824e879f0f3c1f883d109310b5618a82d48bfb0ee42fe447f8692119423f440580ca0f0c0c24157880a10041ba411f823e055a353c38d0d4b010c09d46a38d461a9c0cf86a493db1af40d086cc93d70e340bc89e9807a04ea4f1c17313c5279e174806a93cb04c401944a586fe12924f1c3a713c301540a149df879606221f2c3c907c9146628c89d893ab013c4ea49dd80e606221e6c3cd0311276e20f839b0759276602889d493af01440a049d5873e05024e9c051073a05024e8c4ef09b914be2978188939f0d3c23949cd8056247a267c4cf07c900be017891e807f24cc169803f03090b961728932939701c40c440cb84ca032a011c5750ae6008a478c039135d234e11b822d10a921ee43d8237045a219a43dc86d0462234a1e7c3cf07e11f2e3e5887b046e23c22a1c3430a8522de173838b007e0b5229cc3870a7101f6057807d004521663a78859034622da4e4c47101e6271e01f838b05ce0b4a4e2c3d5072606b41f949c383560daa4e0c00f00360222447c391072a1232431c8b910ea06743b5475990c6223c0cb8758937326e443a49bf84a602c411349bd80160064062406781d6019a4ddc20f05790416085810493731dac0cb889a936f04444d248ed872e04e2467c043026d1d9e13887668ec323b40de876080f701ec49d48ab915622d4117822d0456233c3d983a510bd2436091812710a522f642f873b034221f244ec8990456214a1b0c36106ad220644e876f917a06440ca819310f224340de876e84b7096c440406180c6018401149b582ea04da46ac8ab10d6067c4734869852a237a425c84b10d2229c0c8886690d306540cc885490c30064064484b912622140cf884a8f7701ec02080888f3721843dd886904761e6a3ddc239046e1eea430c8d50f6a08f443049b3872604e24d8c08f0e5526be03a808a935b01e404542f1886e0bc421949ab811e1daa4d4c04700960c624d3c9750c3e02c402480c2808301040228318837b010c0de48c5918a029c3b8432b89de134a175c32b066e0baa4c8c40f0599262e1788308930b00e4045496592ca14342a089a085432694194832b0541041e14e810692ff0dcc1f948d984360a5446c4971852a17821d2c047028f0e5c09f40df819a25c40a3405b80b6037a12fc3a507460cea0dec393037a04fa065c0cf04360a5c23089651316097a037c46500dd031e065800d018d18e631385118c6a165c31c810f0ba203342ad855d091625fc31d448b8692122a14dc511053512fe4c284be86d7010c044430b85e20c2a10ac36b075d02ae10a82bc80bb0174055497f88c21322245c47708ca0c8424c82b70b2611cc245844f088e0e844bf498f877a11b24c2c92b0ac511fe24d849f0b2611cc23f847d07420e241ba4981808604fa4bfc3cf06e925ce14f849a92a70f0c23940ff812a03fa207c4ed09a5102e207840b06e9253e4ba861f090e02f4289494d867203c24a0c3c1133d24be1a78929878211ca491c4770c7f119424c459b8b36173a2fec3bd06e9173e1a780f28b37035408c40f581aa03d22b1c29512451046208840d1295131602282d281bf033404a80df12f613122b0c3c108d9150e228861e8a7f11b41e183bd05a513ce1e48377075a0f9427985168a77006406144c5898a03fa1b5c36b0a2d14e61c78470812301d4048453786920d6a1a9c35305ed14d615183208a670e54169453187160b4a296c04b073204fa295c477093114a61a1846d0c3e25d41de85208a4f187c4ba80c105a5148602482d28a3b0d0c1ad451387220b4a287c44912990b4618782d0895308bc25444a583361292096c3850259142608f85308a030dfc167415782ae150a019c11d0065050608f8140831304840c4412f823a04ba1b5c53906d5) (ReplayFast.packedGroup 6 0x63c258836502d21fbc38b8043081e1fd40148229047608bc4c087870fda0df61b8847486cb02b40dd839d073612d20ddc14506fe009c0cd8195015a06ec1b2838306fa0de21b2c1bb0882009c0cd818f08ba05a438b83650ef9117605681bb08821dec0e987d68377051422e8027033602b40c7892d0376135c0b484ed811e1c5226bc08f0e2d12d63eb81d50fc512c625886e502d21b8a258c16f02ea1f5a22ec37f09ad1106175802703360654056818f06f20e0c0ba87150ef60ebe01c80908707063c3ed871b0f0200f40484379831e1b8c36b86df06cb010c04842eb85be00b41bc404d806a0e0a014c37f005a110416640278ffa00a4400837f004e0b7405687d907c2063c1b283af100e1ffc02681370272011c01e838d0f121b9c17588030476059c06d858a875f063c0038397009a04ec021855086cb1ffc0a2802910020dfc01382dd015a1f640c7804d0376038c51b816910061b9c3f4839d06f906ee1f0845c82cb00d4166404d8376091c01a8788805302b43ec818f0732012c291813f0ffa00a4373816b02ca1fa2014c7fd015a1f64025818f0732148c0a2802705ba0f841d787e902d205b41fd87f910060fcc21287ff06ca149428d8789096600a406d804c875f02b43ec804b031e0e6409f816584ae1fec12087fe804f02b43ec84ed02ca02b43ec802702ee200c0b487e9073a12c41bb81450dce0b7c1bec3af0a2e13dc2a941bb83760b32013c165015a1f641f0818f0a4620041bf802710060e3407186a70276154402382490f12201c0dd84c0804f02b43ec818f004e011c09b82470ffd009e25886e7015a1f640c7852310020b7c016837f02ca0f843c4837d0aa21c6401384b5001a06ec4768139100e0dc4323823504461fea0ddc249037512d609b840f037706ec403437d8a4620041bf80430d4a04dc40382cd0ffe06ee12087fb09521ff20b2c4b10dce02b43ec83e1031e0fec3fc83f300861ffc1be81bb0a4604dc4018801048e0b7c0b287890ffa03bc06d858c86fb063c05687d907c20fec1f980430ff21ffc207880706fa12c43738145096a14941c683991006200416f84250a16154e0168a26896b02b43ec84b10dce1e2425a84ed9266200225ac029028a063c05687d907c20fec1f980430ffe103c403837d0aa613b425a87fd01b612a402687fb05be0904401838d1301154e0c780ad0fb20f841fd83f300861ffc20784c1100d12c61f0845d015a1f640c789eb10060ddc01e83e1136a0ec40ba83970732201c40083910aa21c6412086ee872313740444051873a01441c844af873a013c1c8404d80be0134048877e815b06644044007831e23b41258397028e26040a28025009600f425883fb0ba6038c0b48583100a1e4c41d855310561fcc0908071058a013c02f84af000e02b4121881c8b07066c3c4880110061ff43f482df004e036c02784ed096a017a258c145031e1c241f987270e461b5c071816906fe1c9438b871f05be013c06d805f0b0612c22a8c5510e4120c61ce83908ddf1fec3fe84a90a01174e377819b0dcd0ec601e83b08b9b27441d7458389ee0b322a9c83f05be20ea2a8c83103361ffa284c4a10a11142e50f83648a13021c38d44a1831e023a22ec18f07f6023c1f9440f8492051a1fdc3fb0342066c3fc43fb900a064c40943f38e361c9c0ca871886cf07e44c942ef898e142c04a83fb05dd0cde207811c8663043c4d240bd86960d6c2288543133202f4196c53108d90c9e22c8872856725ec15942e189aa24c449683670a11097e1988327066e0cb412f817b05c20f121c8c14113a20eaa17bc2a3013212841a8835505ee0cdc08443618ba60fcc4ae42d381060f541b040c184f2117450989f9091a1224060839108f60b4a1f9c58311a215442eb42d385a60c0c1f94551819617342a9855113ba174a468c2a70c72160c1908477056e261c24485cd089a086c132822111a101de03b808a8a5f0f2c51a80710a5d28f60bd80ee9093066c424494586462512192c325097528ee1a183a2829323ac43a81491105089e006822681c705dc0714a39939e0e244f7494784c2251a4a9c34f12a528de0da89b4946b0e040d1802e84d709ac47549dd869209e41ca845313ba0e8a503c205058514ae47782b511691246286854109210ffe29b847708ca281c1ff8486881b103431f441188ca104429543a3891211b423783a304d928ce48388750332226a4bbc26112ed277622b84c5870e11b2222c20109d2129c4ec43e988ca127a1a0c3e9097225d41a084c487070e0c222451987962772282c18f07e511161668505088904be28c812e8067066401949898e1202e438e44dd8026002c035400589ba138c0a08005031120e64198839056a205a255c3550211110e19e8988837706ec35340b9815a10e405c84ab08851ef63de82370462235a3dec7c304561ef2518c0af01f1255601e813d871a04f2189c313061e0322083c0d50216041a3a7c43b04410de61bc811f09af0b3427b84d68e6b1d3c39a4873868a25521eec3dd03190eee233846306ea252c1dd4859848206a4514822300320c423b4c79d046a21ba3a7c74f10b206743b4474f8346067c3a7473590e61cd442c4a2f840e28b60ab84328fab1f5447d823710fd28ae05780c29453003400581a9031a0dcc1114027804e0ddc513c2df0599))) (q (ReplayFast.packedGroup 6 0x25aa09ec0470279040e081811887db04ec0058a0487cf05444e943d389d2128c1d5414b86f6052c1ce83ac876b0e7c4ec8a1707f90ea60c781950e8614943854399941e27dc0c988968723283c4584385870a06740d0819310a10e161c1873903221d1a1c1c195033e1cb21b2c19d03421aba06ec0dd06ca215c0c9884c86cb06740cb8886806f00dc1b2405b867a016a1bec46514710b3e1c282ce86f3065428c41a9848206a20f0c46503c109061208a2886df06dc4fa436d868a253a123c247008e030a167c037059d0da6417881702c20da44f186f286d3205c417814d0fed0d961c2899102390d861c0891e86a7067c0d08714866b228c432819d0eb50bde43681a10e65024e1ea8092827304e409b836f00160632084c381139903d620982f681bf104c06a82a301320bdc084833506a503461a7810b01e9012e10d829501a2099402580de855b09a4156434d83fe28921a5c89b1172065448342f38632092c4fc42d785e61e6c11782330ed1041614f8a0080470b5c42d884f03261cda00ec29d0209005e2bc82c70a860044010801d002e008a18ec2c70afe150c2bd430788b20d1418e42f38f361e7c116823110dd0bae0bc895485af0b5c0ce819711110b5e3a881910e8906d60da812084a30fb417941f389e2138a0f0c34908d506a60d482410621044e0f082bc821b0f2c4e54101813e1e0a06ec74d0e6606443a04091932a094202bc87b0f7d00d6318803507b2043c0868057060614dc17f85950c4e024429a8632812309a431682ad0c5d015e1ec810f021a015c06e80910b2d03060ff80598a7a268202bc3d9021e189c086826900ae02442ff806d00b21c02048c4510a51015e1ec810f0c4e09a402b88b507b2043c3138269019e15742ad862b03fe110c31b84bb07fe258c4b0863a80af0f6408781ef019e189c3148289012100d631883d9006a0e9406082a7004e18e201ac05707b218c4313811301a20a3c01a81ff020100d63138035144a189a01ac34b06b600d40f9834b06b60b5c181862e85af0bb418389471282188202bc3d90c62015c08980bd0ba1015e1d28056855b07fc14882eb0559030608980c105ad0c7605f831c86370d2449442eb92c6124a02bc10f00ae175216fc21508d90b5e288811285970cf44c142c99352051a162c125024605fa159c00f143a14ca10ac51d09f227e4024853083770ba41864165925e0f0410583bb07ce1004219414388ce0ed42394121849223b2071c339124e019416b834c804f0c3c2a18451133211b449e82c70716012450e833308ce118c515837504da009a06bc34308a2097205cc0170042035c16440ad819e024613482b3088501a64d988ed0919015e1538639021e0d82026c11312b9012e18f898c806b18bc180862c804f0f4c2434007815a1f9c00380270336065401a804b101e1c8c0c78043081e27d4236404b806a009c0ca85090096063c1cc813f0482148c0cd8169011e1c7c38e82570e2d00d61f0818f011e1542009c39d075a27444964007815a1f9c00980071066009c0cd8195031e01344088725105200d4292824706e2147c0b487f108ea095c40d4035831e010c2078841105200b402b82cb0f2203bc06d823b00d2206c120803480d30dfc05c404d802600b4419837f004e066c0ca83e1031e0e34292804d07e61c7c38480e301b608a4124824113121ca2026c18f071a1494016837f00861a9c4c0840f02ee08a4120880d0f16205440580db0171004e0038027033606540c781bb00261ba436b89f50dd9004e0c789eb09421c92004c4eb07f9001e419802703360654056818f00120b7c00384ed0026023c38d4013848e28dc04786d6800f002416f82dd1066009c0ca80ad000e1e14370878f0f1605d401e8a3700d6090402a878d04ae1e1a003c0ad004e001c004818f03361c5416f86e305ba0ea401c8089002601a4014c329139d001e1f08029000e0c6a01ac4b90b4100a600482df05ba20cc013819b032a063c1248029102a1bc401a87288053002416f82dd004e066c0ca818f00521bac406871f006b05d401e8390805320cc120803506fe009c0cd84a10e3a12a416740099066009c0cd8195015a063c04880090fb61c6c021851f081e08a41238815009a1e2a004c0911066009c1e58121031e06ec00480430a3e1a9409d8229048e09041b6802913c20d940a1881f04ae20b20a1c37f058a01343c6878f08720e740aa8214805306ec41980910012147c120824704521a940a180290de1050e0dd88330122002428f824704521a940a182eb06c9050e04881bb00121a94419851f048207440a18837103e09544164143812206ec00488330a3e08a41238241005100260138833012206ec1bf819b031e0da409b8a370272002402386d706da1c240b284ff09aa047c0a1871686d308a412382490e1201343944029809a1b843c6843900510d963c3804d0fe906ee05680270336128438a409186fe009c0cd80ad031e05140dd8025005a0da4258839d06f21c5404883650ef50de61b484b1073a05141bf819b02ea0d941bc4369828a0dfc0cd81950fb61ba40b583830fd60e741b2c5cd125906ee419802703360654056818f03760da41ce83650fb61c6c3f5804302d6103c40686e9102a00a4114823b045e26043c5837d10150d960dd839d06d220cc013819b015a) (q (ReplayFast.packedGroup 6 0x8e13d827900460374012802305760f9415b8279030e03942f0876f047d061e230802505760adc13c8881030e124413a402580460f9413c802482b315842428446825706440ca887c81f706440ce87488187065c42f4025852e009205dc3fb0176068c42440bb8e5e066439e402581ca25c2011c02304f2130c13c80230e9e12a2011c023004a0aec15b807b0176212c36486cb09760fca011c0250046051415b827b017621ac46b8895047223a424281b30a5e023c3af40bb84e221e4138822b11dd010609581590d35009613d827900820dcc012801500f5009613c827b06e6009403d4057833e21ec3dc805680f71ef40f687a0804b09ec0c683db078e09e4020837301f6121424080830046051415d83e5056e0a9c0638315061e030c1ab8a2b00f6009405d88ab048a086c435424583660e041b083e309a2106c28387750a0224420d9c8f90456239a05dc27b04f201041b980fb090a02ec0d941f1833e1d7411587628367121415d88bc81870dcc1af80c30d6605660ac819f0d8e08ac36641598d7a08ac35d412b93da04ac35881a10d5904ae11581a30d8d03ee16b8015140a0f74243404184f60f9415b827902160104061c373011325942eb821b10d1010608583a507ca030c2fc84bf01860e9415d83e504f609e43498087068a03ec05a897509021214020808881870aec15b827b04f2086c1b982970669022615d82450e9e21ec0cf8733045a1cc2020c0b512ea0b4c3dd8041044a0224118887b00f206540cf86a881770aec13c84f10e9e08ac46a402387ca09ec13c8023036602ec31281f10c0902ee01183e504f602ec061812b0b2202dc23b8265011e1c3a095c3a50c35030e0d981f10186042c05d802307ca0adc13d85d7052a12d2061c0bb004609ec15380c3133218e2061c3e50256030c4cc85ba818702dc13740bb84f606cc06180bb068203ac1698159053102ee061802307ca09e430a80bb004d0d0613c8027018d030e13c80c3036609ec1a0847702b3029c37a81590e0111de04385fe868309e406181b300460f9424d861105330a64399815b0db50a660ac81610db106ce01182bb07ca09ec14c81b284630d0423b87ab0462228223bc23704561ea21a0c85711a61e62169c019001a022214cc08f048a021c31942458e5e1d341158239046e1d2c3aa82450e1906ce011827907ca193a072c10f0cb1008e15b8023052e21e2011c96504f609e401180dd806a188a011c96505760adc13c8477090a008c06e84ff0b920a640d981910d7e1b0407241b384f206cc24282b70d721adc072c4bb0682180206ec477004606cc241827b01ba05640c8815b0d6a1ae407286f881bb11dc01184970576057c362848305760adc13d82970d7e039437d402388ee120c15d827b00460b4c06e8159032f22340cb875685a712c436186c505a512c60ac819d0d3e1a74169402392ca0aec15b827909fe172414c8023030e08fa23bc965057609e423b82990962126c27c85c909ff043c30144f982b213de46684f383461d5a24dc27b011d11de15d82b704f6126c04784768937126c0d188ba88ef11dc3a84335866a228a278c2bb096113b6005886089d701e449d44d78e76217c0c988528977120c13d807a892f0aec13d86cf10e222d43688191092e226424182d2818703ac01d80c2896b23bc3e4823710f112c624b88b489531f54254823904761e82254c7c3047a21c224dc19d034221da11fc23f0ac50cd64328335033e064446e81b31121113e15b890f11de08bc46f4447888e113c1e08a2c84df09bc3ce449791f2067c4384495872e2602249c8ab113206440ca819310e223e40de876488fb231438343738442087c1b98019031911de3b6819f0e6d11ae0f788bd033e06743b9445f908a0aec466443d8fbe209c115881888731194008849a881711940088972880308843a7843d1345018603080ee87f70e1442e888b032e1d4a1f9c75f10d6065c44a43e9845608bc43f43e5856e0c821e2c3fb07e50e2e4fc852109f10b3620b83e480630dfc01882cc8713105c279437d800e1c9c40281970fc10d761c6817707890d56478870285ff205c15b88b884e309c444e42b38a5621e411588de809702dc02541ed90e208b4435401b816e169a00ac00b0a75004600a840108ee006c2f2829f00220fa204dc38b0712187a00dc95708d5005621c8011802a11dc008854b0a9a12541ae85b906aa0d0c49e84730742143a00ac01b002a11f423b835506ba27bc489837d0742117c04d80e70afa143a073c2c71386039c4f9409b892e11dc16082bf040a0a1200dc015080211dc33440158022125c235840108fa11dc00d82810b5a0c5c00a85e48037004424b8477074a15342a5847e802b088446c4011802211dc34240118926147423580d908fa11dc008812d08aa12a4150809b002a006a04dc2ff0566102a00ac2ed0029006e05b804b0bdd0056249895d01b211ac25482a1092e04b422a8011016e11f423b8967002a049400d8127143a156404d809503da0aec3bc44a9825a004420084770ade25a2249c47708d6125c20084930ade15c423f4493816e11dc150804b0be511ae23b864c880311dc200864c88bb0a9c14081191065110608d883288730a8c1f4441388ca0d24096838908e500460108011058e030c4f94401854e11f411084770502) (ReplayFast.packedGroup 6 0x4b62c489650b0903d62f389650bb103be008859d12ca16ba073c9650c4503861d7807506d605f206fc1e702fd035e1cf83fc81ab0ddc16640cf833214ba060c1a1070502d60d784ea812706c40494045808a14c204dc451147501661cd8388809b0cfc0e481c100f225ba01fc4251209004602c809b0022013402d82df08a20c9c05a80c1007e0a4c307864d03f225da060c2df08a217aa05ac0c1007e0c9c04a828f066d00fe49783c105be1154224801706060c9c4ae8349041600fc16280b50631030619380950bd902d60ab80eb0866061412882c8809b0a9c1a4899a8023026c02d8059009a00441a680bd0d11004600880bd064e17ec51185de802304b423283270022126419c83d901ce15644b4404d80b6026c02c82a70099026e02c80c1013602d402d40cd8a860b1c06b40b588a203344ce85610672098405a828f01be1a1a066c0b5054e045c18f8403019a0a541528824816b150c163855701ad026e02c80c1016a026c19c80d5019d037e4a2895a81ab0ce44ac80d4819f177451185f88137026c05ac0df019e02d44ce80e105160862070c28b0b8102d64ce8999016a17e41578586819f037c06785f081bf24fc4f8868f0be216dc4928269125613d415389f1022e0c8414382ab03ea18d413e88228183016422e8059054e046406f80c10bed037e02d834f08b202fc18380ef06520c8a06ac9470cb1033613482ce812b101c04a40c1851616fa04dc5f1128e194202cc0590136016c29b89990a860124228832c8137016418b805900b616d406680c10d16026c065864c81370c0c04d40c1819a1a2c146897d0182170a04dc45901350336151843908b208540f0409b86920e2c037c09b08d9016603780d501be0c74066896500b215940ff80d70ca9037e06f828d133a250c4d082670a8a184c27d8941056207fc34740df8522037c4cc8219016a038206fc97d0b6d03560378691060203d406a80de81eb25f42df406f80de016c19c868681bf116405f83070b9e271c236406f80b61a1c03780f508ca035419a82a701be0a8c34a868d05120bec13943358686116405f89c9060d0c8e4e3847084e70a0418488fc81eb0a9c08d8465054603d434a868d05120bec184883484bb25942d14219933a150c163845106861524148846112b6268416785410a8a097428684fb0b7a09cc50d8219066a166218fc9990a860124228853e855f0a44070c26912b60abc191831f01c10c3e1878a11126d0ce61a184510b250cde492892b09ea0d9c308425188ce118c128433584fa0f42192c2031405016614880588603259432b42a991fe0aa447542ef893e127419c84aa85b300e426e808a859f099c2c742cb882204b2130c26704c2180a15cc9ad03810ab62328539079d0a6e16d830885330a7415e427586a2122207fc115106503f6043872a819f03dc34940cd92ca194205bc8b9057223fa056c02305810256008863e80bb023c043876a80b719ec33f85750ae602542d880ad0bd2017432e80cd0cfa0c0c339853713ba0c043248677016e016a066c0ad0bd2017432e80950b62033407e86810aea15cc067867313ba192405b829b0595033e04a85b1015a17a406680fd0d020d1c506835b0cee0be417780fe815b02542d880fd0d020d24198865d0522033c33e82ad03fe19dc0568a0d0ce5033e07e868106920cc432e8461012a16c406782690a6e0c0c18086730cee0cf422182d9064902561d2865d012a0c5c2f440fd8aea15cc245865d012a14d42f440958cf6017602e834901fa0a9c4cd405d84ea19f42ba8573124a131c25b867f0a6e0c0c17c83010ce619dc04a805d02ca183213ac0f70d02249449584f5051e11941a485750ae6251c4cb86490c1a04b4239841308960ee44bc840d0bf909be0e481bf142223da131c337059d095e3b589070336226a0fbc1f711ae21ac11c88e8848b1cc442a81a110cd08fe3f388210e9e130c423823d0f2d07de1f48871046623ea0cbc8b9032e226a062c89b141222e200fc479089a1222007c00f003e03144a6419783261daa0a1c23b0fc903961a7814312960eec4d140bb81ca09e432583a50b3d022605d8079011106461a281ec82b31a8c1ab40e584f20364013802307b2194205dc00701ca02ec40940e5800e201205dc1910fc1022604483530fc2067439340898fb6286438d4025870a02ea011c27901ca042c01182450bb609e41f280e500460e9407b865880470394085827b04f2008c1fc83e5056e02240ac827b04f2008c1fc82bb056e086c451844f092a00940d0875a82b30394085824507ca0a5c14a85f481cb056414b81f704f2091413d82a70c72008c15d82b7032e039411f85db021e19420cbc26304f20914063827b00460fe415b819704de036c13886f704ae1bfa138c03d13d6051c236426f8f6e095c3d1419784c609e415b8245018e065c06d87c8832f09e413d8023032e0adc382426383ee091413c85a083ef25940ac41b3816e1f0a0acc3e5048a09e413d82a70c72194c0d980c700460fe409182bb04361ea43da826304ca16442a7815903ee1712122c27b04f2008c296854283db14b4164861e836702dc2dd4197807a05ac09b418d834222120c3c1870326066c3d741878e1a065438840e5915a06540c9876081bb0e641c8402580460adc13d848511de092c3e3822d11b9)))) (q (q (ReplayFast.packedGroup 6 0x5d443a81a3146a189c26581c709aa00bc20b81bb121100be0d1802e80a700e43b5890700021c0c029801100b2226c0d280870c4d0166008819b1415014e01c876b000a241400889070002051443a81a3146a189c26981c7095a02743c181e301aa242201cc0050022241c000805302ea00e41eb887511360664505405384160602002c907000a22e402984271206106c484800107860f0402c81790e0601c4185878280e3028c45c4053800a22e40008011120e014c3b581a10c4e07240bc80a70e05014e45c8883120e051402580530f0605e44758703136e22e4008834b03f606e4484405991720044483800110ea067c31381c103c61e0c41980cb0235014e48388831172012c3c18011028a21d40cf862703820d540cf801101d606c2025c145009621d40bc8156809700440cf8381040213a409889cd023a041c38140058022241c000817710ea00143b581a3141500160008883000a00ae0eb88ea800b05dc43a817b0e0600ac4838381028a1e0c002889b039e069c48481ed025d00160cc8004806f0bbc337400585c2132c084400180e2241c44188b9006e24140a8804b000200f407485ff000a1dac0e2809f0f06078c029890905ba0162002c8b9120a05442ff8907084a012c0008377001206ac481889b02aa0f2c16e800481d301c44418037120a012c45c890700020d2c028c1a1136e1daa000c8b902a2241c212801110ea067c2ff81c90002080416e84e913fe129c1f38782809722e43818151009e012c483403780e2220c02888b9120e052407a8703006e185c213841b120604b4484403781ea1c0c48388b901d205242ff8875039200dc48182e905b100de074815505ba0b9c01b890081eb014445c89070152240c00880e9029203ac48480a313161e0a077c0a30f0503ae20d81fa80a322e4483841501d6241421b8433073a0ddc0a8805107561e0c28a84d5126203bc0a081e30012226c086876a81d722e44838011077e03a40a485ff029a1c0c075842f120606dc0e280a501e906de48188b902ab27fc0528782829b0524074841503f62424217814b8152240a0a4c14d11d5050645c8151120e004443a819f0bfe07040f18783023f24d41f340eb920e22e407485ff082a004421a890905d211143c1805313fe00f40e440e9831e06840cf876b0d4e21d205bc935023d01c603881b70ed611dc10280110c0d01c60db888302960524483876b02821c0c0f788eb042605540c781a5120a226c1c682eb00e2097c41980e904b202da074c6d50da6046c07580e9064e277c3e28469116e138448589010a0613020a5c88302821c0c0a48883042a052c4824215840e27aa109c3b113d60e5c23641ff8022199a0dbc1ff036e081404741b7842e06dc0a480110c1107fe0ff81a7011d07fe0ff820b836e023a0ffc1ff0426241c44d8875033205242ff41ff840e241c44d88750022066431340ed85fa19d2017c39d06f60eac195802e81d303b4074833a826f1a9c09b813b08ae11b20fdc93513a907e61c084cf021107d60ed82bc83af075c0f041f393c61c0a0f6c07911d608dc49d87c483c3096447f406b875e1e0a029c05300d504b6174812c811b01540b9808c8377275c07a41b984b207ac47f41538372023a0a5c15511d505060a988ea825b10bc096400186f60e740a585150a2e135426681410002247a001c3cd0006247a0abc0a30e05039e21881ba8027051401c89391136004c48280d782c623aa009c3cb05d20234186830513fe015420a842f05da1e0c441890906f207cc06b4009917200e448382e512020dfc49c889b0696039c16e82e9001224143c1842506f2004c27089311106128c27289db040224240f382a881cf241c186830505da055c3c18409082a05e4046842f00aa039a046c03913cd0026483890506ee22e4212804300ea02340d5889b0796001444181e9121210cc4ed839b061214541768008800b0e741d684ef000906be43a81af0e0506ce0ea89088363078c48441af82be23aa0abc03d00a60bc40bc806a825b0e840bc81fa820f271c480403381d623ac3e28237006503d60f1878281df047c38140e79212220c1e483b481a305340b0888313c21c0a065c0a50146240c3818065061902f608e8874809710941bb8830804f007402e804a803b012c0c7801d017a02ec13f401d803a099400e80d9004e031c0d94027803a036401380bd8096063c142407d8e2606843d9401d803a03dc03e409784561d2a02ec18f00b901f6025818f00fa170432c869700b60d3c22881ed080207da03ec07d012e04440c780871361025e07385c680fb00442d780bd035d012e04b80f700fa036402580e70cb5012e04b804b00fb032c03e80d10196025c0ab80f70cb2086c34b827b0802236a068c1f90197032c06883a501cf009c02d40d181a200444b2864081a300442d78011017b02f433240cb819603441d281e081a3032c1d285c6819700443304097803a025c02d80d9004d025e00e81b1012e0c0434b409783ea177c0fa80cb0bf5007600e8097074a0c5c07a4097869203bc198812c80fb039c31e401d83f2055c1058951003a041c068809703fe00ec00b807c841717744b285f883ff16044b2856483f3004432189650cd507d608783d883c325942d241b1835e00444b28644835f004433840f5802203d20abc25d0b81) (q (ReplayFast.packedGroup 6 0x10ac23640598342016204fc055137d027602a89fa81230154048401d80aa007204cc0550649003e02a800e812b26740c8408d80aa094a03ac055049d01ce02a824c80e30154142406f80aa09fa035c055146d019e0c7849280bf08a411f40598752030202ac02d00a209e4008865e80a703dc2fb4051805a1a1201bc2c1050e00da027c8bd08d613cc22f404b88d613dc45e4045818603ec26b404388ae263a01bc82f10720da40b1884280671d9445a81a111f100b60198043069200b40118362805b010c019840b00860e940218277069200dc01982ad08ca0a841ac808f01720f6402183490066164c124893f04ee004415d82b70c7200b423f4043808600cc008856b00060b2a021c281006624fc02d4037806e02540194039831e0a0a01bc03704f215dc01980170692076201bc033002e004400183ff0cc100ce00e80370066016c1a4806f0a4d00de22c805a8067016c28e89f905c611b2018c0110cd900b60938024800700442b44001800600040e9802d000500ae14e81148007012c000c003041a000c20a88830e06004445c814f000224240fd818f014e26aa000c703000622e4000842d0295000e00188830056000c016c7030f0600040a9809d0ed5000e4418703002222e40a78003006224244ea80a909b6240c259802d120a107c01981fa805b22e40a7804f005900ce0c7808f0002065c4e288628063000c38188b91316052a016c309061a026416e82e3120200b402f80d901fd000e0018782805f02cc10f4013835a0e1c1e083ec80130e3c262400382ae22e2000c0030002076c00080030012072c15e801303561dac0e588b903ba0402009c011120e072c45c80510c4d00260098009000607d40004013800600040ef8009120e22e400180011212106c009801103ba076c47f8295052e00dc2f14013920e002445c89090836004c0a28875033e0044000843302e61c0c2738108802721d448380091172067c001800103be242420d802f0bfe072430b88b903be004a017c02f10e9004e219843503ba0234009402f806622e2004c00303960002002c1a30ed5000e48380010006001400488b9084e109420d8903120a242409681e9002703bc3814009800a000c44d8907000206cc20a83cb082e10644828903074e074c1b7835d0f061dac16e82e300e6066c480818909be00c2002c00311360044483800110ea066400288b90382106c0218626800b0004002890702e2241400184170365001644d890710ea0664002802f000206cc002889b120e21d40048000800b004430480111136241c43a81990c4e071c00081b3120e000c000841708322414481808d035d000e00080050026000c0b4816b0095000e0098145000a241c44d83cb0022000443a8199070200e445c80030087010c4844003840213a427281311262000a021c1e7057900e60a2816f03f21c0a009c043002600e4482861701ae22e201cc001008622e400983a70c2e0344475401380860d2c45c8039000a226c0088907000201140e28013038a10cc21a808d00970af438181e500e21e0a022c9070a46240425289aa8087241c44d80050072010c017820511d6148c4808045120a059c1098702808b0dbc252876a8087241c44d818f03361dac01fc043026d00e6483889b000221d40cc8039117207042ff803382b605740194039913621d400280010366241c0cc8001001200be10285fe801323ac0cc815f03a2074c38182bf0f06015403384bd0f8a138411b89e4800b0004002800902d205b40b5834b0e0601c43c181e9120e24141bb88b9028a0044484839b07a60802004c005120e226c00888750332189c0e082110ccd001644d8011120e0004002800911720d2c31381c5005e004e0f4878306f224c42728201014602943818013120500be002800900220d2c31381c511d6004445c8001005e182c0b18161006707cc482402f808622e40008433086a023438180a3135e1e0a004c00103aa00040e987831212001444d890700121dac0cd851909c612b404e80a101aa1c0c48180e7120900261b786a508d90016008889b120e21d40cc86270382004448381990c4e00040e982070f06182c475851902be13844198703026200cc08d400180020014004802f007e22e43b5809f007100fe01f89b702fd00fe03c88b9120e00fc20d890903c61e0c45c80a3130a1c0a01fc8b9009600e60898782805f002445c8011120e00040a2889b06960f2c017876b1396033c4988875014e1394381820102f200fa017c009069622e40088883120e00040a2802f120a109401c811f0e0623c43c1402f801200bc0e0888311720d2c0028011120e00040a281790e060af403880eb0f0607ac484402f80120d2c45c80111106241c0008145005e24142128039023e01ac381402f80120d2c45c8883120e0004017842712060114480805301c21e0a029c34b1136051403882e10e06132c0bc80bc805f00440a28201009613a43c18131075e01d4381810906d621d2004c00504120002002c883005e22e4002876b013e1e0c475883302060782002c005120a241c01788b9084a00040a2805300b2002421b81fe80b30014017817f0001014e0028905120e00bc45c842506ee220c0008145095e1c0a01cc90711721094008834b016d00be4838005120a220c1ce80110002051401c876b00a6) (ReplayFast.packedGroup 6 0xcc04dc485009101fe008802d001e198c22886688037004400d8796809b013403f88b1114e08b43d7407f80fe026c11687b1082e1eb204dc8af082e22ca03fc8a9082e2292026c04d083610943e788e3045a23d2026c8f3009a08b43e6841f0fa10136470841f11c9010e016805500fe026a01dc04d0076109402140bd8ebe1c4c11a87768177170c05d85c5002227f42d540bb891e007a01bc18f09f900d60c78036801f003c01a403f831e00fa05cc18f05e502de0c78494816b063c13840b3831e103a056c18f024102a60c78146814f063c45540a5831e26ca050c18f049502460c785228107063c041408d831e090a043c18f027d0216103803480e3063c1fa406f831e0fda029c1c3006901260c780708063063c037401f810a1a0c018802700a600b4229808c802f0cfc016899908a2150c00f808701421234024847b0a26005c1684087805a223c22d89f8810b003c01a8683010e003c01689aa80bf082402f4069801e00d4010808510c6017e007805f08a623b202fc00f00d20e4c02f80a508f20242052c02100d20e4c00789e901420002034c39500bf00840078068804301540118021014a02ec011821b00bd029600780351366233c09c83c48043029c0528057017600840fb40a7814a008c05d8055014e10ec2618014814f015411040a5801e015429181b5142a12e402d4097841a001a00bc0170165025600b80e4811f005c223407d802e257a036c01702c9018600b826c8083005c4a54021890a0082015c30d00321f2a00ac015005608dc0a1402b905a08f43ee401580561e52006c47503ed001e03a808f001e00d403680550082003400a80470622001a006c05b001a003c02a80410a5a12e2006c01700da0104007824b081e002c090805500060034030807d005a16ca02cc095012e08b402c87a4812f063439f4095830e06540cd822d0e9501f60368041011e003c0908055092a092c207803d001e00d4417820900fa036c36e81a10df9005627680950029022e06e8097045a022a04bc8a70eba064c449408f80da0294422408b830e1e9a044c245114e06743ae4041808201fe00780bb00e1010603f8041014a0154007807105a6088c112843f090d01fe05280208083029400780350082015c045802480af003c0474041801e00d4052804100ae073c0e682bb010600b40534041801e01040e781cd0576020c04440418082003c0568070808301fc0078083014a00d415a82b700e2120402b8097008202a41698079053a03e435081588153003c01a8081848a02dc3d04041801e00d415a8057010602d402080a90101025e00780830d561ab4118808186ae020414e8a3080af015c05a80b9017a068c04b874c817b229c11588b0817306740f8405780ae08c205bc22d05ed02a635583650d31022601682db0536028c3ef407f801e020c052802d00e2008c24383dd00fe02240e780a785b60a6c051843c8113003c0448034814b003c1fa897f00aa088405d821b00462082051c68305f619e2050c02d0911019e3f388210466211a001c0670005027e1018034813b0d7c1ab4067813a027c00780350176049c091812903ee121403381ef056a0acc050886b112a066447340a1824a095412d4067813e027400780350176048c09481f7090a049c03388ab109608ac095890c813f01d404ec09d024604a44b6409d813e155404e829f0ace11842b283a50992151a04ec00f006a049c09181290139027e0078035024e048c094829d013b270404e80870ece1d6204ec00f006a049c4e080870e85026e00886428133003c0cb80348123027c04882270275023600b848d00120d241d14021801e00d404682bb00410236007804f0069022e15d837c80eb003c0384073869e24844e74035806a004431380730abe01d400e80270c62267c04588b70001022e163888f013501d603a863100aa114c05040758022102c313407380b6150c318403b83de00ec0214053802215b2026c04d117e231c20c88c8809b0134211841d1195013605188c080871f042108427123100ee20f8429122d00de04787348057029c3c74005920e001443a40218fce21140d1872a801f003c015802108a601d400b89dc804300ac007827b040a0af414e8021022a267402d402b801e27f40134021801e09ec503401981da1a0a007c0b9006e083c01589bb001e0c6c00b80b6801f00ac01b80b90266083c026802b006e083c05c89bb00e6010c0998055001e00644de80210076029402983f0805701cc01b80b9041e00aa039c037017204cc1078405011a016a015c915005626ea029c3d500a50086099820f02fa076c48e809880330d2403b8043026601cc04e821d0032003401083750316022c04c404d867e00b4026800b015101de1dc8a20809b00b41ac804d00ee09ba05cc40b004d02de23183c1058a09445178433026a037a029c985037d00de02980370c32043c2e580b701ee187205bc02d0209014e01b805300db015415b8439004d014e1358053040a00dc08882bd05fe23ac0fe81610b8601b4381405380a600dc085826b0b7d014e08280530d2d01b6181806c806f081401b802d058500de30c8205006d02ce1f583ef12be0eda054c96f04dd01de03b830e814f08e43c2408d817e11641838933011901d6094812300e9029615c81c88147105c46140a19246))) (q (ReplayFast.packedGroup 5 0x128402540238006004c02180550b9e034c03f8225001601ea001c01f002600b4011859b0026000c032806b008600b4015401f8026007c15d8023947a00a200fc00f0006004c1a7804300aa002c00f8485004600bc2508048803f00ec007400380a20154001806c8027004c10480130062027a009c04500260144012804108d2061402380e3003d010602a846d0786000c0228051077a01841b684ed0ac20094016891d00b10096028801308c6015423a804500860194031801f08da05e40fb401f88ca0ccc1978055000600b423484510082121406480af076610cc186801e8027004c0284019807201fa009c953069e11bc16a80550a8613b448e834f08de1204242804500aa000c020895305aa150c497802d00ba018c009830d062603240128007003202bc05883df013a013202ec953125e00b402cc30d003211f2010c02100a100be01780f080930124118404d808600b408c843c807f07bc235803f017e1dac02a804300161ddc026808706e221643af822f0ec900fe0f781a10326241c44f80430016246c02c8047048200fa02cc1a1120e01540f7800b1236010c0c9889f010e0dc442c88e7045e23e2026c043008e090405e4049810206740cf87630456022201dc0070071007e01d801e808b0d3c03b403380660174042403f91ce08d43e94033810a0834018401385d611ca004c013001e01640398013001e015c00482bb00be26e2009c073002600240078033004600fa019c0130012015c0078071009a0114052800b0ac1004e02b800900aa0262004c057001e0f54004807100de01d41068033001d0026039802300260a7415e80730046012413a80090026043c02b820d039a023a024c3d5001e0e3c282820d01260a64009400987aa003c00480730026008c14e80a101560834034401387aa003c04d801300910026004806e802700b402b800f01160d241ea81270726004c03e847280930f540398057001e023401182bb00de0e4c024408d811a02841ea800f072601bc0398115024e0252046c08d01430f54007809b80121412047c1cf0536014c3b840498092218a046c057001e022e106886280e7003c02b80fc80b30834038405385f2028c17a8018809b003c01fc0c5069606f40cb403d807e003a012c02500a500ce1c988628017016401c800700aa028404d800b006602cc01e80b7015a010c1e08183011a022c0b681df00e610cc02682650175016624280ad024600c404780068017002c1f0803300aa02dc02180a1072e023402c400b8166002c0d4803300aa02dc0508043014e068406040a7814e010a060c75f045a1c4a05fc749032a1dca019c055016e) (q (ReplayFast.packedGroup 4 0x3419c8004801b0c9c013400381b2000a005c0cd002d00160088004800300042d44009800215a2003c0010cc50016000866080070054000c0090002003c250800c80030004001800f012202e402d400380ae08240048007001d00060008009000a000c01a800e800b000c004800f00020d2c4db801280030004004800f000a002c104803c800b000c0078083039a073c01980530536240a000c0030012003c519800500f200dc000401580061102006c0030009002e0018256800f004c001c003001a0a8c00e4003800e003c00140078062025c018800900ae001c005804e800f00842b08006801b015421c801c8007000c0218055005a045c00680c70035003600f802d0006045c021800d004626643cb803900fe211c11d882e801b00b40018117008600344cc8019002900360168003022e1f9c0a2834300860154006883d0a8600e41314023805a000c08b8055048e011c0588821004602a403f40238086211c117882e803f00b4001811700a20d0c001804300aa11442a189a709b2019a009c03f1171003618a89a700cd000e0018021001a00c403f400d80060d3c02a8043134611b44a48463002604f400640138086015407982eb04420b5a001c34f0086004c001846d129203cc0bc84a88007007c001802300fe015401c80b5090a) (ReplayFast.packedGroup 0 0x4008800900b6002c0024001800600440008011000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14417 : (runProg 6 (evenMask 217) (s14417,get4 s14417 0) p14417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h27 h29 h30 h46 h64 h72 h78 h87 h91 h92 h93 h102 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u46 (R u45 (R u14 Z2333 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2336 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2338 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2339 14) 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s14417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7325 u16 16),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1223 u23 23),(R u87 Z2817 87),(R Z5346 u42 42)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1568 u78 78) u93 93),Z3191,(R (R (R Z5827 u38 38) u42 42) u102 102)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,Z2083,Z3633,(R (R (R Z6847 u64 64) u92 92) u128 128)⟩,⟨(R Z1039 u92 92),(R u49 Z2529 49),(R Z4706 u48 48),(R Z7056 u16 16)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1302 u91 91) u93 93),Z2850,(R (R Z5435 u38 38) u102 102)⟩,⟨⟨(R u8 Z357 8),(R Z7633 u92 92),(R u8 Z357 8),(R u8 Z357 8)⟩,Z1608,Z3263,(R Z6234 u16 16)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u43 Z2214 43),Z3811,(R (R Z6923 u16 16) u30 30)⟩,⟨Z1111,(R u113 Z2602 113),(R Z4985 u42 42),(R (R Z7201 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7390 u16 16),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1338,(R (R Z2970 u42 42) u60 60),(R (R Z5609 u38 38) u102 102)⟩,⟨⟨Z505,Z7674,Z505,Z505⟩,(R (R Z1676 u92 92) u128 128),Z3460,Z6464⟩,⟨(R Z959 u23 23),(R u107 Z2270 107),Z3882,(R Z6961 u92 92)⟩,⟨Z1143,(R u124 Z2672 124),(R Z5050 u48 48),(R Z7255 u92 92)⟩⟩,⟨⟨⟨Z175,(R Z7434 u92 92),Z175,Z175⟩,(R u27 Z1414 27),(R u43 (R u27 Z3018 27) 43),(R (R (R Z5766 u38 38) u62 62) u102 102)⟩,⟨⟨(R Z588 u16 16),Z7723,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1873,Z3521,(R Z6748 u16 16)⟩,⟨Z1006,(R (R Z2482 u110 110) u128 128),Z4354,(R Z6993 u92 92)⟩,⟨(R u87 Z1188 87),Z2734,Z5246,(R Z7303 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u87 Z1232 87),(R u87 Z2823 87),(R Z5377 u48 48)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z7570,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R u29 (R u27 Z1573 27) 29),(R (R Z3207 u110 110) u128 128),(R (R (R Z5833 u38 38) u62 62) u102 102)⟩,⟨⟨Z776,(R (R (R Z7795 u30 30) u64 64) u128 128),Z776,Z776⟩,(R (R Z2099 u72 72) u102 102),Z3641,(R Z6901 u16 16)⟩,⟨(R Z1065 u23 23),(R u113 Z2550 113),Z4936,(R Z7175 u16 16)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7357 u16 16) u92 92),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1307,Z2859,(R (R Z5473 u38 38) u102 102)⟩,⟨⟨(R u8 Z372 8),Z7640,(R u8 Z372 8),(R u8 Z372 8)⟩,Z1630,Z3324,Z6300⟩,⟨(R u113 (R u65 Z876 65) 113),(R u107 Z2229 107),Z3823,(R Z6930 u16 16)⟩,⟨Z1126,Z2628,(R Z5016 u48 48),Z7227⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7411,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1351,(R u124 Z2975 124),(R (R (R Z5626 u38 38) u42 42) u102 102)⟩,⟨⟨(R Z510 u78 78),Z7679,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u113 (R u65 Z1720 65) 113),Z3465,(R (R Z6530 u64 64) u128 128)⟩,⟨Z991,(R u124 (R u107 Z2274 107) 124),(R Z4102 u48 48),(R (R Z6970 u64 64) u128 128)⟩,⟨Z1147,(R u49 Z2682 49),Z5195,(R (R Z7271 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z7442,(R Z189 u72 72),(R Z189 u72 72)⟩,(R u27 Z1419 27),(R u124 Z3080 124),(R (R Z5781 u48 48) u62 62)⟩,⟨⟨Z596,(R (R Z7732 u64 64) u128 128),Z596,Z596⟩,Z1882,Z3547,(R Z6767 u16 16)⟩,⟨Z1016,(R u49 Z2496 49),(R (R Z4558 u38 38) u102 102),(R Z7005 u30 30)⟩,⟨(R u87 Z1193 87),Z2764,(R (R (R Z5286 u38 38) u42 42) u102 102),(R Z7307 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7338 u16 16),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1240,(R u87 Z2831 87),(R (R Z5396 u38 38) u102 102)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z7580,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,(R u27 Z1579 27),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z5855 u42 42) u48 48) u62 62)⟩,⟨⟨Z822,(R (R Z7831 u64 64) u128 128),Z822,Z822⟩,(R u109 (R u107 Z2139 107) 109),Z3763,Z6913⟩,⟨Z1096,(R u113 Z2554 113),Z4951,(R Z7183 u16 16)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7366 u16 16) u30 30),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1315,Z2885,(R (R (R Z5486 u38 38) u62 62) u102 102)⟩,⟨⟨(R u65 Z440 65),(R Z7648 u92 92),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z3352,Z6336⟩,⟨Z908,(R u107 Z2235 107),Z3848,Z6935⟩,⟨Z1130,(R Z2653 u60 60),(R (R (R Z5030 u38 38) u42 42) u102 102),Z7235⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7419,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1356 u92 92),(R u124 Z2984 124),(R (R Z5638 u42 42) u48 48)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z7688 u30 30) u92 92),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,Z1771,Z3495,(R (R (R Z6568 u64 64) u92 92) u128 128)⟩,⟨Z996,(R u109 Z2325 109),Z4194,Z6974⟩,⟨(R u87 Z1179 87),(R u113 Z2712 113),(R Z5216 u42 42),Z7287⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u29 Z1477 29),(R u124 (R Z3102 u92 92) 124),(R Z5788 u62 62)⟩,⟨⟨(R Z614 u92 92),(R (R (R Z7758 u64 64) u92 92) u128 128),(R Z614 u92 92),(R Z614 u92 92)⟩,Z2032,Z3591,(R Z6777 u16 16)⟩,⟨Z1022,(R u113 Z2508 113),(R Z4584 u62 62),(R (R Z7026 u64 64) u128 128)⟩,⟨(R u8 Z1213 8),(R Z2781 u102 102),(R (R Z5298 u42 42) u48 48),(R Z7315 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7347 u16 16),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1254,Z2843,(R (R Z5410 u48 48) u62 62)⟩,⟨⟨(R u87 Z346 87),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u87 Z346 87),(R u87 Z346 87)⟩,(R u29 Z1588 29),(R Z3258 u128 128),Z6042⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z7843,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,(R Z2203 u110 110),Z3795,(R Z6919 u16 16)⟩,⟨Z1102,(R u113 Z2558 113),(R Z4961 u48 48),Z7190⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1322,(R u49 Z2902 49),(R (R Z5497 u42 42) u62 62)⟩,⟨⟨(R Z483 u42 42),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z483 u42 42),(R Z483 u42 42)⟩,Z1659,Z3418,(R (R Z6446 u64 64) u128 128)⟩,⟨Z931,(R u107 Z2240 107),Z3868,Z6942⟩,⟨Z1137,(R u124 Z2663 124),(R (R Z5045 u42 42) u62 62),Z7244⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z7425 u30 30),(R u8 Z158 8),(R u8 Z158 8)⟩,(R u27 Z1365 27),(R u124 Z2988 124),(R Z5646 u48 48)⟩,⟨⟨Z565,(R Z7697 u30 30),Z565,Z565⟩,(R u43 Z1789 43),Z3501,Z6716⟩,⟨Z1000,(R u109 (R u107 Z2409 107) 109),(R Z4246 u62 62),(R Z6983 u30 30)⟩,⟨(R u87 Z1183 87),(R u113 Z2719 113),Z5237,(R Z7294 u16 16)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7467 u64 64) u128 128),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1558,(R u109 Z3137 109),(R (R (R Z5818 u38 38) u48 48) u102 102)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z7765 u64 64) u92 92) u128 128),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,Z2049,Z3616,(R Z6808 u92 92)⟩,⟨Z1031,(R u49 Z2525 49),(R (R (R Z4644 u38 38) u62 62) u102 102),(R Z7044 u30 30)⟩,⟨(R u8 Z1218 8),(R Z2786 u102 102),(R Z5306 u48 48),(R Z7320 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7327 u16 16),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u87 Z1228 87),Z2818,(R Z5347 u48 48)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1569 u78 78) u93 93),Z3193,(R (R (R Z5828 u38 38) u48 48) u102 102)⟩,⟨⟨Z758,(R (R (R Z7786 u30 30) u64 64) u128 128),Z758,Z758⟩,Z2092,Z3635,(R (R (R Z6855 u30 30) u64 64) u128 128)⟩,⟨(R Z1040 u92 92),(R u49 Z2530 49),Z4922,(R (R (R Z7144 u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1304 u91 91),Z2852,(R Z5438 u48 48)⟩,⟨⟨(R u8 Z359 8),Z7635,(R u8 Z359 8),(R u8 Z359 8)⟩,(R u87 Z1618 87),Z3317,(R Z6236 u16 16)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u43 Z2224 43),Z3813,(R Z6925 u16 16)⟩,⟨Z1114,(R u113 Z2603 113),(R Z4986 u48 48),Z7207⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1342,(R (R Z2971 u42 42) u62 62),(R Z5612 u48 48)⟩,⟨⟨(R Z506 u78 78),Z7675,(R Z506 u78 78),(R Z506 u78 78)⟩,(R (R Z1677 u92 92) u128 128),Z3462,(R (R Z6490 u64 64) u128 128)⟩,⟨(R Z986 u91 91),(R u124 (R u107 Z2271 107) 124),Z3885,(R Z6962 u30 30)⟩,⟨Z1144,(R u124 Z2674 124),(R Z5052 u62 62),(R (R (R Z7256 u64 64) u92 92) u128 128)⟩⟩,⟨⟨⟨Z181,(R Z7435 u30 30),Z181,Z181⟩,(R u27 Z1415 27),(R u124 (R u107 Z3028 107) 124),(R (R Z5774 u42 42) u48 48)⟩,⟨⟨(R Z590 u16 16),Z7724,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1875,Z3525,(R Z6764 u16 16)⟩,⟨Z1007,(R (R Z2484 u110 110) u128 128),Z4356,(R Z6997 u92 92)⟩,⟨(R u87 Z1190 87),(R Z2756 u62 62),Z5273,(R Z7304 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7332 u16 16),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u87 Z1234 87),Z2827,Z5378⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z7574,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,(R u29 Z1575 29),(R (R Z3208 u110 110) u128 128),(R (R (R Z5837 u38 38) u62 62) u102 102)⟩,⟨⟨Z809,(R (R (R Z7796 u30 30) u64 64) u128 128),Z809,Z809⟩,(R Z2100 u72 72),Z3684,Z6904⟩,⟨(R u87 Z1072 87),(R u113 Z2551 113),Z4939,(R Z7176 u16 16)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7358 u16 16) u92 92),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1309,Z2867,(R Z5475 u42 42)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z7642 u64 64) u128 128),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,(R (R Z1646 u16 16) u30 30),Z3326,Z6302⟩,⟨Z894,(R u107 Z2230 107),Z3825,(R (R (R Z6931 u16 16) u64 64) u128 128)⟩,⟨Z1127,(R Z2650 u60 60),Z5017,(R Z7228 u92 92)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7412,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1353,(R u124 Z2976 124),(R (R (R Z5627 u38 38) u48 48) u102 102)⟩,⟨⟨(R Z511 u78 78),Z7682,(R Z511 u78 78),(R Z511 u78 78)⟩,Z1731,Z3488,(R (R Z6532 u64 64) u128 128)⟩,⟨Z993,(R u107 Z2275 107),(R Z4114 u62 62),Z6971⟩,⟨(R u87 Z1175 87),(R u49 Z2688 49),(R Z5206 u62 62),(R (R Z7282 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z7443 u64 64) u128 128),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u27 Z1421 27),(R (R u124 Z3099 124) u128 128),(R Z5782 u48 48)⟩,⟨⟨Z602,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z602,Z602⟩,Z1887,Z3563,(R (R Z6769 u16 16) u92 92)⟩,⟨Z1018,(R u49 Z2505 49),(R (R Z4560 u38 38) u102 102),(R (R (R Z7008 u30 30) u64 64) u128 128)⟩,⟨(R u87 Z1194 87),Z2769,(R (R (R Z5290 u38 38) u62 62) u102 102),(R Z7308 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7339 u16 16),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1242,(R u87 Z2833 87),(R (R Z5403 u42 42) u48 48)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z7584,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,Z1582,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z5856 u42 42) u48 48)⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z7833,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,(R u109 (R u107 Z2141 107) 109),Z3767,(R (R Z6916 u64 64) u128 128)⟩,⟨Z1098,(R u113 Z2555 113),Z4957,(R Z7184 u16 16)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1316,(R Z2888 u128 128),(R (R Z5487 u38 38) u102 102)⟩,⟨⟨(R u65 Z446 65),(R Z7649 u92 92),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1650 u16 16) u64 64),Z3357,(R (R Z6348 u64 64) u128 128)⟩,⟨Z920,(R u107 Z2236 107),Z3854,(R Z6936 u92 92)⟩,⟨Z1131,(R Z2654 u60 60),(R (R (R Z5031 u38 38) u48 48) u102 102),(R (R Z7237 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7422 u64 64) u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1359 u92 92),(R u124 Z2985 124),(R Z5642 u42 42)⟩,⟨⟨(R u107 Z542 107),(R Z7693 u92 92),(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1780 u102 102),Z3496,(R (R (R Z6598 u30 30) u64 64) u128 128)⟩,⟨Z997,(R u109 Z2326 109),Z4196,Z6978⟩,⟨(R u87 Z1180 87),(R u113 Z2713 113),(R Z5217 u48 48),(R (R Z7289 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z7457 u30 30),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R u29 (R Z1489 u13 13) 29) u30 30) u61 61),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R (R Z5790 u38 38) u42 42) u102 102)⟩,⟨⟨(R Z615 u92 92),(R Z7759 u92 92),(R Z615 u92 92),(R Z615 u92 92)⟩,Z2046,Z3613,(R (R (R Z6778 u16 16) u64 64) u128 128)⟩,⟨Z1025,(R u113 Z2515 113),(R (R (R Z4626 u38 38) u42 42) u102 102),(R (R Z7033 u64 64) u128 128)⟩,⟨(R u8 Z1215 8),(R Z2783 u102 102),(R (R Z5301 u42 42) u62 62),(R Z7316 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7348 u16 16),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u29 (R u27 Z1255 27) 29),Z2844,(R Z5411 u48 48)⟩,⟨⟨(R Z348 u72 72),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z348 u72 72),(R Z348 u72 72)⟩,(R u27 Z1591 27),(R Z3260 u128 128),Z6044⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z7851 u64 64) u128 128),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,(R Z2204 u110 110),Z3799,(R Z6920 u16 16)⟩,⟨Z1105,(R u49 Z2576 49),Z4965,Z7191⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7379 u16 16),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1323,(R u113 Z2928 113),(R Z5498 u42 42)⟩,⟨⟨Z489,Z7663,Z489,Z489⟩,Z1665,Z3432,Z6452⟩,⟨Z932,(R u107 Z2241 107),Z3875,(R (R Z6945 u64 64) u128 128)⟩,⟨Z1138,(R u124 Z2665 124),(R Z5046 u42 42),Z7246⟩⟩,⟨⟨⟨(R u8 Z159 8),Z7426,(R u8 Z159 8),(R u8 Z159 8)⟩,(R u27 Z1371 27),Z2989,(R Z5652 u62 62)⟩,⟨⟨Z579,(R (R (R Z7704 u30 30) u64 64) u128 128),Z579,Z579⟩,(R u107 Z1815 107),Z3505,(R Z6721 u92 92)⟩,⟨Z1001,(R u109 (R u107 Z2419 107) 109),(R Z4346 u42 42),Z6984⟩,⟨(R u87 Z1185 87),(R u113 Z2720 113),(R Z5241 u42 42),(R Z7295 u16 16)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7478 u64 64) u128 128),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1560,(R u109 Z3139 109),(R (R (R (R Z5823 u38 38) u42 42) u48 48) u102 102)⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R Z7768 u64 64) u92 92) u128 128),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,(R u8 Z2059 8),Z3619,Z6821⟩,⟨Z1034,(R u49 Z2526 49),(R (R Z4676 u42 42) u48 48),(R Z7053 u16 16)⟩,⟨Z1219,Z2795,(R Z5312 u62 62),(R Z7321 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7328 u16 16),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u87 Z1229 87),(R u87 Z2820 87),Z5351⟩,⟨⟨Z247,Z7567,Z247,Z247⟩,(R (R Z1570 u78 78) u93 93),Z3202,(R (R (R (R Z5830 u38 38) u48 48) u62 62) u102 102)⟩,⟨⟨Z773,(R (R (R Z7790 u30 30) u64 64) u128 128),Z773,Z773⟩,(R (R Z2097 u72 72) u102 102),Z3637,(R (R Z6862 u64 64) u128 128)⟩,⟨(R Z1041 u92 92),(R u49 Z2532 49),Z4924,(R Z7173 u16 16)⟩⟩,⟨⟨⟨Z35,(R (R Z7354 u16 16) u92 92),Z35,Z35⟩,(R Z1305 u93 93),Z2853,Z5442⟩,⟨⟨(R u8 Z363 8),Z7638,(R u8 Z363 8),(R u8 Z363 8)⟩,(R (R Z1621 u91 91) u93 93),Z3318,(R Z6248 u16 16)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3817,(R Z6927 u16 16)⟩,⟨Z1122,(R u113 Z2604 113),(R Z4989 u62 62),Z7215⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1343,(R (R (R Z2972 u42 42) u60 60) u62 62),(R Z5615 u62 62)⟩,⟨⟨(R Z507 u78 78),(R (R Z7677 u64 64) u128 128),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u49 (R u1 Z1688 1) 49),Z3463,(R (R Z6492 u64 64) u128 128)⟩,⟨Z989,(R u107 Z2272 107),Z3886,Z6963⟩,⟨Z1145,Z2677,Z5053,(R (R (R Z7264 u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨Z187,Z7436,Z187,Z187⟩,(R u27 Z1416 27),(R u124 (R u107 Z3031 107) 124),(R Z5778 u42 42)⟩,⟨⟨(R Z591 u16 16),Z7727,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1876,Z3545,(R Z6765 u16 16)⟩,⟨Z1008,(R u49 Z2490 49),(R Z4450 u48 48),(R (R (R Z7000 u64 64) u92 92) u128 128)⟩,⟨(R u87 Z1191 87),(R Z2757 u38 38),(R Z5275 u62 62),(R Z7305 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7333 u16 16) u92 92),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u87 Z1236 87),(R u87 Z2828 87),(R (R (R Z5391 u38 38) u42 42) u102 102)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z7577 u64 64) u128 128),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u29 Z1576 29),(R (R Z3210 u110 110) u128 128),(R (R Z5845 u48 48) u62 62)⟩,⟨⟨Z810,(R (R Z7814 u64 64) u128 128),Z810,Z810⟩,(R (R Z2101 u72 72) u102 102),Z3716,Z6905⟩,⟨(R Z1093 u93 93),(R u113 Z2552 113),Z4943,(R Z7177 u16 16)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7360 u16 16) u92 92),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1310,Z2869,(R (R Z5481 u38 38) u102 102)⟩,⟨⟨(R u1 Z414 1),(R Z7644 u92 92),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1647 u30 30) u64 64),Z3328,Z6304⟩,⟨Z906,(R u107 Z2232 107),Z3830,Z6933⟩,⟨Z1128,Z2651,(R Z5019 u62 62),Z7233⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7413 u92 92),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1354 u92 92),Z2978,(R (R (R Z5630 u38 38) u62 62) u102 102)⟩,⟨⟨(R u43 Z519 43),(R (R Z7684 u64 64) u128 128),(R u43 Z519 43),(R u43 Z519 43)⟩,(R Z1755 u42 42),Z3489,(R Z6556 u92 92)⟩,⟨Z994,(R u107 Z2277 107),(R Z4116 u62 62),(R Z6972 u92 92)⟩,⟨(R u87 Z1177 87),(R u49 Z2694 49),Z5209,Z7283⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z7449 u92 92),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1424,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z5784 u62 62)⟩,⟨⟨Z609,(R Z7744 u92 92),Z609,Z609⟩,Z1996,Z3574,(R Z6774 u16 16)⟩,⟨Z1019,(R u113 Z2506 113),Z4574,Z7012⟩,⟨(R u87 Z1195 87),Z2773,(R (R Z5291 u38 38) u102 102),(R Z7309 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7341 u16 16),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1245,Z2840,(R Z5407 u42 42)⟩,⟨⟨(R u8 Z309 8),(R (R Z7587 u64 64) u128 128),(R u8 Z309 8),(R u8 Z309 8)⟩,(R u29 (R u27 Z1584 27) 29),Z3248,(R (R Z5864 u48 48) u62 62)⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z7834,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,Z2201,Z3793,(R Z6917 u16 16)⟩,⟨Z1099,(R u113 Z2556 113),(R (R Z4958 u38 38) u102 102),(R Z7186 u16 16)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7371 u16 16),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1317,(R Z2890 u128 128),(R (R Z5494 u42 42) u48 48)⟩,⟨⟨Z459,(R (R (R Z7651 u64 64) u92 92) u128 128),Z459,Z459⟩,Z1653,Z3359,(R Z6412 u92 92)⟩,⟨Z922,(R u107 Z2238 107),Z3861,(R Z6937 u30 30)⟩,⟨Z1132,(R u124 Z2659 124),(R (R (R Z5034 u38 38) u62 62) u102 102),(R Z7238 u92 92)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7423,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z1361 27),(R u124 Z2986 124),(R Z5643 u48 48)⟩,⟨⟨(R u107 Z545 107),(R Z7695 u92 92),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1781,Z3498,(R (R (R Z6600 u30 30) u64 64) u128 128)⟩,⟨Z998,(R u109 Z2327 109),Z4202,Z6980⟩,⟨(R u87 Z1181 87),(R u113 Z2714 113),(R Z5220 u62 62),(R (R Z7292 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R u29 (R Z1490 u13 13) 29) u30 30) u61 61),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R (R Z5791 u38 38) u48 48) u102 102)⟩,⟨⟨(R Z616 u92 92),(R Z7760 u92 92),(R Z616 u92 92),(R Z616 u92 92)⟩,Z2047,Z3614,(R (R Z6792 u64 64) u128 128)⟩,⟨Z1027,(R u113 Z2521 113),(R (R (R Z4628 u38 38) u42 42) u102 102),(R (R Z7035 u64 64) u128 128)⟩,⟨Z1216,(R Z2784 u102 102),(R Z5302 u42 42),(R Z7318 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7349 u16 16),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1290,Z2846,(R Z5417 u62 62)⟩,⟨⟨(R u8 Z354 8),(R (R Z7611 u64 64) u128 128),(R u8 Z354 8),(R u8 Z354 8)⟩,(R u87 Z1606 87),(R Z3261 u128 128),(R Z6062 u92 92)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2205,Z3800,(R Z6921 u16 16)⟩,⟨Z1107,(R u49 Z2579 49),Z4981,(R Z7192 u92 92)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1327,(R u113 Z2934 113),(R Z5502 u48 48)⟩,⟨⟨Z500,(R (R Z7666 u64 64) u128 128),Z500,Z500⟩,(R (R Z1673 u92 92) u128 128),Z3434,(R Z6456 u92 92)⟩,⟨Z933,(R u43 Z2251 43),Z3880,Z6959⟩,⟨Z1140,(R u124 Z2669 124),(R Z5047 u48 48),(R (R Z7247 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z7430,(R u8 Z160 8),(R u8 Z160 8)⟩,(R u27 Z1382 27),Z2991,(R (R (R Z5762 u38 38) u42 42) u102 102)⟩,⟨⟨(R Z586 u16 16),Z7708,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1837,Z3506,(R (R Z6730 u64 64) u128 128)⟩,⟨Z1002,(R u109 (R u107 Z2420 107) 109),(R Z4348 u42 42),Z6988⟩,⟨(R u87 Z1186 87),(R u113 Z2725 113),(R Z5242 u48 48),(R (R Z7297 u16 16) u92 92)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7485 u64 64) u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1563,(R u109 Z3143 109),(R (R (R Z5824 u38 38) u42 42) u102 102)⟩,⟨⟨Z724,(R Z7770 u30 30),Z724,Z724⟩,(R u8 Z2068 8),Z3620,(R (R Z6828 u64 64) u128 128)⟩,⟨(R Z1036 u92 92),(R u49 Z2527 49),(R (R Z4702 u48 48) u62 62),(R Z7054 u16 16)⟩,⟨(R u8 Z1220 8),(R Z2810 u23 23),Z5314,(R (R Z7322 u16 16) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7330 u16 16),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u87 Z1231 87),(R u87 Z2822 87),(R (R Z5374 u38 38) u102 102)⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R Z7568 u92 92),(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,Z1572,(R (R Z3205 u110 110) u128 128),(R (R (R Z5831 u38 38) u48 48) u102 102)⟩,⟨⟨Z775,(R (R (R Z7793 u30 30) u64 64) u128 128),Z775,Z775⟩,(R (R Z2098 u72 72) u102 102),Z3639,(R (R Z6873 u64 64) u128 128)⟩,⟨Z1042,(R u113 Z2549 113),(R Z4932 u48 48),(R Z7174 u16 16)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7356 u16 16) u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1306 u91 91) u93 93),Z2856,(R (R Z5465 u38 38) u102 102)⟩,⟨⟨(R u8 Z365 8),Z7639,(R u8 Z365 8),(R u8 Z365 8)⟩,Z1625,Z3322,(R Z6280 u16 16)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u107 Z2228 107),Z3818,(R Z6928 u16 16)⟩,⟨Z1124,(R u113 Z2605 113),(R Z5015 u42 42),Z7223⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1350,(R u124 Z2973 124),(R (R Z5617 u38 38) u102 102)⟩,⟨⟨(R Z508 u78 78),Z7678,(R Z508 u78 78),(R Z508 u78 78)⟩,(R u113 (R u65 Z1714 65) 113),Z3464,Z6520⟩,⟨Z990,(R u107 Z2273 107),Z4070,Z6967⟩,⟨Z1146,Z2681,(R Z5056 u62 62),Z7268⟩⟩,⟨⟨⟨(R Z188 u72 72),Z7440,(R Z188 u72 72),(R Z188 u72 72)⟩,(R u27 Z1418 27),(R u124 (R u107 Z3033 107) 124),(R Z5779 u48 48)⟩,⟨⟨Z592,(R (R Z7729 u64 64) u128 128),Z592,Z592⟩,Z1879,Z3546,(R Z6766 u16 16)⟩,⟨Z1009,(R u49 Z2495 49),Z4466,(R Z7001 u30 30)⟩,⟨(R u87 Z1192 87),Z2762,Z5276,(R (R (R Z7306 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7336 u16 16),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1238,Z2830,(R (R (R Z5395 u38 38) u62 62) u102 102)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z7579 u30 30),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,(R u27 Z1578 27),Z3211,(R (R Z5853 u42 42) u48 48)⟩,⟨⟨Z813,(R (R Z7817 u64 64) u128 128),Z813,Z813⟩,(R u109 (R u107 Z2129 107) 109),Z3756,(R Z6907 u92 92)⟩,⟨Z1095,(R u113 Z2553 113),(R Z4947 u48 48),(R (R Z7178 u16 16) u92 92)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1311,Z2872,(R (R Z5484 u38 38) u102 102)⟩,⟨⟨(R u65 Z437 65),(R Z7647 u92 92),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),Z3351,Z6334⟩,⟨Z907,(R u107 Z2233 107),Z3847,Z6934⟩,⟨Z1129,(R Z2652 u60 60),Z5020,Z7234⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7415,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1355 u92 92),(R u124 Z2983 124),(R (R Z5631 u38 38) u102 102)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z7687 u64 64) u128 128),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,(R (R Z1756 u38 38) u42 42),Z3491,(R (R (R Z6566 u64 64) u92 92) u128 128)⟩,⟨Z995,(R u124 (R u107 Z2278 107) 124),Z4120,(R Z6973 u30 30)⟩,⟨(R u87 Z1178 87),(R u113 Z2708 113),(R (R Z5214 u38 38) u102 102),Z7284⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z7451 u92 92),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1427,(R (R u124 (R Z3101 u92 92) 124) u128 128),Z5785⟩,⟨⟨(R Z612 u92 92),(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z2020 u37 37) u47 47),Z3589,(R Z6775 u16 16)⟩,⟨Z1021,(R u113 Z2507 113),(R Z4582 u62 62),(R (R Z7015 u64 64) u128 128)⟩,⟨Z1201,Z2778,(R Z5296 u62 62),(R (R Z7310 u16 16) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1253 u72 72),Z2841,(R Z5408 u48 48)⟩,⟨⟨(R u87 Z343 87),(R Z7593 u92 92),(R u87 Z343 87),(R u87 Z343 87)⟩,(R u29 (R u27 Z1585 27) 29),Z3252,(R (R Z5868 u48 48) u62 62)⟩,⟨⟨(R Z826 u78 78),Z7837,(R Z826 u78 78),(R Z826 u78 78)⟩,(R Z2202 u110 110),Z3794,(R Z6918 u16 16)⟩,⟨Z1101,(R u113 Z2557 113),(R Z4960 u42 42),(R (R (R Z7187 u16 16) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7375 u16 16),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1321,(R Z2892 u128 128),(R Z5495 u42 42)⟩,⟨⟨(R u14 Z471 14),(R Z7656 u30 30),(R u14 Z471 14),(R u14 Z471 14)⟩,Z1654,Z3395,Z6420⟩,⟨Z930,(R u107 Z2239 107),Z3866,Z6938⟩,⟨Z1133,(R u124 Z2662 124),(R (R Z5042 u42 42) u48 48),Z7240⟩⟩,⟨⟨⟨Z141,(R Z7424 u92 92),Z141,Z141⟩,(R u27 Z1362 27),(R u124 Z2987 124),(R (R Z5645 u48 48) u62 62)⟩,⟨⟨(R Z559 u91 91),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z559 u91 91),(R Z559 u91 91)⟩,(R Z1782 u102 102),Z3500,(R Z6715 u16 16)⟩,⟨Z999,(R (R u109 Z2328 109) u110 110),(R Z4234 u48 48),(R (R Z6981 u64 64) u128 128)⟩,⟨(R u87 Z1182 87),(R u113 Z2718 113),Z5221,(R Z7293 u16 16)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7464,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1556,(R u109 Z3134 109),(R (R (R Z5817 u38 38) u42 42) u102 102)⟩,⟨⟨(R Z617 u92 92),(R Z7763 u92 92),(R Z617 u92 92),(R Z617 u92 92)⟩,Z2048,Z3615,Z6798⟩,⟨Z1028,(R u49 Z2523 49),(R (R (R Z4642 u38 38) u62 62) u102 102),(R (R Z7036 u64 64) u128 128)⟩,⟨(R u8 Z1217 8),(R Z2785 u102 102),(R (R Z5305 u48 48) u62 62),(R (R (R Z7319 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7351 u16 16),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1301 u91 91) u93 93),Z2847,Z5433⟩,⟨⟨(R u8 Z356 8),(R (R Z7629 u64 64) u128 128),(R u8 Z356 8),(R u8 Z356 8)⟩,(R u87 Z1607 87),(R Z3262 u128 128),(R Z6064 u92 92)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u43 Z2213 43),Z3810,(R (R Z6922 u16 16) u92 92)⟩,⟨Z1108,(R u49 Z2588 49),(R (R Z4983 u38 38) u102 102),Z7200⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7388 u16 16),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1328 u30 30),(R u113 Z2937 113),Z5505⟩,⟨⟨Z501,Z7673,Z501,Z501⟩,(R (R Z1674 u92 92) u128 128),Z3451,Z6462⟩,⟨Z934,(R u107 Z2269 107),Z3881,Z6960⟩,⟨Z1142,(R u124 Z2671 124),(R (R Z5049 u48 48) u62 62),(R Z7253 u92 92)⟩⟩,⟨⟨⟨Z165,(R (R Z7433 u64 64) u128 128),Z165,Z165⟩,(R u27 Z1383 27),Z2997,(R (R (R Z5763 u38 38) u48 48) u102 102)⟩,⟨⟨(R Z587 u16 16),(R (R Z7711 u64 64) u128 128),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1853,Z3517,(R Z6732 u16 16)⟩,⟨Z1003,(R u109 (R u107 Z2421 107) 109),(R Z4350 u48 48),(R (R Z6991 u64 64) u128 128)⟩,⟨(R u87 Z1187 87),(R u113 Z2726 113),(R Z5245 u62 62),(R Z7301 u16 16)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7488 u64 64) u128 128),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1566 u78 78) u93 93),(R u109 Z3145 109),(R (R (R (R Z5826 u38 38) u42 42) u62 62) u102 102)⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,Z2080,Z3632,Z6831⟩,⟨(R Z1037 u92 92),(R u49 Z2528 49),(R (R Z4704 u48 48) u62 62),(R Z7055 u16 16)⟩,⟨(R u8 Z1221 8),Z2815,(R (R Z5319 u38 38) u102 102),(R (R Z7323 u16 16) u30 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14417 ok14417)
