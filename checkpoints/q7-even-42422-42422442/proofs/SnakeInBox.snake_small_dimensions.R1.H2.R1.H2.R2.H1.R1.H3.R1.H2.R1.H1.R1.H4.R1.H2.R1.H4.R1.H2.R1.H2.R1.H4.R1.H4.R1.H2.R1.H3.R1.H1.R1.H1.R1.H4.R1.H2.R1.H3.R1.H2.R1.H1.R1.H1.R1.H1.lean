import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s31479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870333587488792) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 927853678659469352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 765699907113009166) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040911047)) (node (node (lf 13624500363) (lf 94567664025616) (lf 13624500363) (lf 13624500363)) (node (lf 2886000655) (lf 1004407179904008204) (lf 2886000655) (lf 2886000655)) (node (lf 130306960629957) (lf 10738073648) (lf 130306960629957) (lf 130306960629957)) (lf 16846348531)) (node (node (lf 46732801155093) (lf 94568603549726) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319124) (lf 14966636582) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777863) (lf 7231952430489609371686) (lf 1777863) (lf 1777863)) (lf 2072769)) (node (node (lf 12550660251) (lf 116561655005256) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276699) (lf 8560027915313891016712) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980386013) (lf 13153992772) (lf 16980386013) (lf 16980386013)) (lf 3244369))) (node (node (node (lf 1409392645) (lf 12483584058) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 7527136372163099492404) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 9530114062) (lf 13893165191) (lf 13893165191)) (lf 16040960235)) (node (node (lf 2080514063) (lf 927820693310341136) (lf 2080514063) (lf 2080514063)) (node (lf 26941055115281) (lf 1004407180038225934) (lf 26941055115281) (lf 26941055115281)) (node (lf 12322920480632667160590) (lf 15570567272) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 139104664461493)) (node (node (lf 3691241495) (lf 13422362664) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 122608297689136) (lf 105015642841255) (lf 105015642841255)) (node (lf 729173) (lf 101166478721066) (lf 729173) (lf 729173)) (lf 3277077)) (node (node (lf 105014166282383) (lf 918821190502776862) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592315) (lf 1044909887320358920) (lf 4362592315) (lf 4362592315)) (lf 15101272225) (lf 3514795))) (node (node (node (lf 13355835527) (lf 98966985670696) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 8265069192104676802624) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 801722102901522452) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906726093)) (node (node (lf 927828394254614662) (lf 112160387203096) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133602810945683) (lf 122607895838776) (lf 133602810945683) (lf 133602810945683)) (node (lf 53331750395977) (lf 93469494558756) (lf 53331750395977) (lf 53331750395977)) (lf 206715166064696)) (node (node (lf 10330573011789929414664) (lf 100067638165556) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825655861) (lf 1826896) (lf 3825655861) (lf 3825655861)) (node (lf 1007709) (lf 1098979471933243440) (lf 1007709) (lf 1007709)) (lf 3162407)) (node (node (lf 123708011454617) (lf 7527136360068471586846) (lf 123708011454617) (lf 123708011454617)) (node (lf 516127) (lf 738678309214519308) (lf 516127) (lf 516127)) (lf 1990819) (lf 3482023))) (node (node (node (lf 110511187435657) (lf 927847087293972544) (lf 110511187435657) (lf 110511187435657)) (node (lf 129753983303844) (lf 14966390792) (lf 129753983303844) (lf 129753983303844)) (node (lf 5302231115) (lf 765703206855852070) (lf 5302231115) (lf 5302231115)) (lf 1957999)) (node (node (lf 88520417992841) (lf 7084360455804573614104) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339638464533) (lf 828752496960143396) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 129753378816036) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1711436586065756268)) (node (node (lf 101715631349897) (lf 138550679928886) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825541145) (lf 720654014831771656) (lf 3825541145) (lf 3825541145)) (node (lf 1728715) (lf 101167015591986) (lf 1728715) (lf 1728715)) (lf 3440961)) (node (node (lf 88255274378863047984037892) (lf 954863182198259752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047669808) (lf 1062926485121531916) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15906676933) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 10940039198) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 1135020364117164072) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 1071944681774759950) (lf 125908377247941) (lf 125908377247941)) (lf 9076870068535266164902)) (node (node (lf 81000834017446539126980612) (lf 105562780467216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600039) (lf 950340894765252622) (lf 7449600039) (lf 7449600039)) (node (lf 1062970472097464516) (lf 134151156957232) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2007157)) (node (node (lf 99516071190675) (lf 105563719991326) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796967) (lf 1071979318001647654) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023635) (lf 104464745218086) (lf 2023635) (lf 2023635)) (lf 3260675)) (node (node (lf 1302559) (lf 116561923440716) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 91268592222216) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232471756) (lf 15838576720) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3490133))) (node (node (node (lf 4630814725) (lf 12885450816) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128457) (lf 9298023803242437673012) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120453701) (lf 10738630676) (lf 44535120453701) (lf 44535120453701)) (lf 16846282987)) (node (node (lf 87420906365067) (lf 7379562399781945344016) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 116009215361044) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 1044939577892864062) (lf 131405532684431) (lf 131405532684431)) (lf 1135041812513980596)) (node (node (lf 10268893319) (lf 15033172008) (lf 10268893319) (lf 10268893319)) (node (lf 105015642742935) (lf 14161428530) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288921) (lf 11409162282) (lf 6510288921) (lf 6510288921)) (lf 3424537)) (node (node (lf 8191210140627843104918) (lf 7379472335485979164702) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 107761266884616) (lf 4362592287) (lf 4362592287)) (lf 1925349) (lf 3260771))) (node (node (node (lf 1122313) (lf 138546787147816) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 9298167936022699835476) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 129752305074196) (lf 128106595147913) (lf 128106595147913)) (lf 130307900154029)) (node (node (lf 44531361898509) (lf 138548666662936) (lf 44531361898509) (lf 44531361898509)) (node (lf 6863008549520194945170) (lf 116011631378500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396644407632502292552) (lf 1044925280483147812) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 8389615675)) (node (node (lf 10330573028832560971784) (lf 112162266251316) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772715033) (lf 15839518828) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007691) (lf 15570108464) (lf 1007691) (lf 1007691)) (lf 3277107)) (node (node (lf 1008911880453079184) (lf 9298077834343338311710) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105015911309471) (lf 828750301762093068) (lf 105015911309471) (lf 105015911309471)) (lf 7852597349) (lf 3408249))) (node (node (node (lf 109961364447366) (lf 1135014321366990912) (lf 109961364447366) (lf 109961364447366)) (node (lf 129753983254668) (lf 1004410478170505224) (lf 129753983254668) (lf 129753983254668)) (node (lf 15772278987) (lf 91270203179046) (lf 15772278987) (lf 15772278987)) (lf 16040911055)) (node (node (lf 87970662170764) (lf 7822257240352062128152) (lf 87970662170764) (lf 87970662170764)) (node (lf 101716973740197) (lf 950363985986175012) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 8560172045895129923620) (lf 134704470204565) (lf 134704470204565)) (lf 16980599029)) (node (node (lf 6789122479188201341064) (lf 113262180548666) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288703129) (lf 747685508200841224) (lf 106115288703129) (lf 106115288703129)) (node (lf 1663131) (lf 134152364916786) (lf 1663131) (lf 1663131)) (lf 3178821)) (node (node (lf 125355869642914) (lf 918836583665713192) (lf 125355869642914) (lf 125355869642914)) (node (lf 12953575585) (lf 104463000387596) (lf 12953575585) (lf 12953575585)) (lf 15369543845) (lf 3441023)))) (node (node (node (node (lf 1597579) (lf 548904) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 7379517379178834346028) (lf 57727649128487) (lf 57727649128487)) (node (lf 1026937276964839618) (lf 93468018163726) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7047028777)) (node (node (lf 112711552835723) (lf 123154966773776) (lf 112711552835723) (lf 112711552835723)) (node (lf 11142328850567661928462) (lf 1004392886386851854) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 8707854107422429315212) (lf 882806692772347960) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389566517)) (node (node (lf 98966248267922) (lf 116558836432926) (lf 98966248267922) (lf 98966248267922)) (node (lf 105015777091763) (lf 14966669354) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826967) (lf 1098969576328790054) (lf 1826967) (lf 1826967)) (lf 3547567)) (node (node (lf 1288063580369010702) (lf 123159127523406) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1126004372998078618) (lf 9002758780282980319240) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 130857722298476) (lf 1843297) (lf 1843297)) (lf 3490135))) (node (node (node (lf 4764803079) (lf 13826023502) (lf 4764803079) (lf 4764803079)) (node (lf 3959791659) (lf 8264979114614571089974) (lf 3959791659) (lf 3959791659)) (node (lf 57729259986953) (lf 6789149498030877360148) (lf 57729259986953) (lf 57729259986953)) (lf 15772246187)) (node (node (lf 113810124972175) (lf 86871619387416) (lf 113810124972175) (lf 113810124972175)) (node (lf 92487031319406406334308386) (lf 1098994317488193556) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1071978770998018190) (lf 1099009161700474990) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16577880247)) (node (node (lf 10671546503) (lf 102266124582956) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651925142) (lf 1004407182856798264) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272277) (lf 134151828045866) (lf 15101272277) (lf 15101272277)) (lf 3440927)) (node (node (lf 88521357598865) (lf 6863008537417445982238) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638576148511) (lf 882780299124572168) (lf 34638576148511) (lf 34638576148511)) (lf 1925351) (lf 3309929))) (node (node (node (lf 40134926016521) (lf 954862082686615587) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416805) (lf 122606285029384) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906121) (lf 765702107344224292) (lf 128107668906121) (lf 128107668906121)) (lf 16980484301)) (node (node (lf 26939175837705) (lf 864774695634141208) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929061901273685835922) (lf 127558315409512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745107) (lf 101166076067876) (lf 1745107) (lf 1745107)) (lf 16980599027)) (node (node (lf 88520954929289) (lf 138550545711156) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737953542169) (lf 122608297836606) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 104458973855792) (lf 1827037) (lf 1827037)) (lf 3424567)) (node (node (lf 319523) (lf 864790088797028392) (lf 319523) (lf 319523)) (node (lf 105565935550622) (lf 90169349013516) (lf 105565935550622) (lf 105565935550622)) (lf 7315693637) (lf 3506553))) (node (node (node (lf 9597722763) (lf 927853686511222860) (lf 9597722763) (lf 9597722763)) (node (lf 7449485355) (lf 1004380791624548364) (lf 7449485355) (lf 7449485355)) (node (lf 1679437) (lf 828755800662409258) (lf 1679437) (lf 1679437)) (lf 1958121)) (node (node (lf 3422740499) (lf 7822284261949826400280) (lf 3422740499) (lf 3422740499)) (node (lf 134702322573477) (lf 1044957720103157796) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 11140464678) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980484317)) (node (node (lf 7969822190145161576584) (lf 109964048269376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717040857240) (lf 87970057682952) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510321749) (lf 127555697705016) (lf 6510321749) (lf 6510321749)) (lf 3342661)) (node (node (lf 3691323431) (lf 1135009369000722472) (lf 3691323431) (lf 3691323431)) (node (lf 581699) (lf 129751768203276) (lf 581699) (lf 581699)) (lf 7047274567) (lf 10939924496)))) (node (node (node (node (lf 872488965) (lf 12080930868) (lf 872488965) (lf 872488965)) (node (lf 31339370061861) (lf 9298059827641410191404) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893181639) (lf 78070694674446) (lf 13893181639) (lf 13893181639)) (lf 128108541542600)) (node (node (lf 918828891648401546) (lf 819734300642836496) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362477609) (lf 950360685974847502) (lf 4362477609) (lf 4362477609)) (node (lf 12322920481182758551622) (lf 1098979474886524984) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 139104664576213)) (node (node (lf 1237015) (lf 12080021544) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 122607894986800) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002143725928598) (lf 1062942977795948586) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3244301)) (node (node (lf 88521357615247) (lf 138553498501216) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 828737101985349640) (lf 1564735) (lf 1564735)) (lf 193520556802128) (lf 3408225))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578930204834) (lf 9298113878533520130106) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874249) (lf 9002776801278559600660) (lf 57729796874249) (lf 57729796874249)) (lf 68726792233005)) (node (node (lf 7600770206283894702214) (lf 100065759117336) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 100617462112403) (lf 122606956314666) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535523155985) (lf 747687703466000420) (lf 44535523155985) (lf 44535523155985)) (lf 7047159865)) (node (node (lf 31337759301653) (lf 113261241024556) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 14161526846) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 12348489776) (lf 15101272217) (lf 15101272217)) (lf 3178789)) (node (node (lf 123705863954577) (lf 9297978755151535980574) (lf 123705863954577) (lf 123705863954577)) (node (lf 4228341791) (lf 78074720927756) (lf 4228341791) (lf 4228341791)) (lf 1990891) (lf 3244397))) (node (node (node (lf 79791760605869320014209028) (lf 954870335600754742) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 130303739125925) (lf 116007603929096) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 882795697656070180) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104127590573)) (node (node (lf 10035389090457605750792) (lf 7379472332187444281368) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64325255864371) (lf 1004393987374891044) (lf 64325255864371) (lf 64325255864371)) (node (lf 1744981) (lf 104464611000356) (lf 1744981) (lf 1744981)) (lf 16846250171)) (node (node (lf 119307817394325) (lf 112162400469046) (lf 119307817394325) (lf 119307817394325)) (node (lf 3825639449) (lf 1071984269629177960) (lf 3825639449) (lf 3825639449)) (node (lf 1810587) (lf 107757508788272) (lf 1810587) (lf 1810587)) (lf 3391803)) (node (node (lf 1400995) (lf 1135006070465789992) (lf 1400995) (lf 1400995)) (node (lf 1441187619047669808) (lf 93467883945996) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16443580645) (lf 3375485))) (node (node (node (lf 10403045515) (lf 83572547584016) (lf 10403045515) (lf 10403045515)) (node (lf 4228259855) (lf 1004393985764278284) (lf 4228259855) (lf 4228259855)) (node (lf 59928551661581) (lf 101165807632432) (lf 59928551661581) (lf 59928551661581)) (lf 8255332403)) (node (node (lf 12013756563) (lf 8265096191712208519192) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025301) (lf 1004396186532397094) (lf 134702591025301) (lf 134702591025301)) (node (lf 581655) (lf 1062940778772693030) (lf 581655) (lf 581655)) (lf 210014909087806)) (node (node (lf 2080595979) (lf 123158187999296) (lf 2080595979) (lf 2080595979)) (node (lf 34638576115755) (lf 738665108900970504) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 1071957873766563896) (lf 8389369941) (lf 8389369941)) (lf 3359055)) (node (node (lf 127005875298439) (lf 1135012667535654952) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 1044912086343876620) (lf 1613893) (lf 1613893)) (lf 16577798375) (lf 1135014318145765392))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1134990677302861848) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 954875276826345512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 87970460073998) (lf 117111747322053) (lf 117111747322053)) (lf 16040911015)) (node (node (lf 7453250302387237781643) (lf 98965710602256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449436199) (lf 122604942393356) (lf 7449436199) (lf 7449436199)) (node (lf 121509793800333) (lf 127554087092272) (lf 121509793800333) (lf 121509793800333)) (lf 16577880243)) (node (node (lf 10182836929063844724740) (lf 98966650126366) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098977826827436180) (lf 1004407181648838694) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023641) (lf 828753596270444582) (lf 2023641) (lf 2023641)) (lf 1843393)) (node (node (lf 12550627475) (lf 123158724870216) (lf 12550627475) (lf 12550627475)) (node (lf 138001528610995) (lf 6272640657369000624136) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832804045) (lf 127556503011396) (lf 14832804045) (lf 14832804045)) (lf 3293521))) (node (node (node (lf 2483134469) (lf 13087752250) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 7600923348458071916596) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503777927) (lf 129751902421006) (lf 15503777927) (lf 15503777927)) (lf 16846266603)) (node (node (lf 43432789811215) (lf 1134986279256391696) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416605713) (lf 122605076611086) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405532717255) (lf 15839002732) (lf 131405532717255) (lf 131405532717255)) (lf 139104664330421)) (node (node (lf 3691175943) (lf 13690830888) (lf 3691175943) (lf 3691175943)) (node (lf 135802505322675) (lf 14160625712) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385241) (lf 9002839863767970807850) (lf 5973385241) (lf 5973385241)) (lf 3293461)) (node (node (lf 87421577519247) (lf 927828389891735582) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592311) (lf 101164197019656) (lf 4362592311) (lf 4362592311)) (lf 1013431976714764448) (lf 3539297))) (node (node (node (lf 11208417415) (lf 105564055535656) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131685) (lf 9298113881832055013440) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485861384) (lf 101165002326036) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726061)) (node (node (lf 1187857) (lf 113259898847256) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 1728672) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535388905489) (lf 828752495148138532) (lf 44535388905489) (lf 44535388905489)) (lf 1693417238545760312)) (node (node (lf 10330573028832560988180) (lf 102266661453876) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558569) (lf 15570985064) (lf 35737953558569) (lf 35737953558569)) (node (lf 761883) (lf 12751192112) (lf 761883) (lf 761883)) (lf 3457321)) (node (node (lf 864779649745617040) (lf 7600923336363444011038) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691405495) (lf 747685508469276684) (lf 106115691405495) (lf 106115691405495)) (lf 8929278100447367282850) (lf 3309941))) (node (node (node (lf 83572548509830) (lf 954870336271843392) (lf 83572548509830) (lf 83572548509830)) (node (lf 1062944631225090188) (lf 855758701561626632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893214411) (lf 91270202916902) (lf 13893214411) (lf 13893214411)) (lf 909415)) (node (node (lf 88520417976457) (lf 7822230218754297856024) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864357) (lf 1004403882979688484) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 130852890460196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1711436586065756252)) (node (node (lf 119307817394313) (lf 105565599039546) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115288719541) (lf 78074452492296) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 828760193340211250) (lf 2056403) (lf 2056403)) (lf 3506497)) (node (node (lf 125906229502117) (lf 1008906378532012072) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926222979120) (lf 97865930522636) (lf 175926222979120) (lf 175926222979120)) (lf 15906676901) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 13087522846) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 1135023662652096552) (lf 57727112241189) (lf 57727112241189)) (node (lf 954875284611965122) (lf 738668407435853838) (lf 954875284611965122) (lf 954875284611965122)) (lf 1908841)) (node (node (lf 9887797121270329483268) (lf 109960827043856) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7449403407) (lf 116009215311886) (lf 7449403407) (lf 7449403407)) (node (lf 990904631520952460) (lf 11946688562) (lf 990904631520952460) (lf 990904631520952460)) (lf 8389566579)) (node (node (lf 117108257235091) (lf 109961766567966) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437260579666835947542) (lf 122606955397162) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1728663) (lf 129753513033766) (lf 1728663) (lf 1728663)) (lf 3285391)) (node (node (lf 34636696870935) (lf 123158993305676) (lf 34636696870935) (lf 34636696870935)) (node (lf 138001260109995) (lf 7010510420318724866056) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 15972810832) (lf 1843423) (lf 1843423)) (lf 3359063))) (node (node (node (lf 1105927) (lf 13087801408) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 7822320306140008218676) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 1071944682177413140) (lf 57729259987013) (lf 57729259987013)) (lf 16040943819)) (node (node (lf 113809185431691) (lf 9298023783451228373008) (lf 113809185431691) (lf 113809185431691)) (node (lf 32439284441139) (lf 14161182740) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998051014) (lf 1071964474192019524) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1135041812513849524)) (node (node (lf 12282175639) (lf 16912449576) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322663) (lf 12348710968) (lf 135802505322663) (lf 135802505322663)) (node (lf 729161) (lf 127554758180906) (lf 729161) (lf 729161)) (lf 3490073)) (node (node (lf 8191210140627843104910) (lf 7527082316872943042590) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 532543) (lf 9127460872) (lf 532543) (lf 532543)) (lf 1990885) (lf 3309923))) (node (node (node (lf 13745036271623) (lf 138551552344104) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926403964965) (lf 1004379691844468744) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 134150351650836) (lf 128107668906181) (lf 128107668906181)) (lf 16980484325)) (node (node (lf 26939175854089) (lf 7084261376612771282968) (lf 26939175854089) (lf 26939175854089)) (node (lf 8929061901273753084066) (lf 122608701145156) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12396576851988690042896) (lf 1071946878650023972) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1007731)) (node (node (lf 88520954929301) (lf 113261777895476) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825655849) (lf 15973638254) (lf 3825655849) (lf 3825655849)) (node (lf 614427) (lf 15838576688) (lf 614427) (lf 614427)) (lf 3309875)) (node (node (lf 8265006124671624741008) (lf 9298086841542593069086) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105565935583414) (lf 10738565132) (lf 105565935583414) (lf 105565935583414)) (lf 7047258181) (lf 3424633))) (node (node (node (lf 109961364504713) (lf 918844288233209928) (lf 109961364504713) (lf 109961364504713)) (node (lf 3288686631) (lf 1044957718224109576) (lf 3288686631) (lf 3288686631)) (node (lf 13893197963) (lf 1044926383753330726) (lf 13893197963) (lf 13893197963)) (lf 131407344877774)) (node (node (lf 87970662170760) (lf 9297996766251510611992) (lf 87970662170760) (lf 87970662170760)) (node (lf 101716973740181) (lf 1004407181514620964) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 1044925280483409956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980599021)) (node (node (lf 7969714099905612644488) (lf 116560715481146) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 864792845495992472) (lf 87970057420808) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056347) (lf 104465953177656) (lf 2056347) (lf 2056347)) (lf 3195205)) (node (node (lf 125356406513826) (lf 927843783054671912) (lf 125356406513826) (lf 125356406513826)) (node (lf 12953526433) (lf 107761535320076) (lf 12953526433) (lf 12953526433)) (lf 9003074085041038983332) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 1597480) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 7379535393577343860780) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 828740400520232974) (lf 1630279) (lf 1630279)) (lf 13282128667113555558440)) (node (node (lf 112711552868493) (lf 138548129792016) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288703017) (lf 1004393985898496014) (lf 3288703017) (lf 3288703017)) (node (lf 1062970472097415308) (lf 101165807829048) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7852564565)) (node (node (lf 116558434312338) (lf 123155906297886) (lf 116558434312338) (lf 116558434312338)) (node (lf 101717107957927) (lf 1004407181917274154) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023623) (lf 11408900138) (lf 2023623) (lf 2023623)) (lf 3178761)) (node (node (lf 1288063580368977934) (lf 138552290541646) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1126004372998013082) (lf 765686706665242632) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1585320401323098192) (lf 134156257230956) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359067))) (node (node (node (lf 4764852231) (lf 14228414548) (lf 4764852231) (lf 4764852231)) (node (lf 102815948431499) (lf 7822284278442500816950) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874309) (lf 6567806583544469602324) (lf 57729796874309) (lf 57729796874309)) (lf 9224444023324234301610)) (node (node (lf 113810124955787) (lf 10200875032) (lf 113810124955787) (lf 113810124955787)) (node (lf 92487031301390908245950482) (lf 122606553661476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092016033906830) (lf 747687701318516772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577781943)) (node (node (lf 12282224791) (lf 105564659515436) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 116010825416760) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 9002866885365735079978) (lf 14564368585) (lf 14564368585)) (lf 3473695)) (node (node (lf 106113677910169) (lf 7527091324072197799966) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341815) (lf 8560172030501967134728) (lf 4228341815) (lf 4228341815)) (lf 1990887) (lf 3342697))) (node (node (node (lf 40134926082057) (lf 1008905283517022260) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416781) (lf 1004392885984198664) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874296258756) (lf 90170691289124) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16980484269)) (node (node (lf 44531361882121) (lf 927825091356852248) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 129756533358700) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 828752496758816804) (lf 1728707) (lf 1728707)) (lf 16980599019)) (node (node (lf 101715094462601) (lf 102266795671606) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543157) (lf 1044957721847988286) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1062953972912341040) (lf 1810643) (lf 1810643)) (lf 3506487)) (node (node (lf 417827) (lf 900818886352863272) (lf 417827) (lf 417827)) (node (lf 105015844192414) (lf 7231862344203410636812) (lf 105015844192414) (lf 105015844192414)) (lf 7315693605) (lf 3539321))) (node (node (node (lf 10403029131) (lf 954875284275494988) (lf 10403029131) (lf 10403029131)) (node (lf 4228259879) (lf 116009215295500) (lf 4228259879) (lf 4228259879)) (node (lf 59928820162629) (lf 11409817642) (lf 59928820162629) (lf 59928820162629)) (lf 1941737)) (node (node (lf 10134659219) (lf 8265042148516679974936) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 1062965521542905892) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 855775192826642470) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1139548161054703836)) (node (node (lf 7969822190145161560200) (lf 112163071557696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105565532897432) (lf 1044923083607834632) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321741) (lf 129754720993336) (lf 6510321741) (lf 6510321741)) (lf 3293511)) (node (node (lf 3691307015) (lf 900825483422728232) (lf 3691307015) (lf 3691307015)) (node (lf 1614019) (lf 130851279847436) (lf 1614019) (lf 1614019)) (lf 7047274535) (lf 13087408144)))) (node (node (node (node (lf 1409359877) (lf 13087703092) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 8265096202707324796972) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794375) (lf 101164599672846) (lf 15503794375) (lf 15503794375)) (lf 1925227)) (node (node (lf 112161729912970) (lf 837748699420753936) (lf 112161729912970) (lf 112161729912970)) (node (lf 3288670225) (lf 1004403881503293454) (lf 3288670225) (lf 3288670225)) (node (lf 12322785372643846045710) (lf 12751994942) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 139104664576181)) (node (node (lf 2080579607) (lf 12214255656) (lf 2080579607) (lf 2080579607)) (node (lf 135802505339063) (lf 1728560) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 1098971775351783466) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 105014166282395) (lf 819741997224230942) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356244535) (lf 9127198728) (lf 35738356244535) (lf 35738356244535)) (lf 193520556769360) (lf 3440993))) (node (node (node (lf 13355786375) (lf 16912769148) (lf 13355786375) (lf 13355786375)) (node (lf 1053936882281627786) (lf 9298059838636526469184) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877828) (lf 9932505108) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13429788191944845590572)) (node (node (lf 927820697673220230) (lf 102264782405656) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133602945179827) (lf 14161281072) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750412361) (lf 8560036937906308562980) (lf 53331750412361) (lf 53331750412361)) (lf 206715971502168)) (node (node (lf 31337759301641) (lf 116559775957036) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 14966833214) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564270233) (lf 855785088431358000) (lf 14564270233) (lf 14564270233)) (lf 3195173)) (node (node (lf 123708011454623) (lf 7084387480700872769566) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228309023) (lf 639588118269378572) (lf 4228309023) (lf 4228309023)) (lf 1925315) (lf 3309933))) (node (node (node (lf 84122371432583) (lf 1135014320695902262) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739125901) (lf 122604673695752) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874296258696) (lf 90170691551268) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 130307497500845)) (node (node (lf 10035389090457605734408) (lf 7822194189957278826520) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 29140480991253) (lf 1004396186398179364) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 107763145932836) (lf 51132995510293) (lf 51132995510293)) (lf 1135045111048913082)) (node (node (lf 101715094446217) (lf 113261912113206) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953443865) (lf 720652915320127496) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827019) (lf 1044942872669356080) (lf 1827019) (lf 1827019)) (lf 3350935)) (node (node (lf 1466531) (lf 864791188308672552) (lf 1466531) (lf 1466531)) (node (lf 1441187619047669808) (lf 828739301008605196) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15638241477) (lf 3391869))) (node (node (node (lf 11476787339) (lf 7084234350616960499728) (lf 11476787339) (lf 11476787339)) (node (lf 7449600049) (lf 14161117196) (lf 7449600049) (lf 7449600049)) (node (lf 130305886871749) (lf 1310768) (lf 130305886871749) (lf 130305886871749)) (lf 16577896691)) (node (node (lf 7748434236364146507923) (lf 9298113859841822457880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 122606686961702) (lf 134702322458773) (lf 134702322458773)) (node (lf 1540279456575832086) (lf 1098969576328527910) (lf 1540279456575832086) (lf 1540279456575832086)) (lf 25636487230)) (node (node (lf 3959676955) (lf 138551351017536) (lf 3959676955) (lf 3959676955)) (node (lf 11585104751532957909018) (lf 6789140484234552836104) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389369933) (lf 9003056044246666379320) (lf 8389369933) (lf 8389369933)) (lf 3457359)) (node (node (lf 100066766635142) (lf 918844280247222312) (lf 100066766635142) (lf 100066766635142)) (node (lf 46734412161093) (lf 6789068429939049660430) (lf 46734412161093) (lf 46734412161093)) (lf 15638257863) (lf 13087473688))))) (node (node (node (node (node (lf 1138823) (lf 1134990677303123992) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 1008918473160097832) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840344261) (lf 10738581518) (lf 125907840344261) (lf 125907840344261)) (lf 16577781927)) (node (node (lf 1155085) (lf 100065222246416) (lf 1155085) (lf 1155085)) (node (lf 7449600043) (lf 1044957718492545036) (lf 7449600043) (lf 7449600043)) (node (lf 130305886822541) (lf 129753110380592) (lf 130305886822541) (lf 130305886822541)) (lf 16846315699)) (node (node (lf 83418980840614172431630340) (lf 100066161770526) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098979476296204436) (lf 1044951123167608870) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777815) (lf 8560118003799113007142) (lf 1777815) (lf 1777815)) (lf 16913268928)) (node (node (lf 12550627467) (lf 138551887888456) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 747672308155727880) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980353237) (lf 129755526299716) (lf 16980353237) (lf 16980353237)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 12885426211) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061833) (lf 7822284277342989189172) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486430125394151096454) (lf 130851414065166) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906726091)) (node (node (lf 5301739535) (lf 7084369458605781860368) (lf 5301739535) (lf 5301739535)) (node (lf 35737416572945) (lf 1044957718626762766) (lf 35737416572945) (lf 35737416572945)) (node (lf 113813078204559) (lf 15973220462) (lf 113813078204559) (lf 113813078204559)) (lf 134705544077493)) (node (node (lf 10268893331) (lf 13825065000) (lf 10268893331) (lf 10268893331)) (node (lf 100617327796375) (lf 127558314950704) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 104465013653546) (lf 6510288969) (lf 6510288969)) (lf 3326229)) (node (node (lf 105014032031887) (lf 1008893184392364062) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356211743) (lf 8560117987306438590472) (lf 35738356211743) (lf 35738356211743)) (lf 106994141370981130044981282) (lf 3162467))) (node (node (node (lf 13356032135) (lf 116553870237736) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131661) (lf 8265096218100487585864) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147973) (lf 828743700665794580) (lf 128106595147973) (lf 128106595147973)) (lf 139104127639757)) (node (node (lf 9346855575561) (lf 116558433779736) (lf 9346855575561) (lf 9346855575561)) (node (lf 133603213631667) (lf 1826976) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750395921) (lf 11006246948) (lf 53331750395921) (lf 53331750395921)) (lf 2056315)) (node (node (lf 84628054252196339615170568) (lf 105565196386356) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953558553) (lf 15571083368) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007699) (lf 13153894448) (lf 1007699) (lf 1007699)) (lf 3457327)) (node (node (lf 1008894837821472912) (lf 7822284265248361283614) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115691405471) (lf 765699906978791436) (lf 106115691405471) (lf 106115691405471)) (lf 1876069) (lf 3252619))) (node (node (node (lf 900803498022609030) (lf 1008911880586788928) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 129753983303820) (lf 950363984107126792) (lf 129753983303820) (lf 129753983303820)) (node (lf 15772262603) (lf 828753601639153702) (lf 15772262603) (lf 15772262603)) (lf 909391)) (node (node (lf 720655664502898824) (lf 7084369463003828371480) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325255864341) (lf 14161313828) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 134151425392676) (lf 121510330671253) (lf 121510330671253)) (lf 1711436586065690716)) (node (node (lf 119309428072601) (lf 109963645616186) (lf 119309428072601) (lf 119309428072601)) (node (lf 101717107974297) (lf 9002677715489687502856) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728667) (lf 104465550524466) (lf 1728667) (lf 1728667)) (lf 3522881)) (node (node (lf 98967590576290) (lf 1135007169977434152) (lf 98967590576290) (lf 98967590576290)) (node (lf 106115691389089) (lf 101164465455116) (lf 106115691389089) (lf 106115691389089)) (lf 16443547845) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 327715) (lf 1204363) (lf 1204363)) (node (lf 31339370061863) (lf 1135030259721961512) (lf 31339370061863) (lf 31339370061863)) (node (lf 1026932878649893058) (lf 90169483231246) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7047274569)) (node (node (lf 95117487743115) (lf 112159850332176) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449600015) (lf 122606285078542) (lf 7449600015) (lf 7449600015)) (node (lf 1062962225558880396) (lf 97867272945714) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8389566565)) (node (node (lf 117110136283283) (lf 112160789856286) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437233557518980268054) (lf 1004403883382341674) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1827015) (lf 134151559610406) (lf 1827015) (lf 1827015)) (lf 3318163)) (node (node (lf 1288046537603203086) (lf 138552156323916) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 855786745484361882) (lf 747672310303211528) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827023) (lf 16375513168) (lf 1827023) (lf 1827023)) (lf 3408215))) (node (node (node (lf 1006706695) (lf 13423370312) (lf 1006706695) (lf 1006706695)) (node (lf 89464347826477860678582280) (lf 7822338320538517733428) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729796874311) (lf 90169885884436) (lf 57729796874311) (lf 57729796874311)) (lf 16040943787)) (node (node (lf 87420906365063) (lf 7527172381168909221904) (lf 87420906365063) (lf 87420906365063)) (node (lf 63225878454323) (lf 1044951121959649300) (lf 63225878454323) (lf 63225878454323)) (node (lf 999912930287337614) (lf 127554087092304) (lf 999912930287337614) (lf 999912930287337614)) (lf 1103514964915290292)) (node (node (lf 10671546515) (lf 98967589650476) (lf 10671546515) (lf 10671546515)) (node (lf 7010591510958326464662) (lf 14161477688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973286937) (lf 129753781469226) (lf 5973286937) (lf 5973286937)) (lf 3522841)) (node (node (lf 8191210140627843072142) (lf 7600869293167915466782) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592287) (lf 127552476479496) (lf 4362592287) (lf 4362592287)) (lf 1876163) (lf 3342691))) (node (node (node (lf 22541666230281) (lf 864790095440904244) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964941) (lf 1004380791356112904) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502109321) (lf 1098959680724140052) (lf 119310502109321) (lf 119310502109321)) (lf 15906676941)) (node (node (lf 44531361898505) (lf 810731499300388888) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929043885775664726162) (lf 14161281104) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396644407632368042000) (lf 97867541135396) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1007723)) (node (node (lf 84122774184073) (lf 116560312827956) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825655833) (lf 15973736558) (lf 3825655833) (lf 3825655833)) (node (lf 1007643) (lf 15972810800) (lf 1007643) (lf 1007643)) (lf 3326259)) (node (node (lf 1008911880453030032) (lf 9298167906335885885470) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 864796144299327646) (lf 87970326118412) (lf 864796144299327646) (lf 864796144299327646)) (lf 7047258149) (lf 3449251))) (node (node (node (lf 1006739467) (lf 927851487487967304) (lf 1006739467) (lf 1006739467)) (node (lf 4228259883) (lf 1071972718918615048) (lf 4228259883) (lf 4228259883)) (node (lf 15772246155) (lf 1071947981517602854) (lf 15772246155) (lf 15772246155)) (lf 16040960233)) (node (node (lf 87970662154376) (lf 7379562404179991855128) (lf 87970662154376) (lf 87970662154376)) (node (lf 134702591025331) (lf 122606553006116) (lf 134702591025331) (lf 134702591025331)) (node (lf 8117540287063797563540) (lf 93469628776486) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139105067245805)) (node (node (lf 7969822190145161576596) (lf 123157785346106) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105565532897460) (lf 828750301493657608) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956932425629850) (lf 107764488110136) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227973)) (node (node (lf 1026919682631049378) (lf 954865381221548072) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115624272032) (lf 9395896332) (lf 106115624272032) (lf 106115624272032)) (lf 1892455) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 11544059948) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 7527172396562072010796) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 9529851918) (lf 5302198343) (lf 5302198343)) (lf 15638257865)) (node (node (lf 94567664820362) (lf 711647908646338576) (lf 94567664820362) (lf 94567664820362)) (node (lf 4362477613) (lf 1004396184921784334) (lf 4362477613) (lf 4362477613)) (node (lf 1695823) (lf 1044936279357980728) (lf 1695823) (lf 1695823)) (lf 7852433461)) (node (node (lf 116560313360530) (lf 138549069316126) (lf 116560313360530) (lf 116560313360530)) (node (lf 101717107957911) (lf 1071979318270083114) (lf 101717107957911) (lf 101717107957911)) (node (lf 1630359) (lf 855777391849898026) (lf 1630359) (lf 1630359)) (lf 3293449)) (node (node (lf 10551816850382935736334) (lf 123159530176596) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1126002723126591642) (lf 93467615510536) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401323098192) (lf 9003083069142965534782) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 14228676692) (lf 9597689991) (lf 9597689991)) (node (lf 129205167038635) (lf 9298059833138968330294) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120437257) (lf 6789167512429386874900) (lf 44535120437257) (lf 44535120437257)) (lf 1941613)) (node (node (lf 113810124955783) (lf 94568200896536) (lf 113810124955783) (lf 113810124955783)) (node (lf 92487031319405306755432466) (lf 116009618112550) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523156041) (lf 6789149506826970382372) (lf 44535523156041) (lf 44535523156041)) (lf 135805928259766)) (node (node (lf 12282159239) (lf 109962706092076) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 1044957721445335096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368537) (lf 9003083058147849257002) (lf 14564368537) (lf 14564368537)) (lf 3490079)) (node (node (lf 123705863954585) (lf 7600878300367170224158) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341791) (lf 720654015100207116) (lf 4228341791) (lf 4228341791)) (lf 1892547) (lf 3178861))) (node (node (node (lf 79791760605864921497911300) (lf 1135006073083625524) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 1004393985495842824) (lf 59926403915789) (lf 59926403915789)) (node (lf 972888033719779464) (lf 828752502127525924) (lf 972888033719779464) (lf 972888033719779464)) (lf 15906480301)) (node (node (lf 44533509398541) (lf 1008889885857480728) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638579237) (lf 130856850292846) (lf 31339638579237) (lf 31339638579237)) (node (lf 1990867) (lf 8560118002699601379364) (lf 1990867) (lf 1990867)) (lf 16980598971)) (node (node (lf 88520954912905) (lf 105565330604086) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339638497305) (lf 1062972120357503038) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810635) (lf 1071961172301299760) (lf 1810635) (lf 1810635)) (lf 3522871)) (node (node (lf 1351843) (lf 918833285130780712) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 738667310071709708) (lf 1581121) (lf 1581121)) (lf 6778560549) (lf 3187075))) (node (node (node (lf 11476770955) (lf 1135019269370642508) (lf 11476770955) (lf 11476770955)) (node (lf 3288653839) (lf 122606285062156) (lf 3288653839) (lf 3288653839)) (node (lf 44535388872717) (lf 1044928582776586282) (lf 44535388872717) (lf 44535388872717)) (lf 15973843176)) (node (node (lf 10403094675) (lf 9298059816646293913624) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 1071972720797663268) (lf 101716973625493) (lf 101716973625493)) (node (lf 729159) (lf 91264834207782) (lf 729159) (lf 729159)) (lf 25636585582)) (node (node (lf 1269787) (lf 113262583201856) (lf 1269787) (lf 1269787)) (node (lf 105565532881048) (lf 1098966279136378888) (lf 105565532881048) (lf 105565532881048)) (node (lf 8389402717) (lf 134152767569976) (lf 8389402717) (lf 8389402717)) (lf 3424585)) (node (node (lf 6912663591) (lf 918839882200645672) (lf 6912663591) (lf 6912663591)) (node (lf 1630403) (lf 134149814779916) (lf 1630403) (lf 1630403)) (lf 7449927719) (lf 918841536031588368)))) (node (node (node (node (lf 2483101701) (lf 12215148598) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128485) (lf 7084369478396991160372) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 7010591488410552565774) (lf 13490512007) (lf 13490512007)) (lf 7449976939)) (node (node (lf 112161729937549) (lf 864770297587630096) (lf 112161729937549) (lf 112161729937549)) (node (lf 4362477585) (lf 14161133582) (lf 4362477585) (lf 4362477585)) (node (lf 12322920481182758551566) (lf 13154648132) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 134706483601589)) (node (node (lf 3691192343) (lf 12482723880) (lf 3691192343) (lf 3691192343)) (node (lf 101717107859607) (lf 1826864) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 6789203553321033809962) (lf 6510288981) (lf 6510288981)) (lf 3522833)) (node (node (lf 88521357582479) (lf 837756396002148382) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592315) (lf 855758700152225800) (lf 4362592315) (lf 4362592315)) (lf 15101305049) (lf 3473761))) (node (node (node (lf 10134610055) (lf 16913031292) (lf 10134610055) (lf 10134610055)) (node (lf 8633913990596238000266) (lf 7600977398250670227520) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 1098959680723877908) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13429720636300764741676)) (node (node (lf 927828394321764490) (lf 105563317338136) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 102816485367955) (lf 14966587440) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523123217) (lf 9002758795676143108132) (lf 44535523123217) (lf 44535523123217)) (lf 206715971502136)) (node (node (lf 31337759285257) (lf 123156845821996) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813353) (lf 14161576004) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008925627771322520) (lf 101160438923312) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3309861)) (node (node (lf 106113677861009) (lf 8264979101420431556638) (lf 106113677861009) (lf 106113677861009)) (node (lf 516151) (lf 81373255860236) (lf 516151) (lf 516151)) (lf 1925283) (lf 3342701))) (node (node (node (lf 110510650499207) (lf 900822190994817082) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739076749) (lf 1004403881100640264) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296242312) (lf 1044925284241702948) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 139104127393965)) (node (node (lf 79724190736521) (lf 8264916047727113371672) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412517) (lf 116009482977316) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 11006509092) (lf 64327135043605) (lf 64327135043605)) (lf 2072701)) (node (node (lf 119307280490633) (lf 116560447045686) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543145) (lf 76974940848136) (lf 4362543145) (lf 4362543145)) (node (lf 2056415) (lf 127550328799280) (lf 2056415) (lf 2056415)) (lf 3375425)) (node (node (lf 29140078370853) (lf 918834384642424872) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028280) (lf 9395634188) (lf 175926223028280) (lf 175926223028280)) (lf 15638241445) (lf 3416479))) (node (node (node (lf 13624270987) (lf 86871082516496) (lf 13624270987) (lf 13624270987)) (node (lf 7449485327) (lf 14966423564) (lf 7449485327) (lf 7449485327)) (node (lf 112713566560397) (lf 104464342564912) (lf 112713566560397) (lf 112713566560397)) (lf 16846332147)) (node (node (lf 1220629) (lf 9298167903037351002136) (lf 1220629) (lf 1220629)) (node (lf 828761849185206420) (lf 1004403883113906214) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777875) (lf 101166210285606) (lf 1777875) (lf 1777875)) (lf 210014909087806)) (node (node (lf 10671579283) (lf 112163608428616) (lf 10671579283) (lf 10671579283)) (node (lf 11585104751532957843482) (lf 90169080578056) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305045) (lf 12751339582) (lf 15101305045) (lf 15101305045)) (lf 3539279)) (node (node (lf 126456052375714) (lf 927851479636181032) (lf 126456052375714) (lf 126456052375714)) (node (lf 97926681079912863791333380) (lf 81373390077966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257831) (lf 878301993096364056))))) (node (node (node (node (node (lf 1204359) (lf 1135014318682636312) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 1008919572671741992) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377215173) (lf 87970460336142) (lf 125908377215173) (lf 125908377215173)) (lf 15503777959)) (node (node (lf 42334217707533) (lf 102264245534736) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449436175) (lf 1071979316256817164) (lf 7449436175) (lf 7449436175)) (node (lf 130306960629901) (lf 130852622024752) (lf 130306960629901) (lf 130306960629901)) (lf 9224480056519836713138)) (node (node (lf 10182981059645083369476) (lf 102265185058846) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1499191) (lf 1044957720237375526) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 8707691956389057855526) (lf 1728711) (lf 1728711)) (lf 3162371)) (node (node (lf 837756402512576650) (lf 113263388508236) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138001528610987) (lf 6789149491433807593480) (lf 138001528610987) (lf 138001528610987)) (node (lf 16980353229) (lf 15570108496) (lf 16980353229) (lf 16980353229)) (lf 3391829))) (node (node (node (lf 4630683653) (lf 12886237248) (lf 4630683653) (lf 4630683653)) (node (lf 57728186064937) (lf 8265006135112823734324) (lf 57728186064937) (lf 57728186064937)) (node (lf 1646665) (lf 738678309751390228) (lf 1646665) (lf 1646665)) (lf 15906726059)) (node (node (lf 5301854223) (lf 9297978747454954586128) (lf 5301854223) (lf 5301854223)) (node (lf 11215908654132547092496) (lf 1071979316391034894) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 131405532717199) (lf 16375873652) (lf 131405532717199) (lf 131405532717199)) (lf 1135041812513980628)) (node (node (lf 10671562903) (lf 14227767336) (lf 10671562903) (lf 10671562903)) (node (lf 135801968418983) (lf 130856849883184) (lf 135801968418983) (lf 135801968418983)) (node (lf 794713) (lf 107763548586026) (lf 794713) (lf 794713)) (lf 3375385)) (node (node (lf 8191075032088930599054) (lf 1134993975837786142) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592311) (lf 104462731952136) (lf 4362592311) (lf 4362592311)) (lf 1892581) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 138549404860456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416811) (lf 8265096221399022469198) (lf 59926672416811) (lf 59926672416811)) (node (lf 110514274869385) (lf 104463537258516) (lf 110514274869385) (lf 110514274869385)) (lf 139104127639725)) (node (node (lf 26939175854093) (lf 123155503644696) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213598867) (lf 122608298491966) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750363153) (lf 855774093315014692) (lf 53331750363153) (lf 53331750363153)) (lf 1024123)) (node (node (lf 10330573028832560988168) (lf 109963242962996) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543159) (lf 15839420524) (lf 4362543159) (lf 4362543159)) (node (lf 679963) (lf 655408) (lf 679963) (lf 679963)) (lf 3211569)) (node (node (lf 1008911880453079192) (lf 9298023791147809767454) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691372703) (lf 87970325856268) (lf 106115691372703) (lf 106115691372703)) (lf 7315726437) (lf 3375481))) (node (node (node (lf 109960827576454) (lf 1008913531800387648) (lf 109960827576454) (lf 109960827576454)) (node (lf 1062944631225090188) (lf 1004407179635572744) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 11141382182) (lf 13758980235) (lf 13758980235)) (lf 16040943823)) (node (node (lf 79724123619464) (lf 7822239225953552613400) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987297813) (lf 14966620196) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206549) (lf 882795692287361060) (lf 134705007206549) (lf 134705007206549)) (lf 1711436585663037532)) (node (node (lf 119309428007049) (lf 112162668904506) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719513) (lf 738678308946083848) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 129754318340146) (lf 2056395) (lf 2056395)) (lf 3547567)) (node (node (lf 1026919682631049378) (lf 864793387331960872) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575609) (lf 828739302619283468) (lf 12953575609) (lf 12953575609)) (lf 16443547813) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 1335336) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 7379508371979579588652) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026937276696404162) (lf 91268994875406) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 7047258185)) (node (node (lf 112709673787531) (lf 116557896908816) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567661961230) (lf 950349690858405902) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1062970472097464460) (lf 12349341752) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8389566549)) (node (node (lf 117110136316053) (lf 113260301500446) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437260579666835849238) (lf 14161362986) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 2023647) (lf 882796791798988838) (lf 2023647) (lf 2023647)) (lf 3350935)) (node (node (lf 1288063580369010710) (lf 116562057658446) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1126004372998078634) (lf 8560036922513145774088) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826975) (lf 129757942218856) (lf 1826975) (lf 1826975)) (lf 3424599))) (node (node (node (lf 2617319431) (lf 13691805772) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 9298113875234985246772) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 738671708118220820) (lf 44535120453641) (lf 44535120453641)) (lf 16846250155)) (node (node (lf 113809185431687) (lf 9298077826646756917264) (lf 113809185431687) (lf 113809185431687)) (node (lf 92484965266054652776169490) (lf 1071972719723921428) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071978770998050958) (lf 134151156957264) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1135041811574325428)) (node (node (lf 12282159251) (lf 100067101294636) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 14966784056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729113) (lf 130853293113386) (lf 729113) (lf 729113)) (lf 3359007)) (node (node (lf 8191210140077751713934) (lf 8264952079822667284510) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341815) (lf 129751499767816) (lf 4228341815) (lf 4228341815)) (lf 1876131) (lf 3211625))) (node (node (node (lf 40133852274697) (lf 878307492533633076) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 950340894362599432) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 747687708834709540) (lf 128106595131529) (lf 128106595131529)) (lf 15906676909)) (node (node (lf 44533509398543) (lf 819738698689347608) (lf 44533509398543) (lf 44533509398543)) (node (lf 8929061900174174208146) (lf 14966587472) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 696403) (lf 801730898994544676) (lf 696403) (lf 696403)) (lf 1007675)) (node (node (lf 101715094462613) (lf 123157382692916) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542185) (lf 16376291444) (lf 35737953542185) (lf 35737953542185)) (node (lf 12765696388744587329562) (lf 16375513136) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3359031)) (node (node (lf 303139) (lf 819754091852234792) (lf 303139) (lf 303139)) (node (lf 105565935583390) (lf 1098966279404814348) (lf 105565935583390) (lf 105565935583390)) (lf 7852630117) (lf 3473785))) (node (node (node (lf 2885787659) (lf 1135017070347386952) (lf 2885787659) (lf 2885787659)) (node (lf 3288686607) (lf 1071979315988381704) (lf 3288686607) (lf 3288686607)) (node (lf 8634004080183119200394) (lf 93469226172458) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1958125)) (node (node (lf 3422724115) (lf 7600923333064909127704) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 1044951123033391140) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 828753594659766310) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980549869)) (node (node (lf 7969822186296669536392) (lf 138550948364346) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864792845495992472) (lf 10738532360) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810525) (lf 12348686392) (lf 1810525) (lf 1810525)) (lf 3293509)) (node (node (lf 1368103) (lf 1008908577555300392) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 127552744914956) (lf 565315) (lf 565315)) (lf 7449944167) (lf 3539327)))) (node (node (node (node (lf 873787397950750854) (lf 13087637548) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 57727112241161) (lf 7822320301741961707564) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 855761998687109134) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15638241481)) (node (node (lf 112159850864778) (lf 7084261372214724771856) (lf 112159850864778) (lf 112159850864778)) (node (lf 3288702993) (lf 122605076348942) (lf 3288702993) (lf 3288702993)) (node (lf 61028331806735) (lf 1062950677867495480) (lf 61028331806735) (lf 61028331806735)) (lf 112434676543674628493180980)) (node (node (lf 116560313385109) (lf 11543085096) (lf 116560313385109) (lf 116560313385109)) (node (lf 135802102669491) (lf 116010825220144) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023575) (lf 93463857463338) (lf 2023575) (lf 2023575)) (lf 3326217)) (node (node (lf 88521357615255) (lf 138552693194836) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227823600260169882) (lf 7010528434717234380808) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 193520556802136) (lf 3375457))) (node (node (node (lf 10134560903) (lf 15033720928) (lf 10134560903) (lf 10134560903)) (node (lf 837764100167843978) (lf 9298086854736732602422) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259970569) (lf 93468420816916) (lf 57729259970569) (lf 57729259970569)) (lf 68726792478765)) (node (node (lf 711647915559436422) (lf 98966247473176) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 102816619602099) (lf 122606687879206) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750412365) (lf 91270471270436) (lf 53331750412365) (lf 53331750412365)) (lf 7852597305)) (node (node (lf 1253401) (lf 112161729380396) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 1071979319209607224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 11945787440) (lf 15101272265) (lf 15101272265)) (lf 3522847)) (node (node (lf 106113677910161) (lf 8264961087021922041886) (lf 106113677910161) (lf 106113677910161)) (node (lf 516155) (lf 6789041407241773760524) (lf 516155) (lf 516155)) (lf 1892515) (lf 3195245))) (node (node (node (lf 79791760605869320014209030) (lf 878307492667850806) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 95119232770189) (lf 1004396184519131144) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044945627757707400) (lf 11007164452) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104127590605)) (node (node (lf 44533509398537) (lf 1134990677302902808) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638579221) (lf 134154579869812) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728659) (lf 9002839860469435924516) (lf 1728659) (lf 1728659)) (lf 16846315707)) (node (node (lf 101715631349909) (lf 109963377180726) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825639465) (lf 1071979319612260414) (lf 3825639465) (lf 3825639465)) (node (lf 2056413) (lf 1098982770468175920) (lf 2056413) (lf 2056413)) (lf 3359035)) (node (node (lf 1368227) (lf 1008905279020367912) (lf 1368227) (lf 1368227)) (node (lf 35738356228145) (lf 6789149493632830849036) (lf 35738356228145) (lf 35738356228145)) (lf 15906709733) (lf 3219847))) (node (node (node (lf 13624254603) (lf 1135023667417153620) (lf 13624254603) (lf 13624254603)) (node (lf 7449485351) (lf 1004392886252634124) (lf 7449485351) (lf 7449485351)) (node (lf 59928820162573) (lf 1071950180540858410) (lf 59928820162573) (lf 59928820162573)) (lf 7852679219)) (node (node (lf 12013707411) (lf 9298086838244058185752) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 1071979317867429924) (lf 134702591025317) (lf 134702591025317)) (node (lf 729111) (lf 1044926379994775590) (lf 729111) (lf 729111)) (lf 25636585534)) (node (node (lf 2080595987) (lf 116561118134336) (lf 2080595987) (lf 2080595987)) (node (lf 1531963) (lf 6125057697579801018376) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 1044936275599687736) (lf 6241820749) (lf 6241820749)) (lf 3457353)) (node (node (lf 88859811120682653817520134) (lf 954868679756480552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 882782498147827724) (lf 1663171) (lf 1663171)) (lf 16040927463) (lf 1008913528579162128)))) (node (node (node (node (lf 4630585349) (lf 13087719478) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 8264961099116549947444) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 828740402130911246) (lf 15503843527) (lf 15503843527)) (lf 7315742763)) (node (node (lf 1171471) (lf 900799095143464976) (lf 1171471) (lf 1171471)) (node (lf 35737416605737) (lf 14966439950) (lf 35737416605737) (lf 35737416605737)) (node (lf 12322920481182758518798) (lf 1310800) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 139104664461525)) (node (node (lf 2080563219) (lf 12885426216) (lf 2080563219) (lf 2080563219)) (node (lf 135802102669479) (lf 116011227922480) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 9002812842170206535722) (lf 5973385289) (lf 5973385289)) (lf 3178773)) (node (node (lf 105014166282391) (lf 864777994169024542) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356244511) (lf 882780298319101960) (lf 35738356244511) (lf 35738356244511)) (lf 15101304993) (lf 3490145))) (node (node (node (lf 11208351879) (lf 1008913529518686238) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578863022218) (lf 9298077853035035983936) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527523827993837576) (lf 97866467393556) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16980484331)) (node (node (lf 927828394321764486) (lf 109961363914776) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133603213615283) (lf 116010826072120) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412305) (lf 765702099828031524) (lf 53331750412305) (lf 53331750412305)) (lf 206715971371064)) (node (node (lf 10330428896601853558792) (lf 138550008840236) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772813337) (lf 1728592) (lf 31339772813337) (lf 31339772813337)) (node (lf 761931) (lf 1044936275599491120) (lf 761931) (lf 761931)) (lf 3326245)) (node (node (lf 123705863905425) (lf 7379562407478526738462) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228309023) (lf 9002677717688710758412) (lf 4228309023) (lf 4228309023)) (lf 1990851) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 927843788759089210) (lf 110511187370119) (lf 110511187370119)) (node (lf 95119165653132) (lf 14161084424) (lf 95119165653132) (lf 95119165653132)) (node (lf 1663051) (lf 1098968479770247204) (lf 1663051) (lf 1663051)) (lf 9298226494919463764140)) (node (node (lf 88520417992845) (lf 6715425574329711493144) (lf 88520417992845) (lf 88520417992845)) (node (lf 64324987412501) (lf 122606552743972) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 127554355527716) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14020088513050675347548)) (node (node (lf 119309428007061) (lf 123157516910646) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543129) (lf 7231754255613330292744) (lf 4362543129) (lf 4362543129)) (node (lf 1826971) (lf 1099009158747635760) (lf 1826971) (lf 1826971)) (lf 3408193)) (node (node (lf 88253503491431971867082756) (lf 927841584031383592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223028272) (lf 1044912086343614476) (lf 175926223028272) (lf 175926223028272)) (lf 16443613413) (lf 3441021))) (node (node (node (lf 11476885643) (lf 9664004112) (lf 11476885643) (lf 11476885643)) (node (lf 4228210727) (lf 950363984375562252) (lf 4228210727) (lf 4228210727)) (node (lf 130305886871693) (lf 107762877497392) (lf 130305886871693) (lf 130305886871693)) (lf 16443662515)) (node (node (lf 46730922074117) (lf 10603528222) (lf 46730922074117) (lf 46730922074117)) (node (lf 1098979476296319140) (lf 14161330214) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827033) (lf 7010591501604692099110) (lf 1827033) (lf 1827033)) (lf 2072801)) (node (node (lf 10671579275) (lf 113263120072776) (lf 10671579275) (lf 10671579275)) (node (lf 105015911276715) (lf 7231862342004387381256) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305037) (lf 129755123646526) (lf 15101305037) (lf 15101305037)) (lf 3211601)) (node (node (lf 126455045701766) (lf 1008916274136809512) (lf 126455045701766) (lf 126455045701766)) (node (lf 97926681115941660810297348) (lf 747685508603494414) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577847527) (lf 878307490654584856))))))
set_option maxRecDepth 524288 in
private def p31479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a02791c18f1e43398c1f04f1f9cc20f7a78ec5351d8d3c6e36786f69d4315642a88ea09e331a3c7424f1780c2374a78acdcf0f913c4e02d80169e230d4c787c6950d7d3c361b38e5b02e13c2e3478e6e9cdb149c2ba8e6c9e131f743ac474f8fca1d3a70cce190e9d3c1e74887c68f171f943c584fa9e0b153474444ef8a6a13ba781c7cd0f36165a3b2c7670ec93c063f5877b8f821dea77fc651091d3bae1df8eea9dfb0eec6cd4efb8d221afa6d2c3411b493be636783b31d3d3bde74985969deb043c2774ef3856e0c02778c4d50ad93bbe6cc80169ddb1b1c7444ee78b1e3b9a72dc58f078e396c01a81ac9cb7163c1e38ea31cb605f400b4eeb8d8e3b6e76d8d9a9dd3143c28b8ee7878a369a757c75d0ec61f943d0872f0f3e3abc0c74e3b89a238ea772ce8302363b8e3d1818f0e6f1d9c39b4ee1991e329c1718c569dbf15fc2d147518f9a1d4276ec79b0e531f343944edb8ed63a22732ce65031d3b663638e7e9daf13ec39387e50f153b563ae87630fca1e84397879f031e3b4e2a185969cff0e9c73f8e8c9cc339843f14ea59d4a1cba768c1111d9f003404d4ecd89821652765c2871a993b2605884ac9d8f13442c184ee9d8b13442774ec3880613aa760cc8718de0a0c6314ebf824239da75ec4d109d53aee3d0879e859303dc1644db19b62050a75cc1311d6f107428c4eb5853a0f7a759c34507c13ac605081929d5f13dc2cb4ead856e0e32755c6c90dc53aa615b83909d4f0cfc1854ea58fca1e5a751c58f078e3a8609981a89d3f165c74ec7971d371f943f186f69d3305fc05481a68eab1d9c3aa4e979b3a0f7474ac79f0f421d8a3c3ce710f0d3a4e3cb8e918fca1f8a747c2b706613a361d386f69d171e5c6ce4e89877e1bda743c3c90266369a742c3ad1cdd3a0e29485969d031bdc73fc7e30fca39f63ae83dc9cf7106422d4e798fba1f6a73bc39f02f6063a73ac4cf0a3a138c739cdd11b3939c63ee87e69cdf1b1c72f87db0fba1f9c37b4e6d8dc6165c6e6cdcd0fb539ae095816c8e6b1e8439a4e698d7e399e3cf87a10fa139961ee8e638e5e39863f2875c9cbf1b1c3714e5d824e369a236c46d0ad937d62c58df49cb705fc0d441e18052078272cc583080613b272bc35f0a5e051a72ac46b1b791d0603a8df68e2701543a087d50e25181e30386050a3108060eb8607040138e60eb836d063e14643038e389ca716e42de80f9059d39462de85b1007207fa727c7d10e571e843954e4d80ea0252725c5db088a1862724c62700ea096c11e4e0b9c161cea723c07f0ad93806301862d1c02080a722c62704710c8e2fc868306461ad271ec1db1c79390e2f286a89c8302dc71fc03d0a3138f607b82f31bf938ee2be84ee9c7301140ff4e3780f608ea200c3ef08f2100271ac1db05da19fc166476f8f2a1dba719c09b1c6311fc243856c9c5f106c22d4e2d81ee0442715c4830ad938a62fc85c29c4f107400b4e2587de13741ff4e2383b616c42dc8203000e0b42710c1db000a003410185b305a118ee30e863a9c3f14cc28c4e1d8c86170a100c0450401386e0c28183002d38663f287c68e0f1c1c0014e1783060e4270ac62f0ad910461f9848508211f0e29984ee8e5b120423d856c8e23051c388872c8e1b159c24746978d2e041c38687c29c2718742f7863b0b4a1ed43ea87a49c230fcc2084e0f808a1462706c03f03fd382e3eb87468f7b07ec0fe80050b6208fa387c70f0f7938263ea87409c0f07542f481ea8f5b169438787ac8c4b188c312856c9c0b170c00b81f90b86005c3598135066907b60ea85e703d91d26313823a8e171c2c3a44e0387e617a4206472387e617a4207470d8e1a1c8a700c0050475124e2828334891b124c2aa848c9bff119c24747c58a76116a38cc7190edb1f143b64dfd8cfe0b3a6fdc1d50bd207a26fcc631010208f26fbc62d047537d62be85310b4502fe3f2872e817b02f400280be972f19fc17886ac97270d741a3835f119d2e2e1a5836111c92e0e5c58b83172609cc5cb4b8b9bea2e2c1368b849beb09fc1358b9c9be702042b64df180fa15b26f7c07b0c4e08fa6f6c6030c4219aa6f5c6c11bd30f843e587cd0ec1379e3e787778f821dda6f2c58b0a6e168a6f1c58b09a214c428c4dc3842208145c04dbf8b16370a540c58d1b7d111622584450a3129fe53f8a810a313786317823a9bbf1a0435a4ddd872a376e36c86d70b8537666d481af08bb05fc00b445788ba140422b4dd787e613a42f284108c5718ac314856c9bab14ec0b74dd38a7605c26e8c7991b9f1f743c34dcd8fba1e626e5c35307b1372623584b29b8f07044844dc58b1a10646e1c463095937062c58dbf883212c26dec4190b1612b26ddc6d50de536e623184889b6f2e145cc8215174136d6316823e9b6714bc08d835f0326051c6d8c72f0fca1c9a6d7c17b0d9e36b60c8877f8dee1dae39a87a10fd9133635985c282e718c42b6416982e614140b4438f886a0ff4266876b0fae1dfa1c6c38f0ad60e326d5c61f0c7536a6096817d035d195e1a983dc8c8b191432b85c28c8f191c32c85c29b4f06040d44da585560c2a6d1c52f069a1afa6d0c3a51b35367e1b6816c9b3b14742b885969b3704840c745938a52164a6ccc07300ee15b26cbc0f705992f4e0e781e080472f4c011801d16bd2f4e5e9801916fd) (ReplayFast.packedGroup 6 0x14140d747d588ca15b209ac1350fa9404637a86bb0dbe1984305900f8c6a19d2806c7ed20171cd40c950098ae21a3c6ce8dd19ba2137a803cf010931401624f90039e021be2800c4e11b9e1e642ca4fff825a005a7fec6c70ded3fee0d681a703020f2a7fcc2b901f53fde2f2840c8d5f118c25546ab8d5e16ac3554ff58d1e15e47f9cf4909c53fc636783b11e61382e5e98e0b054d3fbe230849a9fbf04b407d4fcd89e6380c1824eb98a663b1273ac07501351c7e383871e9cb717a40f34e45817e38063cb859a9bb30adc1964dc78162370e23184ac9b5f10642294b8b86923f7a3f2c03b0a311f5e34480fd09e11f5609780168f9b14d47e6438f87de0e3a3e5c1331cb51f062c78dd88f7f15c473a47bd877236ba0f0c5d503c11ede2c78eb88f6707643de463b8b8e18ea3d5c1d91c8910062e884008f53076470047a786ba2e2a3d2c20f1b851e860da8dc68567074c15942b183a60ac215ac1d305690abe0e982ae87fb0fbc1fe43ff87de0ffa271c4cf09c5137e26784de83bf073c0ef47738f421dca3c6c7d70f191cee3eb873a8f2b1f5c3db47438f821d0a27dc7cd09f51e4e3e687ca8a9f1f942a747578fca1d5a3adc75b0f651dc63ad8770882f1e5420b47838f2a1e0a38ac7950e291c863df87208f231f543c847078faa1c1a2d2c7a90b491e463d285a48f1f1eac2d2478d8f4e16922a7c7930a9d13ee3c784fa8ee71e4427d47098f1a13ea20bc773082d000e38480029ea71b3c0bd8f5283ef07440fb4fed801a0b3a761c5330b063b0a7f5c127035113ae2c284ea9f4b14ec7d242c983b60b2272ec58f1cb938de0ec8e369c1b075c706474183b21d026f7c1d91bdd2e5e2f38b969bfb076c6fe4fe985e207b26f0c1d91bc137262c68dc89b6b07646da41eb83aa07aa207c3f3081d1a1e26a868681f7135c07d41e783aa079a0f4c1d503d107960ea81e48407075c101423783b208da2d1c58b0b4507fe0eb81fe83fb075c0fe41fb83ae07ea279c4d109e513b626884ec89e31344278446f87ee11ba205c3f3081510361f9840c895b1634256442587ea109211fc1d9047d08e60ec8238847b076411e423b83b208ea257c58d095d12ae2c684aa8963163425844b38b1a12ca167c1db059d0b460ed82d0859b076c16642cb83b60b2a6cbc1db1b2d06b62c781ac834f163c0d34da78b1e369a0d4c58f035106ae2c781aa9fcf14dc76f4f4d87923d32724c1d91c9137e60ec8df89b53163c6d44fe5824a05aa0d7c58f035d3f8e20d85189fc3152c24d4fdf823a14a40a38edd0b253f76231848e8e231c443d14fdb9d32005a7eccf070d7d1f6e2ba86c70fb53f5e08e830e89d7134434f84ea9fab17e430c4fd38b1a106428c4fd1877a3cf27e7c2e505ce33427e6c16d02e2042c7894e998b1e3a627e5c04907f211527e4c3c902660cc27e3c60b08a53b7e2c58ede9f5b1d9c3f0479f9d061e7c3d087d11f593f1605480ad002d3eb629783611f591f6e29387da9f870d2c35f4fc18d9239b2727c52f06c2014c30881471c9e1b027dfc1b502d93ef62bf84889f7706d474347dd8b1606d472e47db8d7e1f243ee87db0dc53ee63e486ba9f6f16443824fb586ca043c797418f8236063a7c8c4bb1f213ece07e8ec49f6303f40b64faf9cc20f6a7d6c6110d813eae36986d10b853ea67b78d9c9f4f15642b586f28eeb1f343ba463f8c9618fc2e14fa5824e06c4030816a9e4b1b3c7924fa38d823a6c3e34fa19cce1b02738c6cf07661bda3accf4b1ce21d6274fce9f1f3f13dc7984f9d82fa11723f1c6cf0d821f8c3e34f9b8a4e1b3c1dc8e9e9d93163c20c8ec89f330d2c3604ef58a6a3bd2270c4cf09c13c0e78187ca9f2f0a6448b4f958cc22a027c9c35d07c13e4620a84409ed7075417f472f875a0d7408d852f1ed61cba77ac6a31de937de0ec8df69f1f046c0a144ef89a216142774f8b8f3e1e843b18f8a9f1b01840754f8b86ba3db27c4c2b705fd3e1e26780fd09c53e160b4816b02560db27c1c5270b2d3e0603080ed01d61e26038809a8ecf1e843c4471d8ece1c723bcc7e50ef13dfe36a8ea88e9307643a4414987923aa209fc14909ee04fa7bec3bd1ecd3dee3a7875c9ef313dc1874ec389a23b0a72cc4d11cb13dde308852b00a2105425e844087b30e8c1ec4f7584122e62275c40709d51f0e26885850d461f0a7b9cb9d19e608246634ef589a2161477a4f71824e163c0d881a702e205b40548f709b6f33dc1158db69ee304247894f6f8f3e1e843b18f6d85320f8a7b2c35d1ec93dae3f2875d0f8e1c9c1f086c10452051a7b4c76507c13d9e0f8830e9ecb0a641f04f638fd61d163e087449ec319442c386f29ebf134477a4f5d86be3d6e36383ab1d013d6635f832f865e1f6a7abc39f02360f747318e769eab39e43af4f5387723cc279bc52f1e6d3d2678a86be8fc71f943f18f489ea33d3c180869d0d4a170a7a7c10d002d3d362c78133030206ba7a5c6cf1e930edc37b4f478a2a144c1984f458b0a1bca7a1c4630ad93d0608580169e7f149c6ce86951cd13cf62ba86c71d3d1cbe39787e31e77063c79cc54d0ded3cde0a18e4f0d7d0cbe3ee87c8865b0cb428b832e9e6b1b24799c6910dc53cc63bf818e9e5f04ac796c53502d93cae1b183ec9e53155c2ac83909e4f133c34784e29d0f163c7434f258742)) (q (ReplayFast.packedGroup 6 0x46060f883bd19fd45fe3088916a2fb45f466a8cbb04262e028bed17d040e087c5c7517d974a082468251578b0a161c7084b85801e02525bbcb85043a08441148b76970b455c111820b1709455e8ab8b78a2f734ac66f82431a9145e666f8bef049e35228bbcb7318d6082462e5175860a456e07b82d0849745d48ad8bd904962f428adc24d22b545d65f88ce1049234b28b9c0bd008d45c60068112a2df001c089516da2d215b28b5c20b042233128b4c19900f202da8b3c011013545966a18cd904a235fa8b1c5e303d14586443808712cd457e66e8bed049e351a8aec885010e25628adc255198145663168238a2af085c659515583e231928a9c00d022945466cc8094a0db180c836514f8ae61652766c5731d99453605a80b3002d452e0388096a1a314a4263804f0b363b7480b45f187e217c420b87b18f62184a3c6c78d0c253e867d08594a19b1d6c30950b18242149c1df90d10e3f42c42cb41078036063c0c9854702f205dc01684fb020e0fc438f4fb38f261ca47d94e598a663b0c72c868901fa4332186c1d103a60c328a4c5750b29451e29781429f6714bc6d18fb3028544ee298857d227219fc6cb913aa28b19fc8a1c5df0d514506298857d227f0444762513d8302071289dc6a90bca13b289cce2d1d8944de2ab8559072544063638f078d7e3c1c37a4ed78c0e080a531c11d0a5e1054027910114c63b5a89acda9226606bc3e08569084212b2899c515026212b4898c46b002d44be25884af0a2a15a40d7512d8d6a17e422d512b8a663962894c27518d9401e332841508c2401c37e4fc5a2323f1422ed119035a06ac098845ca24f01c405d51258a523f42891c6cf21cd44862b38488a23f06040d549ad884202bc25649ab935612dc4d6511d8b721ab288dcc8b18520b6c62b4da59ce21d546d2511982fa04b40d45117a12e0ff27efc17d1fbd44560968ee6865f1afc19786e6a227184c02a87150f61444603a8096a21f12dc886c4610939442e3448f36a21310ac26f510783060b32882c68505993ffe0988ffea2071a3c7a451018a5e013c80b4f499e92137a87fc7350ea53f063488fc0a19715d48654db1824236c46cd50fd8c721b9287dc25f1bde09a2865c69121951f6e34887daa1f3194c13450f3a1e643ec87c8d12a1f7090c1278bd8a1f309245ee50f3998a43cc66050f78486094469650f58496352a879c24517a143c62d986ac93630ef41e083b7136123e629388f8a1df194c13050ed8df63c1c36050eb8a82165a47cc5210a5e23e2874c5fb0bf2146286ad0d5194d439e74e8594a1cb163c1e950e38ae23fca870c11d0285437e34a85771fe543761fd84e09f5b3eb472f50db8d223f663638fd90ded399e35f8e670b2943663418d96a1af0e446f0838ca1ab322c16e8c56a1a7096c3a450d18a86150479850cf846a170a3aac7550fdd3fd62908ff4a19b047479b4da587663692865cf591e693b561d281211daa0f72864ce1108a5431e3288db8a18b0f0c15b8f289d63048475850c386c2013409f50c18b0e194424450bf8d1e1afa85ec68f0dc542ee05087bca17301ec00b50b7876e3cf285ac3c70f5d148e499870312661c0429150b386b23cfa858cf050f2d42be3a78726a0230fdc2b645238a4624ec49e893f0ae21b1c6ce87970f321e6c7488e790f261a3c80850ad8c16198433a50ab8bce1a9a854ce671b39429e2b88594a14b1dac37d50a382361b1c3bf50a18bee17642e14eb187763ac284fc56d07264276318808104753a3e282850307863a3a77ec7530ea21cd43f48efc9eff06047bf509b8bc6079a82cc5df143718842e148dd9cce368a38cc71907f9236e05190590939148e29188db0a52286a291c5230a3a237284cc04d1715425e3b8873ea12b1784206509382fe02cc0d35091884a14627f8c1211fe1423e26f8f159e2a1aea83ec33920f942363b987d097ab2f9c1718bd4a11702840c850898b661aa2843cebb0b2d421633e86a8a1070d0435f50818f261afa83fc51308b541f60248170a0f7106425550799d321f3283bc51702d941d62b4848ea0e7179420750018ae2147426083fb200141c60578016a0df103c2f0848ea0db00fc101506b8c223e62834c7930d75419e19c86bea0cb0b1434350638bd23842830ccad18d2082c62d505f8ef61e7282ec12702e1416e1d8817b1b3541662a5818ca0af0fe4270505587f21a2475e50538ace1bca828c0a30f7940ce81987eaa04701c404c443d8a5a1a2427983f90886408c21e4ff182f63fc2827c03500c94136032904b800e044275bc03d1d6d4126363900ca08f3eac2b64f878d123e1a822c3590d7d410e0388094a08311942e1503b8ef23a4481d503f88ca122281ec6b105761a1a81dc4992073152437a4f05817e3a4477ecf051df940de2e1903588d2199c25547af83020adc7a68391071a1b6471b47958f2a1eba819c77b093940c636384fb0ee61fa43ef87d1202140be3058674a05b1b1c37a477f81420f043bf81928e13133c22d845708260fe43848dcf09bd40ae0c081aea053003408850278b661a9a7fcc12f1ff1409603d8df6a01b0efc8068e88a04713e435b8146a043199437d4fb38d123eca80fc62b094e11ba80ec34d0d81406e20c84aca0130fec804501988ce122a80bc11d069a051a80ac41509351e363c687aea027) (ReplayFast.packedGroup 6 0x22544cd91ad01d9266e55e807b04ca2ae4337827115a922562c6858f017a225445080a71335174e2c6858f0186174c05e899a950f2b6413b8af693370fa4546426d8abe15741368391056e266c59d499da16223fa4cdc58f051b0f041de899a84db09b44ce858d0b1e0a345508af9134619945ab8b211b2a2a1a57cc0a716a90a3603d8db5051a2d5a4cec3c10b1e0edc4ce45d38b1a163c05280a1134509b60ef808504ca2c2c13685d3162509b62c6826d04e609ec57c8ded16292c2e2c68b21161609fc5938ded15f535ee2a884ff05de0bc47624b558b1a249244cc89903be021454a4b51a3562c7239fc58f06fe0f3a146c73f04f60a3239fc73f16412bb65428ac6954f462c37c4a958b1643e43824a938aea3e6a543c27516052a162c5858f03912a0e2c783d094eb09644efc6f30e09226644c855f0aba277c4f6839293cf157c2ae850f0a22163c1c8833307a1277e2ae855113ce09644ef4a4b83fe002c2e149fb8aba15444efc6f313bd279e44c855f0aba143c288858f05ee0bc41ca839107a20ccc6a08d95169a2c7413e8a9e933f07e4199489991320a9c59d48998b1e279c2c783a10772267a3a3c3cf06611cfe13e827715423504581473b8b5208fa39cc0390bdb180c0ff45d384e216345ab826b1bda2c0a153c58f079d077e4fd889904820b4c2c68b1d14ea292c00e81df0e7e1d6c54982a704d22a1c313866d150a173433585ed15da2a0a153cb1d14960a9c0659048854f090458e8a7514960b4c4fd801d03be1cec3a3889915262a5415383d5075618b42c6866b0bda16d44f580751b6a365412d82d3048200740ef873f0eb61ce4704855d0b16154438286f3154e2d545a98b510ba62bb621c8612954f01d40ec855f0a1e14442c783d106fe0c1c199836505f23fe42c5858f002e071c01581f7156d2a5653a8b4c9527098412f858d0b1e2a4c03880c1017a00fc06f8ab704d62ae2525ca75163a22642c6858f1496098412f8a9300e227fc0608a57007e09ac52a4a938b1a2a9c6f68aed152a09ac5494aed84de35ea553cb1504de2a9a4ffc58d0b1e27fa53cc0c30179292e53a8b1d214e096c5438a4b0b1a163c6f68a7904ea29c403d8aeca14f29d458e889904d201d485351ad8b1a163c57650a78b1a163c5a68a611b2a2c0413a8a9f15db00d40604a75963a29d48538aeca3570f5c59750a784ee09f454f858d0b1e02f406f8d41156d41262c6858f0186035c8244aed963a29d42c6858f04e209dc13e8af9152a00fc03880c094eb2c7444c825f04ee09f453c8d4114e127b62c789ed07a127fe06e80bc81e319e407881771e610a361448afb1a820a3454b49e793ce0eb44ce49fb913229d44ff89fa95b70d940e349ff95b62b7c33889fe94ef0d940b849ff84e22bda4f6c9ed079d27ee44c8a7515b629dc2c6858f13f6429c4ff80bd15d927fe1b4851109fe06f40b88adf01ba27fa853cadb0b16163c55981c901be2bb656f89ff84de2a424d8c58f1361192632485c293f72bc42c6850d0b16163c27f8ab3038a024c0718aed08b6294c21c89ff13fa12dc4fd4e9d80e202e253ac89914ee2b7c53a8d411522365413e8af69b2b16345064a758b1a163c53a8a91017a037c5594a7595b209d456f4a0d8c5a36524f5c58d0c5a17dc33549e986c60cd24f0c07b1b69226644c825714f9277e2c587049133226453e49dd82de071a44cc8991639226e2cc859b0a7e277a44cca750b1a46ac4f08a0d13ba3a7444c87bd13da226c04980df13d22a8c25b89ea93db157c2ae89eca09302f45514e9da16227724efc4f5093527762c6858f1346225404980df1d3a268244cc58d1132277c04980df13ba3a7625b8aa2941b162c49449e1a3562c448d687bd13c1282e293859a9413147485349e184ba157c2ae858b0aa227844f78395056e0bc44f186f30242412450649e184ba09b44f049ed856e0e524f0c58d13c227ac25f89ed13e215d43638e9d0b3127b62c689eb097e15742a886f30d4627b429385711c8a153487349e18b1a157c2ae855109fe0e5415b82ef05e21bcc76289e11412279450584bf024214748538ea5032527863638f3d09ee147480689e0a35b163c47f51ab84de2c426cac6030cd535ee13a8af894eb29d412b8ab9157a09c456a8abd04de09ac5468ab71abf180c7064d418b1a163c6a04d578b1a163c1368279162a2a9c6a0c07b007e0302699cd33166a2c6410e8ae29a6b0b846724d339a662c941108ade9a6708641138af0964f2c845858285164d346e6998d571a360a146af4cd799ae35ec10e8d409a6734d46ca82711a6534d6136827b1a6946a610e82231731469e17f84e905f94696022803f0959468e380865e8ee31dc438b51a18a7206fc76f4e45814612fc72281909ac7199437c4ccf882a12ec24d4c458cfe0b32617cc2f188a334c16d8d62988303748a54c2f985e31041708cce985f0b5416b8c2ea33f19a420f84aaa33b160c231864d2337102424450478b0e411a8ccc44f0bb6103a8cbc525097616528cac0f500f2005a8c9c52522914646292859a9c27171c709503b8a4a105425d86650b3640ec3cb4ee389ea13e47718594a31f04cc1e381b70359463682f8498a3171fac3f6877b1d76126427a8594a3132f7466282551a95461e11c823f00ea09a28c2c5db089e10328c1c2570135))) (q (q (ReplayFast.packedGroup 6 0xfac52e49eb95c627aa208c5e1082127de58e89f715ce077c0e5893313ee2a941218a7515b62c424fbc1df14cd27b64fb868f13f1279e17783908c97295c11c4551814202944e541cb958a0f54542864b13ce2d340e583d503be143427f80e301be2d0454f849713da154422d867303be072c071850d09fe192c5a080df153e279c5a6849707aa27b42a8845b15a229d448b45518b1a162c503891713fa15442608dfb1402121453a49ed94a62b4453845518b1a156c2c58551140e27f42608a69140212243398b4493cf192c4f683d503be279c338866f14e227ec48b82f114e92bae0ed81d907292b6e03a90d2952318cc2e14a6b8072018a4d8c21b14a1192e54889b10c9627b41ea8ac705da0adc1b98a6b02c2297652e8abc94d70f544f5855d0b16154438286730de527ae53589ea958f157c2ae858f15e20e42325c1df0c96245a534c439086629a2550c3e11cc21bea54bc295122d2a46548864b87aa162c382864b163a29d40e581df0ca22b9c1218e7516212a460ef891707aa162c3828b270c970ba417a82f70c9527b61ea858f079e27b2325c1df0aba154437983030c9607a253fc24315cd29d65a48b1d04a22b9a538cd3314cf07a42f185e713f5295e2d481e893db0f544eed0491675143e03a8236879b038c0e442a787aa2bb20e5c3cd153e2b1428781cb07aa0a9c5a88b3a854f157c2ae858f154a295c15389dc8a1f2b1428781cb079a0f5454f8a5713ba2cec2af855d0b1e299c153c2ef054e0e546a089ed07a1299e52b81df14a6245a287cb5103970f3457c89b103962a845488a71151a143c53381df0b1e29d2533c24f152d143e1ea858b0b1e2b6a0e5c3d503be2be44d883ab0a1a143c28884ff158e29fc57581cb14ce2bec48b824f16412bee10d8b2093632be42af855d05d20e444d883d515f215742af82e90722162c2c78365038e429a57cc3d50b1e0f441ea858b0b1e0d940e38ac495e30c641e84ae38bfa07f215ac6770569072e2c5858f02c203840e54adf87a20e42552ca7d154a2b9a1e6c3cd158a0f5404f858b0b1e07240e3816101cd26c64d88b3a95b3001411d4aa5849e2c72543c5fd063207f2541c5d90c310f3654383cd1506178c0ef81e893bb162c288858f09fe2772541cb2f14fa077c5738b1d049e086448b43cd94fa0f5455281df15062b4428785110b1e27ec1788333079a279c33a4a8383be2a0c1908ad10cea163c4f383ce95a317740f44aa5954a077c58a891693cf15742af83951b2a279a552cae704aa2d2254ac2b707a12a1e1d58b3a8e7b015438a873c94eb24041d2892e94c3298410d8ae694d729d4535821b15e129d610e91ae94df25741d9896a94bb2acc102821d156e174c5684a5394ba294c56f821f14b5294e112821914a5297658c8ae304362972526ca4d16322bec10a8b2494af03845424a5585de0cca526ca4d15fa084459a4a4d841a089c58349eb95be296c1118b2493d317f410149bf938a0fec4df499b93362c6456f820715f5266e4cd8ad904322bf24cdc20d040a2b8a2e9c5fd07cb00e410141df83be163c58e83e50ba627ac0fe81fb13d217f401c899b235527ae2e983e5163a077c2c7899b149a2c0c108827704d62d4c5ab89eb162529361398b0093d309ec7048d5693370f9c1e843e5963a077c1f2836313d2293413e826f133636543018b0d03fe089401c8a5693372cdc4cd822514dd27a60ef8b1d07ca0d8c55289e893372d641138b3687cb174c1b283e48ba7266c0ef43e58ba60f942af855d05d20c641c88ded214d174e2e989ed8a1e144419a83330e7e27b22e9c3e50aba143c2c585110aa20ba417b833714ea27b21f2cb1d03be174c57c83e5040a2a1a1f2c1df163a2c541f2836506c62be452a858b0b1e2adc0e580e315290f960ef8b1d15f2174c2c791ad040a2c241f283d123610f9658e81df15f246b410285d316120f948d8c27b160546b60ef8b1d15f2174c54343e587ca2c5257cd1ad03fa07ec2fe803915f22bc48d7c22914a52be610e821b15f146b658a836306322d548248aeb043a086c5a9889914cd429e5639049876e4122704c60303f92ae60848ff894df22645374aa587d22adc1068ac093d3143c28889e893372c744cd8ab9165d2a6e01f81fa949b16342c78a4d152e02f401f8e0d03f617f41b18b25163208ac52d80e11579293670490a7154a17f40fe81ff06c600e454d82251499429e1138229153629341b18af69c1316342c780bd007e38340fd85fd06c638240708ad1044e2b02704d0a71c1229aa8d5ca6704522d4a853c229044a2cd2824c3ab0b1e0f044dd4ea994aa2bec52d820915bd295652a8205041e294a52aca5504362b62704c227045229726f6c58b0b1e071a5aac55f0aba3aa2593cae7163a08145804b159a662d545938b19040e087c58a4b559a662b7c571820d044a2b6444c8a52964f081410c821b15fa226452e4b159a662bec44c8a5a961700e40ff43e587ca2af45598205043a086c55b8af983fa07ec2fe803914d52bde01c81fa95730834580499b963a2cbc112822714c22d1444cc039112b17f40ff45d38ba609844f58d9504d9174e2c6866d1bda09b613685d315b2087458345d384220814578426d95be2c941058afa83bf077c44c826d0ba622544cd83e9010a03a24cdc1df010a09b444c83e90ba6) (ReplayFast.packedGroup 6 0x11841d6926f0fd61fb43bd873524d213e40c9446f8c6211ba938cddb0ad93c8614e834702423c82937c3ad1ff949b614e8f54a4d71a3c58352698972126a933c3150a3138ee2988e3aa4cb14dc20c8454a483078c1304e2787ea389a864c3a9052a0f82846c43109f541561ac834d14391c86267852f0e421afc209908c9f97106429b90c88e4314bc35f87c90fa2373c39584df1f96051a361c7930eea1b0c82a843a82f31d841f0417786be14bc1d692408207027c3308dc080671a245804003806605dc0bc80030e42040a931c3470d7d1b8637083dc952b0e5454a8392a4c30f047fe4faf861e09d41f047d3875a1f1c3e980bf1d221d9437d86f707c209f47d7410786be046c29783ad0d8e1bdc8e487e90fda1f1c39387350d7e395c0a1868f020d196634f86590de5497e297875d0ec21d3c3c987290616368c16f8142a4bb1084023525b8b5e170435450898b4e422292cccd11ac20b6c62152578b5a16fc35451bf8b6a16fc35a91be95f716fc2dd83f715f549562da81fea4a714847f9525180e2493e01a80b6a49b0cd419686b1059d492e03080eca4933a4437d52478d9e0ee47d1524585ea07aa921cefd077e0c2a920c6bf0f8e472605f8e91239148fe04f8a80a2eb45d417f523d80e202da91dc5a90b561b6a91cc0f7059d48de33d86a90b4e1ad291ac6830d6948ce0fd81fd0086181a918c5311c763fdc52e522f83fe010c198522d810208fa915c41d168148a60ea81d904bd489e0ed82c31c0948961bf8260a44703dc1c84f278a423c9a910c5e303d5487e281850506613cde1a68f36a43b19f436d521b82363cda90cc5a90b721aa290bc03500c52c1e3638b06a42b16a42dc86a6a20319948804b07960e3ff2909c4ff0ad9484633f91e6a41f177c2f084f2a36346c4789520d88c212dc332918b0df5443633280a52219482e25b914ea4130d0486d4db1877e36c2903c0af01d5026603a8098a0e302ac83851dd87824772902c2330725480e1e090daa403179c0f551ff8bbe1a9a8fec34d0f261d446d1830b0d120aa418047b18b1a10645a04417882e1ec28fdc3d307d939a63488e68a3f3149c2b986951ba147a635885c123d147968f287d8a3ef0edc87344938a06124a8fac3b91e3547ce36784c521cd47c636390e6a3df106453451ed883246aa8f5c03900cd374626083fb1ba216528f4c4191fa629a409a51e78bce1aa28f2ce911ff9407e1ac901e9f9b3b142998fcc9e973a447a551e38982439a88ec5a92239478636091df8c16116a118c23106f947764d886f6a3b715cc74151d98bce1bca8ebc3b922453b767c78edd1d053ebe2a681909e67046c7a9475f87ba39943af854d1cf23cca7aac3ab1f5e3ff2370cf550dc1475629b8e7a9e4302841d48f21032537ae1d68f2309ee37aa8e9c3e11ef60c2a73ec3ad1cfa472e05f8e9123950a8e15183e2a3a30eb4732854d1d0136c608e81431b621c9c2a68e911d1139f61af8e7ca39f1acc20f8de29e470eb41f08f230eba47362a68e9aa3970eb48e4c6f70a9a063a8e3c3a1238b3ebc5a94f39817e3a4479c8190a38714bc1af86c0a3834704348868f144947065148695148546fe1fa84d30a3146f604680169fcb14d40858fe4a37712d42608990a3730af48da51b78b5216c430c51b5824a03ea83bc50320ed46ce0948046a363076c0eb8332a35f35146a784dd187546b620e8046a357116c22a85db1c2146a601a8066a30714ec6cf4f0f8a423c3a02cc833106a005a02bc81f103a005a000c0570002016253bc12b14ed44c62bd86911cdd43d637d90e39e02443286fc30505fa19fc16850dd8252017c0b54f498a5615dc1fd86951e91434e1d085771e15429e3488b34a09315ec1fd9102a03f14bc08090dea03b14042d150179d221e2c806c5450ded40262d185010a0a12b47dec569034d3dfe2bb90dc9497075c5254f598a4e438a74fc52520112cde2aa8b369d1f04848064e1f844246a269ac2e51a6937b612190f49b2b14bc80e4d578a5e405a20bc3f1082d1b9e2f286e69a831b1c7464d3380ea460a5bbc07b046d2d661b18e8e83c30f247bf41cf839e0782200c02508012d160938b4494bb14c452e4b5785f607b2275c53309d52d4e36783a10ded2d4636383ad1d3d2be61bd8f090fce2be25a6c4b1095e10848984b4583663b9a5a0c4d11c3d126625d841509312cee2b68b3780fa407a59acf591cbd2cbe01d84470849281e5038304964f06042c786d50b0e15b2592c181034d2c860d8812702e23a647894b199afa0f5c6b74b139ae62f9423c8d6c961b07fc1994b0986d20fb2583c7e71cf21b7a581c3f307ee3ef2580c5310afa3af257ec3f30b7e16b429a84ed1d7a043c3544afb8db615b253fc14d0a311e965bb8a7f0f4a32ec10d8b8e95f30ee437b4aed870a15b2438d18704c121b636a856c90d721ac25b84c110d921ae43884bb10d52b9e1f983f721812b561f983f5153f018429d845494ff2ddc5d08cc9041233da538c35f228d29a60558a6788d612b252ec57d09d91b9e274840e8dc31b842a086e694af162c2c781c4936315042a68ee483bf077c4d889fd93fa245a529cabd151a09f456a4a0785fa19fc3534a01954a2b6c4fd49fd93f62a9403a90d314e927ee58e8a7f162126c64fd89f714a60fac55989b1157927ee4fb8b1506c6)) (q (ReplayFast.packedGroup 6 0x3e2e030853b14ee1c2477a90b112ba3ea448d4f6f9306234c3848f6f130224847c58d9c9edf3bd42938921128e0eb41a78f6f0b2e15047404a1f86720d1c1a98a1f1e2d234e38486ff11a542b63448e3a91a7234c73e88c69f2f1a6483248d391c6234c1d48f951f2e0d4c45b4f9787c20a644594f958a4e1d743b182af9d223aec15748f38a821bda469c8e30a4e23cc38490fd0f2e1e6c3d18e910f261d941d48f391f2e0d7404f88d31f2a1bea7cbc70907520f847cb86530df642b43604f97a1923e5a469c0a711a543f62938d9d0b2e23142b986a31d862302824c1db03b20e3275cc5851d713d163518f449c7f36743d187650f2e3a441e08f390df609f41ef48f39c7e39f44794e3f91c622fa3cece3f020d1c863bb879c8e13000c4bd870920921c8285fc521099e1aec84787c70fa21e2c75d84290b2941ae308891ea0d30ce43605049a3421c1271fc7c7069638fa7dbc65504d13d9e2c68463233a467c6ed856d1dcb26b470d4edd87820642384c0030e1225ca71fc74f1b811c2638287210af64a7c0018e3f12ee1a3c290870912e20fec26f87851d223bb44aa47098a7215ec03085210d1e25540908eed0e121fa430590689c7f1c1439085390af64a7c001812b1c7e3b9476e89709dcb018478b816b067203f47fa89769dbb25dc48f83fb24f538fe94f80030d1e25da390c0030e4222f26f5ce9124c1370609083bb1ecd28de2f085df1d791df63489082831b1df439b818c8e431c84001897a946b48cc8aa48fda2560be476147219f6e14bc08d800311fa37d43908fe712ee25c426785790d1e40c41e091c90f8e1e1488486ba8e43000c39089f186c2247a4f2c78509bd1c860018fb711fa37d44b9852f023615ec4bb868f20921c844b848fd800625e242fce3701d1217642e84bb10bd23ae47587d091ef41a43f448f586ca04ac0b49077236121467fe878710a123ae75d86e091af010471f48a38d3a40f2402c5751dc9200e2ba8edc8e1700d400b45a58a4242fa158c35d068e246a083c52b20d5040e4cb898507f62632001c003020e2794001892b2522041c1d6800305320f847918deb0eba04843088e91146a1bec0818665146d0abe87586f6823f060c8dc41078006212c15883ad0006041c1f091c71e464a246f5875d0ec613dc08d811f0b923a4479c8ebb0dee1bec2a086cd0d96165c157836518f10abe2f78661013e0c1c16988fd11ae23ac40188050c220adc2d288f50e1637041578c8d092e23da158c0030562212e1ae892a908f3a4479c827d0df50ac6792810705624a4429c8e6b021229dc00182950532211c42589f1122e0adc93a88a31e26061411985a30aae0e52158c00321fa1cbc49540f1855e03c415849e586ba0d1c4f2506fa0de122a87ec29911ad3ebe14c892a9e4f016c8de80e89e3316b400b4da18d3a1a1a001d291020e0b4c78c81370a7249bc3f387e91b9e1e4c76f8da10a4215e43478f2700061afc07e835d1cd6246a6d0d26f0fde1d943f487510d8e0eb46d08df512ba0d1c0908faf1d1d368629c926f0fce1fbc3b28e791e121b1c1d68fb514ee39ac4c4810921fa24ec2d18da1252625aa6d0c5590aae1554419883503120adc1ca82331e260164447924f007649a4256898e80071a3c2bc8521099e0d1c1d2812124c6440c7fa87c707de009c05f874f0f1636840c9830d000539ae1b28e6aa52705ec94e87bc9e333c641af92929e333c646fa88c49e3315e478c47218a6e1c82942c03f016d238e29383ad0236472c4d888af8f2e3b4c7984107915e25441ea81070e091b8629392a4820f22bc37081070a723b7c4a448518af23c9a083c8af1bea041c3479284820f214408388e2915f0f5438288af0afe4ab484092b6915f420495a83530dc249d445752b5a1024ad48d092b79cfa232295ad0810dc22632959c5070ad94ac604980eca03b15fc80e86aea55f149c1ee8e9525494ab629c85a2a557102458052a980e203b2953c6ab0ace155c84284090bbe1222952c5750b2d46362a4841509764632951c5751ccf149c7334e658f261af23afc69106a60f743b0879325461d7c2a18e64a54713dc35f52a19e4a25ba721c4ed1c863b1294bd2970f2d1b861ea86e1253f37d4382529d87be09bc1be529b8ce212ba94cc3a90cad4a5e748926ea52b0a646f5528582ee22da853c353214d1b86370928512994a4e1d686c71d014a16942908186a61a4484052858dc2265a4ecc0fd23051b864ec86e107521a3c48c829906ba4a12370c9d90d561a3c65783a906a61a3c2bb85210dc211cc881529187aa1c124ecc9d90d2a25424ecd29113b20d741d6829925094a461a9908099330dbc64c528f868e0d4c1af88dea51b0d7415283e09fdf12dc7f7528b87aa3eda76ac527068e3b52943c3fb250d4a261d69284a50f14842bb84de966704a49154a9996662c5c0678a98a50b3c8c27b9272a50704847914fe38d663f8a940c35d068e278a04cc257013149fe05083c11e71287e0958a1ea1030eb48e883dd09ee420287ec57b21f949f62bd8eaaa4f7184484752798d421a6c2e1443b8a5615dc1fd84df0d6e10ea840d0810ec1423e290908e86f705ec1dc86cf248e1bdc3f387e91e121e4c35d82d906f549de1a98f2482073a4479c81030df549d61d6829d01420f8479c875ca4e737a435f52698146) (ReplayFast.packedGroup 6 0x6548d089790e8e1c244f88ef5077614ac078895512ee1f4c427812101fa15c426787c70f921f443c58dcf1d7613842148a088fa703c44f887091dea06544bb85710e8e25540908651077614ac2c38169123e0ce43089247217e258c3448dba8e8f1c244f881950776109c8d080f103121f4c47a886710ca0d940958ef50b0e288c512808f0a061d1a511d06f07ee15a42338a251e2605747fc48f581e227c43848ef5032a25dc2b8882710561f4c1dd852b084e161c512850102ba288c837856908ce3fe447a4a239056023c06e88f5023e3fe44b1856923ae12b425d897486fb0df43f347d381e21c244f88195234225e477a89770ae20d940b480fd077614ac2c3865120d61f4c3448dbb12c60ee48eb86cf09761bdc4ba87e71b72373c82b47d39e2a138a1ddca2313e22cc451983bb0a7601841b68f851e2e049408a43bb93e228cc29d80610e122cc4078900d12aa148409083bb0fa6247a598ca2313e206548d080f1025628cc030853b1e2e29dc0b5833901fa38e44bc4a2594ee39ac02d8109002e119c047906e944703c44f881950e12161c3288535146601842018fe508aa122423388271c4d1b0e28581291ddd110e20f8518832b1c2407881950dfe25e20cac0f112e603c44f88591032a2cc4361844323f225da510c61106ae1b02221c52714422894260857320020fec2ca80fd0f361e4c3ba89d10c2241a422146c381e225cc36180f10ae6149c38f8954909f46044aa46c381e225cc2b980f113e21644598812b032a1b0c260884f06ae247a427c5270b2a1e6c3c9906b0d811b0e2938573098216543cd87930e1216144f880f1109a213c4e886110d821b0c19c8413082a1f345348a228d87149c26085730b2a1e6c3ba85350d8641f42204b3181e225e451989f1032a2cc47ac80610a760db40b8851523553d66598819513e2018429d812b02d603f478b833901e238e64bb89450d2a3d62598c0f112e638e40ca89f100c214ec1b681710a221454094845b0c2a27c456a87090b0a13ac0308fe509a214ec0788945104e43f47d58b3112c538e60788973032a1c244f8858515aa04ac78b80611fca134429d80f1128a209c87e89630daa0f048d889750b1a2cc471c80af235946c62b9920ca1fb15cc29391d721fa0dea519c0f112e11d1e78982b9023e1d1a0cac0f112f20654078897313e21c2451980f10a5615cc26085950f361dd40248ef512ee0fec8358442946703c451989729f3318443678fa2946714ac07884c10ae616543cd8793230214ac2b984c10b2a1e6c3c989f10e123bd40788a33200203f40b4833906ca1b0430889da946728cc1b28f9902d141a6024906902d14606083891e9f3303f44b9900112ed1f4e1a58f7d0e9e1f4c3e3841323be3e628aac34b1b814326092810902d5065638480f113e24034290897312f225c4030853b14ee255409081950f8e1e5c864914f21fb182c25b8e7b12e906561e080bf1d221bec37b86610cca15344ba923f032943267cc891ea01b3bd44bb4fa9802604427b7cd9901353ae63448eb89e773b1427985331c050df6784837c991b178470849f193e203c47718709117a251448f811b0dfe25e47278f3f12e225dc646897322563b0c07e868924353b8e77188d106ae2382771c35906c227424f8c7090dfe03c445e897913e2046c2978f5312c61b5464689730b0e194437986890d461afc8548976991b03c438486ff12f2476c3cb8e9123b92a5e1a689da93e327c445e484781ee0452408c5871e75203656d86748fa71d4c3a887730fd24032366c6bf055f1f1c15787d08d9742c445c464589ae15b221dc4ed1fee3b12078c7091f521bfc07889292162246a078c7090fa63dbc7d483a90dfe14ac18390c906ee24a442383530c8a46443cb87990f363a446e787930eea1bdc2a685410d9a1b2c7718811101a246477a82b7124e10ec49185870ca236ec646868901e21aec3a6860f0c1a1eb2322c6d5084e12ec2608813101e246449289231dea118c8cf85870ca212248398644908f0ea437f89291f2a2a5c1f09191108e1e5a54bcf95097613041f089251246118c2c38651091e024c54b50c99ede1c2437f8fa921920d4c494891d12323e6c77a8571124d432637f8929075242367ca83dca10f421c3b14f039f461b042a08f029fe7161c049865d1fb93dbe38486ff1edd3ea63e9861106ba4a52393c35f023614ac8e583ad1e621f1c393818f0a8a1b0472b908d0e613dbe4698e7d1166231c1d68f951ed93cee3288dba8c8b40f432286f2943f0d4c1ae835f1199234e1ae835f11651f4e38486ff11a63dbc3e98a1e9663005c70d8d990ada01f40724a1f80c214ec79d8f8501fa287c3848189129e0eb459889950a421a547878ff30f8e3e2e2a08e9a966324a450f8ad50a7613447c5836d12be0f448c08b3124653e2e14c84eb09a220dc29d806107b61d7474886fb0cc219944c88e7b23d241ec30a84690b853cee29d8061031229dc1d683d11935047e084811e8fa73dbc4698f3b0fa60eb48588f950cae25023e9cf3b0a4e04ac78b83391f160eb43e98f950d7e3db4493869512313e2e0958f170672149c1d48f9507c204ac0308fe51e2e0ce429d924b1f1a01c414c880f1c4e1f4c8f04f3b8a7601843848ef514ee3e2c19c83471e2e257408c83ad1b3a1e5c05f8e911e75)))) (q (q (q (ReplayFast.packedGroup 6 0x26bc4e689a503e21a4467d8cbd04362e424d0c9ab13921a444d184b71342272c4d949a3936a268c4e5c1f11a1927264e584b713912e3603081291e2e0ce486e853b1f1a116c22a803f0c16375c8d992cb1372269c0f88b8ca597149c2ba8fa0a36726dc4d789cd134a1a440f88d109973163c0569233236527ae4f59232971b2e3465c821b19e94a8e0de924a88b3381c0f585dd08b1317e34892a298b306e46f2477198b2317a000c5cb086e00043b883fca593488413281e4a58f05c40b6803523293c660ea8f1903d54b162ee81eaa587135c2688114a583049c74c81a701d605f478952bf85f607aa5e8c07b047d11067a78e3a84ab09545e8413b8a5a13e409d84409ebf14d47af52bd8c5e08f26b3cd6919ca0b546ba43099ae60c246b352bb94164ae67498b52a56b1b1c1d68e9b9d360f7a24ec7791d221272959c52f06be1afa856c0fd2159299e812862d0c0637dc533866a852307c4148529f8c4e188c1c9529d895612bc21080b6a52b37dc00281fea5270bdc9005189998633541088cb498bf314c62a822718b9095612a9189049e2fc212ac25504a22f725e8cce117a2462262ccc59043a086464a4c599906088463c4c2798be309c26e8c58a523181c84852858c5e08e293dc573098a1662938c0f502211c262638708893b40e424e5009816240240dc85550ab212b4934c515034d48361b38f1689431bec78084a0954319941d5829d154120163cb8e910f461d943a7835f023a0e9c18786fb04ee0f820c6c4bf100a1e5c906818ca007064c0c884f90a96153480184a09ee30dfc6da4b219ee205f4590525f8c4e38da865c11d24be0f7282dc52721953a9682d8ea50dc1379e6f383008f9706cc09583670f96374a923c68f1cd948be19685b30d6248ba832c3ad1e713e7e0bd86cf1f3e166a0cac193032213dc0ca48058ef202fc402418d8b32166c29f818ca01306e48044b378ad22cda669c18319a523d628e88f49eff1ac4832451f8a3e3dfa916c0dd2351437629d90dc9c4718c49164e2186420dfc7108e23047d3ece1a68fb2a08b13448a850078a5e41125a8c57516a139661a68e58896b12d48035133825a44ca1c7c01f071d48fe2328632a44f49fc3cb50699d2247d2427c4630daa2bac3289069109e1bcc2f284e0a43701ec942418d89ee0632906c5430b310636051818d0939478626391909fc312fc2cc8fe10f2d477e339848ca3b7156c28c51d781423a3a74dce9b0eb92f461298bd0a3971e5c2cc51b987d6330a8c0c3f707e612428bbc2c5244d442e36386e497772eec0688c18a1fb3aec952500b9ac61fb4053900a8937417c24d50bf86923df283ec04d20f942ae294811b077e1c7c4d885431e61200e2948802a0fb0d240a3506b8782358a834c6d90cce40427f0c779017e028c0c9819109f23f8282bc11b0325415629492a4a023163423192b30d5d4036050829d051d400682a88e10682239274ace950b350abe29382ae915f26c408d8527239222ba7c2d1b70ce93d662ff86b49e5f185c7974f43853a028460b4f358aea3cd2797c6150b853c5623380829dff134c8084ef1852a0f7a71cc655091d236e46d87ec9bcf42ac17e4dd59b2634c41238d4e9b9b15d472f4d7789aa1ab2669c2c3236930be02f8dd49663027c0734ae18cba1bca519c11b14e128963648575254a288e6e686e491eb15c426f48db9d76166a433c3590fb5219623184ae885f13442c68463233e10ba430c58d1e85213e2c68463233e36e4326864106f521368958ec301fa442a421c4650475201605188db09f2127a3e9c3b510091d1e231907a8e13013c06c46458d2a4a1a270c58d233e0dea217d19d24e10eee231919f0b1a106481a837b0c9a10146dc437b8b86376c77841958a861652078c41f0961039607889f1032a03948d0897881cb0dec07283bb084e1c240ca85870ca2133424685670853103c2f286f288130b0c07d40e593e2039421483bb0e1206542c380f1085e0db42708645029a1022322c0f113e206543848587077610a4072842f06da138429a816d1d8e13b40929201188a0fcc266846308ce1912270c747029a13823a3c09303ca0374047853502da3b1c2768515024a31141f9847d095a1916789884d10c212ec617442f93e2039421483bb0e120654078812b085e056c2708409884e19442668ae7091a118c23387cd081216dc426884310c218643088357097635da270c08f1056209c3e6442f8e1203c44f881950776039429a80490b0e3cbc76384ed06721a24217837b099b161c77f442f87f210bc835852b0d7a379c21f442f88ca118c2ad83f309a2104c20a8861099903960ca80f113e246844bc819508520eec07880e501da0db42958093128a213c48f893303ca25540ee83570f8e04845bd8cd315c210bc3c540e58e120654573865108520eec213858713e203c40c4837b01ca12342478e070ac2156c231846708ca03040048041007e133420785db123e18448bb44cd825614d420485190d6213321bdc709032a2b9c21483bb0a56161c0788093011e2514413891f1266079430881dd06f6258c36a84e112ea163423189ad002e386c32244e18976316a214c9f108521d1c3848195077603c477a84270b0e1f4c837846709c11f4e04784e195ce2554413884f1e261f1c08f8e911ce2258a214c0f113e2) (ReplayFast.packedGroup 6 0x13c250bd30b1d15285629c81b51dbd284638189329353048477e830e91b31c0c4d488d9142224cc37f8002942324cc7f38a15255a16042be8a11127d285648087dd1f760e6449786ff127e37d41a393011275284e1a98f0e942324dc49890d31275283e09383cb035126a6381893311b214e437f8a19000626a476f8a15141e0e641d08e5d1425283e2bd91311e1639bc5078a170d124c3a46ccea111b21c0c499835f1e4a284c37f8a1900064b444d48e8714213c7e78f86f89d4314dc38189330dfe37d42d188b5127e0d7c297893b00063f644808399074e3a84497529186c64ba22a3c54709f5383e707929082e705cc1cb50c780e24a72635c587218d313e6358221189d42fe08e90bea67b2e645c3820516f50b3e2d986b3059e0cc299dcd05043a33ba140ccf1182a0a0468953398436313a99bc1f1075e342299ac3191c1143fe54d80eaa0fb047483e442f8b0610ba0afcdc121fe3ac20a7c15f029e1462999c1fd153616d422e53318b661862997c4c521314cb694e80bca65712b433553298bb61032993c5351d793896639824718f5009e0138e2483ef00bc2f9821703ed4c960329323800a025215ac0ef05694c86183813706e522b623a80d311594c7e460808710f14c6e98d8c7aa63b220c348889297834c745e2824317814c76127824518a14c6e5e5824518e54c662dc865ea62f090404e469781de19dc16f8696a62b06fc07253139bf613c2988c1b91d0d4c3e0878e3aa61b04747d9530b875a492284bc6610df50ffe2ea83ff212e073a984c53300d54b2e1af91c6a00b3ffc28c449f882a12f424f4ccf8cca4012517c66525962822479c5710aea28ba2a4c5270976152466787790ef61e5c3f588f30b294c1e25f92ba8a93149c2a4853f21cd4c1614e9303868e3e541f053018a423f663478fd8a07b1b4481e48dd91ba3e0a81cd1970cca1e5c3bc8e91207212624f8c1c713e13d2e7a58f82a02b06dc1f6443d800a025a0a0c4bd202904ee21e80fd027e050435b813aa5ff16142b652fd824e06c459252fb81423b72845c3a921154be61d591b09e47046c1af8f2282f31ca40bc4aa78ae612dc55346fd876e199436786fca57f179c95f52f783b6075c19652f5923a0f041de88ff1d0e246a979c35d0c2226ba876c3ab0cca43b2978c01f00454bbe2c184030911494e1a9869524a53c2e2bc8f0aa5db0d8469c4e9b8d8e3a6a778c39d1de14bae34a835924a54ba61e183ec9bf337e43138e470479401e3489006a5cf049c0d350f780fa02ea6f6cc5318de09245e346c3824a1b0a1efcf9507bd330666090f71bda344a660ccc519c2091c660518f8162463a972c17f034d4b8e47b91f4a5c30f141e382d09ac3310c7e78d7485bb0b7416c82e319990b7666882dd1ac1481600b8e1b24094b7e333907aa123016c030815321214b7609381b5164940ce33280a520661bd296dc5291e794b661e088ae9bd71b846f58796a5af0cf46e04759876e1d6496b4f4b9e961e5a85bc527216d2be6367817b07722be23e9c17b0fa54b5e3648230954f19942308aa6a5ab149c79e52d38d8e4ac2968c6c71cfd1f563ea85c2a59f01140ff52cd89aa1462965c49d0f2d4b062938ef716a547363ae91cd1d5d374e094805f1ba5050e08e834d028539fe1a28e7ea5630d7c7404f9f9f3e41a43cb4e9586a214a474a83dca5470d7c792524b8c9a170a907c091002d481e90784f31d8a1214299840ca3db17f47064a9189a613542b08563152146ce239843507f9132e24b84caa253141418e90e086f3326c1bc8c72a24f195424650e18402080c0218518a1bb113c65e4c87a1ba321c8948c08a1bb437413e828b18c54376601827717fd406600280669f4309645684d6998ae31ec1028c6685cf0b9c6168ce505be3332173c2e7187e0b7462542e785ce0b6c6b44f8d81922f1a082c0ef02090ace33b82b29a230d148704d0d8242064a67dc1bd13423e0265ec5db0c3132e629d8e27002e017c22a4b9181624b025c6c035224d2a7e0be81a68c0b0d8c15b8dd90662181470649cd825206c405681a69397018429d8583080644ac22a810b1c4e023c80c49c9800e003405d49b381ea061a4d0c1bd13662b544d08129024a46f492549b58ae215cc4c449a1837a3c5c1b48061256214ec0b589a1022a003400391ed1f1a0f9c88c80c0936726840de8061256214ec2d780131c2226d41b489b3022a05aa4d9c0610a7626ca4dac0610a76374c4d9c51508a926860de8061134226d40b4810f136526d60de89a106d226ce40c85c103b207542d781db04c2194c35490d493432b540de80611fca4ac429d92a3011a46f471390dd021e11644d08585153e375c32989ab84c21bcc6dd86d3047d268603081bd1fca4a8c8de81291e2e0d9c19c90dd021e02347138df5256214ec4d089ab12be26644a789290d2207c47c68455007e375c68849ab935615cc030853b08b6182c4d7c5271f4126ae4c68c5f129126864d08061037a3f9495191bd240e14ec0468e2702523c5c1b383391bea4ac422d860b1356149c4d786c10f8e1d3c4d984b722aa248a4d9d155124926be4ad84b712b126ae4cc892912be45544d1c7510fd249824d0c061037a3f9495191bd240e14ec86e810f011a389c0948f1708b20d9c6fa84d1256232e45c680eb08aa00fc6eb89a1136e)) (q (ReplayFast.packedGroup 6 0x14dc28d818110da0ed44188da707321fd443988590ffa0d7c7ec487387320d1c7ec92d110011fd6403887710b621bc267811d0cca105427d87e90df50ed6405858f024e3bfc01985391f7646fa019c839101600cc1da8bfe8faf0ce47d843b5876a2d1441143b5876a20c481d882c8b2b3af417d84ec896b0bbc17884f2876b20c477f83c51c6a1a241da81b71dce14142ca8fb9096916561e281b7223e3b9c28285950c16149c1f983f508aa0fb406e83390e02477c36087d11d76482c439868f10e916561f983f508a512d675985331ead0ed63fd8e350d123bfc293883107e60054008800b096a0ed42998ec31d7a15bc3fa85950f361e4c39487d700ad1fd625f84b70fe90ed671a80150022002c02c868f076938d677f8e671d6614cc7ab87fb0a660f141f980151e6e3a1c7dc8fc709da3ca471a83ec9f8f0be41f64fb987e613c475e8f2905d60fb279bc5330a4e0fcc00a8011001606dc25a8f371f7213b279bc0fd1e6e207a7dcc56f0b2e1e6c3c98da300ad3d5e1f980150222495c2784e679dfe20c43fd8e67036e20d46ce879b096a1e4c6d1881e9ccf3a1c41a85711eae207c3f9834d097e399a7abcee70a0a0f1488f8e8707e60fd42b8881f069a399c25b845508a620bc06e91de9dff00cc4114bff901600cc5ff88229d67161477f4e4587564b525ffc59117fe1c12604c7971d22300633283ab0df52ffe41583f709a62c9c41792f910611f5e6d187d702852de61d58f0a90db162c1fb84d30b0221b256ac49d2395282e113822116f120fe2b9846123161bd23fbc29d07463aca3f1c0a71db912d6008800b01763d32141c797141500ce25a883900660a0c2ba83b58e0220f2141c83105061fec1f9935d105a204c1b0852707ea47dc3f183b7096e182c417845315ce14cc41e8fd910690a0e418828315aa0ed49ae882c876b12d441c4283896a0ed43fb8011001620fc05d80330366049c1bb88310b7600442da800b035a08fc33583c7014a080c141483f896a0ed43fb883120a220fa1dac8310fe62ffc60083b5101530069ab85271c8a202a5ffc7f31eae00cc0d98377106216ec00885b500160f1c0528203047e02ec335828397fe30041418c089eaf4d6401944b58e0600ce25a882b006620c26e8c68f1f7100ce0198dd11eae14cc00a801100161d5c02c4f578ff60d7c29383f307ea0e847e38f029cbf0fcc1fa800b0a6e4d8a6e8c3f307ea002c41c87fb0a6e0d7c22a80631eae202c62c857f1cbe20ba019cad5260e20e437f8dd1107a00cc4175307a60e1fca9aac1b121a7049c78b47578ae24b0225ac82b10621d5c41690d31ba212d441750d3a6aa397e01986ff107900ce5a987e71cf20fcc00a80110016434c2bd8e5f006601629aac0c30b160ddc26980150022002c9aa87fb0a5a20bc2bf8ae706be0e8457d883d1fb2061c9af8058896b1b3c1d084b49ba30fcc1fb80111ba11d5e4168831105620e425d92ba873b1d5c1ce8230a24f024c8934afd8b062bf29b2c35d1e4931be143827d18dd4d8e0318454a6c3195497751f78d9e149c8fb535f837237d29aec4bb23221e5c74886fca6b729745ab8b009f731b8c73c8fb89ba315fc244848b0caa02526b3c51d1ba10b7616e8d66a6b3004400581b3024e02ec0d6535782f6202a9aac82f23421fca77fc6d51dfd4d4e363935187561bda9a7c3a71e794d3629a84ec9dff163c0c08efea6971a4472f53498afa2bf250cc535143121ae56a886aa68f158c2ae85189f2314947c84be18c722f829a2c5851d7938763278e1ca687177c2e140278b9210dc01353418342493a99fc10f225545fe1a68fd89e5b043c79650118d9e1bdc7498f829f670e6496a4f37823a3cda7a0c6111f453a565be820f196d367e86b823b0b720b32553c92f1d0e0edc49847c9954e3bf449f893d1f661f244968d9f116a1c044998e95216624ea74ac4d10b0e49dc49886d51d0e06046d3892f10c20e6474a8e59127212ec49a4d9f8f92149c7d98e99102a205c808893b13961f3449a83390e02367c498917f0fc5367e29a8e991d0e06046cf89cd1e8140463e4892d0b0e4044854c7011265404634a85710a4e0d4c1d592530d7e03f43e38fa51d2224d45a986fb0dee40e449886610d8a24e40c090108f933ecc3288815102e161c38089330f9236ec49892a3116a3bd449d8571267e0d941e58fc48f931c044998fb30d121a8c49d87c9116a42a495947c98ae21a24293933f06720d9417c86bf1cce24bc48b8fa50f921f3c0f88299126a373c3a1861109be10d4116533f902a205c5908f170a0224d481c8dc712710aae1d982aa9f6704cc4978127116a046428285870e0224cc1d388051f0636742a0893b0dee3ecc3f442ab855639c277bc3bd23612a9e77e8ef7127a24bc49b852702663a1c2b989310d9e0edc55390e712721304058893523a3069c2b48ec89def3bf449e89370a4e15cc8e88931077a46c449c80b1164a145425886611dee1bea8e8c9370ae6149c73886cf07661fa48738751096e130449c893501623b242b48917034e0d2c0f88119061d05e608e804f0a5a0d140a3c179028d42b6713845aa07b081c69f469b8d3640f27c7c76b25f53bf637f893e9d4f14bc7c790ad0d7d3a8608d91d0946703f45194e8b8ad21222155c755023a0aac7534e5d8d620b141984a19821e) (ReplayFast.packedGroup 6 0x17d43d48b29169e2cf433b85cf09ba0fbc3c7876f08011c3e3a586730c111c1e0168afe827b187423c863c80db09f4547402d805a01b42fe8ae5043a2d0a036c02d004e01bc5878b0b03fa04f403683191c420bf209ec13d04f62bd209ec21b04f629b2036cae904362992016c70f1616297c527806f161e1c3c3a5813d044a08a40108085168e2d3c5968b4305d247b43d48b29153a2cf40e980ef00da00b41f784dd0e0e1da42004a4f85ee297c1128b2c8f53158426885531efd1d2e0ec84d509a6189c2f185c28e1f17f4387822916851c3e52f806f161e134c26b81d90072005c03d8a9d004e09f45a5413d804e01bc58781d909a6135c557870f0bfa2ab41148a4f0072005c03d813c8e1f009c5578b0b149e08a455691ed027b09f4544402780de2c3c013870f02791c561028aee8e1f4094042866f04d104f67e3870f004e04f40378b0f010a07645968aff04d2180c7dc8303062607f2387c06f161e3f1c57f84778c064a52013c06f161e18b40ec84770e1e0ba417b87a9266a2ca45a78aab16862bfc1088fc70042076431684771686134c26884d700f627841bb8017056a00ac01a874b14be1dbc38a80d1004e015477f8b3c8f531c3c174806f161e15942b1839113c21c6c31681d909aa134c30185c303c64562387cb2d027b01bc587862d027a0904812823b000a2a742f6870e88ef135426985f70bba170a09ec477067201bc587862d03b21354269813d0c06170c0f185e71c123bcc8ac413d88ee01bc587862d03b21354269813d0b86078c2ee8b05122d04f657f87a90bee11dc0378b0f027a40947e3413d960a01bc58781d909a6135c12c8233002e3f1c01a80850ac213442a98b43168e297c09e80d11f2e3dfc59e47a980de1ea45874fc784ea2a72582c20d044e2c1223bc33900de2c3c0ec808508ee0c141348fb90c063f1c19c82fd00de2c3c1bf8aff04e62ce27e3c33900de2c3c0ec830508ee02141348fb90c061ea64f0871b953a1c3e13a8afe88ef0ce40378b0f0c5a076417e830522b20adc3d484770112093c572447789aa134c850408990ae245a037caab1f3e091403780211f8e2cfc5a380d50c3e11dc044871b0ce21c3c5a185c70c793f1e3378f9e9f73135426990589f6f06840e34aef84222bba7d8c26b15fd3e7e1388b4a9f2f11e40004f7f891e418a79bc6710bfa2a42781c0e1242d3c0628384fd08b53bfe21387228c2717341058612943717dc50d4ee386322bda309c5f30c25286e26a84d30bae286a76cc6ef23fd1c2e26984d700e21c2a753c4d109ae044a09ecaab027a297a749c4fd2425132e06684ca9ccf160c24744cb88e6132a126cd4b17ba09346894af3849e094c5794e5f9c064afc75e4e3583c60bfa714c00b002202da28fc0fd0a3d22b621a88ac9ac3163428384a50ad934d603d80b69957130c5d846f987c2398437c4c4b85a60b9c171831106d90b8e6b08d35185a0b8c6254a4394760fec5214aed800e003405b4781870e2bb2265ccab086a1db43c084ca9c0b1ac47144ded81ee044a5e0cbc11bd936de749902c9acf1a3c94347958b8e17bc31d87950c2534161d691cc99ef145c8944001803e000265dc39f1f3d213e2c3884e938b149c78141cf8af22712014c029039d050e2978142996701ec9a04cb18ae64cba1ffc02907fd32ae2e891b298ef0d0482d4c6d8ae6359a15ac2df0569318602492f0985703749284bff88d24b7a437c6d710dd000e36e8002966f158459b4b8f84ba458a237c08108dd2e1e14e829712652bee70685b11c6d298e08e91fc94434bdc7024a1f89aa47a2427cae7109d2716290910290ef14ac51041218242490a43ac4d315f521ce0498fb690df1ac47cb486d943e3b8a435c6f5093f3c0424f48698dae3dfa0e7c5d5222e073a431c2f503c9216e107820d2679216642c885b1b6e089c1128b8e90b721645c38cef0452341242cc85910b6083c1088ba490b721645cc82171a7d2166106821504262e8242bc85910ae462410682151991216642c933b0432088467b4859996a32cc1138cba90af0814105903c9063163c2b6850b035111760ec801100f61172403cb77035605fc11b4801826649323ffc7ff18da09c463047ff84ee09ac63b47fd938e1a3c4e247f581fa3e9239bc0930caa449c33a919901cd072e39b87ef24c1067e1e0900a8067067c41e81cb107237ac01941cb8e0620ac0e5819f006620f441c926f0fd21fd41ae88128ff31a9c17f47f5907a1e4c39485a5106a4d2475387fa876b0a5495a41cb833e149c019883d10564a5c952419f833e1c04415419f8dfe3bfc36a803310620fdc26988390a4e0ed40e583ad11c6067c0ba85430a9a15b47f090e70ff61fcc2c3886a833f20c40cf8032876b20e41d6881b06a642320cfc7e30ed63002019ceff0066202c008800b033e3a1c3ff8f4c833f067c381882a833f20c440583b50fea067c0c0886d10620fcc2dd85bf002a16d42d6866b1bea1a9c0898665195632c461584dd100221dc9688858833f060443681b9033e21cc3fc88070ffa0d1c76c47f98ff20054008800b25a2015a3fcc00b0ff2216c1d38e5f00ca298c43747ff837202ea3fac80b030221b41da858f237e146c29887f510e63b9c6d387ff10d2215c431839922fd21ce0dd882a8feb202c2c791bf0b42202c2c791bf0a62))) (q (q (ReplayFast.packedGroup 6 0x402435c86750cce214c0ea8e07224e0cf46da826501c648048de88e508ae44d408889ad266a3ee41cc855506423cec1a48c6505be0d3c269826f17f90d3e42a8351069e22ca42ac26f18350d2648c894506920d6c45b433d9082002435c86750cce214c703912703aa06dc0588cc920123d347dc88e501c62cb413291351e3248041cc8f71070e26b42aa8f3b0de6215419e8a2911c24b6c513433d86d6319426988cf067a0cea467cc3104ea2fea42ac36b10aa237c19d891890ab34e467e82751835214e0588cc904d2098443880e303b23d347dc88e48d7306dc35c80e303ca19d412a8669122e2c2c1ba88568d731ae47cb86750cd21d040ff81e50f4a330448b46b98162039a269c4d311791aa626091908357130445f4009908202c466490091dfe002428a8133095a15542b3856903562bac1cc83cb0e0204442d785c10d5207540ed86b905ce214c79e8854801302c46648eff1082069c2b48ec9001201a407548418162332480481b1024e4bf47bf81a7035a15a425685011dfe076c2d785c1119e075c0ea870101d626d40ad86710d52215c16e8840936b049c1f3816c919f15a44d68db51e32233c8778704919f19bc6608814867f26d42cb433b867e0d4419d88ce867f276c19f88d091bf0d0c1a788de91cb02c407391bd226649721a4c94f07ba1d8c75d89b51d2e166451584c114590cf61a48355067a23921a4ca1d069223827dcce09040212c246fc35b11bd3e5e4d684631dad3dfe05884af096215a49344eff8162005c8998fbd135928066728d4f049e2fd24ebca01122d275629a815b0875274e4eb89d309822752733ce6719b93bce33d86b49dd7059c8484ed98b564cc276bc00501353a6e01785f3222534be697827d182139b636a839499930fdc6644e679a52090c6a34e3398e6090c63d4e2187ea0fdc25580329c2f34e45f282531ae5384e15e8e169b930fd41fb8d1f006534fe316866a9a471b549424d1f89563476812909d095933b66688d21048634e266acced048633c2664c3f5095a00ca663d2d911893256007809a937b0edc4de4c8b9a9e2fd41228d3098cb34e461d82d71a6d2c462b3919f1f5529f658e8b11048a29f2126c24d18ca322c1228bf0991734b4632c253048e2f62627c27519d930e626892fe94ff004c08a415d82ba4b0c53f49bd878226f25e9c53517a530d611b8b77186701fc0d34c2f88c6467a5e9ce5b03da4d1216fcbd3186a348c16f8d1c97a72f4c61c82d71a3d2f4e17282d918652eee0f68ebc915f22bc45b40f981f2061a5a7c0f91c652d2e87486189687181c87488569673003404a4b2d82aa044211ecfed04792ca610f8cc6960b142c284833095ff035c0658bba95eb169c8134af385ee07b210ac4dd1299081e1038c4f18c9081e10a8c95040e317210ac20b042a3152577c04d117d2ba63038b0a95c3003404b4aaf8d8e475a059c0b31b912ab61c6910507252aae2c38ae090030f044d242cfa23204cc0d68801059e383254bc5851b752a3e0948c2e95132a2410f822519912a2669f821b19a929b61de92d494cb23fc48e89291d4a246a52fc17b1dd5293e29d8e7a940b0f0c1b381bd07d9280e32a9127012621cc13287231c46399a475c29d0746474a424c72914c603f40a14845853a0eac74d47b9822e37b417f47ad8476427411c81850ad91ea67a7912a8f2b1034580478f85e2480205dc07b01751dbe3b68bab180e032c640476d8eda033c06b8b608edb2dac0668c028ed332045b880d117991d2e3a58b9311a11d2e5c98a968b9b17341118bd28e4b161c24747158b062182387c5831fb91c1e3528ec48d73146c72188f88d2f159c2ab919a8cf30b8c91c82dc86f30de464546778caa024c247463b939a3f6a30ec607066d136e26d82dc8bdf149c34888eb2105136e0ab82e689a704044bb44918bb6176475e4401837a04ac90643fd9e2605aa1f7c5311c850ace736899483a723fc0da892883a314d472140ef80ea0952037c03f1dad01b600d8696805b0a94449402786ca05ba010c021004e01bc58781d909aa134c2838509005a189c03681d103a63884077860926860c120e9c4d509a23b6418141d19672009c13d8b4a827b135426883fc820b035470540ef89aa135c1bf831105a101b6339802d805a0084036808504d2245a036c24f004201bc5878af30482009c57a925f00d90086010824122c617d2010c02d00de2c3c48b8259168e01bc587802d122e09642a9813d004e0b4c2b181d105d20bdc3798aab169e2d2c5948b430cee03bc0e9861d0b9e008426885ef07de1a3c42287ad0e4a1d34561810505660fac99043ef9092384a0e8c02d122e078c09e83ef09a213540e843ef965a154c2b1806f161e00b448b82590de60bc436e8027027a02142b084d116962aac5a18b290f2a18ec35c81d3084e1ee4391876d09222cf420083ef08f2136c2198e130cf21bfc3808a0513ea0f5c87341d18d4e07422fac253168d0ff637786a683a32d0c59686b7169d04f6042855303a215843d48491005a009c2688ad104822d1c5558b4b167a174409e802108f21ee4501876d09ba0ff45a78427150617f413b8afe83a301bc7d08b0e805b009c0378b0f0a0e142401681d10e1e074438386730e290746383820515ca1c1c10681d1004e02145558b2d168e2d2c17482f70c3a) (ReplayFast.packedGroup 6 0x8d43038a4a933f08d411985c3002e1acc4cf4cfd8d4238d267dc3ab1d69333e05892fc87b70f6c7308c00998f07c458bcb17246633ba64ecc45066519263248c65891a123c202904098973e1c17e4c458a32181c9674c3387463ad232dd0d90a31138e7d684e28c93196c3244c318afe3f72614cc29193a13746534c1b982a3b2c6894bfb826246b25a6cc631906085c5b54aafa032025a545cdb513c230ca537cab5157609d45454a5fa58a0982524d20104c128e610f8cc491d715940d347d38ab2069a3a6ca65134d0ad684980b5002d07d60588f4c82f30a74297835f074604740bc83e111d649cc3ae87610e9e1e4c394830f2386344483e81f50b921d3415a45498cca12e42a4474da19a1d32319c6550ce91526871902c867f1b3c78f42b38312070c00141a98fa60cfc1598911168a25ac0d981a9131215ec364854912ba1c0c4ca852718ee25341b48a6f21ce1314260888f21a626022a4c33f056624440d9836708d30f1c1f642b38e020aca200c4690c650ace200888f132e0acc557895c856728e44cb833f0d8e29242a4894d0e061a441594a49932e0f045244a3992d6265c1dc87031471100619f8703132a265c0d4898919f610044c0896b0982464c3cb87991d2239e452f8eed12b9297e19f81bd035226242bd854926962532200c9970802297c4ae4401932e1b2419f81a9131215ec2008981077214ac38191e31329292619f81c114734b544ca49cfa22209824c7d2a901d523a6913927a867f1c0c19f47bd883619aa19fc701132e23144ca85290f7a263c19f8fd112b90cfe29481a9106a2534474833e931f273c4ca48e98f361e4c803899691cb07141f6483582663d341e286049067159c2b483908f9741f485790be8f7b1ef43e5870114711f4e38089968f971f2c3e947e3836e098a3e9c7bd0e0229223dec96b132a23e43de8a6f1e791ef646281a9131215ec3e989110f7a223c26291f68f7b06a44c4918f131e0edc8d8477d81fa430a37ec6fd093f1994052849e8397072c97d454986d24ba21cdcd7304a233420d4c70308e206a44ca4263878e3caa118c3e91a8506a64c4877d0f9625dc1d08b530fde1d940d48b4d111d06a63de89110f9625dc5a987ef0eca1f9c78481a9073604ac1d086cf06ee06c4131893b052a08c41ed81750672069c9aa809f016226042a4898e8f7b1ef447487cb12ee2d4c0bd8b51132e1fb439a87e71e1205ec1d086cf0fc608c44c78ff312750e6e3e5897707421b3c95888c48353257441988c50f9625dc1cd86cf1d1a1f9c3f68f090e6a3afc48881a9260a223a0d4c1270d9e25dc4ae839b06ee06c413183cb127606a40ba823090671f2c4bb86cf1cfd1f2e5fd8c45122230c441a88330e02265c3e589810aea306c4724c458e022a4c4cb4bfb98621c044cb86c90aea0ddc4ae8c451222149c63b894d06d206cc0938a6f21ce2fec44784bf098e263c4c090930a76374c0b6810900b12fee0d98833106a4d545c88bfa988b25743808ea5132d30c63808997118a0edc96d4c1b878e20cc41a88fa97f7263c81c898084c7024c0d88bfb01da056c32a912703623e941314bfb8caa049c893809303622fea5fec5570ace122a5fdcf1704c7098c07680e923322c364f0867484c71c8c1314a2d81a231e2473c3eb19351df64c488e712d628b44bb877d161a223c14e8bfb12220eac7ca92d507c2265c1a981e112992fee4bb888f07523e545a6d28d124d2c363be8b0d12222cb60d88e86961b28b44bb83a91f2a2bae7b289268efb28b44bb895d07464c143be4a4f9d22425a3bec3a3106620d44478527068e3b544888181024e06c474c92fd139a027c058898f180219942a490ed0fd2260430587930a76018422d84130a0e005c250811f08be2534593877d132d28b65a28701122237ac4cb4a2b8c82492a514c3a3055e149c93143df852a0f7a513d1271c0e21ca50ec72310e5274e2e1865b2481239e473896b118a274c4bb835f13b70eac84649d3918a14a43808997139e4a943cd87931e9a04cc1e190070c0a25324e7ccc7122123a6050888e91cf23a447349b5811e005a473c95d11ce44944cb48fb836e3f12473c8fb0b2223e447348f187d631ea473cfd111cd23a64c4870111d225dc4ae88cf868a233a474c8e711d223c42c385910ca236ec47c8689068e0e9c36648cf874e14a41ee88cf1cfd239644788e1898e47da46fc3bd2041233e2a09086919b01845274853868e4a0a19dc66d0675210628782548d730f1c7e2466d9c061652167ce87059d0dae1e080a7199d0cee72f92011e750b7e2bf886084030104283856d1ac243da009c01302ae0442004c2df001206dc42088530d720dac08882010cda38241a8922106762462100c0b1022206dc1b5900910ca2a042588201244219cc1a8833b139e274c4668345183e340c1458d7886770dac171833b188a496235cc84100120b7c0db86b890ab43cc12f891681e319a407846b9816204cc80486730cde44bc25784b10aaa14042898421083e07fc1ba86b906a244fc48c81170e0a312c329909a90a7210400482df036e02c4339866f0962108420f81ff123e0dd41a846b99e9a37f45864351a442215a1a7ccc916990b7e16f834983aa0764660826110290b7e16f80b1199219c45a6433d83b6075417342df801206dc42080b11992)) (q (ReplayFast.packedGroup 6 0x33ea909cf0b1189362e6c5835f02f249b44b04d8b908a23226c3c4b1095e14042aa85a29afb26145bc8980966b3bf400189008e7b15e434785211669173621c873d0b992e562138618850b35f46c582851a510b861708b948e33169c6c3431d863a1c628b1c5e304ba197a6c3c5b10cbd360612c916296bb04343e1424984922d72520c4b9098a29025c6c0dd171930866938c3709ba34c25cacd87175610dc6c04249972a09245be4bb9977230849095211848a2fb254fc12d153d2ee69088bb8a42730540648d469c57189c71587aaa4232f740678bec984303540638c2084730f0c11c424f95ca2c6c1278a7a9c571b543d64d71977a2fac26e8bf499e335c45cd8bdd01a6351a1ffc43507fd2e267158b8919e1483606f920ca3cf19ec8f34c259c12306e6128c1aa41b00fc0d0923c9a5f34bc6a48d3904562e6a66fccdf198a2e6c1118d48a3fb068490d519ba20e466c5cd4ad98b4e16a456c81fea3d3071c6514f8f848208ea57fcaff1f1d475e0718096a3a701d412b8094a39b013c5b7519ba336351a607c0690fcb00dc3f24281981e0a028d9c0e3194541d612080949d1722ac0288a3a9c8315647454e2b971246cc6624d839c0e1a8c831470d8aae1c32666c55920e930fe23e8e2a975b401472042cba2ea0b2a5d4c46323490b861708d8308722ea2170c433086a2eb216ac2d5199a0b5c61642d585aa0b8461f51cb83fa169c0f4433b8a620cea8dfc92b03e225828d9c20917353e3e7c78bdca337033460a416382c6054428c518b800a01a2387ce030e1e1c8a016c02d12f544d68c5829d053221fa6b8d1351ae1462e48f829b1111430e861897aa313090411c50058b1e4012627cfff035d30462ff866a981f313c608826b181d45fe2d3866a989f09bc627513581ae03445f6512f93c218b4711932aa20f441c5d580cf16c544a609a833294cb29944954e9597da362423c8d809ae32d7406a8baa95ff2bfc5ae80c716c534be6978bad044a35c2697c229044e2e8a612cd2f04e209bc6124cdf9d2a2df41148cde9d2b087410d8bac97133a5410d82051711445e62b82511945444e59b8ca2a21f109c206510781ae032c6105105818602da881c2570e8143de0d08c2aa1eb05840e640bb807e02ea877c47312f943b623989228e330c7c28c408b863e48ca012c02501aa11d438c808aa1a721fc459804f1241432e86988c4938702944ba48ed8756432a468c62f17a1225e43d88ed00a22342051c0a3112e02944e150e3a60224aa86cd3011319434e98088c8a19b3ccc46350cb876e258a051c889014625d2861c68f12ed38567118e14a15f18bc36d4dd18d8e37424e0c0e5138d26fe4df89c09f7f14e40938fbea14309046dd86f3257a330284bc11124e2488a848ce251945421e1278c56a02b0f1c80a4b15962a311283ec1b71d0d417e2d59318a0b304943e641ed9cb607b49934ee588c63b9443044a18782029c2505051811e1f34092812913693c360d981271e19386696381ac9ad71c0449f48e791ce35aa43bce1910ed239e1f388e683a314d40e8504d837a4ba2689c27f1a2507460e88ec49ad7323c1f48d6aa08b024c0744edb877e3b6a2a2c4d10a8922a6822889d00a622a2822c04f009a27ca820c46325dd40f61f58e86a0771d5485f4eff9bb63bfa81bc3c7036e0b3a518c3b7077a28c2813c3c507d940861e290149f931ac41628fc8a0174c343f44ed59daa1ec27f6c6650972029487a44a18cca12827f0cd39049e33427edc1350f612a5e3518a969fb30d1c3604fc78d6e1efa7dec27d1e713ee6030845a8853161c3288c6b0e8e10a27d6c6531b750f6e14a83da9f4b00cc0588cc89f1f2e6c0628c149f0f05fc0d74f7f8482090c84d8c569ef71adc6a44f79813a160c8224f71a12a09a2103c155040d3cf62c18f5e9e573b1c70141f38ca219d2091c1f302452a5e3298a968247048c1874f279f1e1bda78ccf2701d53c5e3f48c009bd30d1c6f492629e13119c8374effa19e0e4a776d04d2461287e1d59130907f12dc41f49a9877e26a22dfc5bf143d37fe0478dfe8997007c2654d9981be410a67bc50b19ed173600e85cc827b177c09e4cb385e2484259bc0e1196525de0d489768ab7156c59b413b8a5604ea4e7c35321951dce1d593048d8714443614605878618123a9c1d72665040608092ea8e57273c13446638d663b520e8c67f03a115166cc8096882f1d843f480319d1a15141d386fb06be0f8408e852f1eca30043318277061e1d4c3a7872b0ee61f1c6ab803123864acc21885c9082d05ce0c0857d0a62162c26882b702660f24824817311471b5c4514ed58a261ac481b4ecb86a63d6a30ec61910ad05ce0b986b30c393b260c2846706f5009e09580269d7f1a949554eb5857a3f7a752c10b19a53a5e16f84211c3539fe3288e6199724bba1fecfdf07f9100633382350801110e2c686b308852b5625f866515a9166633285989973119c8958403021632e21fec12703623a641fe41739bb605cc2e14e5f837e37d271ac38d220e0e4a6fec7a30eca33ea3eacddb0fa9166625b8599221d29a653480089a233dec7bc4599a0be16623e9c7d30b4527364e68d10943b449c7f38a1c9af315fc71c4d6186ca0f2a688c1bf024e3a648048033002d340e54f80089897312c17f4a4b856e3ab4196921f160a) (q (ReplayFast.packedGroup 6 0x31f262ec99912be35944634b738ad21564245825d09112db65b68b7316ce08a462e4f91923224a449191f912413c1e17a8f3a80af1c0402b499d933a24a2774c87f11fe428c4954ec58782240a684c8931aca2212409c1fd190d0b36980895080af1c0c02b410183fa07ec2d980070599015e0808057168a231c4cc89291aca40f44af405782020f14783836325be015c8df8961077a342202bc3eb02023c1c1b18057168a04c653688b880af3b9c28283c5223e0d8c7c881a91d8a015c22e918080af3b9c28a850b0a0a3ba41e2904900ae204c80240579dce04c488a8d6500ad39a62ba88b70a4e39a47c14f07968a40f41b84dc1922a2324855896090ef268c494415f82be0a34901415f82be2684513887691cf149c904410191ce0404494833913460d8c986410187d60ddc97a88e719b204041b18deb116224146b2d0bf077a1d443f48ffc99b3359448a410199b2289c473837107ce412419c85751bd622c4481880b121a149c36381010d22317c78381a9098212dc330890b121e41ec7ed83171065239e66c83691342289c6e083670672239a901c92b12323a2629390da9b830d9c4d1836706d20ce443bc877120624544859319121921de6e0895112c2261443b92d69b831b1c6e089410a4e480a6e0ce890fd21d446e053198982317a66cccd9125233641f5837725eb4bd4913d2d51255336666c922706c6268c66c922706c6149c3e593138dc21e5c74892611fa224123e5c96111261f2c46452278672489c986c8c7129e244c4cc852f2405495614d88f0a44f489c458890310ce2452913cdeb1acb4b644644cd986720da41b38cd911cf0a34473499d933a246a4f5caf713d533660af89a3922626644d18d64914f489c38f88a682bf149c66c815f245f24147e8891482bf149c76d879b0f261afc98e869102be258276dc5270b2e1b842a185411db62582762c2f505ee0ba47948ec4a2ab0044002800d1d052dce5b6821d04362dca6b2c95f22aa244a66cc9411206057c44142db99b20b6c6b251a5858a48ba506ca0d234a17b2902c2cd05b93cae1b4810f0a6a0adc86282fd0e0e07a2180c30524aa0c02741d04924091c46294811b0e223a0a278c2ef1e5613c292ac2ef2625200e1b0880294430f0c1b1832d856e0cb4510800b24a92886756823504660adc4518a4b05fa0bfc08686a51441292e756823316aa41240f1813514954c1e1b183c3056e20cc75690c50cee4c146fd91a6a60b122456d848aa5ff36d433a52fb84a6351a948c00700cd489e9138596a3a307149484d819b022c2c6dd82fb004d3e7638a84211f39331e14d8cc6a3270f24824463b824e06c431d4cb9a67e32e27b5c4c123252b560528ad4997339fc2c184031d8632e424592a726c23de26cfcd9f02d13b060ed8f6a941f06c450747cd81624742212c29b069631e20aec05b0a6a1f340b685b70b82109435a815c8fff1ffc7604d9f82da14ec03347f983b616bc0ea85c10ff1340e0d982628e2b134438a4a69a2720e32096cd030a2a04b45344d0381623a646814aad9b3e2ab2978c37306014bae893840314054a3e07081cc9ee3380c7b847af87921eba148c293052130966128280a4e316a40f1864f10e112d66fd84b4a30301c412f4a238aea288a899c53524e11abe2bf86ae9087119c4214cb987ee32e273fcae71cfd425666491329faf0d347eb5001a51e400219dc57d0675100636c84009f7314ec7dc4f978e064c52764cf9726452f4e77a8bd299ef144467b4e9b890a42526bdcd7b03bd267e0ec899e9d2f003c7644cd587ea3a5a632d18118c92d3e0068b4e8b3315cc2cc4cb7842e3a6a5c8c1b1172128766fa8a1c8a9302942a442b387aa0aca100c50d0401216e66a8cb687df15f41f741ef83de216a96fca9b03f604c4815486188c626b47ce8860a5a337148218fdca28f0d1c4974d05875a3412036d1471aae367403652cf8caa024c6664e19824e38647f5413b82762592923c1a91f231b1c9234f8b8a523f444aa4a3d897e28f2390c66b0ce9164e25d8f910e42164a7c3cb771f0e08da682c75d1f163412963c8c91e66245235cc1b70d714b0e0de8fb4a57f14747e852b5824e3cb2958c1d921721f0215ac1271fbe0ad2955c34b020e184402887cf0e8608b21eec35f07b94aa644a8674873b150c2a0839c93e306244f84f3d8d121a3c79e81a88277013c263813a835b02c46e385150359288e51186e0a52f1e146b350f18b4e43c294ad29521a6014445f5295826e013486952838d8e1b3c4b742a38ec20a8a938c155087549a67f68992a4bb23240bc8960867f0e8419f5257807636fa91ec57924791abe7ee866f0d5d44267ae92209ba304248da4b2f8142300a3eccb2f02c51d9e2c58a5d2462111c5a04139899e15e439e868f09c642f46e881390fb21f843c58767221149460cf89748f4f04dc3d3524d81ca232a8f7c90306822412641c951068225825b6cb6b1906088c629437d8d9e0df2516cb6d145a2f227edd1ef1fb5398e7319056a4430f54910432f8d220cba16fc2df1319101e2038ed4a497119c0488d78a4130efc9045243960649063378e2087b70eac1ed4b75995e322406b8b74a47b15ec4c444e38a421a3c2bc84e2a44721444a64ea19eba0d7c75089148e971e9c3a5522191920acc45850bd8af242f267dd27f0eba) (ReplayFast.packedGroup 6 0x1f6e29393128f97479479a479fa5aa1e7c1de89408f3f1b842f7879b11721c263c990068c0b47bc74442cf860a03dc17f40d981b224ac38180d90c0a0b3c4948709036622cc29492a50f361e4c2ba8f4b200e247441a89188e1303644948deb11fd181638180d912360ef41d745a5a40221c2144c2891125109608482b91bcd036638180d88513224443c88671105036614482cf00ae10940e283c70c0a169406c88c9009a0a6c1b08b991a760edc4b78f031e991696463829b25d90366167842500ae0a240e283c70aea4bdc06c860502662b542ba87090a524a943cd87931e960d843cf85a5104634544b48965035249c433187b08e133d2c45d40d9838a18147a68835013e28d429492a50f461c743cd87930f2e3a44026857505362b5438480d9098a40b480386611296251c3a389488c0b224c44888790aea1b847a5879b110e1e4c41a9007110510961449005059e06cc2128913101624542ba86e10a4e3d2c3cc879b120e373c3c9832d08d2240a212c2cf036610940958605107a266493f88e90f2e26348f08d9d0caa261473081a88c0b18141e090bb0fb5181602b83c31bd60f0414d80a11a76305c1ab8605129d11a61ab8efa884b21f44498deb11210cb602b83c3234a0cb415b8a4b189606a2144c703059e10940e283b308d21f2c85188b91fb614a495287971d22015c1e292df25aa0d84816828919dd1f2e21283b314da11a646485290f95109616781b31346149c751922e859f015c2128469059e0fb41e38ee9116511a6381842500ae11a44dc8ac100ae2a4c1b089a69527221c43e8893152622424dcc9b908492b0621282cf1192231c2ba89b911763e6c4588263146b22dc1ab8e689373015c97444258e0610944948425059e22cc495912512351ece48e892b123631dc48c44258f6610947ed895e884b0b3c02b84251a111ece02b82cf07660fb41cc83c525aa33621d7d22712510b3e38183af00ae1ecc1e38d03059d1d363a6896c91c30d5c86d47db92da4b544b747b38f661f6c453c9152176224a3edc7db216e244a3edc17b1526072c44847b3914e25b44838deb12dd1d364a183570fb50ebe38189b9114e015c1d7874d024e24a4495887f1236247463b857512324ad458481a9073247dc42884c701fa24846e98d9e875f26e44538057075e254c4af8905024e163c4b085750a4e2074442881f0f6638640b6839901fa47cc8fb885112b2131c0d48cb912ad1ece2ba853b11c2255a1d7c34b1372015c1d78915112646fc2c7829b255628d44c243af80ae229c4dc8ac106963df41d7839921ca0a6c0f88b170a6a3b6a1d7c3af0f653df643e91f911060ebc95a8edba60206a2560c34b110e241c14d81f10b1e4aac4b28a358a762c5a4dcc8a700ae06248fd49b786ae0d2c4a049a7853631e2453c05725d22d1402b870307da0e6475188a7134e4b544d248a780ae2d143818ea307da0e6445389b925aa26da453c057114e14d4268834b158228d2751c8771db61e5c74890b124c22582453c05725d2229c0d48b4500ae0fb41cc8703122a2674980834b1209229e5a280570e060fb41cc81a90a4221dc96a8571114d23de34788f71ff9355691282fe98fb15cc8084c5f85364aaa62ed25b0679015e381870100ad1b264598f3311fd015e62f8c7d06d20d8c1db83b300ae2324495896120763c6a1d9cc5d1251015e02b8c5f076635541db81b7067215d436490e3222a203c0d4852f22464bac49191b1098224947be89208d93317c364805718fa0d8c1d98d55076e06dc1b483391d4622e440e852f1f464c0430881a912ae4bac7ccc95923623df44ad4ea398fa0d8c62f83b31aaa06dc1f38ea29efb02c47a0d0950f993a8e3a993369b4b149c8658f1b1f464bac3f4861111821d4445f91b11efa230c08c87cc9aab31f41b1836918be015c5328d55119226644b090ab122935561b1836918ba0d8c2ba8d551aca3e6c4824d5586d237ac4584c7d98be0ecc19c8c7d06e235540db83c7231e3a8c6d28999129e231c4c886910a5e44026d2cda513260edc8d892cf13193696019905b10323f126aacc7d18be35544cc894f118e244c80390690f8d355696385751f823e6c4814c7d98be0ecc02b833906ce26846aa895f18fa25026aac367076e460419c8da5133235544a74da58a4e36947cc89849b4b149c3648c771e82251a63ed05b12c1317e02b891d18be0da41b18da498bf015c4b6805712de345402b894307660ce44d0896518be1304513896687671c0c63e8929076631f402b891b123a0d8c48c8fc10e0224aa1d9cc7d1252480c63e870100ae247449583b325b5480e3808c7d00ae445688a8369116547e6449889120b6221a88ad115230324744958919125231dc48d511586ce22ca81ec29b174131f63808c7ca00b003c0ea81d92452025c32a826098fb1c0c63e4da5917625bc6b289529aab0ecc6d284f721b5345645d886712850aae4b089510556232263ecc7d00ae345492a88908fb725bc3ed89429a2b0d8c19c8d1524aa0edc8024d15a4aa221a3d9c29b03e21eca63ec05718fa22444af8a3103e20a6c1f387b399e61ecc7048a9b1a2a35541438c1698fb0f9c63e903d06d20a6c684cd0910f140f685183bd2079428e14d8884a07b0ce414d900591263a244414c7d80ae31f47edc961216e254a63ec3bd07d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3be04e836301de405404e80ef00ae42d468185751e961b843cc8e791b9a1a243cd87290eea15d444388bb221618e44b385831d8604ea0afc3b1096a487a077c09d115e0f0c86282b716aa3ab41b186dd00ae3cac5ac84d107620bfc352815f260e124c36c8de10cbe03ba249cf6f0f5a189c12a415f87860d8c2c888e4813b015c04e815f12623f04496415f813a057c02b8deb1201057e02b8b4502bd027602b81e500ae02743028594813b027409fc05703c9027609f8e8707d6027206cc07b213a37842b6409d827e3f247a68b4520fa015c04e80d92086095206cc5750dba18d48a1910b1d861f8406c90fc8513015c84d413f851204fa1cdd11711e10a261f5805703ca0a22196c25317950a264788c5704a20d4209fc05703ca124c1968a3506c204fc0fcc39b1a7104fe974828909260cb451a836119da14a4952879b0e520f0c2ba86dd00ae19cc31381f90cbe177c66b813f151208a411191b8827f04fc3888fcf1205124e826828883f34bdc36e858303f233046ff8dc9026a39742498e43243e0e2c1c4909d1d25124e6f0909683f3160c97b84d10aea1b7431a86410cde388436484ff0a0a146c90f84931cba4a941618a2b0f3207e473c89b50dca43cc36287ac8d9346942c192f7228628ac3598c9c8c0b18d41a842898786015c144812b0c0a39740f2809c86a31b1c511409d80ae027436e825521e619cc8a18a01263a2ee457d83510d222462144c6dd0b2207141968289146a0d841508c788c0b0f0c0958e5d0dba160c97b86c915fa1812364cb1700ae1b24398c2551c9a3302364cafd0a6a04ac97b84d11456450c359844313d60cd470784851549181673091431d8513c617884f08b2b210466043b19bf61652196c8b310ce24620d5ce5b1775057e4968867116904b64988f9b120103662948525117d015e0d587010e0626640d5870300ae1b1c06c812d0fc6244c0af896d219a06ac381805701b204b43f189130d8e057c4b683b91e361f9c6e781bd13423ed44c18a030352359c4c5415f83561c0c06c815f025a1f8c4898839140a231c1e0811b23923cc43c285430659015e0d587030e020ecc0d583b119ca1c0c06c8057025a28c44af81b71ffa1fa43c99355256a291449443b183561c0c3808876835704b406c870100ae0ec40db826319ca05740d5896f0a4e3c6c3f487ed0ea23aec302898514063b344c6460592c24d5446490bf125506ae1d88ce501b2015c0db812d04c605742ba879f0d92280c0d585290d8e18147fe811d1aca1fa487387930e520d345318d9501fa051421c8920835722ec0d591f68d930ec467280d900ae06dc096826302ba3e943ed86c90e6206a43a6881d1f311d3636385290aea3ff46b287e921ce203c4918a63096e043449290711e811cc6398891b06c24c02398c6c70a5215d43a690e68d931e7c1d88ce501b206dc09682630e02057445c88bb11661b1c1a58da487631ecc06c87010d9225bc48a817b025a0ec48fa83b90fda26c475d88c9037a26847da89850352280c50484c113190ec63d987010d9224544b7812d00ae25841d888e70e622322364c0d90f6623e40de86c891f3015c3d992e90d92239e06c87010f6626843cec92b122a25843ce89848f671ecc457cd0925a91f6e06c809301da449c32a904504ca113c58647cb8a3a15d434786c711ee3ff458390e70fce373c26f843321dd1ece2ba812d0e06036402b87db140a0f0c15b8a211bb23ab441981a911f236743cc8dcf141a388419641ab835623023cfc12d01b206f47d98b088e9b3ff43f487930fce373c3478b0709be3f0c87646c999ca1c0466c460592ae256429391e288d3049c83c412d8e0604b438089991252253c1ab815f21b60edc1e0896d19ca244a0afc0d90a5e14ac46389a1130504b606c80570c0a40dc2348701025a3364364874d02be1e7a364c6c912391e7e3e588ae88d31c040968ce508d20ebc1e088fe88d31c046728cd90dc21e5c74884691206477445b44698dc21e6c3c9852708d11816380812d0c0a0aae155815d0f6626dc734852711c235944a046058e0204b4672879f19b1057e1db874c82bb0edc1de8952825b27bc0af80d9037a015c1f6839913421c0447381a90a6a18142c7812d024e3e9482e8e9902b9181648a8605120527be06c81bd00ae0fb41e18399144e268438092830dee1fb475d89ef12a2251c7b5894893df4a0c4f7892b0f9624724f7c52706ae23847d186111309239e06c81bd00ae0fb41cc8a2713421c047c888e712a2251c74f894891cf14744708695130a31b44c6415f83121c040af8c83136e2464473891a934b23544f78f33134934261e083b7120d25a64b488ae99cb036402b902099731bbc9934185830a08cc73649b1823626c479846cb8d9622c264ed13f227204bc1984c7786820d5c48d49eb8b064c9a424c9eb10ad0ae626b812f05723272398c52710921cc43cd8ed31b3522be48188af129d30b605080a5121d305e007809724512c5e7039201264d2b060958e5d056e3ab408f8cfd133d036638080d8952714bc1ac90da948b0d2c083930114890aae155896e9497385411f49b9985a336c26e8ce485930b7416482e2934f22dc1a6894093471c8c244825d20dd25a64a083bf120523a66ed8e1b002e0e441638efe90e3042c07d483587ea0fdc0198e290959) (ReplayFast.packedGroup 6 0x29649c8881014a19940c6893d097e1274141418d9102063445a8665014a3bf4363819f097a23640da81c1120224cc1d6906b03771dac801419f9dfa1b1c440818d116a06ec46c81b512020dac27c819e8377220433280a510d50636052866507c624f40c6890107b221ac46c81bb12662e1c1d5835f0df10f8e25f8529093a38021ecc5410d8e3bf456a893c831b19940c6811b127a067c3638efc828712fc56a85410a7e40ca0a0c1b10c7606947e240c5927a22040628141039a3bd449f85750dc21e6473c814307b21a2475587af12610f661b2810f0a6a0c020a1c93d018a22040a081cd1dea24fc37087971d2224cc6a0892e828306cc09d8659116a24bc49b8cb1122d031649e8527110224b4062893724f61e6c3c98729028206cc09d88b5125e050c2f790d1210603f449f8eb91269050649e8881018a24dc93d87a30eca24b449983d9028224cc49b85730a4e0f8c853893e87c70f240c0858f09a2161430443d9925a24cc1a9892f170e0f62062c92d110224f42c18659126607340f680c5028349dc49840c5910219644998353102a205c062892f1e9a3a9404f914d12722e1c25f851b07c503160c085271102163c26885ef127e1b5459387151ef2117c49c84bf0b361e5c3cd87790f26420c34484ef1d86055c0aa893517aa2eac06281408cb306cc09d88b5125e434472c89348c131b5484f45b5927616d43048df503722202304c609166a2842304c901142224ec2da8881037e22d449d8efd0c0f49bc0bb87e90d121ca45198e3a8b6b16d44808607142206d446c852b084e15f477e8531142a24dc21d857b021e429c4964607916a3bf4381893306be49b2302d00b1a8116d65088efd24de0eb43f78765251a245a28dc75d0ec61de475d889a8a1b06a44994423848e34ac69886b71a410ffe223844d0a310cd62c286588663011418e426d83b2433a11ec08f08ce1c92044c6b30b6616c409585351dea13441988bd304da0ffc19a83330a1a3f8c87485190112108c28d837f0479146e2db85b50a6a161426890f319823a6c99384ed0dda042c777450d8d6604ac268853507fe0ccc19a899b122e12ce5528a7513f60dfc72443ff8d66181c58a89fc84db04ac29a84d106ce09b43038319062615742af839113b909b61988bd30a6a134409584430b6e16d42d985b10b0a0ffc259850d0a363aa4136815b089e13b228dc5b10b6616d42db853509a204ac221833117a60ffc4eb84b28a1b2f4c2c2850d122e2a9474d8cb88a1b1614754865113a912ce2c58a75122e3aa413681611e5e24d449e893909762b3a1ffc3ff09a214d409590e90d661464300867487ff0cc4268853502563f8c87486b30a32108c3778bd30b4e161426884ef264e042c0ad840d0f4a245c1ff84851c5621521ffc5b70b6a09544da873086631acc2db85b50b66169c09585351dea16142688653066236ec27793270de6042c91c855d268e3f8c3038423081a0ccc907924504d10cc6329853509a204ac22185a71dea12cc2868331252609a428d83130c0a27fc754860908b60ffa304c53509a204ac22185b70b6a16cc2d885a71e5e0ffa302c51b062609a452480750a1a14d4268812b08861acc2db85b50b6616c436486091e5e169475286048d9309a403a850d0a6a134409584430b6e16d46da8ea5002e1b2402f80468a3709a452480750abe14342c7853509a204ac22185b70b6a146c43880170d9218547dc805f22e51b262db85b5002e09a428685a70c0a19c413683ff008e058455b8abd04ea2a321ffc58f048213644ff83ff017918162db85b5002e163c12085a709b218144ff80bd1d520ffe06f8093081a2b3c5658ab307fe2942302c50d008e0584529451b80ae16c456385a4866312cc2c7865300ae1acc2da85b30b4e04ac77a851b06620f3c5248ea5133d146e259855d0ca616d42d885a71dea146c19085a522aa45da28dc6b302560cd425980570ca63bd439f8a488967134429a812b0d66146421186530b6e16d42d884b304d2098403a80171d4a461a259cef50b0a2c5a249c493018e033c5f34493983e03545db439b9232253c4a48945128e15cc26092f286ab0f0448442a19a0a4a6209dc09d02761c0449588f100ae0a4c49f415f936638c209dc70101de027409d81a90ae23d2c4b7413b81de02744b7813b02be0a84077809d12de405496342a181de02744b7813b02be2324495889300ae24fc15092ec82bf027441e883b0a6a4b0c78688a68277015c49f8951125607740f2835719a104b61f5839a81df1c0404e80ef20fa336450280ef80ae164407790b5025a47441e18363056e2c148628b551bb23ab45ac8ef5025606a4303851d0ae236743cc8dcf1b02312a096c0ef00ae42d42c891d100ae03bc85a809d07863ab41b18dd924360adc7a38a67106612cc79581a91126264c2b88ad481df1c0404e89511126015c49f892b03ba0a8407788c906aa04b404e80ef1d0e3362077c057013a24fc449892b054225440ee836701de015c1ab812d83ca46e2077c057127e254449581dd03ca0d5c62a409da48e02741b180ef027640540af80570aea04b20afc0ef00ae245c04e813b06c6405496183c3056e43140af82fd01fa240440188b4827703bc04e857500ae04ec85a8f4b126104ee077809d0aea015c2c8812d06c6015c1e18f2b11c9)) (q (ReplayFast.packedGroup 6 0x246c1df80a483f717b433a407784760d9c09587030e0206f402b842507a608841f692c303f616240f485dd0c96169c2f1923b049a3b5c04d81ff00e601dc5268e930ada39ac2848a54884b281411d43d3801608ec1b38701037a015c11083ed258607ec3fc81e90bba192c2d385a90b56178c12684250cea26d4764866a847706f402b823b16120da40fd81e90bba169c2d485e30a1a002c0ea83d317221c82286c00b037a08ec584836903f6075408f805703d217748e588591e26018402d85e30bce37ec50c87030a1a01d49168c248a1b29343808057049a1234019909d0b121e0438d8b1a847706f411d813f0a1a015c025826121e6216c339866f22f61e94108820b00c248b42a6450d80ae07940de80570096165428645ad81d60f942e987190ce91656110805700961654339812c8b2b1d044064221837a015c0f282208a9b32fc60582871995146e02b8595009508ee54d8af701d508861f681fb837a015c025851b03f60f0c287826119da19cc8bd8221044e33120fdc1bd0a3608ec03081fb0b5e16dc0eb861c847706f428d854d04c201d402b823b0c6218b40de80eb0cea2ddc8db8b4520f6374c060454d8ce643fc42b451b80ae012c879850d84aa189c42f41fb80c2016c38080570a1a00340fd8261047618b47c241fb8ce607ec42b450d8016016c78989b500ea098433987190406215a285c24b04d208ea1fac2d305c60b7407b83f50221117e02b91a287eb0fd417143f780161444285803d1c3637c400b43f582963b820d1d11f1062068c6d340ef851a03bc40043f380ae143a150c6530095004e009806d104d004e009881905420e5e2ba8527214d0a8641d82a11032004c404835303b2076c93b88210daa06041cb839921190a8640c82a100250f8e1a991c480270f8c41b86ff07e6004c6fa8a7e87e7317440c43e390320f8c0ed81d524b60b721f1c81903aa076c16e81d503b21bbc130433d83b2075491490f3009509861308cc1009501b60ec81d500ae012c8798cc10b5e16f4380865f090a20642e09143067a3ea44f58a7e80b3155c89040338016076485c40159c7a48e434286f2802304741a6806c8017005437f8e211072198429380110ae6165c3cb8e910016153437a400b802a1bfc41c8527002215cc00585970f2e02fc664809f1db9002e0058fa51015004600a8ae7105d002e019800b002a16ec008823f1d6620d2019d2410022005457380970499005600a870507c6016400a800b006616341f983f707ea00442988a5d160215f49a48df51eae0bcc17d84ad1c42070c0cc81a10cde21d439590d687c720f41f18cc9013e38843308fa50016202c81683ad0fda1cd496a905710724d243fd43e3802a20aa02cd2430e0a005602c801500ae16ec2d6865f22ce20e400583f326b60f8a02cc00b00660fcc2c18058802b04ec02b85bb0b5a207c22f80150cbe143200ac00b07e60fdc00a445f801600cc1fa801122ce025457e8dc70ff642ac4054059a48236e200ac5830915002e920845f160616b40198e210cc219c47e5851b002a0044005882d105e0164291d02d0f0e359a22fc8390a46117c4158e451079148e41c851b027606a495f881e8a37117c41e450d80ae00cc1fb83f51a3e093222fc6ff08be0054008800b00b2202c41c87011056285c3308e2088bf1c0422f86ff1071117e00a8011001601642b88527105600cc6ce92c10f361e8c41187930eca3c4440d81e1103e0d1c1d3880507c21fec667829d0fe50f8e2dd80110476092a126c24d04cb099402543dd9ef634e212dc25b1ce90f6637786aa84cf38946518c731efe31ea125c2670496012a1dcc4650c4a12221bec3c1075626ea0e0c51d0ae220142cb418d87720df478d40c59ec61bea025c04b12660eac062404b818a012c0c68901036e2a9c1de80c4831b0f04062c0c50e0624f4380818c818b24cc062893d1dfa16d40e0930086d70d7c980419f868a36c2062c5911266012c0cf893125aa24fc062890113e220548468353125a3bd408f893b1b3a285c3cb86610cca3ce449c8283813e0d3a062cf95009603141ee88b483e715cc7c1419f9266067c0e0c35d122d067e0cf92af127d067e2938817102a0abc78d9011138a1afc3f5856f0a7e15cc2b8860b0d121dec49b893b0ca207cc76186f30cc224d434b8499162224e20c6d2d5127d03160d887c8814b15d48f8404b9102067c49e80a5125e04ec499804b0392031449d8dfd1b390296025819f127a149c44080a51202072475880bf0f2e4a946b540a5833e24f402580c5127636743d18765110230cc0c6404b833e24f429380a5092a22040e089370ae613148a787970f363a443c98729050624cc09d892f1ce242c44988901168a3b9c45a811921a242646d18d951aae172402583bd0be2405a141c19f127a22040e08937098a149c8a78797257624c4141927f12010a0e0cf893d11023a1c3b9892e8383067c49e888103820a0c49a84c7193d0a0e0cf83d5014a1c142c3865125a107060cf893d014a24cc09d892f038224d43a390a9127e19bc82083bd0a1a4c041a589168383067c49e89331102131c6b58933027624bc29391490f361e4c0838916833f28440cf893107423bf478585b4833f067c4808efd0b6a14842bc90a7125a0eac3d791472601067e67d8880831b24cc0d980c50a45) (ReplayFast.packedGroup 6 0x90439848f9982e012a478cd55009523a671c804a8d931b2402548e796e6012a472c9a300952366802804a91ab43ec02546b98d72012a34bc697009519de33b804a896b090425a468b8d16012a02bc057009522e67b8804a8e33090438c48b58482408a457d2cf0095229e12093249137492c0254477848211da440c24115b121de1208e7490eb09045c2487384824c8a438c2411c5508e612082389087090442141ed848207b2200c401009521ae822804a8c6718cc02548679f5a012a431ca970095187630e804a8e571cac02545f38be6012a430ccfd0095217e50e804a8e9309043a4485d9af2012a42aca5f00951e261208788909b090476748418482325241eca27009520e61208ed6906b090468e482f8482347a416c2411edd20ae1209150904709049ad47ad84821eb2410c2411869207e7f9804a903b090459c481b84822d3a403c241100d20661208df88a1f090428748178482366240ac24110c51cde39b804a8b6f16dc025480da6c2012a405c24124bd2026893804a9007090472d480184824af23fdc24125091fe64d5804a8fe7090484e47e390e6012a3f0c24121ad1eae12087aa8a13142402547db84822b423eac24122b11f2e12090248f9309046fb47c18482410a3d9c24121351ebe1208b768f5309045ab479fa1f2012a3c6c2411da11de61208e368e8309043a0476b848237ea3acc2411fd11d561208de0851b0a34025425d84ba012a0f3c24103cd095e12b804a84b309640254235846a012a048c091009507a612081e883cb09040f24237848208da321c6430095195632a804a8cbf090432f409b8482026a134c2690095193e327804a83c7078c025425f84be012a046c08d009508ce119804a8ea72aac025465d8cba012a3a6c1331fc5024e049804a8e7f11c4052409580e6025239ec35d238d1c6e9918095084a01d41c94715a5ca005a388cb0f1636090c57246f991aa0d344f146f59ae61adc6c746ed991646bc6b88245186e137469343dd87ba3752372d1af1ae2094c6248d8509ba364a1d9c057035a012a136cd8919ba09446a3418d82f606320d6cca318ae094463d41318c5a0882052c1bd014a1c0c03688c7026206b4489892906c2046c7278983109a1cf40d441ad835a1c0c03681b704c60eca005c00b04d9192600586488d97002c56046c9801623a2361c00b1f391ae6005920e8d2f002c4e9468d80164532345c00b1d05198e00592b08cb3002c43042b580160ad2203c00b080d194e0058bac8c97002c89446478016313a31fc00b1da918ee00587d48c6f002c331461d80163c62304c00b1d2d05ce00581728be7002c4cf45ef801626d22e1c00b1455170600587a88b77002c70245b7801638722dac00b0c7d16be00590708b2b002c93c458980163ffa2a6c00b0d85110600584408a1b002c79743bb80160eea1bdc00b06f5138600584e0885f002c2174509801646f209ac00b026911a60059046885b002c8ca44258016386a1fec00b1f890fc60058faa87a7002c78943bf80163d3a1b3c00b1ea10d060058b20865f002c6ed430d80161f02155c00b1bb90a3600586468443002c2e140178016005a0d6c1ad0e062664381806d118e253c1de8a92835b1c0c03688c7129e002c09880130e06257c0d686b9122506b61e08a9282631c0c4cc40a5844201b409d80a502620f1415541318016004c47d40a5801604ec11081b7037a04c4052881d1f8902960058221036e06f409883ed067204ec3a981ad0a4e0a341de80a5260206a447e8fc5101e4cdc824885c86033ff43aa8fd6851b015c025892b237e0ef41498cf2826304c409d8399078a4a0c37b87e90ea20a344b091bf1fad0a360058399078a4a0c37b87e71cf204c409d81b700ae012c2ba828d103a254c3ac90bd1d561b940ba81a90d1218d42c18ec31bfe255c7ff9039034e02c44ad428d8732149c05285750dee1fa43a887930fce39e408e834d061a368c6ca8fd7217e1a3434585f300ae012c3728637051a13ec1f8842d0f190a361f38b2a826301b4464806d027604c211dc00b0b0613447b3422180da088409d86ca8443088496c8a6d02762412110c06d03a304ec6e041bd931a06f4381898a837b06f409d89591aca248a0dec06d118105069808984813b15e493540778276253a036c0770e0601b40d48301028224a404e873d12320d0448d414180da0c040d48579044206f458483991e7a39ba036c14103b607540368369021e0bf20a0c00b04421c0c3808077037a015c025823b20a2023c1b4836703ca07447f280eb136a0504094804114ca0a3419783e715590cbe29a84d10abe146491b89eb090a33041c2916483a3002c1b383690442160c381870100ee056c0a98f1303a221c47ef818314c908ee00582210b0614d426887030e0201dc0de8057009603b411d836906ce056c0f28ec703a248dc953908907fa29947728aa51dd508ee0de80ed00b603a402b804b04762f04005807b20b200ca180c70100ee24aa110c2210e0601dc0de80571f0206a41808b091f210c061108701035206f402b8f810e0601dc1cc892b0f9624a211dc53500ae079408783010d4a07a2110c7030e0201dc11083690672015c025892b1252248c48c85750c72149c197422180161c0c3808077037a015c4078f81125624a44918469124204ec47f84c10a4a))) (q (q (ReplayFast.packedGroup 6 0x467c25585b70a26151c1e9811f058e1aac3434677837e1e7c1d5809f0cee1c9c1ae82c28e4f432c1f08e63136919de3cf83ab0bb70a64161c8b306be0b0a2dfc0c5031e1e7c15a83ab013e14e42d0854787aa03b442880491b6626d21c3c2df018a063c1c3842f9c0601ec3a48254870f0b7c06288b882eb193c8cf84e10b6e05d434e838714221d7c4c2872711910e1e45b89030e4e251a16fc18f015e031403d82b507aa076429b8bff1f1e2f4416f80e11bea37942aa907b0ce219bc6d790630a150b7e5ff853723aa49942ed850d0c2a1b242df83d0856719c43a340c5831e0ad41d5807b013e0f5411782b308c60b7c94e8661226a031414742df81be024c3e5901c8567063c15a807b012e037c6fa86ff015e34cc61583ab00660acc29c812502d643240b888470d560ce486a82cd859a2532159c3d50fad063e0c786ff05660a543f98dbd130a0ad448a84af095a1d041d587c900fe1f54283842f11263d0c33b838705bd10be07481bf1e462322159c18f0fe612bc1d586610d8e0a5478f418f885e1bfc15a82b308320f540c78915131a261433b8893262a4ada0c7c42f056a0eac15984190842104c37f81d91ffa1f9c3f487ed1b9e1cd44228a111d96063c4db88bb118222fc45b82331ace23141df9230831f046c2978547031d211615a83ab0566145428088451bea147c0018910908b0eac7fe87ef0eca06fc7b2884510fd285e08792308cef0a7450b442f856a0eac15984190842141c28086ff07aa0764432857f08c63b7c33b889b10ba4c1431681c3047e474c35c8cd5084a10bc08f838b20e646d426d80fd2446254250bc0a1098630623cec2b11eaa1e72159c2b50dfe3a8415a84ad0aaa12c433082b30756168c11786fb0fde1d947b288ff11a71bec3f787651eca1fac3a2900d11a5278e45b81bf1105234e45981bf10fd0ace2d085390dfe0ad41ea82b30faf1f5c428c0e511611f5e1ea80e513690ace91089b50fae0acc44947d7853a2cba3c5cc81190a11cc63f454f9162232445f88c511824c2c94b42c3a1c6249a15ac6ff20120ad41618539036a049c50a87d30b4637d484985550ab23fac1cc854f151637bc83d89e30816147c44789891302130c74a454f873202d40da85390a9e2624898894d023e00ca2a7c1270a3f4c043eb885085870ad480483d5058621e41af83ab26a61fbc3b2913507c10b0e15a88d324d90ad68048893053a0eac15a88c906be14bc1f09273238e1d74344896f02f23a440c0896126a20f243628391056e0b0c4a891410d2a265a15ad0091126153c05a829d0b16076429c81b5142a37d42d1898d132e15542ac919f1fd6147c7dd837f040625841a3810320f60ad4338892b198e056c5a64103836a37d44c689850816040c26191bf1a1d147e1d583d512de2f441e58b5307c62ffc3f38951130a373c28f8e6a8a9f153c4648539036a049c3e9454f853a0d7c8e3896f02f23d344b0418b8a561b1c2bd84cf1ace1e14748854f0f16062c7fe4a11936a22c24facbaf173609445be49f393e6130c4fa4a0988c619342704a0598f6421c5e54a038c4e175c32f49ff838627f634e930e93df2da45b5820516cd278e29c8edf012d277e0ec8e231b6a08fc25784ab242a486402083bf14b91f8603d87e10f5d277632e848c93af01c401f801693a710941ca49bb8fe615b22fbca5b14b215b2098c5f7026126de792835d116526d61af8f5b122926ce7cb8e5f0dfe23fc488891506ba0eac98049b1856e0d9417e49ab9016039a4d1c5d916952686032899f806a495a27ac0bf0f2e1ccc3bd920b09ea3fba4b3c6850db5254e2138068927f05540e6433782660f2419b474d8b1e1d3249ec219174124e61508938915b115c6ae8bdf1ab622b45d0493b9312223c26284b9148d24de45e897b1f1625e2343c64f0b6e0cbc343437d876e0df2189c3130201088e54489370446330a49cc67b228500a610d802882af055c0e3493784522a221cfcc81179a031c603439d82f60e7c778875d073a3aba49ac0fb002d0f7e1d583de926336744a6492f827625a2435cd7f1a4a091c6a1427f9aa233d413f8d168e6f354c67c827f1a311c962c481a68c073ad47fc83ca8bdf16c4232846885f733fc60e82751a7508f617d85ef047a21ac0dc8930847b17bc32a80930e1a0bec073880903aa163c2c3823d0e4a16242b084651c0e3d1437987370e4616542ff83fe8bdf17bc32885870ed607a402c91d88bdf0bec0ea8603036e2a7c07480eb0bde0bec0d3876b12663902301c2fb125e24dc3018b0b126a03aa49bc2fb125e24dc3ea8280926f075417d8935153e03a40758b250bdf00dc2f7493583721c12497c93303d2177433a42fb85f6161c2bf8471125d24c602b870485f724c4499893500ae19dc40480930ace1194703824d17a2384c75a81a105f6217c4ef4935926224cc0be84d70162163c3b581e90772169c2ee87209267178c0f486549263075405680a9002d24be0528704925b0bd41748fde8b97172c21b8cb6922f28dc32f48f59ce623d2482c7971f05090629386cc812b090404a471b84821c6a480c24115e523f61208d228b5b09042d641858482417a025c1850095036612080d891f709047c34335866a012a1d8c241076116962d2804a8017002c02546498c92012a365c6cb009506ae12081aa8e63) (ReplayFast.packedGroup 6 0x17541c790d3086a2bba014c05706ea21b40c787e30dfe11c421381cb14ba412c0318cd11a7235b40148ba28397015c1ba886d022e1aac1718d751ada0854621418f8afe381c0f28655091236e496284650cea45fc0f541419152225a08cc38b215d03165728b4704a22c6a059c07520e9027637f809d0d56026401e8703238202cc28085050a72168481a9093047e3a1c08c40b3807a1c0c444809d23821aac04c8141036a045c062809d0d5600f438191c11112050404c81b5022e02cc2c591d3128a134c17182e71562313461e836f062a035c28c8fd316ca10840324141807a027438191c10d56329a059c03d0e06222404e91c10d56026428b80b30afe167c8498097179e32bc06a8c888233400464c40b3807a1c0c444809d23821aac04c81d90b4606d408b80b323a603164a284d3189a2efc06a8c3c816702cc31b836f05c62512059c5a70b561ad44a282e3062e0b9a04ec0990b160764268857d0a621bfc6fa81b5013a031481a80b3023204cc28c86370d6228dc1f790291f1e1cac8f385e91601046601e86ff01321c0c0598889018a40d4298809d222237d40da84d10b1640041b7913b019202d48b48bd1033a06840858519072219a46ef410b895612c40d088328167031481a8099013a44440ec80b300f602d45e883bf1d6a1a32059c4b10cd244bc7a6809d1bea06d42be87030dfe134401e858b03b202cc41a912f021606040f18373065e2cec08c874b0191046645588a5113a359443d40c989262f6c60980c91a7902ce6fa853109a2162c25880b3033a146477980b50881042e41a866f04d10316298857d013202746fa81b50e0600f40ec85150a26108420c841f018a159c31884a508d6388c8158f4d06fe080c08583bf1b421c1c110410b9dda0dbc4a2897106760b745418119123d031620f84210a2a14c42be80991bea13442c581d9018a042c0c087810ada06bc19784a9146e124433a41198c2245f2085c23f1b6a18bc8b684ae818b10642108515013202746fa81b50afa14c4268858b03b2003403d843b0cc60d3c81487810cde1f54336872a813b37d40ec8463233a467c04e86c30c5e0cbc8c4889b047d0276231919f03b236fc81a882f00f602d45e881a10d91026601e858b0132118c8cf8703018a13442988df5233a070c0a0810b000a267c2108ba9013a4a746da86af0a32002c33891d30cf61a0c3d2930f09b62742085c463028246748cf81d91a6a12bc316866f044230c403a80171b6a042c0c18386818b0264231857f260a0fe437f803d12f624244448977218649fc2bc852113c9026601e809912ee00f438186ff018a07644bd890911120d5436380a10efe3a3c08c84f712aa062c4a288e1123d062e8e7857d0a72043c383863f142d05d608788a30e0e002a04cc7030dfe00f44bd80c50a721c0c04c803d11122424363868f09b248f4290927f03961dfc3c2854b09f2137c4b9818b07f236bc4b841418a2a04a469a84ac826300d401940c5807a1c0c0e186ff0132222409881c31bea25dc444807b2436025c92791d508160314347876916ea27cc35587a505ee2162098d11101b30e7c06c8bb501aa300a06cc0cf1f1902763f987c92539026638186ff01320274339872a818b28ec51f8a43115627e47458caa813b280c39840998fb602740ec80990ce202de5409291069d026604c803d15fe222204ec07b016e010481a8bd115da493c2ee80990dfe00f42c581d9258a027445c833b1db204c4005932d0bf22bd42b086530a7216844bb81131851027629b850d235627fc6fa403d8b1607641ea82b5031e01ec0ba80d9016e493c020803d206a3e3c04e80c5028219c4395932d0ac208bc29b8de524ca111428684592356070c33d930e845f063c0ba80d900f60ad406283d50ce24cb42b0809d016e010481a8f8f0e5617745e8803d0dfe0eac04f858b1db2002c874833b226a14e491082c306b61c9a0a0c0c5031e0ad403d817501b21554338929c818b063c03d82b502ea036492791d5013a02dc02090351f1e1bfc062822f0e5622e433a866107560f5419d9135115a0a3c3088140851f0eac49588ff058604dc4698002828326041ae8140813b063c03d82b502ea036405b8041206a3e3c90d86ff249e0eac31a82590c9e19cc8ea87a5013a24ac49187950af61a24583409d8f4a24ac04e892682eb03140c7807b0afe118c42e87491fb9036606282b50756063c04f86ff01b206fc2df40d9856a063c04f83ab018a0b7c147817501b20ca42d086ff0ce609a42ee807b0b16076430c8fd5058616bc20f829909ae146409a879c870f0b1c07d43298dfe151a06cc7f3105e141c0c787af015e031415a83ab013e162c0ec86ff0b7e167c21280d8851f05d416f80c5031e19cc147842f10460952147c33b04d105d616f818f015e031403d81d9070e0a3c2be85310dfe37d42768e5f160203841df89df243205d428586750bce129c21284e082eb063c03d857d0dfe48647c79089056a0eac1ea81d904b2193c0ba914512720cbc2b484a510662b7c6f183290f4a24ac7658918851f063c03d828f0f961d2433a428f85be031415a83ab031e027c11785b704b219d433086ff0b7e06fc2a789b520ae1ccc3a285db051d16fe4d985468b6f031415a83ab031e01ec04f81d90f3e235413485bf0cee03b42d185550cde)) (q (ReplayFast.packedGroup 6 0x1bfc035804f026e15fc449910906be14bc1d590db2602220c44785311e4a18140b9406b809e1bfc42f81b91d41013e37f8703009e028c0ee806b10be23240dc8a1103db0eb493787ef0eca3d94459406b80d60776381804f00521bfc8d08a1510fa224c1d686c71d020d7443f40a38e06013c01486ff0146468450a887d076a224a051c703009e1bfc03588c9014606e49af8edf242614141cc83a11b4e22ea051c8c9076a22c2035c02910f1013e01488bd23422222014c0a30e06285403588bd00d600a47f380a30e0628544b88fe70186013c64f8b6f097a26844ba406b80523b7c28286ff014628540f681dd00d60eac64d41dd91924a8c4b7406b87321bfc0518a15005237d476f850503da01ac0ee8fe71bea030c6be904f239a26da0f6c3771b4e0f246c5406b814600a47f3806a83bb25ac1b588ba827321cc1864029805204e4051806b942a030c03581dd220e2e6a0c8c74921e500a609c8bb9005219bc09c8adb183500a601480c30afe0644244876b0e61070e5878b1b048e2d1a0c8c4670fe60642014c6ff01461c0c50a80291136195429b8139018615fc2c588d9038618cc30a86170402066c1098f4d06e61d2c0f680c90c760afc155825711e20bf434e916f00c644d4066cc131732033469e42138b161bfc2bf80a30e06285409c85370caa226c01480c311b2070c31986150402185c2c483cb042620342e0922b08ca16ea109c58b0afe285429b82010796066c109831b062208bc11f862f0c62485410a856d04ae3a9c181422f84c22a4449687b7002d084e2c5857f142a14dc10083cb0b12084c11783230d6219243538de70f72095c140422f8b120ae4199801702260aec3db8a070c92095c548421383fe0cac190841d22de146426a8de6840316243238da9061a15942b487b709124bbc227811317f607f419883270d62379a0e1c0c30146236444d87030b1204e429b8671038640ac6d4830d1b6a42b401c8280838716246e28537142a030c2bf858b0336070c00b8e27215a00e4100866b0c5a0a02100c58b0bfe14640f68f4d1b6a0a020f6c3730e962a620e1c00709ae018c31587bd08b504e60518703142a3c0c09c81dd1736030c89a41398b42030c051813911b21c0c50a8f0303da00a40d081990afe162c0e182130402115423e856d11da44d458f42138186028c0cc81a102721bfc3818a150052195478188d9038616840f6889b0ac6159c91d92ef045e275c35c90ad11a21edc33886810d4e094419c8b831a36092447690c319e6084c16142518dfe028c3818a15034204e432a8f030186066401488d90386159c97781ed045e275c468889b0b4242b433885630d721edc12886810c2a1a5c30d923b0d4e109c23885911a361cdc13f85cf0c7a1eec3c184c91542430a128cb8301ae0a12117c0c3045e2ffc4e4424981ae08946c68b1913d908be09c86ff0186028c0cc81a1142a00a478188d90386158c2d0819d0db61a047e989c88387226c2bf83bb045e1b5c36c89c9038508be44d83930722384c11a825083db04e442e84650caa1c340518a150052226c0d081ed03aa08bc12488331c26094615f81c2849304e432a885d08ca226c11f8264845f04e40518a15005206840f681e310ba158432a848d033a162c391853109e22d2c4198b0d04c907b632a8268838714dc28690ac8273028c0cc8a15018615fc09c87c11e0606ec0e190f303da08560ec85b10b72189c63241ed8f821de487941c381861f048378f0908ca070c0eec0c32529070e7c7824883771dac499848c832341d4126413989a2030c2bf858b0f8204e42b68465032243cc411872d04990646268858b0f5904e606187c1014628542bf85670916100c8278cf08147028c0e980c30afe064404c81390caa23646dc826103862c5c39141398132074c231919f0afe04e47ee848b21e61c8c0f689fd067a170a09cc46303a6026409c8463233e15fc333866f1b72123c13088750bd21c8c0dd81ec8387074c231919f0afe195444d8db904c24a742f487230cce06ee4fe8220832315fc381819103763f720c8c703032236fc28081c31dbd0646038870303a6118c2bf932d0cde02640e187c1032209820e9c5371b8a1064159845b18561aba0ddc66f038640720c8cdf511c904e68638864817b1b1c296813881471bfc0518551032202f405186ff0e06271a0c8c6ff132605061e0866503761bea05ec6ff014615444c98915075619940dd8c008147028c1d58c2d017a14e476f85911ffa1fbc3b2928d03a63ff43f78765251a1fb439a8925032613e40c8854b0941028e0618703014602f40a0897506aa1b1c0e7c6f70cca06ea0a0c5390f423b7a05ec0c30e06070c7f386ff221201ac05e80a302822d820b9c887111e221475f8172831f08f43f140298052063c45b891906c21c0c1ba8945053e34e20c7c029031e1bfc0e7870310da0dd40e58cd10d121aac0ee935f1166247c0bb88fe839f00a40c786ff0e0621b41ba8cd103ba22cc495891f10fe1c2415141cb85c60b7408b80f72281014e441894524da2542014c6ff031e015c1ba886d00520fe40298403022e1aac1718951039e2532029c18f0fc6072c10a90d310f2014c4454215831e1f8c94a81cb831e1f8c035805706ea21b45d14029831e1f8c014806b00ae0dd443684710b2235bc6688d6d1746) (ReplayFast.packedGroup 6 0x252c0a1888300d6250c7a68e87013e037c0548599129208f43f18191000901ae004894b0286220c03584b7129208f43f182950cca0cfa035c6cf074200244a5806b116e14a410a406b8012252c124822f002606c41fe40098006253c099822f001201ac4414009816206bc6d4817f001101ae03589471bfa4782035c13300260eac128894d1b3a1e5c3d18e910eca2d4c4a18f4d016201ac441425197fe0952117c13300260f244a1822f128e000c4a7825112962ffc5a987ed1d7636744a6825589a214cc3d884430d62101c2868dae84a30e641e48003129e250c3678d630fda3aec49883c912861b3c1cc822f128e000c4a78d630fce39e4332883f1292004c26885331d861d34344825112a215d4371425188063b0c86084eb0d32119411042498286220a117c0030792250c36783990266253c1178249129619946b187eb0fda1dec75d84990a7e465a124c943257208e6849801323c21aa444189490162118c54f89ad002d08be4a785250792250c36783990b1e004c0cd81a1042e252c11792a51b3a1aa44a8894d129203c4268919d08c611a2117c3c92572250a10bc4bb042b236c6b142139e9a4a3c74342018b5217ba0f6c3650d950776169867883a70eac1aa41cf85a60b220cfc06d141d062e964802682ef461c1304175803e172a0b9c3b10355051625a81e48243210c02b41198d0a046208dc0df2295040e11c805681ff190c20040bd9d82004a037c1db0cfe0882029c57d1221013e85087f8805b135c40d400f814e073a002c25504d1000e02786ff005200b40018053261e397c3448df5036a003c0029283075601bc37b87e71cf2212c93e835d123901be1ea91352512471c483400f801e07540ec8097004f43cc12f4005805a000c029858b005214e42be89fd023e001403780271bea043c38384d10876109400b80ff0836185422d8151017903fe197846d044102f6016805300060eac027857b0d8e043c52e930f0d1227f40148767230a3d647fe87e71cf2403c36f406f8a72043c2be870709a200a42c5812b056e26c450b84251fc607a40ba82aa804f00b402980031bea06d472f804f0dfe00a441d8893122a0eb401389610256062c93440279e42224a002c10f000a10ec713805f1666009c8964053800600b429c86ff07aa014c41d806f023e02f498a81bf0b4624542ac89cc817b00b4001806f023e1bfc029883b009e224c05e8915075606d409380ff164902f637f80531126212c93a406f87aa1bfc029883b000600b44b78b530fda1cd40378893017a24540bd908a817b00b409381b50dfe014c1ea8003107601bc449896f074214e402787d30b4615647f580bd1f7e042407fc68d24d102f61ea8d6080df1bfc29c9315037e24542d183410ab20d94507405387563ff478587ef0eca2baa001c3ab00a6013c0018ffd22621fbc3b2806ba51a2462001c04f00a600b429c8137143e278c44180031cbe240c2d1894d024e156428f83991fd5014e016804f0dfe0f544a8835300a6224c72f9315132e24542bb8f4924a61fd44c240538dfe25441d583d506a600b429c80290b1649d414e891507c606d4093896f0b461f4c7dd8df50aa615bc4cb806f24a62764081402d8dfe014c016895100d6013c80f899724ee25bc73e89b526be224c298857d06be14bc92e83ab15420a741e4899324e600f43448a6880a7013c2bd806b005a1bfc1ea852f06be429c1d58053059a181c9af89b480d700b402786ff1192287c45b402d80d600b405e80ff26be07b445840ff875600b405e88791ffa1fbc3b2928d116502f61d592d3005b01ac37f88c90dfe24ac1ea86ff0e5e26d49af8893005a0eac1af852f1f2649cc3b086890e521df471d406b8dfe01ac05e88c906be24ac39789b51f5e1cf44b782b726220f24449838d154200f44c940bd96f20eac37f89971ffa1fbc3b28f650585028e3dc830480d70eac37f83d500d6265c462895d17263ff4363852f023a0c043f48fa30f261ca43a892b306161a2415492f101fa051410b892680d70eac37f806b17264a8437f88c912c214845c980bd136a0ddc051925d1125028e0519009132502f61ea81770242067c34482a901fa4bc2051c0c31e2e047429084cf0f261ca43a884fb2566470c5388e571fae105434980ff196d01ae1d58b932601013e37f8029009e26244c6923d00d623041af83ab21b101ae4c68521214e2524347853900d606d4742890c80d7138c07e80031cd624344ac8127074e147a027cdf50dfe00a44c6804f118206fc0da888d121a0eb493787ef0eca4a34491404f80521bfc4c6806b0afa0d7c303890d18b2013a035cdf5005225f429586ff131a14c42be806b226606d448683ad24de1d7c3f489490f26043c98780270d12498c4ac406b805223041af8607121a06e4027d26d111900a6027806b00521c0c444404f80d61bfc381897b009e028c381806b017a25dc08d86c7031205cc4b881d324a105ce08d868f0af2133c0c4852f06aa40c447b91c90856279205ec0a3009e046c3818f530d8e01ac413896304764942051c70300d6028c4bb935f1211028e381806b0dfe25ec2bf870300d6013c0518c591211028e05e897080d71bfc035804f014626d414a8f228147013c37f80a300d605cc804899306be0f6a0b9cf5d009d028e02780290dfe3d74449406b8052)))) (q (q (q (ReplayFast.packedGroup 6 0x9bc54e4245961e29ec1228b1a846f1584283855309fa122424584530fb609720e7c4d11aed06563d58056830b0b945de4087846e18d40ca826704fe1c0402b8185004e178c32f8623010e06f402b8027048611d43b581ce84d325841a688c8810f0fa404341cf9a8a0914693408780ae073c0138703010e04ec29383eb04d228948b040879316021c448427f8cde06541338bf317b209c45ee426980ae0e3489b8e3519660bbc7e681a920c61bb20e7c1cf1319099e3138237032a117c2f185d70bbe099602b8a0122f21adc1f5825f9fc22f9212dc1ff059e03dc16e80b2846f065402b82370c4e1c0432f85e30429095602b83c50f55090e69492111a8d08de02b81951782074602b819f8bc607a20cacb8f00ae4c5c0ca80e3108221dc0e883ed0ce61c040c2809b00da213441c808f078e0f1474c92e1033e141428a806923fe450c8d3845283a32e3c1f383fd011d06560ca870122c6188402b87891a66306a0cac25b00ae4c5c04781b7131e026a0acc30305ce02ca047c05704c2009c04786ef032a056438c908908e2121c242822b014a0742115c10f269907460ca815904c2009c04786ef00ae1c6423f919f090a19cc7338703038a0742105c22b1415074602b887300c62db474e892900c6115c3b688a10976227a0cac261011e177c37780570e22009c4fd86a7032a19f4243873f1055056602b8261011e1bbc388802713f6056410582370e7e098402b89fb0e22023c377870302b2177c34486350cbe18942b781d104862c1c4cc424387324a7c4de41d184c2023c377805713f6009c3888159041608dc2ef865f109a1894273856f00da1a2431a813b0a4e07443638b070dbe0e643ef929f0f26419c86f423780ae4c5c34e805710ea170a105c5df22864214718818482b3015c388802713f615642b5882b02b2015c013807301350566130808f0dde1cfa0a5c1130485023e02b814b07d6099c0a583eb04c2009c047805710e619cc381836900c62db411b414b84c2023c0138057262e19043268485090e21d4339917b0e021c0c38889fb19da082c18282ff01fa20ac4b3832f07060fb40e2814b02b227ac5a181a91f8e24a2105d3170166094417189eb22a641d20ffc30505c602ca0afc05d0a7a1f92047c08f004e09840af848704bd057e02b82610ce645ec3808255011e0c141b183eb07ce0c0c38180270e32061441c884d05a2080c89b885b240e10444ce81a90416309a047c2550e0601b402b8711004e27ec13081ff07d20f9c17f866f0e0219cc0478719030a1e240af9175064204ec42b89a482bf0f0c409408f811e19040af8383070238c20ffc25503fe0fb4175838d07da0d8c381826100ae19bc380867314ca45ec39f80270f1216b48b5885a83ff009c381805704c2038c380867304ca1c6441c81ff0f4a08da132c7010e7d057e4b3815e84ab0954059425f804e481c121c02700ae06a420891af1842090c4dc425580da015c169825107d6099a128c2d305ba38b417141a38fe6201c22e87550345092626b80f50e5908e65648aa909ba2b5a11bc92902762672117c7e500c507ce6c78baf045635ca0e7c0871125067e02b81cf016645d42dc8185231209820cac18523fd064631385e30cbd04063f987fb1c8e08da059c1930e06064c02b81e50166064c02b81950166064c02b822f033e06441c68101052e216c6898d42832b0fa413340b38326015c0f281950326015c05981f31d8a45920cac19307ce0652059c193032a015c3d983eb0322064c02b80c30166064c10aca0500ad079e0f385ab1b2d06560c9805703ca08540f9819f0326015c0c880c30e02253c0ca84d10a6a08e400286731092267211ccadb0e6108be0f9819f1286240c7f88940832b067c0c981a911e614740ca421583e6064406181c50326015c0c8829718f507ce0cf894f1282064c38089510a4e07cc2ba88b71df22d144a141f3833e250429481930e023f444a8419f83261c0c03b819282ff0f040bf41918322064e00489448323220c0c98190832b240c38f8940832706dc381894f00da24ba0c8c8830e061c040368191129e04ec1b8902712d106460368057116e25444a1894f0a5e029431c8a2482ff49fc3cb8f830a8615047934011823a0f846f4875d0ec21d8c3a787930e523aec18586c1254a1724008417b874e0f843ae87631d223aec8758e8c81531a2443340a180524c5a035c461096e0ea405384f50326065427c849a80130024481801300d6250c0bd8003129e32ec8348f9b16a21e5c2b9857112a225244a688e3116e39fc4a384bb23c2252c441839d103d01ae0358009120602a40508883014e252c04f83d50b2205fc3cb930b0cc22194540839a82ff004c6ce894d047607cc4a440a98012240c1d690650f2e3e0c2a185411b59002600489410006253c1d380a902fe22dc29492db12a21b5440282af0b2e498c2b9819082ff02a40048941074e000c4a7817f199e4bf44a5809f0cca4be460089490fd6063c3a28291123102a60cf80a9116d067e00489410006233c4a740a9801225044a18e710fda3aec0bf819f015215ac4a587ed1d761fa43c98003129e00244a083d50a4e498c382920b03231a247b0894882ff220c004894100061dcc4a741438a4e482a054c127036240243e6894f0472251a004c00900d7000c4a740098012) (ReplayFast.packedGroup 6 0x2a9407e84270dce2ff412f867301fa109c37382f305c103f63d4808f004e189c37785df0cbe093c55280fd0dce2ff408c825f89ce1eb208cc0fd011e1ea433991790232097c179820b12410bce3d4808f004e0bcc405874901d205548b840fd868203f408cc2f907b103f61a0811905e6023c3d4867322f2097c10580fc86831ea404780270c4e1bbc2ef865f049e2a9427484e717fa1eb207ec7a9011e009c31386ef0bbe197c014868901fa24a43df892685e71ea404780270c4e177c377865f005224fc50241198f52023c0138627023201848b88f8e82331ea404789ab004d023e37787a915b627ec388834b0682177c32f802921120bcc1ac8705243a046404743598dde177c1a5865f090e1ea4415835900521bbc382434b8dde177c2dc86230c8220b427386a6868319cc3d4834b00260be41a0434b8dde177c32f84870f522b6c38889fb044219f4415834b06b3023c1aac1b702050d2e37785df065a197a1a0c1d710ae203a0d5c58518723a4c4fb81ab13f50cb60148704864f0b7415442ed87d6040a175c7410ce907be10d81ef1969088e111834085cf2f5c68084791a0d0b2e2c48b24858317fc91a426780e2099a03fc07f064d0ace0e3823d03990aae4b9864512ed09962d985ab07e21d4a131c01d0b990956281907e84a3000c4bd423990d20882115c00d0fe604043aa81830ad9085601980e683ff0aac48f41db857a005a0d2cd4f04a62fd20d1c6990d3e08820cac26103d21f6c2f3814b87ba375421186f482330f141c641038e02040c02b8119029601d483a873f1a65040e08c814b0206015a0a5c11900ae04f6848812d9c662e3c62b411980ae03dc0e88a0481ef328c1968c7a812b418c7f3872280ef0744016c05700ee00b40138005049e2a9431386ef010e177c0378af50232160c3d6402d80ee19fc02b809501ee1bbc09683ed09662b6c04783c525c20b9c016412d8dde0bb48a240f7876602561f483eb012a021c02b931701c627d40db870322ca015c28d81f901dd025603b867f03b6015c04a826114ea031403a812d07160e247c7846501ed04b604a83f304c103de2d4856d0402160c353409580ee015c3778487090a03dc72489fb0e22025471883b924390256724808f036e025402b40f780ae03dc0ff8181011d03de242848700ee177c37783eb07d2076c02b929f00de19cc3818a0915ea422409e822b03be0bcc15b80f72256023c6768e6722f606dc453820b10fe1be425f892482072b6c0d640f79c920e2c7184077825a021c02b807709a2160c07b83e90206163c0db814b004e12144158ebd0f8215ac809414b81ee040c1f4812d010e01dc2c1805703fe052c75e850506a9040e03b812d011e040c0a5c05703fe021c2c184d1090a11ec552856d07160652081c08f00ae0d8c03b812d010e160c75e84ff00ae023c31384d10f5903de096808700ee160c268826500ae052c047862703463af407b84ff07da040c1bf86851031068e2428a0481ef160c27980f705d604420a5c0870b06015c0a582550345052e2c780870b0613440ed8057004e11fc24292071d7a38b4282826305d63b9c8ad83ed0b6616e43428e930566069432c80eb0cd60f94643407784ca04b402b8077042a052c1f6825115b6023c67683c70596269c16081130609052e0968087042a121423f848700ee06a413280570296023c724838b03fe2b14016856d022608e20a5c3e7025a021c10a847f090e01dc13280572232052c0ff8e49071620c210ac21500ef0994381812d07d60d2c56d80a300ae097c08b82e300ee269a1aac80b035d0d2e1f5826500ae023c01381b704a22074089834a85970f141e382ca82070fb41bf810305950996096808706aa121c24091df04ca08521aac05706aa009c1ac836387161fea1acc12d06aa009c3138057154a093c3d64355825a2b6c043848506aa015c4fd808f0e220ee45a28e310dd6259a1aac06d00ae07fc04a802683ff15ac2af85650ab20e2440c412d80ae04b4130851b07120e2c002807500ae031453a81ff20ea026c03687b90b0626ea0fcc1f9044a28e21a5c3050165006e00d8cb686832e9470f8b7a867f128c33541f7805e1c4c0fb43218642247a194c21b1c150c9e729823e822b03d408a432386a60d6445e432183e2255218dc9e120da3a1c90d431584fa308a185c017060301fc6f942ff8d3e1a64044822085cf188c36d42df9a720b6469b42d59b760052168c5b50de5003e1e0800e859f0a7c17e80b2808f46b402385fb19790b3604486ac85931b5440042c38dd21b6a15dca4113150ae61b6825b240a02ca15ace4511250ace41585831bd90aae1a5895485530bfc05942a3a2e2379a14fc2d524b10a466618f7519dd0a3e0bb82818c5a1884130427f87564c0a133c035002d00461af85270746004211bc23709a2418c499823704fe1dac1338257161e07542f48b1b1e6e3ec213fc2370ed6099c268906303aa135c35c809300ae3c04385803900be09fc5374267846e1dac268826684ff00a40e64267a0c615842a988e8846f2c6c213823704fe0a0459e85d104ce29ec0128b3e84cf2b0c12b811b04ce2c3a142c2a10de50a0613f828505022c3a142cb1b03aa141c27e8b4708a6286c7cf428184b22d1a137c26f14f509fe27e87db0a0e114a137c5f51635020e041801684cf)) (q (ReplayFast.packedGroup 6 0x1c0403680570b5216ac2ee88811f1e2164151918b0a6605ca03bc02d00ee34cc047c70108e2029409d407780ee015c176819480ef1c0c0998077028900b63818193011e001402b80c504c206a403a813303be04ec036805705da00b4794883305fa026c24491a70456044a047c05705da00b4167808f064d06be1aa813a8353064c09980b3027601b402b82ed005a3ca441981bb05ba0a7c002811709d212243c641859a762ca45ce413b80ae04ec176802d059e0c9c047873082971dac40a89010dc905160c9838c8277015c09d813f8bce07a209dc703032604cc0ea80570276155c794871b024104ee381813f032604cc08180570ed604ec0a28a191d7a0e3489e81c50a0a1f840d7413b8352064c176870300ae1dac0f485e30bba052c0c2813b0dc9061608181b30bba04cc02b82ef02aa0e340c288811bb10616697899c8297015c0f485e30b5616a4380814b024209341518f8e829717742f180570277474c0a5413982723622090c70102320ba40998077049a0e2c1c480571c2e09bc0c98103056e04ec6bd818503a204840db87f30ada160c0de8be900ae0ef44428959052e2f820ded31f069a4572090c13b030a074408c8d7b026601dc126838b0712040c0e2805704de09343f9856d0b0606f431c812083a3046402b82f103a1061609d811905e2015c0c281d18ed628620c2c11905d204cc03b80571c2e0adc134413b80ae046403b82ef0ed607da08cc2890e0207440c2813b1332015c38080b319661a4408c4185851204840e8805705da385c3ac81e701660464172818504a630ea0e8c28900ae0bb470b8121046202cc0e882d70f5230ec1298bbc83ef015c0d48b970dc906961298000830b061408c4139a5f62fb2099c1930266015c09c81f703fd04e60d28103032607fc09983f303e604ec4de413383fe04ec0d283490326040c02b824d03f6015c40b81b7026604e20ffc057034a07fc0c9815d10d507fe02b850f03fd08c65f182531a6d07fe0d28103032605740f941fb937a21aa0fbc13311f507ce02b81210462094c5f441d19c2e046416f82d904a62f8a0d2c057034a0b4c17680770f6606ee14f808f05b906960e8807705da015c154808f059d064e1f4810280ab1944660805482eb0b6c62341379dea0bfc1b640d786ba0d8445e40cf8b4e16cc16640558cba0982022c11f07a500be3818003111100ae15881fe803f14d49844001994600ac00f8d91000219c46a58d8f045208440178baf14d6342a017c229044e00bc5d7403f856a2242015c0450056352c6c480d517e2033c61180d7175e00a4620402b803e36446a58d8901aa2fc40678c2301ae2ebc65190f71afe048400090f51ae60f5c3388d8f044e247a00fcd4b049200ac5d78d4b003e032c6118ca3000200fc0c9401f803e0116000887e807f48348fe824c8057352c01582711a5900ae01f802b1a1500fe6a58001168e2d2401c8a6b23d614ec13e8c2300660494574402b9a9609cc1458d7f2226308a00fc02b003e2ebc1798d4a803f007c330800100e200d40338b8d0e8e025a00fc001242e00d4033853b168e2d246a5824d006604945748d0b0422007c6c7402f82c235ca015cc2304fa352a00ec7db04ad00662ec806e8003000400c889503f5000600e8019007e039c6a58d89184601140008baf005619c46c884b1092e0154492402b975e36146c484351b1e115c1148920800304dc00c81fb003a04dc01780190002030c015804500862ebc6c78d4b04522d246c4817519c20984175826282eb380c8318255168104de00c88951a9619c46c88019007e0c5202ac21b19c21f6c12b82871a5900be00e8019005e363c8f680e6805f182c00c802f1846357c33a402f9662007600e801900724aa200ec7390033342c00c8baf026e352a00cc019041e352a00cc001003200bc213801d1b0a01546c784391b1101560009328803b10d46c44019803a00646708bf11a6634b41358d4a805f00bc06180550e2e1d6c0d28d8f02ea184c65b81f71b0a33842e48e071b260bdc3c78308834b007c6a5413784ea308c0708ca2803f19c413b8d90800300043f1801f1a9609841758671026e037c6514137862a364200fc0050003000412f827a800308f46c4802908e2030c0dd8baf03ca1dac6c2801f086a1f6c0f481a51b1e169c2e28137196e000468581f306ca07f20ddd1b30375097e11e81d50052024c40488af0e1a097c17c8d8f2332160c7a281a51bfe3d7c659810f236a0f4a17cc23d04be352c049824d101200a4305867505f2308c13a87391a150be601a807b01820694466870e84bf352c0498bf100ae36240618baf01ce0064179825f1b1e19d421c8d5f1a1607dc139830707a235fa12fc67123da097a179c20f0452342c8f68d8e84f7079441e425f9b22092613b8d0a834b04848f4419384f635fa090c2ed1ae61c0438181210e061c046a5819300ae0d4414b88908327015c14b8892824301b40908999027609a2090c6c71446231c1b08928823306946c940fd8cae064a047c5df0f52023c19e8027154a093c31386ef0cbe03f41a0825f02420bcc3c086ab05f20fb457a86a70ce619bc08c832f0c1219ec37382490e8e389c08987d90f890bce07e825f00ee040c1f48f2884bf1ea404787ab004d0466090848a81fb1ea404780270c4e177c377865f049e) (ReplayFast.packedGroup 6 0x5040db81cd0b464ab4280903517a2026474381830e960dcc51641cd836e03940858099013a02d40d081cd0ace1fcc7118e130d1507362ee919f0c3106de0a080230499050607280292295039601690090dfe050406f92ad01ca2844484414180464024085824d02824b120b2c02d016600a419d886d04a225dc2698ff4828300b405580af03aa05042ee8fd50c3246dc8cf8bd10ace15a40198119057a192c56f410b8bba0754011802917fe185428684191bca19c425584b10ad211ac0b2824d1c46042c07080af042a499408c82c71c220d9c703410b8ce21064255802300522ffc0ea850d1bca12c42358165049a388c04c809d057e042a0b2c0df012d008e339802282af00b41ca8393058a0f4208cc02d248a07ac94982e91ff246d497840b78f4a01aa011c0b723aa004401481190045041615f89d2804705943278157016e47540088029020a1034013803d23aa00440db8022820b0fe4170402380462ecc5af8b9f17622dfc308860f020906de013803d23aa004463081b7039a184430784391ab22fdc67380d11c1507368ea8011004e00f463081b719d2356c10d806a836f10d421b8d5d17f233ac06885d50651059601480b723aa055c0b286ff0cbe17840d441658022189c08c802682af02dc8ea80111d360b8205bc029016e19bc080815718822b8446c834e82af0284080c0dd01c6361a05bc15702ca19bc3278101005202dc0db8fcb00ca413c21084b0836f00a42be8531036e19b477641b7a42e2a0205bc165067a19bc0ab82a1005202dc6fa857d02c205440aa91331c762a3c83d8cb30ad211ac49a40b78cde055c327810100523f2c19e8067006a02da0c1d1a91b0d059619e866f02ae193c0808029004e05946fa8d871f9600d46f78d35013a019408f868c82cb009c19e866f02ae193c32181010b3e059401a8b3722d237bc01984e10ace384c04e4165950212c425784211c46019496e809882af19bc19e819f00e643ca080c66f000600b42c581011f2e039407085a1150212c42898507181d04060169009121103d6062802d152622f2062c02d12f501ce3138f8f101600341a7403f805a00fc4444047805a011c328832c808f031466680c50abe15942ac80290ed6098402381d7005a0732023c76b00e61dac06281b703a215642b5854d04c203d40238817035903d60c081b1104101ce3a08260808f00b43b580c5036e07442ac856b0a9a01ac0398029008e03d41e989f501d6055c0fc40478cea09842af85650202060c212838907a60b3c0ac80eb008e05942fe83311de64382080c2610abe15942ac810083af060408041d18692121419e41cd838e06b20e2c02d065903163b580c5038a2a94002824f0e5907163b580c5004e1c3401481130f5504d60eb9233026a3112062c1b7090612146ff80c5038a1d5413041c5805a12140db84831bfe0314014823d0e0a1b5416483cf06fa21aa0e0c02d0dd21c120dec3f1020506de3b584850e61031624281b7018a06ee26882370e4506de016848508fa120c2b689f7100629d20d9c02d1ff506be030801083530b840cac4570021064e29284bb042e46342cd4149830205220c7c85700d505fe01680e482e700b43a54141a36e3b642fe85dd044104ee0168974826700b4035832118bd046670182e081fb00b41e540118232000c0088118817726b42124011805a02ec0088965130a0e845a987ef0eca03f44b28b530fda3aec4c192a3117e3bd46ce8980817700444c1857525822592054c3ab0151004600881890175004648589830022222c1d58773053a3e5496a83e112ae26141a981e1001102ee0088983121605fc4454011930602ec008813281530d7c1578f9507c24acc14a80a88267260c48583ad00db34147b2806a8023333c0588f4d0a4e22fc4ab801107563f441578295130a4acc0e0868900da260205dc98312fe04cc0c480bb130a04ec97c897c82771b547b0823d031e1a2402a813b12ae3d3474380df0fe6133209dca29130504ce4bf890b014f029c0a040bb800625fc48580bb130622fc60490548177260c2ba8127072e0024099895706ca4b0496a8965073240ac7568b2d01763762099c9830a4e4d3a090c02d039901ae0908929027623fc035817f10fd01ae0168121027623fc099892700d627c2099c133027623fc0908e3f125101ae099813b11fe0484494880f02e6248c2b9806b1f36249448e890520ca4c2c782809f0cc2246c752834e82e704cc09d88ff101e05cc3cb906920ca2474053823b124905ce09089290266203c4e589210a4a464495284bb125624941ef881e827704cc1d58121125204ec48d82b125aa1dcc13f89c5125621fc14a860b0542063c49185731f061e5c0a2ca4f0ce904ee0168121125204cc09d88b307560d7c7ca83e1052a44d40c789230ae646c4808892503ea247209dc02d02660eac0908929028a3e5409d891d165a078489a8dcb123104ee099812112523d2c93b85710275051609983ab02420eba09dc9271dea0022099c02d123d04860168003123d04660168970822700b436a8704820700b438240ef805a0f32052c02d0576131451e408f9c460932043c02d12e501de092810902dd01b62c2886680af07540ec8054805b064c047802d00ae07a409d8703026606bc0438077020607cc07782ed005a0464090838d1e52))) (q (q (ReplayFast.packedGroup 6 0x84439c8c66813b026c5b7806b0ce2329404e801d113235a204ec0dd18de301204dcc7b00d60124114820f1942319c2fe8e0d01d50196093806481330c5c181409581ba2a7c2c7808d0a12162447587e480e310dc6a2406d98ae08746504065953e1c52029cdf5012900fe0138aa5049e21c201ec693003500be20c8010803f134400f822e8047011c32a4009805e00fc004827b1122008c442823b04fd008e13d88910756008c36a814900da21f2004c02304f62244004803d10f242cc4478585015100f613d800906a6224429380230daa1fc41d5803d055e3cfc35f888f0d1221bc028c58501120b4201ec27b1122221400483530a4e08ec0bd402384f6008c0049277110d008e443827b1122008c3ab888e804709ec77a92a310f1002e014802300a2002c029802f04c200f400280dd0202038c33086ff00ca12b42aa810480cb37d48048419002208f40bf890d122208ac05d928680a7030c028802300521cac028802301420012021c37702ed002e04d80110016014c01e802912ee1bfc021860b00ca0312021c07100a6010c2808669225e1bfc282866100a200a405b859d0b42041404c831b1649019691e868f00c9010e03880430a0e144c28a80510b1619c462280b68087008c028807100a620d40559009013a19a489786ff0466199c00581d90b1619c405b8043016a1aac2f58238816b0adc506856110660cac09a404382ae41b410184ad0086158441982c10a3102ae0118051000a01c4014843d0ce217b405b409d8136002c014840a8137002c014809a80e3002c01480710022026e29b92651cf6185c708407180a61bfc005803d12ee008c01480c5247a1a3c8178065a11e0fec043400b80a2008c0148df50a62002c73d86711502046c002400b80a2008c002857d0dfe14c46fa8053007a076401480752462026c08d809701e2397c005867109224a6c258834f1c46108408686c901660e6407a400b80a601440118675016e283403a8db5005237d491880971cbe402408d80f10136159c2518065160201c434e86a5001501c6088909701e6055c1958de280cb128c2b380751b6a00a491880971cbe40240ec8051081a3fdc2d580650166425c12481ca80cb14c4268858b0882010c6f18f59063a3e22029c05100460982028c05300e201942cf80ed00ca167c02980ab002201c42aa919f004600bc126809d01ee078c03586190c220142029c07100ca15642aa802300a612b428a859f034e0934074809880a700d403280ab002215f42c0856f005201ac03480670c22000c7cb9009045608c48478052815700a4032857d20c6155420c853720f619c42294071805201942be90630aaa01c480d8c4124c901c601480650aaa16040088071188212bc33080ab2012038c0bf890d122a148c02940ab80522abc038c071201202ac06f817f000606da055c07100ca167c07540718052025c0388065005e167c3b740658052019409b914b01ca008c33a813700ca008c0a080b5049a00a4032855b0cd2199c09b80ab0b162784085809c8283008c0a041378156019407280230052162c05786750dfe198433386690ab6041407080df037e4754126803d13c20594085c1d503c610941bd4105a01237d46f2817f0022243448a8523122102ee3c3902c8157019401481050156026c03280e5004602ea082c06501ca008c01488b5017719d43e5824c80cb041407280230cea0194014858b0ed604dc804829f2206042c0e180110176159c25685010b46038c170429f8cce008c12680e701d220d47c781bf0832462a09bc10501ca008c33a8667005e04dc1268aff106a3e3c20c9018826f0284082c0e5004619d40328029020a402496e8f4d005e01ac0c181731c12032442c810b155d00b60168136852f00b415540d7805a035a14ac02d056500ae016802a835700b40d5428b805a0c82144c02d064509f601682b884f700b44444213805a084a139c02d138509be016893684d700b43014269805a2a120e9c02d03a5098e01689f084bf00b49264253805a1e9a128c02d1f6d09260168af0847b00b44e0423b805a44d211bc02d11d908c601689be845700b43fe4217805a2b7a10ac02d152907fe016918283f700b44fb41f9805a0db20e4c02d039107de0168826838f00b40e341f5805a23ba0f9c02d12c5079e016897883cb00b44aa41df805a22f20ebc02d105107460168824839b00b41ba41b7805a24220dac02d1195060e016837282af00b41e84105805a039401186750cd2199c03281d50052041420c85372036114c83185e91c0e088445182bf07a220ca082c0e5004619d40328183020a06fc9564105805a1bfc00181050cd2199c0ea858b02ca01a40f189ad065e08842b08569057e055c419910307a203a431b85a10fc9041601686690cce075407380eb220606fc0b281e3065e088454a81050ad226b20c1c01101ca060c0da861100d506d6017801100a201aa0c1c0230052406404b814181320932028c051207902ee01681d503d207942d487ad152a15a405d406581ca008c33a8669028209348978501084210642d18183201206d4017806515fd060e011824d0132039c0df8068828300b4072802902160044701806b0c220b84557900901c60f3c1be8ca8821747546f28e5523ad0396072810b0bba03c430c40e58ce200b408580e5005e) (ReplayFast.packedGroup 6 0x17c04b80170496135c05186f322ae16ac39d827d04b6056c66940a39f4e155c2ae86d514950116007840b0b0a275402284ee80c700fc031808d0009018e01f872a808b0b54193400f808a003c8c280630146038c03581cd0ee1028e00780750009018e0358045001e46140318039039a215a022c075001e00fc022840d08160cd436a840d0b52462c11f8260808b07ec03a800f089a111c05b85530b0a16048ab86a10146060c06e830322de011403140b7801e02dc70880bd0306003c03a844d088e02dc70880bd0d421bcc2b181fb01ba0c0c079916f00c503ce00280e31bca011206ec31724cd02f635080a2816f11340fd8075001e461426884eb1e8a1a8c36a86d1016e02f48d3917507e23f8c192818e816f01d47a28b5d09d6134422681fb001e00fc05b805d04c207642848004816f00fc47c822f03061acc1f84075807e0a8200fc2dd07ea196a007c03f0542380c83185e903aa00fc007801f00ba07ac5ae8508803f003c2f4915720c6007c03a86e914ae151203ac01f20c6003c2f491570dd22b142a2401f8bd2455c83181d5230a1bcc2ae83f1016e007a007ce0320c614cc2f49157037607548c2824d00ea360c0f586f31b7602745ae86c50ace0fc4098901b01d2003c37f8675038e1ce43a6815d01fa0bea007c06b06c205cc1ae81f50e9a003c0da40759c06111c2f4915720c606ec8c28d830a6607543798f3b0aba0fc403a811101e64d1c05bc5ff0ce901d6004809d242e08bc06486b302e500fe01f8075000a07a401f8075000a179c01f80dd00eb03dc03a80b720e903de01f80b704c24c5c83a876b08ce430201fc19f007d034e5b5876901a62f1a050c5610376122201fc651014200fc98b80b7816e03dc07c407188ae01c400840f98202028401f80f881cb065c0724101833e03e607c8005027e03e406ec0dd049903e605b80f781c601e205bc0f9212203e407b80b71a6606b205bc10101f202dc05087f30ed61222080d09101f303dc07c812d01ef03dc50280a102024c6c5618870820307ec3d940f980ea1d22072c19903360c3206ec0a111fa1bca062c5b309aa11a2054c087098a079a050c6f10b0a161c06290630152037407280a1002203c421980f597d606946a240f19a9206945f740a1818a1bc406e80790142155407280f701c207a42d385a920361c82072c6f10b0e031403c80a11a66038c84840dd8fb60312050c6f10b0a161c06280a90b021f6c00480d900224c5c83180a10a76114c20c806b014a24ec0a5835d1c2d036626384c31315031637880b68153161c05486f1027102a637880a8812b0314018c0030205006e29483a3023a0d143668f95138a00c42e487e90fda1ca43a88ebb1aae29c47eb859b0872006a034c53b00210196111820b151224f45c0404580ca19c4022800504c602dc0498065230a182c130807523ae0d240fd80d90d121764034805d1faa040c3748f450a7a057c04a8ac915a62b34239890c80d301ac131800501263104130807523ae0d242848069153e2a044868913121e1e2c29384b72416316c3cd82191cc9036603582630c16024c62091d701b214240348a9f04b62a044868913121e0ce42b984b7135d03661318049000e01741a7801102063e9c392890d1226243c2b991bb0b264bcc12f4065800a02dc0498c4104c201d48eb83490cea01942c482cb15150196002804504c619d405b80931882098403a91d700ca316c6568c81043a01aa032c913016e0014049890d0502098403a8349098212dc008890f01e2406c08185550b2a013a022c005016e024c130807506920114030806501b210342d4817680cb09840028075016e024c8eb8c410692187408484d700b601940928061008a07ec07c82fd0606059c4d192fe81b3001405b80931882098403a91d70692187455c804525fe00140498c4104c201d48eb834900b601944f4806100220984002807500d6475c0bf890d122613043c58c69040a316a05bc00504c203644fa8075016e41d206cc04900f102ee0f78290816f038c0d640b5808e2ff2055c5270a422652045cc7b16de08a46504079811600248cd87c100f102a60008d4704da091c6998d288117022c03cc079000a02a43ed81a8815301e43b5800480fb185400840798ce602a407380ab004e178c1228a7d067a06a440180b51c06418c12a85331c5e3adc05b80790f8610b41df807d035501e605580270bc602d40d490631c0614cc1228a7d0152039c12a8eb71cf603b432f80790c4a15f4081407980f2066406040b78aae188c1f88916816b011c0d440ab935602a6678800880e32e6c0388d488143048407b409d85ee3c1a04dc0e901b2002204cc0990609022e04d80df01c601ac045809d014234ba04ec08b0136038c94980a903521dac703809305ea027470140a98116026c06f80a1803a19c460d409da0c638ec3e18102811701ac04d80e30116298406f80a11712337c04e86710bfa33dc543800115c60c7c0548b6304f22e9a054c21b19ba30345728ce31c96132c66d408b8136037c03580e301422e2466f809d0ce217f467b8001163a2c6c6a38b9b182a35342658d45197a392c225808a81432e3c3398cde813b02740508a3917350286112821916f902765d18cd1043634e204dc06b18f6026c5c7867300d9026e63d806b01362dbc04e86751942)) (q (ReplayFast.packedGroup 6 0x48464f40bb8b1e29e46168aa280ff052c0378675000e004c0d181a918d619aa037c5d9172a001a01cc4bd007100664c881b512bd001e01485870166052c01f8013000e04440e783f1021600640d180f710aa03ec33d82570126024406a806b00d215341ab806f0b4a0084090858f026a0cdc0fc80bb174501be86e810d23b61222003c587029600fc00986750216068c335858d18d63f7423181bf023601bc07b8091018a0454065809300fe001a065cfdf0195001e0c380072209042e2c3814b0216447203fc14b0cea4804059801300aa0a0469f81a3109e01fc1c281150302074c0ba410b826e40fa07dc14b02ba381c00240eb81da327a06ac0b3022e03b488d40d380d214d40a240d18dfa04ea065c68d037d031e02f8016817306940d5409b8aaa414a03dc129034d00e62638990806f03e4008402583e2257a010c00d00d500761a481bd247e1a5c33d815f0205003601c801d001a19c43ff401d807200340108025003a00dc5ad8b6b001203545b840378042003401c8025003a00dc6318bc301a2002201bc20f0042003401c8025003a034c004402593de0094104820f18a5009601c933918c5008601080391ad1008601c8021006e009455a8abb041a2afa01bc00d003a4b142ee810b172a16c404d8035026201ec4a9811f047d0096006801d258a00842ee81fb004a00dc0458131013500de0068953006e031a012c021001a4b1400e87db1f42041404d81310116035c63c8c9719222f2464985d10049022e084812502d9008600692c5003a17740a6808b004203ac065810d013600d4098807b125a060c08c81a5023e15a405c89e10955032e0658153006e254a075c1670305032e96281fb0bba031e8748b9480432aec0108a7281170034962836505d205349498fa1003a026c01a813112a604bc07d810b0ab23e9c2d18102807300e404591ed0019022e3b780ea80db19cc0d640399132003663d806d028e072c0e4800d0bc607a412c81c30632032a006c13d0392072c0a3808b001a095c77181c2801b022c0a381c918f6093458585a700720754063800d03a2109408c41d19ca208fa063cbcb0262031c602413d839204f423b86748393072463d41cb828e0ba463d83130393319c1088ca0828f31ec64782271941032e54d8c051c1231ec0e58b6f01960894114821b039231d4628814718e1072e2e98ca1043a174c70481cb03a20a1c65241d198a22e3c33a41cb83922f14063c0c701d107261388ca483870de41c681ae828f17f42ee924519ee060c5ca81468373024c0e38008804719d40118194816b1c3405a8654801f05040078010835f06e40d7896c837f118c06141b9800607ca0dac49f11bd06be0d7806a825b1f9428c8067025906c601784b0835f07cc14c82371f2a3e4a0d5c093001106460c89118835317940a241a781fe14620a3c069034a05aa026c35b07461fdc0f88d11068a047402682a5028d030e01784ac80cf030c03340b9818602e2090c0c3039103b60618120801303b400440e981d20022075c0eb0011017602e8008834b06bc00440938126002206fc0df001106660dc8008815b02b400440af815e0022058c0b100110236046800881c7038c004405b80b600220cbc1b1001103860708008832719940c940c580ae0312039c1d900e506460be826a831b00fc431413d827a4c6a067c0cf21110626300833e82ff19f4161417b8b7a0802050c553014101fe1c4807e82cb064412c415f807e09920aec03f13b9055e01f886682a300fc430414d8bba4912025c03f0095052e01f865c80cf109c0334145884e103a008c45b002105062298010827f1154008413788060042096c4470021046e20280108223185c008410d88920042085c45100210416227801080bb0174008405f80be0042080c533002103fe20e801081f3106c00840f780260882079c03f0205039e34d82b7007e21842f940dd8ace15a42378392817b04bc2044089811200fc36a886f066a03fc11040a58d8e029205bc4b92219029637f809481471b7408140998002040c04bcef5007e07dc4bb90b10ae236740f28f9b0f2e07cc0f6811f073200549248f390cc20a0a000c00121620792000c1030166000401f82a10a4e06244bb81d30d2a367415786bb0f2e182c0a24001820600fc009808900021b544378335044203fc00ac0a70275000608180890a6a161401f82a10166004c0008689268a13bc379801507e217a426d90d48003040c01f82a10dba02cc0098527000207cc0eb81d125c6063457c8f9b0b8e187c6d582ad0ae61ed404387911cfe18340084063807e0fc414686f2805b360c2f49157005a00fc142402d9c0600b40ea86d30da21432016cd8320c617a48ab8e03001e00fc150802c80c32bfc022c0e7001100b60ea85330de638bc1f8400f801e00b42f4906322ae3bd458b402d801e46140228dd70bca3fdc8ab8e11089a111c37486ef00c23bd4009806b0012134402f86ff00c6025c0b681ff005a033c81a80b31616418488d80a5062203741d582a6812f1344288854d024a0c2c125406380c201ac268815102c209a45748856808b003c0228ef5191a018c2a985630de5018e007804500c6054c0a6830480c7003c0228ef5081601ac70885ab0b4e07ec8c283ff0d6a2c2c1b282070131011601f82a10026003c031804500c2) (q (ReplayFast.packedGroup 6 0x1c0fd858700ae0084019800911ce0044050848900b236e477a854d0772026c2ca868925261e3c2fc85fd00fa0ccc01c80188067007401f814b005a00a404880850b0e015c0038021009e19c434486a30dd210a401980430b2a01f401c80c501260062019c029004200fc0a5802d000e00740488587009e01ac01986e900ce01540fd85b108ca011c5ca9305018201a4082806506ca29dc09081850336068461f85f7019a087c56e406595c601dc7b9401d8052008401f814b005a01ac0198675000e035400e806d00ca033c0c780931c110196014800703f6052c2c3803f0012239c05084891b7205ec0c48b8d1822058c973401d800e00fc0108071003a019206ac029004200fc0a5802d00d600cc33a8057000e0d9470480d500e200743d240d580660d94036816102b6054c0d9819104cd006606a80ab003247843cd87a30f261c7435d926301b610dc47a895c81ab09cc0f38977145e04ea029c053035d034e06e81ae81a3039c0d74089811206ba009c013035d033e1bb828e8197084c0d740bd817a06ba064c157035d031e8c981ae8097012c0d740c186ee08da05fcfc9035d02ee0c681ae817317cc0d740b59cda06ba057c86f035d02b610a81ae8153047c0d7409d884a06ba049c1e1035d023e3ee81ae81173d340d740838daa06ba040c181035d01fe16281ae80f70adc0d7407786ee03f2037c3c9035d01b6077800c80cf1a840034021804200a407986550059010602080c1034a0112020c04100d5011e11a81ae8043024c01080e300f1008601080930fb601b2010c093008e01ac010829300e100b6016848c8043038c0104061846606ba02fc421015e12b2029c425010500de2dd86830cf6056419384e503063d7c0fc40359226257c018ce87035d007e169801f05c500b600280239c0e00d40119063006e00b40188df50f4200560058014806b008c01a40378046418c01b806b01ae014c076857d013a35bc0058003010e12e409d4053804600b402981028083071c0064037804600b4035800d006e071c005803b806200540db40378332040a01ac02d0205008e014800980120a54010401d80120046019806a801317a40ea80110052002402f801d02aa491408480410d72119c2668102803b0754008800900be04140d28029003a097435c85e901a607ec0dd8125025a19d42ff85e901a607ec0dd81d5037a30fc081817d1ec203bc7358ef2803b004400480290102075449980b5091e333423380c71ba20bc47b08102801302042f481451ebe1a2406980bb021e3bd40148011009200240d781fb03760fe403580950c2200740498023006a01042338933091d00d6308852b0092058c209843f0eea1ddc3cd87cf0dc21af41ae81e6804714ac83b86bb032e1f1c3e787d1017e1ddc75d843f0dc213e40f38e771225007603586110a56019c01a803b0d761f3c3e887771d763ddc8f08dc31321004601480810bd2034c0fd81bb03aa24cc01b8011028a02ec05480770d72005c180824c802300dc49985e901a600240fd81bb03aa007433880610022093428a80ff012630fc03f80e50241007601b8933010200240fd85e903760754011807d00de333412b854d003a392a037c1fb037630fc047856c806f17a406981d500de022c0a28037004601f40de403792661c3412b85e901a600240ea86710c5201ec01b817f02be1a5a045c10f017605a40b78127024101ee2b58933010217a4069800903f606ec0ea862912ce487436d8dd11ebe1a040a2807b0d721c32030c25713c20182040c57f0b0e040a020c5e901a6022c04040098082047c499800901020244119824c810317a406981d5002e04a403f80c7028a02ec796407f82d649140b84009805224cc02085e901a6002403f81fb037604840c08c3f049a052408f808102c204c401580c8810302040d080608103049c0c089e707220ba40b74041801201ac014803381da0032004c0810012038401040098066024c0408933049a08cc014807f03aa0024020801704a2384a020c033010200a405681b8806701fc0498081005224cc12680cb046a33340fd85e9037607540d280d3023e02e401981970082235c008807d0b7608843418216819717a40ea81450b06032c069811f021e02ec09883f702dd032e065800904a2071c709819d015a198a065c03512a502ee94992451d8d02a62f480d302523d7c08782f702dd020604980e9008a24cc0148ccd052a024c03f81fb0bd206ec0ea81a5023e016c0a2868b002e02a42c180810f0102a64e98f1503b501fe36a81c480df024c05a400181660d4c0f38001036d018e04380a90972002c09d401382260e42003c0fb000e30bc2c3814b007e02440098063091204dc8788e07009d018e0038c2f002603e403e814b013611f487881010281004e003814b007e024c2d380290b0e004c01c806321e2073c0e080eb019e153429a806f0cea17f487492c500d607e44cd406f8bfe180405d851880c7001c2d3814b1ec201640a28e071ec215742b18811007e024400385b30166052c02a81dd1b6a19d42fd85f9039a053c78e40078b0e052c009800702be20447b080630da601642f48176800f004c003806f02ba133423281a3035101be00380290166052c01f809300de19d403f85a908ca0a0433381cf0072031459381af01a20d4c9498d6e818b) (ReplayFast.packedGroup 6 0x280070006018c0004005800e000c04380010012002c09d82730cca12743cb80050286079a002c0070006021c00080b70ef61fac0528d6307320edc002400b800e000c00581e7001a021c2b98001018a00248fb80a3012a003c09981e4801f001c001800b03ce021c35487991b9e07dc0448093052e02ca006c0070016000c04381e70ae647dc005802f206a040c003800900d2000c04381e70ae6000406281f7001e182c088807d135e088419c80bf005500260038003010e000407586ff012a002c2a4813a8007001c00180010012036414e8d468013001c00480030756262c000829d001a12e44c8802f002200544af8013001e02546a0806b0fde0d0c7b44013800e000c004801512be004c008898b0002003425c8991005e40d42c68837053a044403e806b25020884790802509aa244c09385191de6006400b80b303f24b1400f4019800e002400188371316000400684b9132200bc81a811100fa088400884d50b1a004c00a895f1e42244c093851900f204fc01180371c21005e035860b009243741168a190e8602ac3e78fd8802b001c0098011000600244c58001001a12e44c8802f206a163441b812b002a044403e85bb259a088200ac007000600244c58001001a12e44c88011005e003c081401380060024000829d118e004c79189128027000c00488c70026257c00080ed053a4b2c01840138002013403540118012000c000829d00d203b44638f23259605e401a400d800e000c004800d132200bc81a8001018a163c41b829d1646040c0758069024e003c28c811100fa16ec03581fd004a33d2006c0070012000c1d5898b1fda0002004c9db06ba01aa002c08f03a50006035800d000e004c0028019002a00242c880df0116071c0db80870ae63e0c3cb8e910002025c93080948013004c0f28015001242c40db4009800e004c004800503ca0054043857303ee023406f8019032e02040ef86470a5204741cc85971dee1e5c3cd874f0f261ca40b988dd1b2a355c80b90bf0246172421885f0800b001c008800500260054022808703ca15cc7c190b10f2e06dc74880b111be04ea008c0010032001400980150b2201140088093038e02640db4011800e027c04380950b324b5409d80b103a5000600c80130166000434486910d2a02544bb8585019100060038013002a021c2b985910a4e165c3cd879301661afc144819700010016002807501c2006400980150b2200440e3808b04dd00460038013010e038419e8009002a00640cb805b02aa0694035809d0d521e6c3c98011017a005c030818b00a6159c0564011820e0792002c007067a00240098019000a093401180610022016c0aa8161010e027400b80bd162602a463b80b28023001c00880e10092004c00a85910032021c0e381df0d52022c3cd81e50e52355a008c0090032093403080e10092004c00a81a500ba006c00880070b22021c02081df00d615cc0458b8b03c9006e003805d034a002400c80050046038400980150b2206c42f68087038e077c035808b0516094c0c182e68023004c00a80070059002600d807901c603840048005049a1fcc3ed867501e200440f485a7018634fa00dc0070026005403c80e30012067c013866f010e01cc0144013802a004c0cb81d300363e541588f6d00d5006e00380150026065c0e992d5012a01d41a4801901060abc00e80b306a6284c00d824113121a240578050803b004c0958015032e074c96a809500ea0064054807b06ca034405a8fa700d61a241ae82408037004c0cb81d3002a149c2b985970f2e3a4437d866125aa025403a8353205e2712009c015003a05cc009801b0ae61aa42608797135e3a4430583ab002a4b5437d8033012900760038013003200542c881c7011602c400e89870756064a00ec57309824bcc0354013803a005400992f90037001c460801b12b1004e00e8495003200542c881c70102022c06380cb00de037c07980210072001400980230cd601f40ca403980ea4a2a009c675000a177403e801300fe088200ec007002a16440e385270032007404580b1130e230c2b985970f2e1e6c748879307563ff48e186fb012a182c019c66100ea19d200ec015003a256c00d88c2803b00542c881c702e60064058802f036212b43308555003a025406486890756090200ecdb70dc1005600a80030039008602386430499007600a8021122600744af83a5068e214c4d4827504ee4294686401d820600840e38019003a0d9403d80a90256244c41b803f0d36054402580b9002e029c05a89910ad2017a00ec021038e244c41b8015003202cc1a983a9210202540538991011226540558f0f0d2a1f1c00e8fbd24e5008600a8197118e0d7c297801902060eac010895f023a00cc05980bb132a133c20b87930e521d4427d8da31fb229c46ab830f086200f2019c3ab139d008600380190106065c46380810b1e262c045809300de02c405980d3203e30e44ca4015804206dc00a81e6803300640cc800b0dfe00ea00cc0c100d64d9400c402d810e00a625b813a8033001c00c40218332079a00ed2490f8d00660438c7d03cd00460038005086603d42f4910e8013001c01f824322be059409c40078052040c0108007053601aa003c01d007e052c0168029010a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31479 : (runProg 6 (evenMask 217) (s31479,get4 s31479 0) p31479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h63 h64 h66 h78 h84 h87 h88 h94 h104 h120 h124 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s31479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4100,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z986 u84 84),(R Z5390 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1756,(R Z7055 u16 16),Z1756,Z1756⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z239 65),(R (R Z4753 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1160 23),Z6072,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1986,(R (R (R Z7337 u16 16) u88 88) u104 104),Z1986,Z1986⟩,(R u113 Z2930 113)⟩,⟨⟨Z475,(R (R Z5058 u14 14) u78 78),Z475,Z475⟩,⟨(R Z1356 u94 94),(R (R Z6368 u30 30) u94 94),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2228 107),Z7524,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u109 Z660 109),(R (R Z5159 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1504,Z6788,Z1504,Z1504⟩,⟨(R u109 Z2358 109),(R (R (R Z7776 u30 30) u94 94) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4146 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,Z5609,Z1004,Z1004⟩,⟨(R u107 Z1828 107),(R (R (R Z7139 u30 30) u94 94) u104 104),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u23 Z308 23),(R Z4792 u84 84),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1213,Z6140,Z1213,Z1213⟩,⟨(R Z2022 u47 47),(R (R (R Z7365 u16 16) u30 30) u94 94),(R Z2022 u47 47),(R Z2022 u47 47)⟩,Z2990⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,(R Z6464 u88 88),Z1397,Z1397⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7588 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3417⟩,⟨⟨Z758,(R Z5200 u84 84),Z758,Z758⟩,⟨(R u63 Z1576 63),(R Z6824 u88 88),(R u63 Z1576 63),(R u63 Z1576 63)⟩,(R u128 Z2480 128),Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4262 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z5769,Z1095,Z1095⟩,⟨Z1862,(R Z7242 u104 104),Z1862,Z1862⟩,(R u120 Z2763 120)⟩,⟨⟨(R Z352 u87 87),(R (R Z4913 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1290,(R Z6256 u16 16),Z1290,Z1290⟩,⟨Z2060,(R (R Z7414 u30 30) u94 94),Z2060,Z2060⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R Z587 u16 16),(R (R Z5115 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1417 60),(R (R (R Z6580 u30 30) u94 94) u104 104),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2300 45),(R Z7650 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3498⟩,⟨⟨Z822,Z5269,Z822,Z822⟩,⟨(R u63 (R u23 Z1592 23) 63),(R Z6917 u16 16),(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,(R u113 Z2519 113),Z3830⟩⟩,⟨⟨⟨Z185,Z4562,Z185,Z185⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5996 u30 30) u94 94),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u45 Z1892 45),(R Z7307 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2787⟩,⟨⟨Z384,Z4981,Z384,Z384⟩,⟨Z1321,Z6309,Z1321,Z1321⟩,⟨Z2177,(R (R Z7457 u30 30) u94 94),Z2177,Z2177⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z608,(R (R Z5136 u14 14) u78 78),Z608,Z608⟩,⟨(R u60 Z1433 60),(R Z6732 u16 16),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2322 109),(R (R Z7688 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3616⟩,⟨⟨Z906,(R Z5357 u84 84),Z906,Z906⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6978 u88 88),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2554 113),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4122 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,(R Z5401 u84 84),Z992,Z992⟩,⟨Z1774,(R Z7065 u16 16),Z1774,Z1774⟩,Z2626⟩,⟨⟨Z270,(R (R Z4758 u14 14) u78 78),Z270,Z270⟩,⟨(R u23 Z1166 23),Z6102,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z1990 u104 104),(R (R Z7341 u16 16) u88 88),(R Z1990 u104 104),(R Z1990 u104 104)⟩,Z2946⟩,⟨⟨Z488,(R (R Z5063 u14 14) u78 78),Z488,Z488⟩,⟨Z1362,Z6392,Z1362,Z1362⟩,⟨(R u107 Z2233 107),(R (R Z7531 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3323⟩,⟨⟨Z724,(R (R Z5166 u14 14) u78 78),Z724,Z724⟩,⟨Z1509,(R (R Z6797 u30 30) u94 94),Z1509,Z1509⟩,⟨(R Z2381 u78 78),(R (R (R Z7783 u30 30) u94 94) u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4151 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1008,Z5615,Z1008,Z1008⟩,⟨Z1838,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1838,Z1838⟩,(R u113 Z2718 113)⟩,⟨⟨Z328,Z4859,Z328,Z328⟩,⟨Z1254,(R Z6170 u16 16),Z1254,Z1254⟩,⟨Z2041,(R Z7372 u16 16),Z2041,Z2041⟩,(R Z2994 u124 124)⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1403,(R (R Z6498 u30 30) u94 94),Z1403,Z1403⟩,⟨(R u43 Z2249 43),(R (R (R Z7599 u30 30) u94 94) u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3434⟩,⟨⟨Z773,Z5213,Z773,Z773⟩,⟨(R u23 Z1580 23),(R (R Z6849 u30 30) u94 94),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2507 113),Z3771⟩⟩,⟨⟨⟨Z141,(R Z4307 u84 84),Z141,Z141⟩,⟨Z1101,Z5855,Z1101,Z1101⟩,⟨Z1873,(R (R Z7261 u30 30) u94 94),Z1873,Z1873⟩,Z2770⟩,⟨⟨Z357,(R (R Z4919 u14 14) u78 78),Z357,Z357⟩,⟨Z1301,(R Z6266 u16 16),Z1301,Z1301⟩,⟨(R Z2070 u56 56),(R Z7429 u88 88),(R Z2070 u56 56),(R Z2070 u56 56)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z591 u16 16),(R (R Z5119 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1421,(R (R Z6588 u30 30) u94 94),Z1421,Z1421⟩,⟨(R u45 Z2309 45),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3559⟩,⟨⟨(R Z827 u78 78),Z5290,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1610,(R Z6922 u16 16),Z1610,Z1610⟩,(R u49 Z2524 49),Z3859⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4584,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R (R Z1147 u88 88) u94 94),Z6004,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u109 Z1930 109),(R (R Z7314 u16 16) u104 104),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2819 120)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5006,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1335,Z6318,Z1335,Z1335⟩,⟨Z2201,Z7469,Z2201,Z2201⟩,(R u128 Z3185 128)⟩,⟨⟨Z612,(R (R Z5141 u14 14) u78 78),Z612,Z612⟩,⟨Z1451,(R Z6765 u16 16),Z1451,Z1451⟩,⟨(R u109 Z2326 109),(R (R Z7703 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3632⟩,⟨⟨(R (R Z932 u66 66) u84 84),(R Z5365 u84 84),(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨(R u128 Z1661 128),(R (R Z7001 u30 30) u94 94),(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u113 Z2558 113),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4127 u14 14) u78 78) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z996,Z5445,Z996,Z996⟩,⟨(R Z1782 u66 66),(R (R Z7098 u30 30) u94 94),(R Z1782 u66 66),(R Z1782 u66 66)⟩,(R u60 Z2648 60)⟩,⟨⟨Z283,(R (R Z4763 u14 14) u78 78),Z283,Z283⟩,⟨(R u23 Z1173 23),Z6112,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1994,(R Z7355 u16 16),Z1994,Z1994⟩,(R u60 Z2959 60)⟩,⟨⟨(R (R Z506 u66 66) u78 78),(R (R Z5067 u14 14) u78 78),(R (R Z506 u66 66) u78 78),(R (R Z506 u66 66) u78 78)⟩,⟨Z1387,(R (R Z6416 u30 30) u94 94),Z1387,Z1387⟩,⟨(R u107 Z2237 107),(R Z7555 u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3339⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z5173 u14 14) u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1515 u94 94),Z6804,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2435,(R (R Z7791 u30 30) u94 94),Z2435,Z2435⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4164 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1044 23),Z5658,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1847,Z7205,Z1847,Z1847⟩,(R u113 Z2726 113)⟩,⟨⟨Z335,(R (R Z4904 u14 14) u78 78),Z335,Z335⟩,⟨Z1276,Z6226,Z1276,Z1276⟩,⟨(R Z2047 u104 104),(R Z7395 u16 16),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z556 107),(R (R Z5091 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1409,Z6540,Z1409,Z1409⟩,⟨(R u107 Z2269 107),(R (R Z7603 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3463⟩,⟨⟨Z808,Z5247,Z808,Z808⟩,⟨Z1584,(R Z6863 u104 104),Z1584,Z1584⟩,(R u113 Z2511 113),Z3799⟩⟩,⟨⟨⟨Z160,Z4445,Z160,Z160⟩,⟨Z1108,(R Z5968 u16 16),Z1108,Z1108⟩,⟨Z1883,(R Z7294 u16 16),Z1883,Z1883⟩,(R u120 Z2774 120)⟩,⟨⟨Z365,(R Z4942 u84 84),Z365,Z365⟩,⟨Z1306,(R Z6276 u16 16),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7444 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z596,(R (R Z5125 u14 14) u78 78),Z596,Z596⟩,⟨Z1425,(R Z6608 u104 104),Z1425,Z1425⟩,⟨(R u109 Z2313 109),(R (R Z7661 u88 88) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5342 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z6937 u30 30) u94 94),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R u49 Z2528 49),Z3863⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4624,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1152 23),Z6032,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1943,(R Z7322 u16 16),Z1943,Z1943⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨(R u1 Z420 1),Z5015,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1342,Z6332,Z1342,Z1342⟩,⟨Z2205,(R (R (R Z7503 u30 30) u88 88) u94 94),Z2205,Z2205⟩,(R u128 Z3198 128)⟩,⟨⟨Z616,(R (R Z5148 u14 14) u78 78),Z616,Z616⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z6773 u16 16) u104 104),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2330 45),(R (R Z7736 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3641⟩,⟨⟨(R u23 Z941 23),(R Z5371 u84 84),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7005 u30 30) u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2578 49),(R (R Z3978 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4138 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1000,Z5479,Z1000,Z1000⟩,⟨(R u107 Z1815 107),(R (R Z7112 u88 88) u104 104),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨(R Z296 u66 66),(R Z4787 u84 84),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u23 Z1206 23),Z6130,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R Z2017 u47 47),(R Z7360 u16 16),(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2978⟩,⟨⟨Z512,(R (R (R Z5075 u14 14) u78 78) u84 84),Z512,Z512⟩,⟨Z1391,(R Z6456 u88 88),Z1391,Z1391⟩,⟨(R u107 Z2241 107),(R Z7574 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3375⟩,⟨⟨Z752,(R (R Z5185 u14 14) u78 78),Z752,Z752⟩,⟨Z1572,(R Z6819 u88 88),Z1572,Z1572⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4172 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1090 u87 87),Z5741,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1856,Z7225,Z1856,Z1856⟩,Z2754⟩,⟨⟨Z348,(R (R Z4909 u14 14) u78 78),Z348,Z348⟩,⟨Z1283,(R Z6244 u16 16),Z1283,Z1283⟩,⟨Z2053,(R Z7405 u104 104),Z2053,Z2053⟩,(R u60 Z3072 60)⟩,⟨⟨Z568,(R (R Z5095 u14 14) u78 78),Z568,Z568⟩,⟨Z1413,(R (R Z6570 u30 30) u94 94),Z1413,Z1413⟩,⟨(R u107 Z2275 107),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3488⟩,⟨⟨Z812,Z5256,Z812,Z812⟩,⟨(R u63 Z1588 63),(R (R Z6892 u30 30) u94 94),(R u63 Z1588 63),(R u63 Z1588 63)⟩,(R u113 Z2515 113),Z3813⟩⟩,⟨⟨⟨Z167,Z4492,Z167,Z167⟩,⟨Z1128,(R Z5982 u88 88),Z1128,Z1128⟩,⟨Z1887,(R Z7300 u16 16),Z1887,Z1887⟩,Z2778⟩,⟨⟨(R Z378 u16 16),Z4957,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1311,Z6296,Z1311,Z1311⟩,⟨Z2155,(R (R Z7453 u30 30) u94 94),Z2155,Z2155⟩,(R u109 Z3151 109)⟩,⟨⟨Z604,(R (R Z5130 u14 14) u78 78),Z604,Z604⟩,⟨(R u60 Z1429 60),Z6680,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2317 109),(R (R Z7667 u88 88) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5350 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z6962 u30 30) u94 94),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2550 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4733 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1156 23),Z6048,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1962,(R (R Z7333 u16 16) u88 88),Z1962,Z1962⟩,(R u49 Z2911 49)⟩,⟨⟨(R u65 Z449 65),Z5042,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1349,Z6352,Z1349,Z1349⟩,⟨(R u43 Z2223 43),(R Z7508 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩,⟨⟨(R u45 Z633 45),(R (R Z5152 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1477,(R Z6781 u88 88),Z1477,Z1477⟩,⟨(R u45 Z2335 45),(R Z7756 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3680⟩,⟨⟨Z982,(R Z5380 u84 84),Z982,Z982⟩,⟨Z1731,(R Z7022 u104 104),Z1731,Z1731⟩,(R u113 Z2603 113),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4113,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z988 u87 87),(R Z5391 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1768,(R (R Z7056 u16 16) u88 88),Z1768,Z1768⟩,(R u113 Z2614 113)⟩,⟨⟨Z244,(R (R Z4755 u14 14) u78 78),Z244,Z244⟩,⟨(R u23 Z1161 23),(R Z6080 u104 104),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1987,(R (R Z7338 u16 16) u88 88),Z1987,Z1987⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z480 u14 14),(R (R Z5060 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1358 u94 94),Z6372,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2229 107),(R Z7525 u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R u109 Z663 109),(R (R Z5160 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1505,Z6793,Z1505,Z1505⟩,⟨(R u109 Z2360 109),(R (R Z7777 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4148 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,Z5610,Z1005,Z1005⟩,⟨(R u107 Z1830 107),(R (R Z7141 u30 30) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2712 113)⟩,⟨⟨Z309,(R Z4797 u84 84),Z309,Z309⟩,⟨Z1215,(R Z6148 u104 104),Z1215,Z1215⟩,⟨Z2034,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2034,Z2034⟩,Z2991⟩,⟨⟨(R u43 Z532 43),(R (R (R Z5080 u14 14) u78 78) u84 84),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1399,(R (R Z6470 u88 88) u104 104),Z1399,Z1399⟩,⟨(R u43 Z2246 43),Z7595,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3418⟩,⟨⟨Z761,(R Z5201 u84 84),Z761,Z761⟩,⟨(R u23 Z1577 23),(R (R Z6839 u30 30) u94 94),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R Z2483 u104 104),Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4274 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,Z5777,Z1096,Z1096⟩,⟨Z1863,(R (R Z7248 u30 30) u94 94),Z1863,Z1863⟩,(R u120 Z2764 120)⟩,⟨⟨Z353,(R (R Z4914 u14 14) u78 78),Z353,Z353⟩,⟨Z1292,(R (R (R Z6258 u16 16) u30 30) u94 94),Z1292,Z1292⟩,⟨Z2062,(R Z7424 u88 88),Z2062,Z2062⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z588 u16 16),(R (R Z5116 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1418,(R (R Z6582 u30 30) u94 94),Z1418,Z1418⟩,⟨(R u45 Z2301 45),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3512⟩,⟨⟨(R Z824 u78 78),Z5270,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1599,(R Z6918 u16 16),Z1599,Z1599⟩,(R u113 Z2521 113),Z3848⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4568,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R Z1144 u88 88),Z5997,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1918 109),(R (R Z7308 u16 16) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u63 (R u23 Z2805 23) 63)⟩,⟨⟨Z390,Z4985,Z390,Z390⟩,⟨Z1322,Z6312,Z1322,Z1322⟩,⟨Z2178,(R (R Z7458 u30 30) u94 94),Z2178,Z2178⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z609,(R (R Z5138 u14 14) u78 78),Z609,Z609⟩,⟨Z1440,(R (R Z6739 u30 30) u94 94),Z1440,Z1440⟩,⟨(R u109 Z2323 109),(R Z7691 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3618⟩,⟨⟨Z927,(R Z5358 u84 84),Z927,Z927⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6983 u30 30) u94 94),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2555 113),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4124 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,(R Z5406 u84 84),Z993,Z993⟩,⟨(R Z1779 u66 66),(R Z7070 u88 88),(R Z1779 u66 66),(R Z1779 u66 66)⟩,Z2628⟩,⟨⟨(R Z273 u14 14),(R (R Z4759 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u23 Z1167 23),(R Z6106 u16 16),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z1991 u104 104),(R (R (R Z7344 u16 16) u30 30) u94 94),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u60 Z2947 60)⟩,⟨⟨Z489,(R (R Z5064 u14 14) u78 78),Z489,Z489⟩,⟨(R Z1383 u59 59),(R Z6404 u88 88),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u107 Z2234 107),(R (R Z7535 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3324⟩,⟨⟨Z736,(R (R Z5167 u14 14) u78 78),Z736,Z736⟩,⟨Z1510,Z6798,Z1510,Z1510⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7784 u30 30) u94 94) u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3716⟩⟩,⟨⟨⟨Z88,(R (R Z4152 u14 14) u78 78),Z88,Z88⟩,⟨Z1009,Z5619,Z1009,Z1009⟩,⟨Z1840,(R Z7185 u16 16),Z1840,Z1840⟩,(R u113 Z2719 113)⟩,⟨⟨Z330,Z4866,Z330,Z330⟩,⟨Z1255,(R (R Z6198 u30 30) u94 94),Z1255,Z1255⟩,⟨(R Z2043 u104 104),(R Z7380 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1404,(R (R Z6533 u30 30) u94 94),Z1404,Z1404⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7600 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3437⟩,⟨⟨Z774,Z5239,Z774,Z774⟩,⟨(R u63 (R u23 Z1581 23) 63),(R (R (R Z6850 u30 30) u94 94) u104 104),(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,(R u113 Z2508 113),Z3773⟩⟩,⟨⟨⟨Z146,(R Z4308 u84 84),Z146,Z146⟩,⟨Z1102,Z5956,Z1102,Z1102⟩,⟨Z1877,(R (R Z7263 u30 30) u94 94),Z1877,Z1877⟩,(R u120 Z2771 120)⟩,⟨⟨Z359,Z4927,Z359,Z359⟩,⟨Z1302,(R Z6268 u16 16),Z1302,Z1302⟩,⟨(R Z2072 u56 56),(R Z7431 u88 88),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨Z592,(R (R Z5120 u14 14) u78 78),Z592,Z592⟩,⟨(R u60 Z1422 60),(R (R Z6590 u30 30) u94 94),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2310 45),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3560⟩,⟨⟨Z828,Z5296,Z828,Z828⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R (R Z6923 u16 16) u30 30) u94 94),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u49 Z2525 49),Z3860⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4592,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,⟨(R u23 Z1149 23),Z6012,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 Z1931 109),(R Z7315 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5010,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1336,Z6320,Z1336,Z1336⟩,⟨Z2202,(R Z7474 u104 104),Z2202,Z2202⟩,(R u128 Z3186 128)⟩,⟨⟨Z613,(R (R Z5142 u14 14) u78 78),Z613,Z613⟩,⟨(R Z1460 u84 84),(R (R Z6767 u16 16) u88 88),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2327 109),(R (R Z7733 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3633⟩,⟨⟨(R (R Z933 u66 66) u84 84),(R Z5366 u84 84),(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨(R u128 Z1670 128),(R (R Z7002 u30 30) u94 94),(R u128 Z1670 128),(R u128 Z1670 128)⟩,Z2574,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,Z5455,Z997,Z997⟩,⟨Z1784,(R Z7108 u88 88),Z1784,Z1784⟩,(R Z2651 u56 56)⟩,⟨⟨Z289,(R (R Z4766 u14 14) u78 78),Z289,Z289⟩,⟨(R u23 Z1202 23),Z6116,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R Z1995 u104 104),(R (R Z7356 u16 16) u104 104),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u60 Z2960 60)⟩,⟨⟨(R (R Z507 u66 66) u78 78),(R (R Z5068 u14 14) u78 78),(R (R Z507 u66 66) u78 78),(R (R Z507 u66 66) u78 78)⟩,⟨Z1388,Z6420,Z1388,Z1388⟩,⟨(R u107 Z2238 107),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3351⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z5176 u14 14) u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1516 u94 94),(R Z6806 u88 88),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7792 u30 30) u94 94),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4166 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1076,Z5666,Z1076,Z1076⟩,⟨Z1849,Z7216,Z1849,Z1849⟩,Z2731⟩,⟨⟨Z341,(R (R (R Z4905 u14 14) u78 78) u84 84),Z341,Z341⟩,⟨Z1278,(R Z6236 u16 16),Z1278,Z1278⟩,⟨Z2048,(R Z7399 u88 88),Z2048,Z2048⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z557 107),(R (R Z5092 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1410,(R Z6546 u104 104),Z1410,Z1410⟩,⟨(R u107 Z2270 107),Z7610,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3464⟩,⟨⟨Z809,Z5250,Z809,Z809⟩,⟨(R u63 Z1585 63),Z6864,(R u63 Z1585 63),(R u63 Z1585 63)⟩,(R u113 Z2512 113),Z3800⟩⟩,⟨⟨⟨Z161,Z4450,Z161,Z161⟩,⟨Z1111,Z5972,Z1111,Z1111⟩,⟨(R Z1884 u104 104),(R (R Z7295 u16 16) u88 88),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u120 Z2775 120)⟩,⟨⟨Z366,(R Z4945 u84 84),Z366,Z366⟩,⟨Z1307,(R Z6278 u16 16),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7447 u104 104),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z599,(R (R Z5127 u14 14) u78 78),Z599,Z599⟩,⟨(R u60 Z1426 60),Z6612,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),(R Z7663 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5343 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1624 u87 87) u127 127),Z6939,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u49 Z2529 49),Z3864⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4628,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1153 23),(R Z6038 u16 16),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1955,(R (R (R Z7323 u16 16) u30 30) u94 94),Z1955,Z1955⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨(R u65 Z434 65),Z5024,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z6334,Z1343,Z1343⟩,⟨Z2206,(R Z7504 u88 88),Z2206,Z2206⟩,(R Z3209 u94 94)⟩,⟨⟨Z617,(R (R Z5149 u14 14) u78 78),Z617,Z617⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6774 u16 16),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2331 45),(R (R Z7737 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3649⟩,⟨⟨(R u23 Z953 23),(R Z5373 u84 84),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7006 u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2579 49),(R (R Z3980 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4140 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1001,Z5494,Z1001,Z1001⟩,⟨(R u107 Z1818 107),(R (R Z7128 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2681⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R Z4788 u84 84),(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨(R u23 Z1207 23),Z6132,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R Z2018 u47 47),(R (R (R Z7362 u16 16) u30 30) u94 94),(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z2979⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1393,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1393,Z1393⟩,⟨Z2242,(R Z7576 u88 88),Z2242,Z2242⟩,Z3380⟩,⟨⟨Z753,(R Z5196 u84 84),Z753,Z753⟩,⟨Z1573,(R (R (R Z6820 u30 30) u88 88) u94 94),Z1573,Z1573⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4182 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1091 u87 87),Z5759,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1858,(R (R (R Z7229 u30 30) u88 88) u94 94),Z1858,Z1858⟩,(R Z2756 u56 56)⟩,⟨⟨(R Z349 u87 87),(R (R Z4910 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1284,(R (R Z6246 u16 16) u88 88),Z1284,Z1284⟩,⟨Z2054,Z7406,Z2054,Z2054⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z573,(R (R Z5096 u14 14) u78 78),Z573,Z573⟩,⟨Z1414,(R (R Z6572 u30 30) u94 94),Z1414,Z1414⟩,⟨(R u107 Z2277 107),(R Z7644 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3489⟩,⟨⟨Z813,Z5258,Z813,Z813⟩,⟨(R u23 Z1589 23),(R Z6895 u104 104),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2516 113),Z3816⟩⟩,⟨⟨⟨Z172,Z4508,Z172,Z172⟩,⟨Z1131,(R Z5984 u88 88),Z1131,Z1131⟩,⟨(R Z1888 u104 104),(R (R Z7301 u16 16) u104 104),(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2779⟩,⟨⟨(R Z379 u16 16),Z4960,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1315,Z6300,Z1315,Z1315⟩,⟨Z2173,(R (R Z7454 u30 30) u94 94),Z2173,Z2173⟩,(R Z3153 u127 127)⟩,⟨⟨Z605,(R (R Z5131 u14 14) u78 78),Z605,Z605⟩,⟨Z1430,(R Z6715 u16 16),Z1430,Z1430⟩,⟨(R u109 Z2319 109),(R Z7668 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5353 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6972 u88 88),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2551 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4741,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1157 23),(R (R Z6066 u30 30) u94 94),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1975,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z1975,Z1975⟩,(R u113 Z2921 113)⟩,⟨⟨Z455,Z5045,Z455,Z455⟩,⟨Z1353,(R Z6356 u88 88),Z1353,Z1353⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),(R Z7510 u88 88),(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R u45 Z634 45),(R (R Z5155 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1489 u30 30),Z6783,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2337 45),Z7761,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3684⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5382 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1742,Z7043,Z1742,Z1742⟩,(R u113 Z2604 113),(R (R Z4052 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4115,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,(R Z5392 u84 84),Z990,Z990⟩,⟨Z1769,(R (R (R Z7059 u16 16) u30 30) u94 94),Z1769,Z1769⟩,(R u113 Z2616 113)⟩,⟨⟨Z247,(R (R Z4756 u14 14) u78 78),Z247,Z247⟩,⟨(R u23 Z1163 23),Z6084,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1988,(R (R Z7339 u16 16) u88 88),Z1988,Z1988⟩,(R u113 Z2937 113)⟩,⟨⟨Z483,(R (R Z5061 u14 14) u78 78),Z483,Z483⟩,⟨(R Z1359 u94 94),Z6382,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2230 107),Z7526,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u109 Z664 109),(R (R Z5163 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1506,(R Z6794 u88 88),Z1506,Z1506⟩,⟨(R u109 Z2361 109),(R (R Z7778 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4149 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1006,Z5611,Z1006,Z1006⟩,⟨Z1833,(R (R Z7142 u30 30) u94 94),Z1833,Z1833⟩,(R u113 Z2713 113)⟩,⟨⟨(R u23 Z310 23),Z4839,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1218,Z6152,Z1218,Z1218⟩,⟨Z2035,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2035,Z2035⟩,Z2992⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1400,(R Z6476 u88 88),Z1400,Z1400⟩,⟨(R u43 Z2247 43),(R (R Z7597 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3420⟩,⟨⟨Z764,(R Z5203 u84 84),Z764,Z764⟩,⟨Z1578,Z6843,Z1578,Z1578⟩,(R u49 Z2505 49),Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4291 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1098,Z5802,Z1098,Z1098⟩,⟨Z1866,(R Z7251 u104 104),Z1866,Z1866⟩,Z2768⟩,⟨⟨Z354,(R (R Z4915 u14 14) u78 78),Z354,Z354⟩,⟨Z1293,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1293,Z1293⟩,⟨Z2064,(R (R (R Z7425 u30 30) u88 88) u94 94),Z2064,Z2064⟩,Z3105⟩,⟨⟨Z589,(R (R Z5117 u14 14) u78 78),Z589,Z589⟩,⟨Z1419,(R (R Z6584 u30 30) u94 94),Z1419,Z1419⟩,⟨(R u45 Z2307 45),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3540⟩,⟨⟨(R Z825 u78 78),Z5271,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1601,(R Z6919 u16 16),Z1601,Z1601⟩,Z2522,Z3854⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4570,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5998,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 Z1924 109),(R Z7310 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u63 (R u23 Z2807 23) 63)⟩,⟨⟨(R Z401 u104 104),Z4992,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1323,(R (R Z6314 u30 30) u94 94),Z1323,Z1323⟩,⟨Z2199,(R (R Z7459 u30 30) u94 94),Z2199,Z2199⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z610,(R (R Z5139 u14 14) u78 78),Z610,Z610⟩,⟨Z1442,Z6762,Z1442,Z1442⟩,⟨(R u109 Z2324 109),(R (R Z7697 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3619⟩,⟨⟨(R (R Z930 u66 66) u84 84),(R Z5361 u84 84),(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨Z1657,(R (R Z6992 u30 30) u94 94),Z1657,Z1657⟩,(R u113 Z2556 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4125 u14 14) u78 78) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z994,(R Z5410 u84 84),Z994,Z994⟩,⟨(R Z1780 u66 66),(R (R Z7073 u30 30) u94 94),(R Z1780 u66 66),(R Z1780 u66 66)⟩,(R u60 Z2636 60)⟩,⟨⟨Z276,(R (R Z4760 u14 14) u78 78),Z276,Z276⟩,⟨(R u23 Z1168 23),(R Z6108 u16 16),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z1992 u104 104),(R (R Z7347 u16 16) u104 104),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R u60 Z2957 60)⟩,⟨⟨Z495,(R (R Z5065 u14 14) u78 78),Z495,Z495⟩,⟨(R Z1384 u59 59),Z6412,(R Z1384 u59 59),(R Z1384 u59 59)⟩,⟨(R u107 Z2235 107),(R (R Z7537 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3326⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z5170 u14 14) u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1513 u94 94),(R Z6800 u104 104),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7785 u30 30) u94 94) u104 104),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4156 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1014,Z5626,Z1014,Z1014⟩,⟨Z1843,(R (R Z7193 u30 30) u94 94),Z1843,Z1843⟩,(R u113 Z2720 113)⟩,⟨⟨Z331,Z4868,Z331,Z331⟩,⟨Z1261,Z6214,Z1261,Z1261⟩,⟨(R Z2044 u104 104),(R (R Z7383 u16 16) u104 104),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u107 Z551 107),(R (R Z5089 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1407,(R (R Z6534 u30 30) u94 94),Z1407,Z1407⟩,⟨(R u43 Z2251 43),(R (R Z7601 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3439⟩,⟨⟨Z775,Z5240,Z775,Z775⟩,⟨(R u63 Z1582 63),(R (R Z6851 u30 30) u94 94),(R u63 Z1582 63),(R u63 Z1582 63)⟩,(R u113 Z2509 113),Z3774⟩⟩,⟨⟨⟨Z158,Z4430,Z158,Z158⟩,⟨Z1105,Z5960,Z1105,Z1105⟩,⟨Z1878,(R Z7281 u104 104),Z1878,Z1878⟩,(R u120 Z2772 120)⟩,⟨⟨Z360,(R Z4939 u84 84),Z360,Z360⟩,⟨Z1304,(R (R Z6270 u16 16) u104 104),Z1304,Z1304⟩,⟨(R Z2075 u56 56),(R (R Z7435 u30 30) u94 94),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨Z593,(R (R Z5121 u14 14) u78 78),Z593,Z593⟩,⟨(R u60 Z1423 60),(R (R Z6592 u30 30) u94 94),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2311 45),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3561⟩,⟨⟨(R Z829 u78 78),Z5305,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1621 u127 127),(R (R Z6926 u16 16) u104 104),(R Z1621 u127 127),(R Z1621 u127 127)⟩,(R u49 Z2526 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4596,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1150 23),Z6018,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 Z1936 109),(R Z7317 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u120 Z2867 120)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5012,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1337,(R Z6328 u104 104),Z1337,Z1337⟩,⟨Z2203,(R (R Z7492 u30 30) u94 94),Z2203,Z2203⟩,Z3189⟩,⟨⟨Z614,(R (R Z5143 u14 14) u78 78),Z614,Z614⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6769 u16 16),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2328 109),(R (R Z7734 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3635⟩,⟨⟨(R Z934 u66 66),(R Z5367 u84 84),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R (R Z7003 u30 30) u94 94) u104 104),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,Z2575,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4130 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,Z5473,Z998,Z998⟩,⟨(R u43 Z1789 43),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 Z2660 120)⟩,⟨⟨(R (R Z294 u66 66) u78 78),(R Z4768 u84 84),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨(R u23 Z1203 23),Z6120,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1996,(R Z7357 u16 16),Z1996,Z1996⟩,(R u60 Z2962 60)⟩,⟨⟨(R (R Z510 u66 66) u78 78),(R (R Z5071 u14 14) u78 78),(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨Z1389,Z6440,Z1389,Z1389⟩,⟨(R u107 Z2239 107),(R Z7570 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3357⟩,⟨⟨(R Z750 u47 47),(R (R Z5178 u14 14) u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1517 u94 94),(R (R Z6809 u30 30) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R Z2457 u16 16) u47 47),Z7815,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4168 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1077,Z5678,Z1077,Z1077⟩,⟨Z1850,Z7217,Z1850,Z1850⟩,Z2734⟩,⟨⟨Z344,(R (R Z4906 u14 14) u78 78),Z344,Z344⟩,⟨Z1279,(R Z6238 u16 16),Z1279,Z1279⟩,⟨Z2050,Z7401,Z2050,Z2050⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u107 Z558 107),(R (R Z5093 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1411,Z6552,Z1411,Z1411⟩,⟨(R u107 Z2272 107),Z7630,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3465⟩,⟨⟨Z810,Z5251,Z810,Z810⟩,⟨(R u23 Z1586 23),(R Z6885 u16 16),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2513 113),Z3810⟩⟩,⟨⟨⟨Z164,Z4462,Z164,Z164⟩,⟨Z1114,Z5976,Z1114,Z1114⟩,⟨(R Z1885 u104 104),(R Z7297 u16 16),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u120 Z2776 120)⟩,⟨⟨Z369,(R Z4947 u84 84),Z369,Z369⟩,⟨Z1309,(R Z6284 u16 16),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7448,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨Z602,(R (R Z5128 u14 14) u78 78),Z602,Z602⟩,⟨Z1427,Z6616,Z1427,Z1427⟩,⟨(R u109 Z2315 109),(R Z7664 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3579⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5344 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,(R Z6940 u104 104),Z1625,Z1625⟩,(R u49 Z2532 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4644,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1154 23),(R Z6040 u16 16),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1956,(R Z7327 u16 16),Z1956,Z1956⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨⟨(R u65 Z437 65),Z5027,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1347,Z6338,Z1347,Z1347⟩,⟨(R u43 Z2212 43),(R (R Z7506 u88 88) u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z618,(R (R Z5150 u14 14) u78 78),Z618,Z618⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6777 u16 16),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2332 45),(R (R Z7739 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3654⟩,⟨⟨(R u23 Z954 23),(R Z5374 u84 84),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7007 u30 30) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2588 49),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4142 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1002,Z5588,Z1002,Z1002⟩,⟨(R u107 Z1819 107),Z7129,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2682 49)⟩,⟨⟨(R (R Z299 u66 66) u78 78),(R Z4789 u84 84),(R (R Z299 u66 66) u78 78),(R (R Z299 u66 66) u78 78)⟩,⟨(R u23 Z1209 23),(R (R Z6134 u30 30) u94 94),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R Z2020 u47 47),(R (R (R Z7363 u16 16) u30 30) u94 94),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2982⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5077 u14 14) u78 78) u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1394,(R (R (R Z6460 u30 30) u88 88) u94 94),Z1394,Z1394⟩,⟨(R u43 Z2243 43),Z7578,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3399⟩,⟨⟨Z755,(R Z5197 u84 84),Z755,Z755⟩,⟨(R u23 Z1574 23),(R Z6821 u88 88),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u128 Z2473 128),Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4184 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1093,Z5761,Z1093,Z1093⟩,⟨Z1859,(R Z7236 u88 88),Z1859,Z1859⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z350 u87 87),(R (R Z4911 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1286,(R (R Z6248 u16 16) u88 88),Z1286,Z1286⟩,⟨Z2056,Z7409,Z2056,Z2056⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨Z579,(R (R Z5097 u14 14) u78 78),Z579,Z579⟩,⟨Z1415,(R (R Z6574 u30 30) u94 94),Z1415,Z1415⟩,⟨(R Z2294 u124 124),(R (R Z7646 u88 88) u104 104),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3495⟩,⟨⟨Z820,Z5263,Z820,Z820⟩,⟨(R u63 (R u23 Z1590 23) 63),(R (R Z6908 u30 30) u94 94),(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,(R u113 Z2517 113),Z3817⟩⟩,⟨⟨⟨Z174,Z4518,Z174,Z174⟩,⟨Z1140,Z5992,Z1140,Z1140⟩,⟨(R Z1889 u104 104),(R Z7302 u16 16),(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2780⟩,⟨⟨Z380,Z4961,Z380,Z380⟩,⟨Z1316,(R Z6302 u88 88),Z1316,Z1316⟩,⟨Z2175,(R (R (R Z7455 u30 30) u94 94) u104 104),Z2175,Z2175⟩,Z3158⟩,⟨⟨Z606,(R (R Z5132 u14 14) u78 78),Z606,Z606⟩,⟨(R u60 Z1431 60),(R (R Z6722 u30 30) u94 94),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2320 109),(R (R Z7673 u88 88) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3614⟩,⟨⟨Z894,(R Z5355 u84 84),Z894,Z894⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z6973 u30 30) u88 88) u94 94),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2552 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4751 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1158 23),(R (R Z6068 u30 30) u94 94),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1976,(R (R Z7335 u16 16) u88 88),Z1976,Z1976⟩,(R u113 Z2924 113)⟩,⟨⟨Z459,Z5049,Z459,Z459⟩,⟨(R Z1354 u94 94),Z6364,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2226 107),(R (R Z7522 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨⟨(R u109 Z657 109),(R (R Z5157 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1490 u30 30),(R (R Z6784 u30 30) u94 94),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2356 109),(R (R (R Z7770 u30 30) u94 94) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3688⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5383 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1754,(R (R Z7044 u30 30) u94 94),Z1754,Z1754⟩,(R u113 Z2605 113),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z991,(R Z5398 u84 84),Z991,Z991⟩,⟨Z1771,(R (R Z7062 u16 16) u104 104),Z1771,Z1771⟩,(R u113 Z2617 113)⟩,⟨⟨Z263,(R (R Z4757 u14 14) u78 78),Z263,Z263⟩,⟨(R u23 Z1164 23),Z6092,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1989,(R (R Z7340 u16 16) u88 88),Z1989,Z1989⟩,Z2942⟩,⟨⟨(R Z484 u14 14),(R (R Z5062 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1360,Z6384,Z1360,Z1360⟩,⟨(R u107 Z2232 107),Z7527,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3317⟩,⟨⟨(R Z665 u78 78),(R (R Z5165 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1507,Z6796,Z1507,Z1507⟩,⟨(R u109 Z2363 109),(R (R (R Z7782 u30 30) u94 94) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4150 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1007,Z5612,Z1007,Z1007⟩,⟨Z1837,(R Z7173 u16 16),Z1837,Z1837⟩,(R u113 Z2714 113)⟩,⟨⟨(R u23 Z320 23),Z4847,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1227 u56 56),Z6160,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2038,(R (R (R Z7368 u16 16) u30 30) u94 94),Z2038,Z2038⟩,(R Z2993 u124 124)⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1401,(R Z6484 u88 88),Z1401,Z1401⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7598 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3432⟩,⟨⟨Z772,(R Z5206 u84 84),Z772,Z772⟩,⟨(R u63 Z1579 63),(R (R Z6848 u30 30) u94 94),(R u63 Z1579 63),(R u63 Z1579 63)⟩,(R u113 Z2506 113),Z3767⟩⟩,⟨⟨⟨Z139,(R Z4306 u84 84),Z139,Z139⟩,⟨Z1099,Z5838,Z1099,Z1099⟩,⟨Z1867,(R (R Z7257 u30 30) u94 94),Z1867,Z1867⟩,Z2769⟩,⟨⟨Z356,(R (R Z4916 u14 14) u78 78),Z356,Z356⟩,⟨Z1299,(R Z6264 u16 16),Z1299,Z1299⟩,⟨Z2067,(R Z7426 u88 88),Z2067,Z2067⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨(R Z590 u16 16),(R (R Z5118 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1420 60),(R (R Z6586 u30 30) u94 94),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2308 45),(R (R (R (R Z7654 u30 30) u88 88) u94 94) u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3546⟩,⟨⟨(R Z826 u78 78),Z5275,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1604,(R (R Z6920 u16 16) u88 88),Z1604,Z1604⟩,(R u49 Z2523 49),Z3858⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4572,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R Z1146 u94 94),Z6000,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z1925 109),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2816 120)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4996,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1327,(R (R Z6316 u30 30) u94 94),Z1327,Z1327⟩,⟨Z2200,(R Z7468 u104 104),Z2200,Z2200⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z611,(R (R Z5140 u14 14) u78 78),Z611,Z611⟩,⟨Z1445,(R Z6764 u16 16),Z1445,Z1445⟩,⟨(R u109 Z2325 109),(R (R Z7701 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3620⟩,⟨⟨(R Z931 u84 84),(R Z5363 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u128 Z1658 128),(R Z6995 u104 104),(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u113 Z2557 113),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z995,Z5434,Z995,Z995⟩,⟨(R Z1781 u66 66),(R (R Z7086 u30 30) u94 94),(R Z1781 u66 66),(R Z1781 u66 66)⟩,(R u60 Z2642 60)⟩,⟨⟨Z277,(R (R Z4762 u14 14) u78 78),Z277,Z277⟩,⟨(R u23 Z1172 23),Z6110,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R Z1993 u104 104),(R (R (R Z7353 u16 16) u30 30) u94 94),(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R u60 Z2958 60)⟩,⟨⟨Z501,(R (R Z5066 u14 14) u78 78),Z501,Z501⟩,⟨(R Z1385 u59 59),(R (R Z6414 u30 30) u94 94),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u107 Z2236 107),(R Z7546 u104 104),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3328⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z5172 u14 14) u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1514 u94 94),Z6801,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7787 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4160 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,Z5641,Z1042,Z1042⟩,⟨Z1844,(R Z7196 u104 104),Z1844,Z1844⟩,(R u113 Z2725 113)⟩,⟨⟨Z333,Z4881,Z333,Z333⟩,⟨Z1275,Z6222,Z1275,Z1275⟩,⟨(R Z2046 u104 104),(R (R Z7386 u16 16) u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u107 Z554 107),(R (R Z5090 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1408,(R (R Z6536 u30 30) u94 94),Z1408,Z1408⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7602 u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3460⟩,⟨⟨Z776,Z5242,Z776,Z776⟩,⟨(R u23 Z1583 23),(R (R Z6852 u30 30) u94 94),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u113 Z2510 113),Z3794⟩⟩,⟨⟨⟨Z159,Z4432,Z159,Z159⟩,⟨Z1107,Z5962,Z1107,Z1107⟩,⟨Z1879,(R Z7293 u16 16),Z1879,Z1879⟩,(R u120 Z2773 120)⟩,⟨⟨Z363,(R Z4940 u84 84),Z363,Z363⟩,⟨Z1305,(R (R Z6272 u16 16) u104 104),Z1305,Z1305⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7438 u104 104),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨Z594,(R (R Z5122 u14 14) u78 78),Z594,Z594⟩,⟨Z1424,(R (R Z6594 u30 30) u94 94),Z1424,Z1424⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R (R Z7658 u30 30) u88 88) u94 94),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5340 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6930 u16 16),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u49 Z2527 49),Z3862⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4616,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1151 23),Z6020,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1939,(R (R Z7320 u16 16) u88 88),Z1939,Z1939⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨(R u1 Z414 1),Z5014,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,Z6330,Z1341,Z1341⟩,⟨Z2204,(R Z7502 u88 88),Z2204,Z2204⟩,(R u128 Z3195 128)⟩,⟨⟨Z615,(R (R Z5146 u14 14) u78 78),Z615,Z615⟩,⟨(R Z1462 u124 124),(R (R (R Z6770 u16 16) u30 30) u94 94),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2329,(R (R (R Z7735 u30 30) u94 94) u104 104),Z2329,Z2329⟩,Z3639⟩,⟨⟨Z936,(R Z5368 u84 84),Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7004 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2576 49),Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4132 u14 14) u78 78),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z999,Z5475,Z999,Z999⟩,⟨Z1807,(R Z7110 u88 88),Z1807,Z1807⟩,(R u120 Z2666 120)⟩,⟨⟨(R (R Z295 u66 66) u78 78),Z4774,(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨(R u23 Z1204 23),(R Z6124 u88 88),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2006,(R Z7358 u16 16),Z2006,Z2006⟩,Z2971⟩,⟨⟨(R (R Z511 u66 66) u78 78),(R (R (R Z5073 u14 14) u78 78) u84 84),(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,⟨Z1390,(R Z6454 u88 88),Z1390,Z1390⟩,⟨(R u107 Z2240 107),(R (R Z7572 u88 88) u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3359⟩,⟨⟨Z751,(R (R Z5181 u14 14) u78 78),Z751,Z751⟩,⟨Z1518,Z6810,Z1518,Z1518⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4170 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1089 u87 87),Z5691,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1853,(R (R Z7218 u30 30) u94 94),Z1853,Z1853⟩,Z2743⟩,⟨⟨(R Z347 u87 87),(R (R Z4908 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1281,(R Z6240 u16 16),Z1281,Z1281⟩,⟨Z2051,(R (R Z7402 u30 30) u94 94),Z2051,Z2051⟩,(R u60 Z3067 60)⟩,⟨⟨Z565,(R (R Z5094 u14 14) u78 78),Z565,Z565⟩,⟨Z1412,Z6560,Z1412,Z1412⟩,⟨(R u107 Z2273 107),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3467⟩,⟨⟨Z811,Z5253,Z811,Z811⟩,⟨(R u63 (R u23 Z1587 23) 63),Z6891,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,(R u113 Z2514 113),Z3811⟩⟩,⟨⟨⟨Z166,Z4476,Z166,Z166⟩,⟨Z1127,Z5980,Z1127,Z1127⟩,⟨(R Z1886 u104 104),(R (R (R Z7298 u16 16) u30 30) u94 94),(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2777⟩,⟨⟨Z372,(R Z4950 u84 84),Z372,Z372⟩,⟨Z1310,(R Z6286 u16 16),Z1310,Z1310⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7451,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z603,(R (R Z5129 u14 14) u78 78),Z603,Z603⟩,⟨(R u60 Z1428 60),Z6620,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2316 109),(R Z7665 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5347 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1630,Z6949,Z1630,Z1630⟩,(R u113 Z2549 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4688,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1155 23),Z6044,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1959,(R Z7329 u16 16),Z1959,Z1959⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z440 65),Z5040,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,Z6340,Z1348,Z1348⟩,⟨(R u43 Z2214 43),(R Z7507 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R u45 Z631 45),(R (R Z5151 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1466,Z6779,Z1466,Z1466⟩,⟨(R u45 Z2334 45),(R Z7754 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3656⟩,⟨⟨Z960,(R Z5376 u84 84),Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7016 u104 104),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2602 113),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4144 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1003,Z5593,Z1003,Z1003⟩,⟨(R u107 Z1827 107),(R Z7131 u104 104),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2688 49)⟩,⟨⟨Z300,(R Z4790 u84 84),Z300,Z300⟩,⟨Z1212,(R (R Z6136 u30 30) u94 94),Z1212,Z1212⟩,⟨(R Z2021 u47 47),(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2989⟩,⟨⟨(R u43 Z525 43),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1395,(R Z6462 u88 88),Z1395,Z1395⟩,⟨(R u43 Z2244 43),Z7586,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3412⟩,⟨⟨Z756,(R Z5198 u84 84),Z756,Z756⟩,⟨Z1575,(R Z6822 u88 88),Z1575,Z1575⟩,(R u128 Z2477 128),Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4236,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1094 u87 87),Z5766,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1861,(R (R Z7239 u30 30) u94 94),Z1861,Z1861⟩,(R u120 Z2762 120)⟩,⟨⟨(R Z351 u87 87),(R (R Z4912 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1287,(R Z6254 u16 16),Z1287,Z1287⟩,⟨Z2058,(R Z7411 u88 88),Z2058,Z2058⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨(R Z586 u16 16),(R (R Z5100 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1416,(R (R (R Z6578 u30 30) u94 94) u104 104),Z1416,Z1416⟩,⟨(R u45 Z2299 45),(R Z7647 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3496⟩,⟨⟨Z821,Z5268,Z821,Z821⟩,⟨(R u63 Z1591 63),Z6915,(R u63 Z1591 63),(R u63 Z1591 63)⟩,(R u113 Z2518 113),Z3823⟩⟩,⟨⟨⟨Z176,Z4526,Z176,Z176⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5994 u30 30) u94 94),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1890,(R Z7305 u16 16),Z1890,Z1890⟩,Z2785⟩,⟨⟨Z381,Z4979,Z381,Z381⟩,⟨Z1317,(R Z6304 u88 88),Z1317,Z1317⟩,⟨Z2176,(R (R Z7456 u30 30) u94 94),Z2176,Z2176⟩,(R Z3179 u64 64)⟩,⟨⟨Z607,(R (R Z5133 u14 14) u78 78),Z607,Z607⟩,⟨(R u60 Z1432 60),Z6724,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2321 109),(R Z7685 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3615⟩,⟨⟨Z904,(R Z5356 u84 84),Z904,Z904⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6977 u88 88),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2553 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1159 23),Z6070,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1979,(R (R Z7336 u16 16) u88 88),Z1979,Z1979⟩,(R u113 Z2928 113)⟩,⟨⟨Z474,(R (R (R Z5057 u14 14) u78 78) u84 84),Z474,Z474⟩,⟨(R Z1355 u94 94),(R (R Z6366 u30 30) u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2227 107),Z7523,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u109 Z659 109),(R (R Z5158 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1503,Z6786,Z1503,Z1503⟩,⟨(R u109 Z2357 109),(R (R Z7772 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3690⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5385 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1755,(R Z7054 u16 16),Z1755,Z1755⟩,(R u113 Z2612 113),Z4084⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31479 ok31479)
