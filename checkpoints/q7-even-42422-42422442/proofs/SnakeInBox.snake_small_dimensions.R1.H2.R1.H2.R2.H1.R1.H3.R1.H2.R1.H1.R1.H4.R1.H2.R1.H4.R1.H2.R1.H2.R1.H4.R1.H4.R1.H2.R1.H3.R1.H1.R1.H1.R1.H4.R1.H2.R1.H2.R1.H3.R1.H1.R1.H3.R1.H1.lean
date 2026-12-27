import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s14460 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 93469494558756) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 483371) (lf 909391) (lf 774702701744455704)) (node (lf 15944059559947) (lf 99740291179273090748661770) (lf 3342661) (lf 92365419511836)) (node (lf 10671546503) (lf 522468140216131604) (lf 837756396002107422) (lf 7822347315643144585246)) (node (lf 1400875) (lf 1990819) (lf 13087260768) (lf 918833288486420532))) (node (node (node (lf 9463472261) (lf 1900648) (lf 9463472261) (lf 9463472261)) (lf 483359) (lf 16443662549) (lf 756688308737998872)) (node (lf 2080514063) (lf 130306960662733) (lf 94560953065488) (lf 954863182198259740)) (node (lf 10671579283) (lf 2023575) (lf 837761893560287267) (lf 7379517376979811090472)) (node (lf 7315234829) (lf 15369543845) (lf 98959536390160) (lf 918834387998048310))) (node (node (lf 11208351879) (lf 125908377215173) (lf 7785480280) (lf 819738703521300504)) (node (lf 1220629) (lf 113813078204559) (lf 878301993096364056) (lf 6346436652957855711262)) (node (lf 1368227) (lf 1007691) (lf 819754092724666420) (lf 810742497369554988)) (node (lf 102816619602099) (lf 7047028777) (lf 819747494782369808) (lf 954875279644983372))) (node (node (lf 110512261243017) (lf 1646665) (lf 3195139) (lf 756691601501437980)) (node (lf 117110136283269) (lf 5436448841) (lf 107214866432028) (lf 7379517371482252951582)) (node (lf 8412526037914533249156) (lf 6241755165) (lf 927848738104918074) (lf 954857687458938924)) (node (lf 134702322573477) (lf 9224444023324234301610) (lf 900819985864507408) (lf 114358605185036)))) (node (node (node (node (lf 1335429) (lf 97867541135396) (lf 1335429) (lf 1335429)) (lf 102816283967642) (lf 16040935630) (lf 918817891967795224)) (node (lf 42334217707533) (lf 13893197963) (lf 3162467) (lf 837764092583575580)) (node (lf 13745371906056) (lf 1098999269854716052) (lf 954849988058570782) (lf 86869875097630)) (node (lf 129205167022219) (lf 7047258149) (lf 810731499300257808) (lf 954862085505450036))) (node (node (node (lf 10000375941) (lf 134154378182736) (lf 10000375941) (lf 10000375941)) (lf 1040439) (lf 16443416757) (lf 7379472332187444281368)) (node (lf 86871016292486) (lf 8707854109071898132676) (lf 107214597963792) (lf 918836583665713180)) (node (lf 12550627467) (lf 5973385289) (lf 107213659029544) (lf 7527109343968265453608)) (node (lf 130303739076749) (lf 15638257863) (lf 116553869918224) (lf 954863185017077814))) (node (node (lf 1122313) (lf 8412634141899923931268) (lf 8523833403) (lf 7822257240352062128152)) (node (lf 15944596496389) (lf 1071971074416656526) (lf 900827138058944536) (lf 6641602572536254922782)) (node (lf 88255274414894044227608610) (lf 1810635) (lf 927848737702264884) (lf 819749696624312364)) (node (lf 133603213631667) (lf 128108541542568) (lf 810742494416699408) (lf 1114120))) (node (node (lf 900812294652502148) (lf 3837319128084159971336) (lf 3326211) (lf 837756396002066460)) (node (lf 954862087049461892) (lf 5436448785) (lf 116561319460892) (lf 819742000042917918)) (node (lf 100616656707719) (lf 106994141370981130044981282) (lf 954873085252239432) (lf 7822239241346715402292)) (node (lf 134152566751396) (lf 13429720636300764741676) (lf 100064014286864) (lf 130851414065166)))) (node (node (node (node (lf 1597575) (lf 1392682) (lf 1597575) (lf 1597575)) (lf 3959857197) (lf 7248609360) (lf 6346391613663047041048)) (node (lf 94567463469188) (lf 59928551661581) (lf 3178861) (lf 94566456066076)) (node (lf 48380189507592) (lf 581655) (lf 86869874597918) (lf 7379472340983537303592)) (node (lf 8633913990596238000266) (lf 15906709733) (lf 918817891967762448) (lf 7600896327959819272246))) (node (node (node (lf 13221666949) (lf 130855843250256) (lf 13221666949) (lf 13221666949)) (lf 581699) (lf 8523800691) (lf 6715425574329711493144)) (node (lf 44531361898505) (lf 8707854107422429315212) (lf 13087014928) (lf 109959619084316)) (node (lf 17044175241230) (lf 794713) (lf 900814488306286627) (lf 900812290893873192)) (node (lf 129753983303820) (lf 15503777959) (lf 810734797835190288) (lf 7822338323837052616762))) (node (node (lf 40133852274697) (lf 5302198343) (lf 16846315707) (lf 900803496814116888)) (node (lf 29139004465157) (lf 5436465229) (lf 107212585041944) (lf 7822194193255813709854)) (node (lf 125905692598437) (lf 1663131) (lf 918841538581725238) (lf 7822257251347178405932)) (node (lf 8929061901273685835922) (lf 16846266603) (lf 94566456066064) (lf 90169349013516))) (node (node (lf 11476770955) (lf 7969930299079227113608) (lf 3227941) (lf 86869874556956)) (node (lf 2080579607) (lf 6510223377) (lf 756691603313459230) (lf 7600896314765679738910)) (node (lf 1035927981061849222) (lf 1876163) (lf 112163273048140) (lf 7527109350565335220276)) (node (lf 531454995955236886) (lf 15906676909) (lf 954865381221548048) (lf 114359142055956)))) (node (node (node (node (lf 1597587) (lf 134151828045866) (lf 1597587) (lf 1597587)) (lf 173726729928748) (lf 2007157) (lf 6346436649659320827928)) (node (lf 112161729912964) (lf 114912724082829) (lf 3187075) (lf 954862082686615580)) (node (lf 2080612379) (lf 2023641) (lf 810740295393411107) (lf 6715425583125804515368)) (node (lf 3020251149) (lf 16443613413) (lf 83571339624464) (lf 900819987475267638))) (node (node (lf 2617319431) (lf 1613893) (lf 135805928259766) (lf 810731504266543128)) (node (lf 10403094675) (lf 495439944778072078) (lf 810731499300347928) (lf 113258154016796)) (node (lf 1294488) (lf 729113) (lf 94564442988588) (lf 92367433236520)) (node (lf 909351) (lf 860261) (lf 954849988058529808) (lf 954865382027067450))) (node (node (lf 92919001325703) (lf 15503794375) (lf 2007261) (lf 927825094578389016)) (node (lf 117108257235091) (lf 6510223439) (lf 107212987154460) (lf 6862999530218191224862)) (node (lf 125906229502117) (lf 6510321741) (lf 954870335600754742) (lf 900814491930394668)) (node (lf 3557072917) (lf 16040943819) (lf 954862082686615568) (lf 107761535320076))) (node (node (lf 13624270987) (lf 1663051) (lf 3277117) (lf 837761893560287260)) (node (lf 10268893319) (lf 14027423944) (lf 810734798842003486) (lf 7822320294045380313118)) (node (lf 92919873962120) (lf 1990891) (lf 113262784921678) (lf 837768495193604148)) (node (lf 1107986125593821334) (lf 8523735147) (lf 109959619084304) (lf 130851816718356))))) (node (node (node (node (node (lf 1106053) (lf 1343524) (lf 1106053) (lf 1106053)) (lf 3959840811) (lf 8523735119) (lf 810731499300290584)) (node (lf 15944059559941) (lf 13893214411) (lf 3244363) (lf 92367432777756)) (node (lf 12282224791) (lf 134704470204565) (lf 837756396606275614) (lf 927828393113272350)) (node (lf 3959791659) (lf 8929278100447367282850) (lf 83564762955792) (lf 7822347327737772490804))) (node (node (node (lf 10000343173) (lf 1933420) (lf 10000343173) (lf 10000343173)) (lf 1040443) (lf 16443662517) (lf 6641602569237720039448)) (node (lf 43432789811215) (lf 130306960629957) (lf 98966985670672) (lf 100062001020956)) (node (lf 10671579275) (lf 135254427353238) (lf 837761894164414504) (lf 7822239234749645635624)) (node (lf 95119232770189) (lf 7047274535) (lf 100059182235664) (lf 7822347328837284118582))) (node (node (lf 13355835527) (lf 117111478853765) (lf 2056315) (lf 7379535382582227583000)) (node (lf 15944596496403) (lf 131405532717199) (lf 837753097467224088) (lf 7822176178857304195102)) (node (lf 1400995) (lf 614427) (lf 878301994975412276) (lf 810742499382820908)) (node (lf 133602945179827) (lf 128108608430249) (lf 837761893560287248) (lf 954876379156611150))) (node (node (lf 756688309476966532) (lf 57729259970569) (lf 3252619) (lf 774706000279355420)) (node (lf 810731505810817156) (lf 44535388905489) (lf 109964249595932) (lf 7527091324072197799966)) (node (lf 8412526040113556504708) (lf 14832804045) (lf 954870335869190202) (lf 94566456492076)) (node (lf 134702322573461) (lf 1941613) (lf 918834384642424848) (lf 7674728317161321299980)))) (node (node (node (node (lf 1597573) (lf 134151425392676) (lf 1597573) (lf 1597573)) (lf 137451504287914) (lf 16040902862) (lf 954846689523630104)) (node (lf 42334217805837) (lf 8634004080183119200394) (lf 3228003) (lf 900814488306286620)) (node (lf 396330512580509704) (lf 1098999269653250196) (lf 954849988058832926) (lf 6641602578033813061672)) (node (lf 837764100167843978) (lf 7315693637) (lf 819738698689216528) (lf 98964503003188))) (node (node (node (lf 11074117765) (lf 130857722298476) (lf 11074117765) (lf 11074117765)) (lf 8523276319) (lf 1103514964915290292) (lf 7822194189957278826520)) (node (lf 113259295359110) (lf 8117504253868195217548) (lf 102265520603152) (lf 954865381221548060)) (node (lf 1946329101) (lf 729173) (lf 810742494416699427) (lf 7822257249148155150376)) (node (lf 95119165653132) (lf 15638257831) (lf 6442680336) (lf 100064014630966))) (node (node (lf 13745036271623) (lf 8412670170696942895236) (lf 2056435) (lf 837753100017549336)) (node (lf 29139004497941) (lf 1071971074416623758) (lf 918841536568459288) (lf 6715389548831227346974)) (node (lf 88255274414894044026257412) (lf 2056413) (lf 107214464090164) (lf 819749698637578284)) (node (lf 133602945163411) (lf 128108541313192) (lf 819749693805658128) (lf 127552476479496))) (node (node (lf 5033271307) (lf 128107132035271) (lf 3350935) (lf 900806791724777500)) (node (lf 954862087250813060) (lf 6510223433) (lf 13087014940) (lf 819742002056183838)) (node (lf 127005875314855) (lf 1892581) (lf 109964250038344) (lf 819754094670823476)) (node (lf 134152566751380) (lf 15906726093) (lf 900822184887795728) (lf 90169885884436)))) (node (node (node (node (lf 1204363) (lf 107763548586026) (lf 1204363) (lf 1204363)) (lf 3959857181) (lf 16577896691) (lf 6715326495137909162008)) (node (lf 112159649513604) (lf 3394561239868911419404) (lf 3244397) (lf 819754091852234780)) (node (lf 10268876937) (lf 974871) (lf 86869874860062) (lf 7822194198753371848744)) (node (lf 1053944578863022218) (lf 16443580645) (lf 927825091356721168) (lf 7822257256844736544822))) (node (node (node (lf 13221798021) (lf 130857453863016) (lf 13221798021) (lf 13221798021)) (lf 1614019) (lf 8523800679) (lf 6862999526919656341528)) (node (lf 43981606076428) (lf 8707854109071898083468) (lf 13087260688) (lf 954875276826345500)) (node (lf 10671579279) (lf 6510288921) (lf 918828887084204067) (lf 900812292907139112)) (node (lf 129753983254668) (lf 9076870068535266164902) (lf 819741997224149008) (lf 918836587021303866))) (node (node (lf 40134926016521) (lf 6912811079) (lf 16846250171) (lf 7822338305145354944536)) (node (lf 46731190509573) (lf 44535523155985) (lf 107212585287704) (lf 774706003769131038)) (node (lf 99517145063557) (lf 2056347) (lf 927848737836482614) (lf 837764095133827116)) (node (lf 1482805) (lf 15906726091) (lf 819754091852234768) (lf 93467883945996))) (node (node (lf 13624254603) (lf 8560226109437932765320) (lf 3309861) (lf 774711497837576220)) (node (lf 1677910023) (lf 114912858317001) (lf 774706000279396382) (lf 7822257243650597011486)) (node (lf 1384489) (lf 1925351) (lf 112163273293900) (lf 7600896326860307644468)) (node (lf 100617260679318) (lf 15906480301) (lf 102261024309264) (lf 129752305074196)))) (node (node (node (node (lf 7158066364012550996100) (lf 1458226) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 483383) (lf 7852679253) (lf 6715371531134182948888)) (node (lf 1171471) (lf 130305886871749) (lf 3219847) (lf 98962489376796)) (node (lf 1946378259) (lf 1777815) (lf 810740296400142376) (lf 6862999535715749363752)) (node (lf 7315234859) (lf 15906676933) (lf 86863432089616) (lf 900819989488533558))) (node (node (lf 9597689991) (lf 46734412161093) (lf 64878971519064) (lf 7527091320773662916632)) (node (lf 12013707411) (lf 495439944778039310) (lf 810731500307120152) (lf 116554675683356)) (node (lf 303139) (lf 14564368585) (lf 94566456066083) (lf 6715425585324827770924)) (node (lf 909327) (lf 860233) (lf 86869874556944) (lf 954865384040333370))) (node (node (lf 110511187370119) (lf 13490512007) (lf 1941725) (lf 954846690329395224)) (node (lf 99516071190661) (lf 53331750412305) (lf 107213658325020) (lf 7822230222052832739358)) (node (lf 6641602578041397330052) (lf 6510321693) (lf 107214598307894) (lf 918828888426643500)) (node (lf 7852171301) (lf 16040943787) (lf 98962489376784) (lf 129751768203276))) (node (node (lf 11476885643) (lf 5302231115) (lf 3350935) (lf 900812289282998300)) (node (lf 12282175639) (lf 64327135043605) (lf 819741997224189982) (lf 900806795349000222)) (node (lf 127554691580068) (lf 1925315) (lf 116556688949283) (lf 7822320306140008218676)) (node (lf 135252212498582) (lf 8523735143) (lf 116556688949264) (lf 134150351650836))))) (node (node (node (node (node (lf 1138821) (lf 129753378816036) (lf 1138821) (lf 1138821)) (lf 102816351084699) (lf 131407344877774) (lf 819738698689249304)) (node (lf 24740957921293) (lf 15772262603) (lf 3342667) (lf 810742494416699420)) (node (lf 12282159239) (lf 1098999269854716100) (lf 918821190502735902) (lf 954849988864278558)) (node (lf 102815948431499) (lf 7315726437) (lf 711652306021711888) (lf 927840487741177908))) (node (node (node (lf 11074084997) (lf 1949806) (lf 11074084997) (lf 11074084997)) (lf 8523309087) (lf 16443547861) (lf 6715389545532692463640)) (node (lf 5301739535) (lf 130305886822541) (lf 107214463729680) (lf 100064014286876)) (node (lf 12550660251) (lf 1777753) (lf 900812289282998307) (lf 819747499614322728)) (node (lf 130303739125925) (lf 16040927463) (lf 102258473926672) (lf 927841587252805686))) (node (node (lf 13356032135) (lf 117111747289221) (lf 8523833459) (lf 7527109335172172431384)) (node (lf 29139004465171) (lf 1071971074416656582) (lf 837753098071392280) (lf 756691605259616286)) (node (lf 1466531) (lf 1007643) (lf 837768490630152227) (lf 6863008545114027376684)) (node (lf 102816485367955) (lf 128108474212521) (lf 927833887449874448) (lf 113258154164302))) (node (node (lf 900803497552822404) (lf 3837319128084159971396) (lf 3260675) (lf 810734797835190300)) (node (lf 954846693886673028) (lf 6510223437) (lf 113262784528412) (lf 7600878300367170224158)) (node (lf 1368103) (lf 1810645) (lf 107214866743354) (lf 6863008549512073887796)) (node (lf 134702322458773) (lf 7315742797) (lf 954863182198259728) (lf 93468018163726)))) (node (node (node (node (lf 1138823) (lf 1359910) (lf 1138823) (lf 1138823)) (lf 137451504287898) (lf 7382859856) (lf 83569326391320)) (node (lf 112711552835723) (lf 1679437) (lf 3309923) (lf 954857684640038940)) (node (lf 48380189523988) (lf 729111) (lf 954870333990141982) (lf 6715389554328785485864)) (node (lf 1053944578930204834) (lf 7315693605) (lf 837753097467133968) (lf 7379535399074901999670))) (node (node (node (lf 13221601413) (lf 134156257230956) (lf 13221601413) (lf 13221601413)) (lf 1040415) (lf 1040503) (lf 774702705234247704)) (node (lf 113260302033034) (lf 8707800064226900869260) (lf 107214866432016) (lf 102261024309276)) (node (lf 414347110381682700) (lf 5973385241) (lf 819749693805658147) (lf 837761896110571560)) (node (lf 129753983303844) (lf 16040911015) (lf 8455946256) (lf 900822186498523194))) (node (node (lf 13745036271621) (lf 8412670172895966150788) (lf 2056427) (lf 837753102030815256)) (node (lf 46731190542357) (lf 1071970524325265550) (lf 927848735823216664) (lf 6862963501421172195358)) (node (lf 99517413531813) (lf 1810587) (lf 107214464335924) (lf 7379535393577343860780)) (node (lf 8929043885775664726162) (lf 128108407095464) (lf 837764092583575568) (lf 81373255860236))) (node (node (lf 9597722763) (lf 128107668971721) (lf 3211529) (lf 954849988058529820)) (node (lf 1237015) (lf 53331750363153) (lf 13087260700) (lf 7379535385880762466334)) (node (lf 127005875298439) (lf 1925349) (lf 927853686511222860) (lf 819754096684089396)) (node (lf 134152566636692) (lf 15906726061) (lf 918836583665713168) (lf 93468420816916)))) (node (node (node (node (lf 1335435) (lf 129753781469226) (lf 1335435) (lf 1335435)) (lf 3959791645) (lf 16443662515) (lf 7822131139562495524888)) (node (lf 112161729912970) (lf 3984911095072614334476) (lf 3285391) (lf 837768490630152220)) (node (lf 972861642219094152) (lf 64877092192278) (lf 107212987940894) (lf 774711501327269928)) (node (lf 1417261) (lf 15638241477) (lf 954846689523597328) (lf 837769592691966006))) (node (node (node (lf 7231862348606289805445) (lf 8560226106682844512324) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1630403) (lf 16577880247) (lf 7822230218754297856024)) (node (lf 43981606076424) (lf 495439944778072134) (lf 107212584484888) (lf 112158642372636)) (node (lf 87421510402190) (lf 729161) (lf 927836086473162787) (lf 918826691416653864)) (node (lf 909355) (lf 1908841) (lf 837756396002066448) (lf 7822347331036307374138))) (node (node (lf 40134926082057) (lf 4899528711) (lf 2056429) (lf 918817895323631640)) (node (lf 46732801187861) (lf 53331750412361) (lf 86863767650332) (lf 774706005782396958)) (node (lf 125906229469349) (lf 137453719077018) (lf 954863182198259747) (lf 837764097147093036)) (node (lf 3557187621) (lf 15906726059) (lf 837768490630152208) (lf 97865930522636))) (node (node (lf 10403045515) (lf 8560262138234951729288) (lf 3227943) (lf 810740295393411100)) (node (lf 3691192343) (lf 14027440332) (lf 774706001822973982) (lf 837756398552432670)) (node (lf 57727112241189) (lf 1990887) (lf 954876383787122766) (lf 7822257255745224917044)) (node (lf 135252212596902) (lf 1067481769849749676) (lf 102263037575184) (lf 130851816718356)))) (node (node (node (node (lf 4630585349) (lf 1605700) (lf 4630585349) (lf 4630585349)) (lf 3959873567) (lf 7852564565) (lf 6862945483724127797272)) (node (lf 1140973579) (lf 130305886871693) (lf 107212584452112) (lf 98964502642716)) (node (lf 1946378251) (lf 2023623) (lf 819747494782369827) (lf 7379508369780556333096)) (node (lf 3020201997) (lf 15906676901) (lf 92361661317136) (lf 7822338321638029361206))) (node (node (lf 11208302727) (lf 97926681079912863791333380) (lf 7919796312) (lf 7822239225953552613400)) (node (lf 12013756563) (lf 114912858300559) (lf 819738698689306648) (lf 116556688949276)) (node (lf 319523) (lf 14564368537) (lf 107213927465004) (lf 6862999537914772619308)) (node (lf 60475958411278) (lf 860201) (lf 774711497837576208) (lf 102263037886522))) (node (node (lf 110512261111943) (lf 15503843527) (lf 137455329968348) (lf 954846692342661144)) (node (lf 117108257235077) (lf 5436465169) (lf 107214463729692) (lf 810734800788160542)) (node (lf 8412526040113757855906) (lf 6241820749) (lf 107214598553654) (lf 918828890439909420)) (node (lf 7852171285) (lf 16846250155) (lf 98964502642704) (lf 130851279847436))) (node (node (lf 13624500363) (lf 7181279307) (lf 3178821) (lf 927833887449874460)) (node (lf 10671546515) (lf 522468140216131652) (lf 819741998096760862) (lf 7822338308443889827870)) (node (lf 127554691580040) (lf 1925283) (lf 116556688949315) (lf 900818889976905780)) (node (lf 1531963) (lf 8523735119) (lf 8456503312) (lf 8781587009179482718228))))) (node (node (node (node (node (lf 1204357) (lf 130852890460196) (lf 1204357) (lf 1204357)) (lf 138001260109995) (lf 16040935654) (lf 837753097467166744)) (node (lf 42333143965709) (lf 15772278987) (lf 3318163) (lf 819749693805658140)) (node (lf 1253401) (lf 990910679573102740) (lf 927848736225869854) (lf 954849990877544478)) (node (lf 129205167038635) (lf 7047258181) (lf 756688302966505488) (lf 954862083492184116))) (node (node (node (lf 13221568645) (lf 129755526299716) (lf 13221568645) (lf 13221568645)) (lf 450591) (lf 16443547829) (lf 6862963498122637312024)) (node (lf 113810124955783) (lf 130306960629901) (lf 100066497314832) (lf 900822184887795740)) (node (lf 12550627475) (lf 6510288981) (lf 900812289283219496) (lf 7379535391378320605224)) (node (lf 130303739125901) (lf 16577798375) (lf 109955994845200) (lf 954863183003811894))) (node (node (lf 7305658333200028598407) (lf 125908377182341) (lf 8523833451) (lf 7600896311467144855576)) (node (lf 46731190509587) (lf 936862535504150670) (lf 878304192119652376) (lf 756691607272882206)) (node (lf 29140078370853) (lf 67076383916058) (lf 837768491234181172) (lf 7822239236948668891180)) (node (lf 102816619585683) (lf 128108541542600) (lf 92367432777744) (lf 116556689047636))) (node (node (lf 900812294652502150) (lf 3246987285079943315464) (lf 3293443) (lf 819741997224149020)) (node (lf 954862087250813074) (lf 53331750395921) (lf 116559171977244) (lf 7822239229252087496734)) (node (lf 88859811120682653817520134) (lf 1810637) (lf 107214866989114) (lf 7379517383576880857140)) (node (lf 99517749035156) (lf 7315497005) (lf 100062001020944) (lf 1163278)))) (node (node (node (node (lf 1204359) (lf 97867943788586) (lf 1204359) (lf 1204359)) (lf 137451504222362) (lf 7382827088) (lf 83571339657240)) (node (lf 112711552835717) (lf 42336231399437) (lf 3342691) (lf 94564442800156)) (node (lf 48380189523976) (lf 974919) (lf 107212987695134) (lf 6862963506918730334248)) (node (lf 1053936882281627786) (lf 7852564549) (lf 900803493189845008) (lf 7527109351664846848054))) (node (node (node (lf 11074183301) (lf 114362363281476) (lf 11074183301) (lf 11074183301)) (lf 565315) (lf 974903) (lf 774702707247513624)) (node (lf 113260302033030) (lf 8707854109071898132620) (lf 113262784528400) (lf 102263037575196)) (node (lf 1302559) (lf 6510288969) (lf 837764092583575587) (lf 837761898123837480)) (node (lf 1062944631225090188) (lf 16577781927) (lf 756691601501437968) (lf 900822188511789114))) (node (node (lf 22541666230281) (lf 1630279) (lf 2056379) (lf 7822320290746845429784)) (node (lf 46732801155093) (lf 1712209) (lf 954870333587488792) (lf 7379472335485979164702)) (node (lf 95119098552453) (lf 2056395) (lf 900827140072210486) (lf 7527109346167288709164)) (node (lf 8929061900174174208146) (lf 16040960235) (lf 94564442800144) (lf 7674512144379207122956))) (node (node (lf 10403029131) (lf 8560262142083443769540) (lf 3326217) (lf 86867861291036)) (node (lf 1677910035) (lf 5436416017) (lf 756691601501478942) (lf 7527109338470707314718)) (node (lf 1035920284480454790) (lf 1990885) (lf 954875284275494988) (lf 7379535397975390371892)) (node (lf 1499191) (lf 15906676941) (lf 927843783054671888) (lf 1212436)))) (node (node (node (node (lf 1597579) (lf 130853293113386) (lf 1597579) (lf 1597579)) (lf 3557138461) (lf 1126035163149394098) (lf 711652312464211992)) (node (lf 918828891447050372) (lf 130306155323595) (lf 3252619) (lf 918833285130780700)) (node (lf 1269787) (lf 1777863) (lf 774711505823563816) (lf 774711503340535848)) (node (lf 3020251173) (lf 15638241445) (lf 83569326358544) (lf 837769594705231926))) (node (node (lf 1006706695) (lf 1663171) (lf 16577781943) (lf 810731502253277208)) (node (lf 43981606060040) (lf 360331405865566222) (lf 878288798956634136) (lf 954876376337989660)) (node (lf 1302681) (lf 5973286937) (lf 94564442800163) (lf 954855488435683368)) (node (lf 319503) (lf 860263) (lf 927828389891653648) (lf 927843786276061242))) (node (node (lf 79791760605869319544422404) (lf 13893181639) (lf 2007277) (lf 7822347312344609701912)) (node (lf 99516071190675) (lf 44535523123217) (lf 86865915133980) (lf 6715425577628246376478)) (node (lf 99517413499013) (lf 6510321749) (lf 954863182198366262) (lf 900814489917128748)) (node (lf 3557187605) (lf 16846282987) (lf 927840484519739408) (lf 1146892))) (node (node (lf 11476787339) (lf 8560262142083443753096) (lf 3244349) (lf 819747494782369820)) (node (lf 10268893331) (lf 14027440328) (lf 810734797835231262) (lf 837756400565698590)) (node (lf 92919941079177) (lf 1892547) (lf 113262784675918) (lf 837768493180338228)) (node (lf 135252212596886) (lf 1957999) (lf 918844280247222288) (lf 97866467393556)))) (node (node (node (node (lf 4630618117) (lf 1704016) (lf 4630618117) (lf 4630618117)) (lf 8523309111) (lf 7852433461) (lf 756688306724732952)) (node (lf 1140973575) (lf 130306155323589) (lf 107212987154448) (lf 837769590141796380)) (node (lf 3959660571) (lf 1630359) (lf 819747495654899752) (lf 810740300359565352)) (node (lf 7315234853) (lf 16443547813) (lf 94560953008144) (lf 918834385984782390))) (node (node (lf 10134610055) (lf 117111747322053) (lf 7919698008) (lf 819738701508034584)) (node (lf 801725406134829203) (lf 131405666967695) (lf 819738699561877528) (lf 8456503324)) (node (lf 1351843) (lf 14564270233) (lf 819754091852234787) (lf 7822230229749414133804)) (node (lf 1466419) (lf 7047028777) (lf 810740295393411088) (lf 954873080621727816))) (node (node (lf 92919001325701) (lf 13893165191) (lf 69827176611950) (lf 83571340214296)) (node (lf 117110136316053) (lf 53331750395977) (lf 107214597963804) (lf 810734802801426462)) (node (lf 8412490009117514285188) (lf 6241820701) (lf 900827140340645946) (lf 954857685445673004)) (node (lf 99517816152213) (lf 15772246187) (lf 837769590141796368) (lf 134149814779916))) (node (node (lf 1155085) (lf 5167996939) (lf 3227973) (lf 954855485616750620)) (node (lf 12282159251) (lf 414379549934518292) (lf 878301993499017246) (lf 918821193858514974)) (node (lf 127554691563656) (lf 1990851) (lf 116561319805012) (lf 7822338320538517733428)) (node (lf 483379) (lf 1040495) (lf 756688302966538264) (lf 8781713109969049321492))))))
set_option maxRecDepth 524288 in
private def p14460 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7ae0e0885503d607a405c8486878b10b421e43c387860f141c148bb809e22ea46dc0a311b60ae2476c343052923ae097813891d303d4086810f018201240f5817d037e05940f848e782fe09d442385bc91cb239431583330ebd239619683270c590ade1cd824882630adc098406d80da0242471c257058911061de844091c30d5c19388d984760bfa125c24b07360aba13fc8d908b909f613f827d10ad11d623a83e891bf0c5c18f811487470e8c00048838136220c16643a185060b32126c3a104990ade18882b691bb0fbc22e48db868604c2468c25705e90f3e1e783f482f700f40bd48c3810e234238ac0f50e2911e6016824882cf11e40b34267866e106418582391186099a46cc34f05612266216889891af11341aa487d883221f246ac333019e07d2469c10d062610f244cc3fd08bd0aa6154806d113123461b0812d06860a4a467c0290121233621a81c3082d232e15a88c98682117a229c12503821c2c106820908a621ba463c42d08bd231603b80ae91870c4408748c18622099a45fc3e3081922d620c88b485170f5c161828a917b03d408748878776221a242c1050909229e0788881823204c20fac35703e903f607e801a90ef10a4182485f8616214c0f6485788ce119224dc339114e1c5224cc16910ad125620c830a891b00cc1d0816288db07040f94297852e0d52230c46108d912260118027060d121607f801a89070d7c440448186ae21da23dc14310bd08f60a18494829308bc11e413b827605220a5c13b0295118624d8460874711ec1d1446988f612021b4c49909120da2232c48d06d10a06241828087471214140400188d200020b3c465000104f61d1813d02cd01a619d836300d120ee217883a911b0d9444644978282125a437c14310dd11ae0a0846a8763050c1d84847873e211a426c145109911460a184508813050c2044163827e058a0b0c13f02c1092e119824a82bb04fc0ae415f827e057a0adc13f02b505c60a081708317050c0c5416f828205ba145c2370515092611982488327050c0c9418d828606320c8c1430321063e0a1818e839f05140e741d1828a07420e6c145039920e60a288389093050c424425984b20c8a45dc333021d22e614182ae91630084031488d884a223243dc0cf10f5216e08181f688ff216c23f43c1809202da02ac33900aa0f0445848b7885e10f2452c2d5114922d60608308889b1134225838291670d341a9845c9163229c08748af8802103a456c42f087d1c4e19e871284830c14034824107e922ae065835f10f7107c43d48a980a602da453c313087d2296128826891270d84449426584760992243c02f01c9119e000848708cd1c4e2148712815f050c057461986ca1862451c0cb02192286027810e913f0bac207487d81820c0242ac44f10f90c3601080908223050c42a410982220c34084489d885a1c5a44dc32b01aa107c1af830085af0f0419a805304a20b5c1344899805a024244bc331112310bc38b488d84820c1238bc3bd087d123e1b28429091d1c56196888c8e270d9406f470f8672043228bc5170e2d1c2e08186c1824a04d228bc42d0a2e224438745bd863e0c740fb4517889e16f421687150662145c11686c10206049409a820d041e01dc0e0818f0e160f5421e832108321c4c44ac36508b9224e043812c8ce70a0c1aa4321866219ca0fac41f060107ce0f9832103e9221e443843a91231124388c3ff08bd1c361a5834d04190afe15f80ac8ce7107c21e4619867a0c222dec70d0ce616f411386c08b7b10bc09b85bd0e2a186419880f5047e03040668713087a043c20c80510e22223e19d836506112236066810c81bf037c184488b866a22261dd843e910f0c3c134410b80a2042a442c3ff081d08fe199810c80d308fc182406780ce000c034488387ee103a440c0cd060121fe0e0820890fb0704106487b865a0c0243cc1c103ed21de193830090eb012405a487386c608fc18343b180e202ba1d7c3b1075e0c8a438c3db080d0df61be8373007a05ba431c0710121125e1d58862813301ec1aa4095812a001404c4471892e11c224ac3d5031911e624a847890df01dc0c7486d86de0de41fa429d853a0a9c1aa486b86ea0dbc1e4486986760c8a433c031060603a2432c129024e006a431c04102e121861bc840690bf01040c7837302e12176093820c88c311840004497892e11da42dc4970925123e19d830885470a8c14d835488eb0da4248849909110936119824c88d701040b7446388c611d21e9c36908d6123a1e8c3d107a60d5242cc383003605b41c1801b086e215e08281fa90ab0f540c74853846600cc1d0824890a308cc01983a104950d261ea83f485670c6c0fd42ad85660d24156484f892e11fa426c415039d212e09f80330742057a424c3df00fa0642245c46309160da2057c3db031d02b6056800d015d211e20a81e108550e5e0be8179072e0f1a1e6c07906a90f2e1e6836b079511461ee818e87b3114c228838284ef20fc09a8123003509ce13b831704e50f5e1ec83d706a9211619f811490870d6c096484184f60a4a163c25705060bcc163440b889e1172204c3db0325082e2058373081108261058353041120fe07e8121026920f61c983c687df0fac1f7838287e30fb41f8838290770ce421e407380de01cc1aa48398176073241bc0290125) (ReplayFast.packedGroup 6 0x184422426585c20992420c2d31081259e1a288c692cb0ba404483e705290e461c883c692c71094184480b87760b842074161805605820ecc1d9101509760b8825d075a0b324b0c37106ee0f1a24bc179092e05fa49ac377046a0dec11b893492bf089c3d5424d806609324aec02f1295256e0a681ec887b10f40f44959886e10d41f8406580ca01740bf495787ce02243ed407d80fa064a4aac145038e21624a9c953044a08743d549538f7a08ac3ca485f8852217a0ebc1d7103520f60bf8179075620f24a8c3bb0f7d253e02788bc929b05340d9471d877a1c7218dc0bb0419073e18c831b03ed03fe0f981fb01fe073a4a5c39d02c523460c2820e82c30e7c0b0478d845a08843de406580ca05fa159c78d00a2177a0bdc319056501960bd806484eb0cc4469427384ea2344139494984760bf2164c2c9059a095c17c485f86120cec42f48e586da23924a3c339021e10fc0248945876a05f24a1c45d04830cec120494187c6106422e47df900a065c40a44e987ce103212dc1c5017d03de3ef82fb0f9902fe07b80be808f096c02344e789ce13a400d467b877619ea46cc14d03a307b40f3841503a10d761ae88d8914703d445148a186722282220c339088107d619881f4917b0ce445e409780e2025a49fc07703152236193835705fd14d60f2853485970cec446428985960b2412f8288927b0bac208492f838205540a9892e85170d5403c828a92770494227836706a924e602880b4926f063c107490386ee0dc41e442d185a2240a49ac407059924ce1198235067e09d248cc919035924c60a6817e925f07cc0b4816b10ca0f64106492d829a07a2190c42d064124ae1b08337047624a606682fe915b0ce4456492786f6063a492c2210da9248e0ef820c923f062c0c68005123d069e03881a6924300f403149138056244a48fc36d02bd2476038818a923700ac0af41f9807a05ba0b6c16d03f1202621682508fef04644214249844608b4366402790a60924013817e83ab07543fb81d9101107560eb81d50fd5235e20082d90571232e20a81cc85ab0d9c46b425184a20b5420188ca923306340c980710365245e1de83bb0e61025e0d1802b012d00560c981aa8013002400a80908cf70ef433d471d87761c7248ac3bd0a2d10f60f680bb03a104ce198843c80eb04cc03a80a892270e740af4719877a1c62354c087016d022e354808b010a17b2354c5a501121aa22f1c08b010a178a488c02b02b5243e06687ee8407206c1018810921b0cc438b490b873a0572484c0850be5164617882e50b21241e038809291df0ccc4774905805e0c2a45ac02f00660c1a444c3311111043619c883b116a0432481c27b052923f618288fd06112406092813891ff0c2418280bb11fb00c4071434b86960d3410742898512006a439c33b10e500b6014802d060d14b619c852c91eb049410648e786360c7c13a48e586f210aa40cc1a3041d03c6078806a8ebf03d4035473f81ea08fa314c2170001189e227820c8c4b02840594623824e073207ec10101f9172e217842d0d4914ee1dd86e08a7314e40cb819d0fa514e63e88199100114de3ef8199103114d60178533873e058a195c227043608a437b426d86620cac19c865a84d709b413583228a630ea41d3832286030d5c180452f81ea0432296c3bb115914ae216842f0f511286216842f0c81119619c843f062604321fdc005031d069e0d381108747061c1c1416781ea1c3a075c1c10e19039e0278108800f03ac00380e681e7021c42140cf875605c2000c0cf000203cc3a3876102ce088c3a841678c56113c0b386d1024a114c106873f038e032c07387ee82cf08b43b040f391ca1d7c31580f5107610bc456823f08320ed41de80cb11fa145a035c0cb047d00061fd80cf06be2394000862f1136188c03580ef8446189a035c62f085a07ac0e08487083207cc18082fd0876030411c83b507760ef40f386290a2e05dc473400187f6033c47281390002173c3b180cd06be0c0420f806b0e82114c3a9406b885a14e429b80cd021a042407780f3009a2402000c0cf11ca0fec09c80cd06be0c0417f838f0836226c11780cd06be08fc084849b062603bc0798049003a0ed41dd83b7000207f422985c90e8614ac0b34001847208bc1af80010746047c224806b025a117c2508531010e0ff4139853305e614d21d1c5cd0a5e059e1d1812d043202040b343a3868a047422f846708c9000611785d10a761d5408f812d010e02040a4846900010a3e015809080d708bc1af811f089204b41a3845f003e01ac14783a287f7239406781390a5a0fea245c07700350fee31783f984521892140c3fb07f2122c140452d8b96033447a835f05fe08bc086810901da0c4c07a80ef01e60124027804d0a5a145c24d83b512021d1447f817c92030d7c08f8449025a0d1c22f808701020e8e1fe83f9074523fe2278125041e04d423dc07708f5172e38a85ca91eb1c543a543d391ea1b52025c3d30096000247ec8e90e7d11961fc846491f7033411f48f9846e0d5247bc053016923d611186cc91e7028405a48ef80a222f243cc355041e1a361ef807d031d121e18d831910f1033e34788e50c021a343488357027223bc2438301019e1a1434488f1824a2152243c4870d13088c34448ef8d2208a434344878d1a10640f5841f0d09)) (q (ReplayFast.packedGroup 6 0x94616e897880bb0ba4274404780ba011a122c2e7016508fe1b1824482eb203440181751041028e0ae815b06da00140c8408386be020c069812c8127028c2c0822d0125028e049823f045a12cc20080a2815714bc2ad40938126160419f80ab047e08dc13d84b08157024c137856481270cfc09b826f0156024c2168566812709bc055823f0126157c12885668157024c11f8237002e00441e080ab0e160dc4404893b0ae612bc26484a104a2134a16bc1df03c20c2a049c32f078208fc16c832f05ae10140058019002e004404984e706621254119823709be14bc49d82fb05ea20ba049c32f092a0b5c04983a50e2a12a2049c495046e24ec2a8800b002e024c04388a485af1014197823f001608dc00c8017093a0b6c1e084cf1276132c04980e5096a210404382fb05ad101619783c1065e101424f84950905127e1988301092a20ec26f448390761562202c32f092a13041bbc42f02650c060668300865f09bc26385490ac60cbc005801901ca09bc2b3823f06f60ddc20283fd0ff10f061b2827486e315a4271854f0e2a132219fc23f0a1e0b6424f833f0a2909ee49d827b0ae10cfe1fe85e4865f033427042d785ea1f3a137c23f04de1394276426f847e1584198800b0032139413784d30426085416b80e50afe033424184190a9a14f40f6814d135614a216bc561047e0b64272826f0a9215ac1dd88ae84df08fc2b084e50966085429e826f12c215ac1dd82d7065e14a4024821312621532137c23f03fa158416c84e50966085429e811f00320ddc1b8826f05ea0d9c1f9898d00fe210c06082130a9a0cfc1e483c112650cfe17088d884df0cfc119823504de09c403089028ac308fc27285808aa701fc47645518aa21c542b745498676141e1b282330016006418383050852038a272c449113113361938948895f13b42bf892b0ad509d62278274892b005c00880ab0e1509d609288f8847f08fc2a4827506ca139444d857484eb08fc2a4823304ea133409b85070aee139444d8575067a0c1418380c10fee01fc257856d08ae263213ac23f020e15dc2a482330016006427280e3019622ac13a84950ae908fe11f85750af213342b0855301ea15dc47d84e4847f15e426685610aa603d4119836508520c2c060823f0aed15862b0823301d6121c43b856109ca15e426683390aea07ac0668419060215da2bcc579026e08b428345618ac2088c2bc49b1883226be19883c48adb002c00b80930ada021c2bb82e7114b0bd43f0432f865e22924d6c365060926ae4868313047d26a606080f2819f05e4067817e82e305c41cb444b87c6102a211c4230895269e16382c8934b10d40e481f693470b9c35449a1813602ca23ac40d088a111c23a499f810e1892085c3370215267645a8532882b0eec36741e3882a078a131c01d04c509ee201827a93370cf4182499986c62332237c00d012111a6234846f00ad24160ca8094821b03d4086404b809a012a466c0331209112e22588cc932f021405948398842113c41c820c927308e446148ed86be033409648d1867609c2420c361010e2102133c26701820422424c36506a917ee1b386728bcb029415d4389810a02da1c3c051071109fe1b383f304fd05060a2814103e5098e1c382628bb3021c476884283b721241ea8099032101e603c80aa83b3076c0ee81d88b73006c43288d08b530d9c1f9840a8b2b10b43e843a5874a179411485fa874b16e42ca83a50bb216a42f8c0cb000e1fba2dcc1370b7208b42fd43a5874a17ec478822d0b71019600d83b500c90e962fd82230be105be1d28939080d0116022816e811b0234047801a932b0eac2354993832a0fd249cc36d0791018e006800500c5078e0f18838850f0a1c16648c987fa0aea441c331087d0226173808901651fee216842f0ed91f4619883bb08750b4e3e882d281bf0cf406f4035867600d21eec3dd03211f460cf819d0fb50b4e40281a10fa10ae61ee818c84f709ec16980a5057102e605c80e28fd70bbc49c430f85da24e215dc2bb05720c3c46440a385b6028a131c26302910f7e0d2894a83b71fec0ed87ea817f049c05f42fd864e0bf21aec32906b901f61ef807c816302c4441492f827e24ba469c33911a5264603f82ae931f0eb4438496f80ee25ba29ac53512ba11724c6c23704660ac24aac1c912a9262e471865093130304170498780c20cfc4738114930b096c2118383084e096a4c1c07f07810bde15882ad05060bda4c0c05912d102fe0e380be80b7016c422497f87e6117217ec35705f925f6221845c848b091418343a1844e1e5a127c09b07ee093c1d048db84421de2051c0a311b525ee0a781b2917f0124498488780a2221a157c28305e6238c15783f7117d25e6050840111b7236c18882ba91c70a0c17988e28263028c098493d877624f24bbc3eb031d223e20c83c4871b1064447430986120c2c19d885281d302ec01780e882770e3409d489f8776227a12dc8cd11b9035e06b825a92eb0cfc06e803492e7034c42b404782d2011a4b8c3bd081d1dce0a2814304111dc63b882c70ee52256214889490bf0d9442f439987360e64182425b824e096a125c24b05550e2617680b682970e240a5496f808202a24b6c02d012500d61218489005a22d401a4727877a1c9a12cc43704b125ae244811492d303ec08a42e181f6) (q (ReplayFast.packedGroup 6 0x14f415d80cb0ebe03cc2ab855506860d1408d811d07fe221414a84af016e117c1c283e5013e0134218843310ad035601482c1074a021c0db822905ce0ffc44280d5016e01741da80491262043a0dbc7a901ea14ac25781b703e107ae385809b01920e920a5c7c7029608a43d3414b80520b040208139074a0ba404389a10e150356391826d062622ea064c0870489023e1a783510419010602086ab011e001c3ba80d50fdd023e020808f0d561eec216802905820d64172890d0e560e940648751110a0ed445f86a881930b041d2808707ce259402e899705a209e41fb809b05921ed2020c0c900821102064c441056a023c0f580290582085421c82f502060e9408f80f3042a088c17280c90186021c0e9857b0afa02cc354809b014a027c04e804f00a204d43e184670e6e1efc1a88473029a095c058814b1005023e04787b88a1306ec206443984461d82014c439051a00a428644398a16142414680290f7204943e3865b0d76113c10682290f4e070400384390f0d142e14680290a161f1a286c7c7026e142e11687048a130a34014808f84461f1a014c029011e110611186bc811f00a4047813705eb088c1108706855f10b4486408f855e00a416082b504420bd40208223011e08543b0408f82060fcc0478353026a026c1d282f1016a02cc027807f129a1cda047c57f06ce050408183f308ba10642208737129a0e9403f808f05e212bc16e809b0f7e011c13b40418446010217ac2230e0d0ad6111865c855f00a40f5c21b04461ea2020c2130f1100a6014804103bb04dc0f94041808207aa087c10f0ec101d60ee83c480830b0401482b5055e04dc286814101f60b04227870707fe01d436d81c1090e11b442a887f0b7a0ebc43882f5074a01041438701092302943f4407587fe142428583a505e210344638885088e11141dc83b706d2124410b83e88083010403a443f81420c461788996855f08b41b38331074a0bc412880a10c4a1f0c440807f06260abc4a8843e856b04dc18881370569100e11486e6857708a43b4410f84521d1a014c2c1021e00a4355860b06660d9c22786bd03e60494385820f00ee0f1420c840b0b5225da0f9c6bd045a19b20b5c8a1062624320b2c40305b20aea014c165021e0b04014816b03d71eec160836707fe231c22183a505e210341f189b108b905ae38588f10136001c1d2816b08721e220b5c36702d60ffc3f582f105761dec05989910f0505ae06588d3083216a4314402980521eec11686f2805300a438388a701420e92014c55103d61064116885506a207040f9836708461dcc28684410d8624bc0b5816903ce0fbc432803100520ac22a8c22d0db6032c10b86d111a610642d441658582043c324865d089e0d9c1ff8413024a1c2c0b2820d01360e9420680b3132e0f8c03f862b0816211c0d94413845a18520b2c2f10749043e087879304521eea087c2c1021e113c2098125041a06fc2a8865d0f5203d429588970e6e07c40b289468aa315442acc2290d4115461d2822905e210b413685550aae113c092820d05820d9c21683ff110a117c20683b507720edc223844507c60da4205849103c20fa40bf80490711153e114863c88270ad4188c7a9044e1c1a15ac229045a1b9a136c90d0e45043e08787930d5619243af8774821f0d9c227853d0826049410681bf127619cc13c826d074a153c15a85cb0d421adc17880f507fa25c4087867f03e222b4024816512890ad6114876905e21e8c03583fd06220ad22a7c44f06ce0494339820f000e18d4250865705e20ff444481331106193c20c83b5057611740ec809b05460f7c01288e70d8114f632e87a90d7a1d7c3c44413882614f4199822d0dce228c36d453d8d4208ac33644138c7a08ac30a42c185821ec411187c085831acc160877f082617c4329443981961fba209c7c1026e104a160c2c10f8223c4209c22d0df90b063e082290f3908de04287d680f32474169404380860d541608078846b104c21c4093846a08dc1628092833f067c402819b1001067e0cf87de8a631f5c0d088228a5f071442e450f92a61ba437a821f0e11133e267821304221a3a267c753042e1ab20c8c0710321105e1fd815e832f20440cb88028703133c3c682230e11075e0eb87ee83970e0421a801b0396105a273c7430e7a089436444e384361eaa267c78d0de9035606a80cb0c91051e0a38802899b0cf4265c365091a26744d6430b86ca0c2a264c0fb022a0c640fb4175875e14c40ba403586ca00d2263c1130046038a258c2f1016912be17880b2893f0494107449586ea2182249c36712fd049e1a8812710ce0ac207cc33b04b1016e07c805a85ef0fcc1b382f68907077445b447f810a22a2235c23905f90e2e1c5801f08fe0fa2072c00701ca07a20c6c18f0d1a0634094835485170a2c09a446386ca258a00fc38b003e0522215c3630ce50aae1b382aa872b05ac0fd4305872a0e4c1824249849224943aa440588ae07b20fcc17703f105660ac81a103361f4a0acc7db03322052054c15903d10046008801701510b06160835486e30e4c215433f88c6124a072c0bb01c903de07b87d886030c9c180432d865a24a2082c3590999011e0828046866b24d404941a98352244a197c46b06e621ba17ac3671309096e1b3825a85bb0cd4443427b82822162137c3651285) (ReplayFast.packedGroup 6 0x23b404d80a500a20d0c3d2879b12ca0b1c3d041018f2e14b40b38715038a1eba04cc21b086901562f4852d02ce1c54080400b80ca23c4081814b0016045c1a1811f026a17d404d810f019212bc18787b70f6601fc3d7836707e60bcc45c400b8282108c1ad8055046e0cb40a6800b05320d94060812d00fe25340d584550131002e014830111da106403f80e5129a002c1f8423782d614a411b802906ca096c133873284b7108c1914237819a0c0416888ed1126106411c807f04fe1cd202ac141084612cc02a825d0b8d01561de89ab00aa126c080c0c1020217e20a5c8f100ca052c2fa875505e20c441c4809b014a01443db87af058e025411b414b823e052c10a800108520d94133875900d21d744d4885e829708542e8406586660ffc1118229085a231c1a283410886052c12d82a9029a09b425485df094e049403242a985520494107868d109200a416888ed0472000403f85e303420aac167840c8553177c3a282f1021e0c4402e83890f22026c3c782c70565096e1ff88c7088a111c2218345085a243411485c10a3e1474171414b87fe231c11188f10846040c0a0831f065a052c0a6825b095a09b6178846684b7110c1a2826d07e200a42a9894c829705041ff88c7088e110c1a28223113e052c178840d07c6225401480cd05a223b444980850715052e44f8423095a17342f582a9081a13a41f185ed112a052c12d42a9895a0b6417285ef0bda0d9c1f782a8863f0ffc4638445088e110c1a2842d121a088c2e185210a460b8e1788885113e10341db83b907c60da444a847d00520b4400f88ec8513074410742878e2a03344d5872484bb053419683f104af253448c807f06da23b417180288297052c01441d18d1a212401441c581820406247802881df03bc08081c50c82166444b82f10c420534233846b080220fc32c81d10c9a049422780cf0bf60124354865483a305340fe811f03a2030444988430caa01fc1f981b2838b0cc41f3814d07fe071411484670b1507161788404820303bc47884230206050408084d30c9a166408f82f1038a0534196846707e20fdc200894d1232196403f80b3108602dc04d80c100920a1c4ad8257107907162cc82f10c4225c41fb84010cb206ec144410191e20ffc111858d05e225c430e814d08cd03be07781c50c8218bc2cc8897042a0bc418886210c9a026c0528125089e1b0432c8389041e0c7c08080490d1a09744a280b0838b03bc1fc83ff038a0494227820f0d1a1014178822909d224ec31d44058452162a1f3c3ff07ce0bc411489710c350f9e2c588910b0d03be47880ef0c5e085432640ef81de07161ff822308720214178840d01660f9c04d80a50c8a191c44f82c70c850196067820d041e07140c280650046006c01d80fc80cb05344ad8405083206cc21d802100c9033e0a680cf092e1102235c09b10ea125a233c40f081a0ed41f1817f130606ca144c0c9016a1954144898a8883040436044398b1a088c2cc42a985060bcc16382a91171091e123830a860b24fc182818a886b1d2c10a86a485df1fcc41382fb10590b060a1848b04ed099e177805104ce0b02219c339083e0f12218c2890e65105e1ea81a5073a105a213c3d5047a113c0c6400980120fbc04a4413800611ba201c195031d0a3e03881a3051d0fee0ca809087d305740ad836d07f50f9630780510d6103f607e813487bb009449043d985e20b9417585f6878f0e6c23c4399809e0e621d8c3ff03250e961ff84010f890e8e27187bc873301443984337877619aa0c9c4010d7102661ea807d0132064a085c051066e042a1cac195081611741ee819e8637038c05c831a869306541a4435f867a12344ce899a86930b4c29c839906910d761e883f486b3226c31b427184160bcc138435184461cb216ec3d905b9042e460810a869f10d40e4885a867f226c014413d87d20cfc09e432d886e0e52191c2cb0676096417140e5829a03920dfc1c1037d0c4e0a881b2860b048c09a42b7856e06ca17ac30507910ba619d88fe84d709ac1e340e581ca256a171c44d04d90b761d1820e8523256422e428980a2014c310409381260a2200fc291003d0b461af832c847f0cf411f42c9885220e2160c2ef05b90aee039896c81b30c141e340bf81b202fa15ac2db119106be01688b5035d0a66214895a852b1094205426d87e22252122c92d09260514226423f81ba08fa0f4c2090c46083a0dbc1b703d105b60c381850706006c21b816c8153109c054415788d60ac206dc0db02ae079a0f9c2e300a61aa20f8c299012907ae1a2889283bb036c0ab81ec837f053449681b790fa079a022c323075e01120b0c7b306ba1eba0a5c419060104ce0d68161036104761d882d2821f029446b4041877e103a014c02903ba0102014c041026e047438384030082047401482c1021e0e9409b808705ca1c1c1ff88c712e2202c1a286c30df22624421411d8052043c16083a5010e0b9c312411b877a2212087c50d0081035603080ce809b241c0d64041809a1af42ac804101aa013435d870b11e2026c0038699074a00a416082e70d7a10b4099841903b209341ff84af081a0a4440e40d583e60136020804d0cba196c01482c101aa07ac2a740d5809a104c32e404d808204e42278125041a06fc01482c1029607ac01482c1074a0b9c043836101aa)))) (q (q (ReplayFast.packedGroup 6 0x42420c83b5009223fc205833b034a05fc390405191a611941dd841905d21782013c00f00720ccc01188a30196012c092844f041e0834005806b11aa234c4d5846507760424076802908320ed4024813506ca23fc23d88c5062e0c6419d83b3072e1c82011c0390096002c01180510e2a22b441d816700520ed420c80c106ca04342d4830b08160cec1cd80270e3901460258125089e083c011818500a21dcc007800b0eda150c29f854105e20ffc442871903fa09b404d814f01f9008e028803900960494227820f00461c540e840238016003c0258125089e083401c873b05e202144cb838701361d9c41f81cd11960de41378029000e1f5c06680230fe10146007800b0bba08a42e9404b801e00e4199804b0196084c45187970bbe0c84469802902121064159806906761e3c4d6823905ce230a025c00b0072003c02880a7001600e400780510096086c0bb40a78eca23bc38a876f0052015619d81c480a317742e9821f0ba9003e0078125089e08340e4820f0ee600e40538103016a061c028832d017501460078125089e083c05380390196015407380b5030e08340e4870b01361dcc08188d500520d940858043086e21a408480510862149c29281fc816b0494227820f016a00e202ac039001e0494227820d0392083c3b980a70206015419680b5030e02ee08580c2816b113c34688490185015601c800f014e032c02a80bb024a113c1078187007208340e4870b0ee6040c46a802906ca21240858043086e21a404d80b508560af416183d907fe20c202ac00f024a113c107870b00ee029c0058054817726ac2e340b582ca0abc2e240558d1a063c1f480199092239400381d8801f00e4053800b0196084c00780b502820154081832d01860d944698465021210641da804900a205fc0a8814f02020c2407180190176113414881f68203124c034855f0899030e46a8028816b032c07382130e5e0bc4190842d11a611944458029021210641da8727009201a419d827312721ca202ac0cb042e084c3aa8321085a234c232888b05e200a40848419076a1d340248069067609cc49c874e801f040c25684ab0bea0c8421688d308ca2434014888b021210641da85c306ca17ac024832d00d20cec1658273089a23f4121845d001e004c090805507e20d72053c0b5024a113c10681c9041e1c2c03b809b0ee6029c01c81030016030c19688710202061c0858029000e0c0420c85a9027a03243c0413d819a0ffc3fa410b87820d941f882950705040601c800b0d1a04440c78849000223940148007010a11740668367012a1f32061c101037a146c28c81fc816b029c01c8103001602d4196814106b6012c3bc854d023e08543a180c3025a03cc03f878106ce0fcc0d981b102a201f422682b1092608e4446810b00521df418188728187153406080cd00520d94133877d067621cc1658781089a021c15d87d680970bc40e3804b07fe088c2a385450279012e0e382f101860ffc11188850a8e15141db83b9118e07f411d8447088a027402589a2838f0bc410a8085132e0e1c04d80a507fe1dbc2748770816b029c01c800b016a04060b5871e816b088c0b5871a814f00e4081800b06b6128c2ee84a5085a0abc2df832d016a0494227870b069e0834107809b038e01dc438816507fe175c22f80a7068a0b04080812d00fe072c1f8897a8397172434681110342212400387fe8203113c10780c1019a00a4424810105ba1a320dec04f096104f646381eb0475042e176810a816b175411185dc8073072c092800b089e083401c80b50c72190444d8331094200a41b288b7083223fc19d88890ca102d605a803903960494227820f00160bc4198813d113600a4424868d032a08a41ff84bf097a0606463823b068a021c03a8842827b08a431840b5880a00e60e58125089e002c385809b007218e444d802906ca212413c859911ae032432c86730ca900e60e58125089e083c385809b03e208dc44d802910921a340ca81ef03020bc41ff8885118e25c420680c9037a02d41dc8447007204f20f8c23703960494227820d038e1c2c10787730016226c014884906ca0cc424e80770136010c1ff81650b26029c33982bd0586006c2c8807503e21ff42c78031098e234211bc1cb0e16026c0058589097612e40fec2f101920c4411d41cb83fa19340e5842d0662130c262858d05e2085c11b807501e608ee44283ff07720edc23a88c6846f0d1438841fd8426072a0f8c42d1111072e00586390016088c31941c586ca04320bbc76d04261e5a02bc0c91346027c04e846100ad05b642982b6820b0d6c470823b05be04141298255018e0a4c20d841d04f9052e05282db132d049e217883b083222b41da88e8821f0ca41324101884a091a077c17707b9039638984cc81c30a941e34099828605b2032c34d024d01561bf81ca804702540f8893a801703bc032800b00aa0bc40b58099021e0404092844f0ee6083c0c2802306ca0f0413388950296069414c846b01c203f2011c02906020a1c20c80e512b6008c067410f82d60bc40fe811f021e00a4214836504ce052c0a6829908d610f4060833506de0dd40b38893048a1e820a5c7250e660cec086410f8e2a033418082d111da224c20c823900fe09fc3d0409980aa02640808125089e0a24178835b0e2a1d2c04283110712) (q (ReplayFast.packedGroup 6 0x120c0b3406580ca031411485fc818b08a407140b3807204e405982290cbd02ce00582290c1d027e2c285970016160a032c8eb007300e40328137013e1ba2032c03901aa04dc04f8039826e019405982f1032a031400e8365066200e437588b7019a1064195844b0819031633382290ce102ce2d982290b75019606880d300ca089c11682210f2d0196050833d0e260bc406288810192089c05980ed045a12c403f87a100920fcc2d4811500ca0b22068c01d018b089c070408186721c5a01cc1070e2608a433384fd09f61b5c04080d1018a00e2071c5bb001616b2070c22d0d49035611687aa81a7089c11685e8819b06d40dd81b910221f9c4b7880c80cf0f2c0338399122e1f2a063c5bb044616d205dc6930456199201bc313006d02d611680b184421aba01ec1370016187a00ac03d06fa03bc03188b1002902961118668813f08a44af8708813b1afc2e5890c812b084c3c540838d5e1a7c115866880bb089410f866680af014411186a480a708a41d14051843608a4357404d90d60dc2025c69b0c1a10cc35f4031889e124c1b2899b0c32102c070803102d90106341867506421a02009c22d12bd003600b800d000a004c013401180220cd201bc773036206cc0c28187029e0e0c242832c804f1dcc2dc401f8312083a00ec029009a00741788027089e226c00f80370142094431283110192010403f87430f02124c1f98367050610640ab4037809a00a400e822d003f0c9c1ad889b05e2002c27c84f70dbe07f421683ff110a027c04e845f113e0edc1a28447088a007a013c00b1136008c11688da804703f436c401d80520c9c1ad801d0016008c0738027044e0134178822d133e1e82013c01d044e0d9c014832706b6002c026802301ce007401382f1023202b42d483f308320bf411c862500fe0bdc15682b105e609e4098822d0f49009e026843f003b0134178802906b60c9c02582ff045e120420c800b0046039c227801d006e16a402988910e2a01440ee8057029a009c1f1810106b6176202bc00b0d8e13bc0404053801613ec04086ea806f0d6c005804d00520c9c17f822f0daa13cc040401d890210641ad832705fe002c042812d0686259400e810100b9007604284af064e0bc405b8037003a026c0ca836700a611744488715085e0f8c06a893d08d2098a025c00b004600a4193835b009a039c06680510106031c06980c100ae02c4448842f012a029402586c709e202d2025c14d00950296005804d0052033406380d30149025600582f1018202ec17c87d10776106417d81ed049a20d409583cb0fc6256c04a40b1801613f4058405786b6002c026802300520c9c07382f1019a014404180c701a603040ca8085012a02dc024805d112210bc0718261108a03b418a82310452144402b86fe81c70bc417c87e080bb1b8c37583ff00b9035621d89410821020e01480cd018e034c060835b00160c9c026802301ce020c0ca85a908320bf41178239001601440588891085e10ec3e883b50176261c36380b589de00e2058c00b09f600e43754083819a031c06980c10016020c052c6d509e613d401c408385e2002c0288085095e02dc04d804911be014c114814b0e060a0c16380b1077602ea029c2f100161bac0718885058e14ea028c0a50c2d012e02d80d48047074c0268029064e0d6c01181190106012c24087f705fe03cc20c807f010a08e41c78221043211dc427814904c208b43aa827f02c1012e011804b016a08b402682f10182002c02880a111e6189407d80c90622012403f82490f66211417b83f310a206ca025c2210047012c0ca835b00520c9c026800b0046120417f822f00a6140437b808185e208ec1ff896701e5014e1ad832705fe0e3c11c822f0832002c08f812d01e601fc040827f0dfe141420d844909ca0d1c14088c68047012c0ca8029016a0134083800b01a6031c01185030a021bdc01cc2f1047622141de83bb00ad008e05a804b0016008c111821b0dd5008e060802901a6013400580fb0046088c37f85130a22021c4d18049108a1bec1dd8038804701341788029064e002c1f9822300a6008c363895b029a0b844a689831079008e178800b12e2008c1fb88e30df5012e026800b07a6021410a86f705e212bc44283ff0096026c1dd84e90de21bb416386ee820308a437f40fd84461b7a020c22d0f09007e206840f070a0da4020847d05fe007c09640e380161b2c0a586e4815b08b43a54053815a1c0c10584010921008e176800b00a60efc0f988f7004609a412786fe81771b8411486fa80a308b41d0404d8052226c014804d00a208b42ee406b86ce2372026c02901fa013405d80e300d503f605d800b0b75038e05a832706b6038a073c0e3027102ee0268029045a02ea071c1c1090e11b4075887f01f6029c0db83af0187105c0fc840b03ca25a205dc00b06b602ec11485b281770c9c0e0846d10fe16f4047896f131e0b342db83fd05b2029c4b885ae816b002c09c40a7838206dc43f81bf125e005c49340a58452184a035c2270bd1013602685f5045a013400585b480a3002c44d85b0809b088400582230b75012e05282b48083031c4b94039820a043a013c04d0365008e1758040801f0bb423f400b826e00e419980231146032c0258125089e083c106800f0016009c061836500a2039c46984650776) (ReplayFast.packedGroup 6 0x84422867b009a208202cc00b027200740058063003f03ec1b2803d000e039422789a5028202fc19e8079065a004403e811300b2118c432801b003e0e0a03ec14102fe05e406c83c302d2219400f801a80f303ec1b280e5067a145c0ba82f500eb2454410403d867a00f2031c01d01f62694005806300cf03ec196800701ca050419e8061022a03740088009009d018e00e80fb134a01161b2800701ca050419e80fb00c2045406e804f08ae266c1198009086e01140fd400986ca00241f7834880c30d94072833d0226122430c8457009d0176332822d0d39015e03b868d08a20d52028c2050d1a0d52027c2d310c6067a023c103008e0cd413b404b80f2067a024c11d033d010e2d089570d2d00f606e896a8073015c028869e806f1df43fd87d0804703c425087d10ca1005602e86a5043a19c2006c4ed003a1602003c043007a00e4011800d0282040c0038423002a0cb40a6803702e6074c11181950aca0ffc1f881ad10e220ac403821908e204ea01bc14d0d7e16043de83f1023e095a00ac043007a003400a842d01020d4200ac03900460034021803d006e04dc3de8739009e1f2403180150402203440881b908122092003c043007a00e4011800d0282040c09b8007065a012402580610092012c216888b0096088c1b287770aca1eb41ff80cb067620943f7849510e2101c1f881af01720f5a030c0291156088c3bb40498d7e088c3564007808600f419c80390046003401b8103026e019c024804b000e0d9419d825905ea20841de8350800f00a4003890e809702543de40498d7e22743404043889e00e40118125041e061c1a788f1007a00340a08103026e010c196810b0091010e2278039004604941078187069e23c401e800d006e050409b8067008601260148007121e012a021c10300e900f601c8023001a04dc32f803d0446192a01ec1370cbe0ffc081844f024a083c01e832d10e2209201ec44f024a083c0c3834f11e21c2c09b860d0282040c01e83bd06b200a4085843703f626541d68832806f17f401b82230be500de2fe83ff0b560504081844f0e160494478834f041e176c0c3889b00520d940858043086e0cb40fd8869132a0eb448b8832801b00e4011800b020604dc0468037001a012403e842d010202640a6806080fb0bc4211814109da05ac341832d029a0fc448c826d036606b41ed819300fe01f405b84af07ca026c4d34049826e002c02480a104461a52050c2f1066223541e2802908320d941ff840d118e0f8c4be4099844619e2024c00b0282040c27686af0d3a05ac46a868300520cb41b282670d6207fc100833b0596206c40888ff089a01f44268121109100360468137006e1c2c04d809905e223240de844f024a083c0c3800d11ea0d3c478800b0282040c050832d021600a41ab887b09ba012403040a1808219f401483ff06ca10ac14588248133113c092820f030e0d3c478800b0282040c34e816b11aa1a0c014832d021500de0058065096a0bc41ff840d07c6088c46389710c0e110c2ff8125069e00dc40c8060811b002c09b812f013e0274216808d04461692046c00b0282040c227812511e20d3c10785a1030e235444480290b4e01d607c810a80c30ffc136404982a2053c4aa4027885a243433c82250cc1008e030802702720e0400e8713032a012403a822d00460bc4198822307fe1404281818080eb08b40634049803a1c4c02486df04261bda024c07501420bc402440758b7608842fa4061804e00b4018c0b5014900b60588670804f00e409c801100c201d404680990152009c014822d11361b72013c0fb134a1dcc19683f1006e113c0068365067a02fc018802d12da109401380c904f502a61ff822d0d8a0ef4410816f1049023603080390272004405480990f1603ec4d2844f001a1dcc059845708b203141968037113600a419e80bf084a25b4046838301930a144c0816900b212640c383e106060e5c18e8270818b1ce41de8821009a0e4c1e483cb074e0ea443440b381321e2c018833e8153004403ac01d017e0cf41b2809901f62694227800d0ee600c422b842500ea009c13d8373030e0b740d8813300fe26040608117108501d645a802d036500c605f836501f62694227800d0062102c165897507da09ea030c07500c208b4337406180ea04e401c80a906620bc421680fb134a0044227800d032a02cc20c845708760ef411684d509ae0cdc330823b00c2211401b828d106d02ce17880fb134a113c00685a9045a0ffc442840d12e20cdc1f1866100c2211441b8036815308b42cd40758b5a1afc1788074813303ec4d281c110fe035c05480db013101d62d686710142012640f87e7019a0afc4124039809200e405980cf0192031403a80d104461e52068c0c50192033c03a842d089e23d40688339018a223c2278125041e003435180cf0b521e7c04387d7106e068c0f640d18d461dac06588ab111600a43cc8365067623fc0f187ee80eb002c03a82230d3d01d60058339089e05ac1ff867704da05340a78693063601d43f740cf8b46002c2f340c98c0a002c31f40c58f56002c35240b3807204e204ec0e30bf9019632f800b0c1d012601c80b300ca027409c8229018a253c39c805301ea22f438780490196033c3c540c584521afa04ec0390272002c05982290672027434181270d3a))) (q (ReplayFast.packedGroup 6 0x1f60ca83ce80f306542464077832a0ae203ac1950d1901b60ca853480d706542994069832a252a033c19512b901960ca823c80c706540574061832a11ea02fc19502c501760d9800080b306ac000405783c2077c00740558826024401f8071041d01361ca8071002d00360038001001a0e7c48d84570a61012e3ea8199101d0036003884b001a0e740af802f061600140d4800100520444007400d800e0004025891b06da0dac1b7800d0322011a006c13f089e102c00680970695012e459804b000e212c000804d089e2254491804900510136003891f0031012e003890b1222012c05180188097001c0ad800502ba0db448588b3089e24da007c00f0a6d012617781a101ed003e00780f6808f208c0cd8810808b113c24f40318a1e00c400ac0150105004e00986dc801b00340354043801a24ba020c00d05a900fe0068864807b003413d401b801a006a01bc6a3042a1e52016c0bb0d39009e003804b0001008e00383f48043003401f8865079a006a00fc0071239005e0d6819f000100460068143091500360068365002213ac276800909be005c26c8275043e138200bc01109d6002426f822b09d900460068365046600441988009003e0cf44cd8307083203040108017116e1572010c00d06ca08cc00f899b0832004400589af0a29007e008800b00120034119801f01820c2c20c802109fe20ec25b402180420034119801f01820c2c2148011001208ac26080f10a8500860068233003e0304185842908321524008800b001214540118036803f00342a480110012007c00b856b0aba14b4269401f8022002c00484ff0e7e12da00bc0110012001c00087f7045602142544011801a08cc0088565002e1c4c214850709a20c2c1928487018202aa00bc0070002085c2a54011800e0854000400d8022003401080070002002c00b82150ac9005e003837b002e007a010c007002e0dec275800909be087c270801f889e063c24f401982b206c4000c0010ec608b400080190da50006000801f0016007400480210d9610bc1b286d5043e1b3422783770832117444486cf04820de41ea81e88043002411380ac8003008401e8749004e00b4000403d805a007c01e801d00160d941138611115a043419d8414807b007c0058021015a1b2a016c021003e00b43a480318e260072016c01f0e2600743b1801d026e08ac3694027844e1b4a010c0090062009c0048021005a1d4a018c02100121d4c09b86d3005b08943b1402780021b4a010c00908a61b4c1168762803f1a3c00f80090d0d007e00c82270cc5006609b80018002006434783310b3e04dc00486010d0e059c47788b701820e343454019801604dc00c874106ca133c480844f10f1006600585cf0032007c2298753004e00843ad4027885201a2010c11f010e0d8424780c10259007e00c800b026e18b402a87488033002c09b862d0b9e1d5c1b28266801f06643f682fb1025002600c81390012007400380e506ca03ec01e800f0032007c1968061009e05fc0338457072201a44364009803200240168009003200c200fc019000e002412440198012001c00580190d1204dc00c800f020605040058009000e0c14111801f0b4a181c0508694803f0ffc11185a505e210341f1819f02b2227c0a986a700da011a00cc00b001e002435780070d2204bc04e801904221a7200cc69105e21abc081832d0282108c00c813506a6048c0c581830fca06ec28481ff102e0f8c40780491166225442340198d2213b404d84af011201fc35a83ef127e0562007c00f00160064341812f026e02740b580648033003c09b800b00120064216808101310066005812f0bfe046c178809e801f003c00480270059003e09c801d06ca03ec01e833d0e26001c1af8009003e00642738045009e0de421082150482175438d800f0edd007e43582f5086e0eac07f4019800e085c03a4009800e00242298139038203ac236887f090e1c4c07d8029075e0c9c1ab80a7018606da004c01f00121dcc2278059000e240409c820f02061c2c1a7832d00ee0064147868d0222063c424837b11ca00040358043003e002409c8901089e001c107834f02060cb402c80190d1a212401483570ee61c2c03b818f06f62394035800102220a3c010895710f6182200cc1390e16026c081832d069e24043b9800700321a142d084dd011212bc34b807f07de0b4a00cc44f041e1c2c03b80070d1a00640c74021889e007c48081390e16083c02c80070b062354014836500ad007e02c8009026e007c00380e50052017407280fb134a0cb43b9844f004200440fa841f05e2030417081d7108e01ac17c8828804316b40fa841f0182165417085a6803f04dc02c805d001203ec4d2813700b2001c0108691003e00a40fa841f01821654170868a8043001c033802903ea030417081d908ae20f402f804e8013008402c800702721c2c04d80090b3e18040de85168013016401081390e16026c0208007089e2404107800912160a3c29840418b4219d40de86028013001c22780211202083c09c870b065e026c10681c90ee60164081800702f607ec21b804d028e136c02084af005201fc00482d2809b051c2ce4021800e0134010815b121600ac298404d826e01640038691045a198a010c0fb134a04dc02c804500ba00a400381f50182076422b82d3009e) (q (ReplayFast.packedGroup 5 0xe0048001000600ac09f805080070014001813f00120004227800d02aa054c02182090e1a023c313852f007e004400a8089010611740058373076208d400740158252018a008c003001a054c09f8009000a189c01f8129089e14bc047870d0412010c0aa80010112020c031845d112a0dcc00e8235001e0e94005400f8022097c166802100c200ec135817c800b003c002400b80021f740d0882a800b14c4000400380120004001800f000a0822001c00d0012000400c800b025222cc0018054802700b400e8012800722cc035802500060d34227806d003208140408035039e020c1b9817080170064004844f000201e4106801501d2002a00ac365009d002e0008029108e0122004c0090002011c005828f00020024298400b804e0026011800106ce1154004807f012d002600780330012002c00d800080170054005820300bd0056000804b0002017c48487d6801300540048380802b115c01180010a1e005400e8031133201a2008c143058a024c12f8010803700ac039400f803e02f400b800f00560514037801b011a000200fc00f0002005c1ce8098801f00040078065004611541518095000201d4155400f8002005c011845707d6115422d839d001e01a400f82a3017a00bc01b81c3001200f40918380806f000401880390016014c01b4031806204e2017c00108aa008c00b845708b6003c034801f05460a7c14d8067028a011401f813900b6037c125401f8002007c02b8028803f0d8c16b4017805e005c22b805c802f000448281450002013400b8071003e08140208402803f013400f8016809b115c017c04d00460164153802e80b3000403e80590116081c03b408b809a01f402c83d50106000203ec09b009901961a9834d040a01fa026c05d000201341b3890480bf1ab4357800904521a7a019c0650001008e019809d0046000402c839d00be116c22b800e806702740118033000201f4104808b009707fc025407d80b200040ef885f0052093402bc05700b100ce000809d004600cc03e87d3036a1f72019c39d0046027402c402387aa0274011839d005f00043eb819d1005003e02c8001119a00cc017800f0051027648280008137069c04b409988b60f444c984550539025e0cb800080a3113c0284073920a0fec153845500e50016042800507bd01061b68040809f081c027405383de014a02cc53900b10176169805c80cf077c033409585420a5a020c373050a010202ac8e5080501460ca8054809f06540284007832a013a000c007000102460ca830c811b06542094089832a109a043c195119d02160ca8110810706540c64081832a132a03fc19503b5) (ReplayFast.packedGroup 1 0x4001801700120824313807b010a002400180170c4e2404104807b089e23d4000805d000e24140438091047e079c0ea84c90025)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14460 : (runProg 6 (evenMask 217) (s14460,get4 s14460 0) p14460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h23 h24 h28 h56 h60 h64 h72 h78 h80 h87 h94 h112 h120 h124 h127 h128 h176
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u176 := posOk (f:=f) (i:=176) ((endpointIff z 47 (by decide)).mpr h176)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u126 := (R u128 (R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127) 128)
  have u96 := (R u128 (R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127) 128)
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u212 := (R u176 Z3761 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3885 u214 214)
  have u32 := (R u96 Z1625 96)
  have u95 := (R u128 (R u96 (R u80 Z1661 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1670 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1671 80) 96) 128)
  have u62 := (R u126 Z3158 126)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u41 := (R (R (R (R Z6453 u24 24) u28 28) u88 88) u92 92)
  have u105 := (R (R (R (R Z6454 u24 24) u28 28) u88 88) u92 92)
  have u47 := (R (R (R (R Z6455 u24 24) u28 28) u88 88) u92 92)
  have u111 := (R (R (R (R Z6456 u24 24) u28 28) u88 88) u92 92)
  have u30 := (R (R (R (R (R Z7643 u24 24) u28 28) u88 88) u92 92) u94 94)
  have u31 := (R (R (R (R (R Z7644 u24 24) u28 28) u88 88) u92 92) u95 95)
  have good : Claims4 f s14460 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7411 u24 24) u88 88),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u31 (R u30 Z1468 30) 31),(R u56 (R u23 Z2797 23) 56),(R Z4906 u78 78)⟩,⟨Z249,Z1913,Z3641,(R (R Z5083 u78 78) u112 112)⟩,⟨(R u107 Z556 107),(R (R Z2178 u41 41) u170 170),Z4209,Z5292⟩,⟨Z1042,(R u113 Z2519 113),(R (R Z4708 u112 112) u127 127),(R Z5631 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z7647 u24 24) u28 28) u88 88) u92 92),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u31 (R u23 Z1586 23) 31),(R u126 Z2978 126),(R Z4951 u127 127)⟩,⟨(R u23 Z308 23),Z1983,(R Z3989 u72 72),(R Z5132 u78 78)⟩,⟨(R u109 Z657 109),(R u107 Z2240 107),Z4269,Z5354⟩,⟨(R u30 Z1115 30),(R u113 Z2558 113),(R (R Z4755 u72 72) u78 78),(R Z5686 u127 127)⟩⟩,⟨⟨(R u65 Z126 65),Z1771,(R (R (R u60 (R Z3078 u28 28) 60) u64 64) u188 188),(R Z5001 u127 127)⟩,⟨Z459,Z2035,Z4076,Z5193⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2309 45),Z4423,(R Z5438 u112 112)⟩,⟨Z1281,(R u60 Z2648 60),(R Z4787 u72 72),(R Z5827 u127 127)⟩⟩,⟨⟨Z187,Z1837,Z3319,(R Z5057 u78 78)⟩,⟨Z505,(R u56 Z2061 56),(R Z4148 u78 78),Z5249⟩,⟨Z933,(R u45 Z2338 45),Z4528,(R Z5498 u127 127)⟩,⟨Z1342,Z2731,(R Z4840 u72 72),(R (R Z6995 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7434 u28 28) u92 92),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1513 u94 94) u95 95),(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z4913 u78 78)⟩,⟨Z263,(R u109 Z1931 109),Z3765,(R Z5091 u78 78)⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),(R Z2204 u105 105),Z4229,(R (R Z5306 u112 112) u127 127)⟩,⟨Z1088,(R u49 Z2526 49),(R Z4738 u72 72),(R Z5642 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7676 u24 24) u88 88),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u31 (R u23 Z1590 23) 31),(R u126 Z2991 126),Z4957⟩,⟨(R (R Z347 u72 72) u87 87),Z1990,(R Z4004 u72 72),(R Z5140 u78 78)⟩,⟨(R u109 Z664 109),(R u43 Z2244 43),(R Z4312 u127 127),Z5365⟩,⟨Z1140,(R u113 Z2604 113),(R (R Z4762 u72 72) u78 78),(R Z5697 u127 127)⟩⟩,⟨⟨Z141,Z1780,(R u45 Z3121 45),Z5006⟩,⟨Z470,(R Z2046 u111 111),Z4088,Z5209⟩,⟨Z905,(R u109 Z2315 109),Z4444,(R Z5449 u112 112)⟩,⟨Z1293,(R (R Z2676 u120 120) u124 124),(R Z4800 u72 72),(R (R (R (R Z6819 u24 24) u28 28) u88 88) u92 92)⟩⟩,⟨⟨(R Z193 u72 72),(R Z1862 u164 164),Z3327,(R Z5062 u78 78)⟩,⟨(R Z510 u78 78),(R u56 Z2065 56),(R Z4168 u78 78),(R Z5253 u112 112)⟩,⟨Z970,(R u49 Z2505 49),Z4600,Z5592⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z2759 u62 62),(R (R Z4848 u72 72) u127 127),(R (R Z7115 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z7568 u24 24) u28 28) u88 88) u92 92),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u30 Z1524 30),(R (R (R u56 (R Z2866 u24 24) 56) u64 64) u184 184),Z4922⟩,⟨(R (R Z294 u72 72) u78 78),Z1962,Z3810,(R (R Z5101 u78 78) u127 127)⟩,⟨(R (R (R Z591 u16 16) u28 28) u140 140),(R u43 Z2223 43),(R Z4249 u127 127),Z5318⟩,⟨Z1093,(R u113 Z2549 113),(R Z4743 u72 72),Z5656⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7756 u28 28) u92 92),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u49 (R u1 Z1694 1) 49),(R u43 Z3011 43),Z4979⟩,⟨Z360,Z1994,(R (R Z4032 u72 72) u112 112),(R (R Z5164 u78 78) u127 127)⟩,⟨(R (R (R Z746 u16 16) u47 47) u143 143),(R u60 (R u43 Z2248 43) 60),Z4333,(R Z5385 u112 112)⟩,⟨(R (R Z1145 u88 88) u94 94),(R u113 Z2617 113),(R Z4771 u72 72),Z5726⟩⟩,⟨⟨Z159,(R u43 Z1789 43),(R u109 Z3150 109),(R Z5028 u127 127)⟩,⟨Z476,(R u56 Z2052 56),(R Z4104 u112 112),Z5216⟩,⟨Z922,(R u109 Z2326 109),Z4484,Z5458⟩,⟨Z1306,(R u113 Z2712 113),(R (R Z4812 u72 72) u127 127),(R (R Z6934 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z226 65),Z1885,Z3491,(R (R Z5072 u78 78) u127 127)⟩,⟨(R u43 Z519 43),(R u56 Z2069 56),Z4191,Z5261⟩,⟨(R Z988 u87 87),(R u113 Z2509 113),(R Z4632 u112 112),Z5600⟩,⟨(R (R Z1384 u28 28) u155 155),(R u126 Z2778 126),(R Z4853 u72 72),(R (R Z7232 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7576 u24 24) u88 88),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R u30 Z1541 30) u32 32) u62 62),Z2946,Z4937⟩,⟨(R (R Z299 u72 72) u78 78),Z1973,Z3866,(R Z5121 u78 78)⟩,⟨(R u45 Z622 45),(R u107 Z2229 107),Z4261,Z5340⟩,⟨(R u30 Z1103 30),(R u113 Z2553 113),(R (R Z4750 u72 72) u127 127),(R Z5675 u112 112)⟩⟩,⟨⟨(R u1 Z91 1),Z1731,(R (R Z3047 u124 124) u127 127),(R Z4990 u127 127)⟩,⟨(R u65 Z437 65),(R (R Z2020 u47 47) u167 167),Z4069,(R (R Z5177 u78 78) u127 127)⟩,⟨(R (R u80 (R (R Z825 u72 72) u78 78) 80) u112 112),(R u60 (R u43 Z2252 43) 60),(R Z4351 u112 112),(R (R Z5411 u112 112) u127 127)⟩,⟨(R u31 (R u23 Z1166 23) 31),(R u60 (R u56 Z2639 56) 60),(R Z4778 u72 72),(R Z5738 u112 112)⟩⟩,⟨⟨Z175,(R u107 Z1818 107),(R u128 (R u126 Z3196 126) 128),(R Z5041 u127 127)⟩,⟨Z489,(R u56 Z2057 56),(R Z4124 u78 78),Z5236⟩,⟨Z927,(R u45 Z2331 45),Z4492,(R Z5480 u127 127)⟩,⟨(R u30 Z1324 30),(R u113 Z2719 113),(R Z4832 u72 72),(R (R Z6975 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z233 65),Z1890,Z3602,(R Z5077 u78 78)⟩,⟨(R u107 Z547 107),(R (R (R Z2101 u72 72) u112 112) u120 120),Z4203,Z5279⟩,⟨(R (R Z1036 u88 88) u92 92),(R u113 Z2515 113),(R Z4672 u127 127),(R Z5607 u127 127)⟩,⟨(R Z1410 u92 92),(R u56 Z2789 56),(R (R Z4875 u72 72) u127 127),(R (R Z7254 u28 28) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z7424 u24 24) u28 28) u88 88) u92 92),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u31 Z1477 31),(R u23 Z2807 23),(R Z4908 u78 78)⟩,⟨Z258,(R u109 Z1918 109),Z3665,(R (R Z5087 u78 78) u127 127)⟩,⟨(R u107 Z557 107),Z2201,Z4211,(R Z5297 u127 127)⟩,⟨(R u23 Z1044 23),(R u113 Z2521 113),(R (R Z4733 u72 72) u78 78),Z5632⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z7648 u24 24) u28 28) u88 88) u92 92),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u31 (R u23 Z1587 23) 31),(R u126 Z2979 126),Z4953⟩,⟨Z309,Z1986,(R Z3998 u72 72),(R (R Z5133 u78 78) u112 112)⟩,⟨(R u109 Z659 109),(R (R u107 (R Z2241 u105 105) 107) u111 111),Z4271,Z5357⟩,⟨Z1127,(R u49 Z2579 49),(R (R Z4756 u72 72) u78 78),Z5687⟩⟩,⟨⟨(R u65 Z127 65),Z1772,Z3105,Z5003⟩,⟨Z460,Z2038,Z4077,Z5202⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2310 45),Z4424,(R Z5442 u127 127)⟩,⟨Z1284,Z2664,(R Z4788 u72 72),(R Z5842 u127 127)⟩⟩,⟨⟨(R Z188 u72 72),Z1853,Z3322,(R Z5058 u78 78)⟩,⟨(R Z506 u78 78),Z2062,(R Z4156 u78 78),Z5250⟩,⟨Z934,(R u109 Z2360 109),Z4532,(R (R Z5502 u112 112) u127 127)⟩,⟨Z1343,Z2734,(R Z4841 u72 72),Z7016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7451 u28 28) u92 92),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1514 u94 94) u95 95),(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z4915 u78 78)⟩,⟨Z267,Z1939,Z3769,(R Z5093 u78 78)⟩,⟨(R (R Z587 u16 16) u140 140),(R Z2206 u105 105),Z4231,Z5314⟩,⟨(R Z1089 u87 87),(R u49 Z2528 49),(R Z4739 u72 72),(R (R Z5646 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7682 u24 24) u88 88),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u31 Z1591 31),(R Z2996 u124 124),Z4960⟩,⟨(R (R Z349 u72 72) u87 87),Z1991,(R Z4006 u72 72),(R Z5142 u78 78)⟩,⟨(R u30 Z688 30),(R u60 (R u43 Z2245 43) 60),Z4317,Z5367⟩,⟨(R (R Z1142 u88 88) u94 94),(R u113 Z2605 113),(R (R (R Z4763 u72 72) u78 78) u112 112),(R (R Z5701 u112 112) u127 127)⟩⟩,⟨⟨Z146,Z1781,(R u126 (R u109 Z3137 109) 126),(R Z5007 u112 112)⟩,⟨Z471,(R Z2047 u111 111),Z4092,Z5210⟩,⟨Z908,(R u109 Z2316 109),(R Z4452 u112 112),(R Z5453 u127 127)⟩,⟨Z1296,(R (R Z2679 u120 120) u124 124),(R Z4801 u72 72),(R (R Z6843 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z201 1),Z1869,Z3328,(R Z5064 u78 78)⟩,⟨(R Z511 u78 78),(R u56 Z2066 56),(R (R Z4172 u78 78) u112 112),(R Z5257 u127 127)⟩,⟨Z971,(R u113 Z2506 113),(R Z4620 u127 127),(R Z5593 u112 112)⟩,⟨(R (R Z1356 u92 92) u94 94),(R u126 Z2768 126),(R Z4850 u72 72),(R (R Z7192 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7571 u24 24) u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u30 Z1525 30),(R u113 Z2921 113),Z4925⟩,⟨(R (R Z295 u72 72) u78 78),(R Z1965 u166 166),Z3813,(R Z5115 u78 78)⟩,⟨(R u80 Z602 80),(R u43 Z2224 43),(R Z4251 u127 127),Z5321⟩,⟨(R Z1094 u87 87),(R u113 Z2550 113),(R Z4744 u72 72),Z5657⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7760 u28 28) u92 92),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u113 (R u65 Z1714 65) 113),(R u43 Z3016 43),Z4980⟩,⟨(R (R (R Z377 u16 16) u24 24) u136 136),Z1995,(R (R Z4048 u72 72) u127 127),(R Z5166 u78 78)⟩,⟨(R u80 Z752 80),(R u43 Z2249 43),Z4337,(R Z5389 u127 127)⟩,⟨(R (R Z1147 u88 88) u94 94),Z2626,(R Z4772 u72 72),(R Z5731 u127 127)⟩⟩,⟨⟨Z160,(R u43 Z1792 43),(R u109 Z3151 109),Z5030⟩,⟨Z477,Z2053,(R Z4120 u127 127),(R Z5217 u112 112)⟩,⟨Z923,(R u109 Z2327 109),Z4488,(R Z5459 u112 112)⟩,⟨Z1307,(R u113 Z2713 113),(R Z4826 u72 72),(R (R Z6959 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z227 65),Z1886,Z3495,(R Z5073 u78 78)⟩,⟨(R u43 Z521 43),Z2076,Z4193,Z5262⟩,⟨Z989,(R u113 Z2511 113),(R Z4648 u127 127),Z5601⟩,⟨(R (R Z1407 u92 92) u95 95),(R u126 Z2780 126),(R (R Z4854 u72 72) u112 112),(R (R Z7234 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z7633 u24 24) u28 28) u88 88) u92 92),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u31 (R u23 Z1583 23) 31),(R u60 Z2949 60),Z4940⟩,⟨Z300,Z1975,Z3868,(R (R Z5122 u78 78) u112 112)⟩,⟨(R u45 Z625 45),(R u107 Z2230 107),Z4263,Z5341⟩,⟨(R u30 Z1104 30),(R u113 Z2554 113),(R (R Z4751 u72 72) u78 78),(R Z5679 u127 127)⟩⟩,⟨⟨(R u65 Z115 65),Z1742,(R (R (R u60 Z3073 60) u64 64) u188 188),Z4994⟩,⟨(R u65 Z440 65),(R (R Z2021 u47 47) u167 167),Z4071,(R (R Z5178 u78 78) u112 112)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u107 Z2270 107),(R Z4365 u127 127),Z5431⟩,⟨(R u31 (R u23 Z1168 23) 31),(R u60 (R u56 Z2645 56) 60),(R (R Z4783 u72 72) u127 127),(R Z5742 u127 127)⟩⟩,⟨⟨Z176,(R u107 Z1819 107),(R u128 (R u126 Z3198 126) 128),(R Z5042 u112 112)⟩,⟨Z499,Z2058,(R Z4128 u78 78),Z5241⟩,⟨Z930,(R u45 Z2333 45),(R Z4496 u112 112),(R Z5483 u112 112)⟩,⟨(R u30 Z1325 30),(R u113 Z2720 113),(R (R Z4833 u72 72) u112 112),(R (R Z6978 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z237 65),(R u45 Z1892 45),Z3613,(R Z5079 u78 78)⟩,⟨(R u107 Z548 107),Z2175,Z4205,(R Z5284 u127 127)⟩,⟨(R (R Z1037 u88 88) u92 92),(R u113 Z2516 113),(R Z4689 u127 127),Z5619⟩,⟨(R (R Z1411 u92 92) u95 95),(R u56 Z2792 56),(R (R Z4893 u72 72) u127 127),(R (R Z7255 u28 28) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7430 u24 24) u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1509,(R (R Z2834 u120 120) u127 127),(R Z4909 u78 78)⟩,⟨Z261,(R u109 Z1924 109),Z3670,(R Z5089 u78 78)⟩,⟨(R u107 Z558 107),(R Z2202 u105 105),Z4221,(R Z5298 u112 112)⟩,⟨Z1076,(R u49 Z2523 49),(R Z4734 u72 72),(R Z5637 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z7649 u24 24) u28 28) u88 88) u92 92),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u31 Z1588 31),(R u126 Z2989 126),Z4954⟩,⟨(R u23 Z310 23),Z1988,(R Z4000 u72 72),(R (R Z5137 u78 78) u127 127)⟩,⟨(R u109 Z660 109),Z2242,Z4277,(R Z5362 u127 127)⟩,⟨Z1128,(R u113 Z2602 113),(R (R Z4757 u72 72) u78 78),(R Z5692 u127 127)⟩⟩,⟨⟨(R u65 Z130 65),Z1775,(R u45 Z3117 45),Z5004⟩,⟨Z465,(R Z2043 u111 111),Z4079,(R Z5203 u112 112)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2311 45),Z4425,Z5443⟩,⟨Z1286,Z2670,(R Z4792 u72 72),(R (R Z5846 u112 112) u127 127)⟩⟩,⟨⟨(R Z189 u72 72),(R Z1858 u164 164),Z3323,(R Z5060 u78 78)⟩,⟨(R Z507 u78 78),(R u56 Z2063 56),(R Z4164 u78 78),Z5251⟩,⟨Z936,(R u126 (R u109 Z2361 109) 126),(R Z4536 u112 112),Z5587⟩,⟨Z1353,(R u56 Z2737 56),(R Z4843 u72 72),(R (R Z7095 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z7502 u24 24) u28 28) u88 88) u92 92),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1515 u94 94) u95 95),(R (R (R u56 (R Z2864 u24 24) 56) u64 64) u184 184),(R (R Z4916 u78 78) u112 112)⟩,⟨Z283,Z1943,Z3773,(R Z5096 u78 78)⟩,⟨(R (R (R Z588 u16 16) u28 28) u140 140),(R u43 Z2214 43),Z4232,Z5315⟩,⟨(R Z1090 u87 87),(R u49 Z2529 49),(R Z4740 u72 72),Z5654⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7683 u24 24) u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u31 (R u23 Z1592 23) 31),(R u60 (R u43 Z3005 43) 60),(R Z4961 u112 112)⟩,⟨(R (R Z350 u72 72) u87 87),Z1992,(R Z4008 u72 72),(R (R Z5143 u78 78) u112 112)⟩,⟨(R (R Z693 u16 16) u142 142),(R u43 Z2246 43),Z4321,(R Z5368 u112 112)⟩,⟨(R (R Z1143 u88 88) u94 94),(R u113 Z2614 113),(R (R (R Z4767 u72 72) u78 78) u127 127),(R Z5720 u112 112)⟩⟩,⟨⟨Z152,Z1782,(R u126 (R u109 Z3139 109) 126),(R Z5011 u127 127)⟩,⟨Z472,(R Z2048 u111 111),Z4096,Z5211⟩,⟨Z920,(R u109 Z2317 109),(R Z4468 u127 127),Z5455⟩,⟨Z1304,(R (R Z2680 u120 120) u124 124),(R Z4802 u72 72),(R (R Z6905 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z221 65),Z1880,Z3352,(R Z5067 u78 78)⟩,⟨Z512,Z2067,(R (R Z4188 u78 78) u127 127),Z5259⟩,⟨Z982,(R u113 Z2507 113),Z4624,(R Z5597 u127 127)⟩,⟨(R (R Z1359 u92 92) u94 94),(R u126 Z2769 126),(R Z4851 u72 72),(R (R Z7215 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7574 u24 24) u88 88),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u30 Z1527 30),(R u113 Z2928 113),Z4931⟩,⟨(R (R Z297 u72 72) u78 78),(R Z1967 u166 166),Z3823,(R Z5116 u78 78)⟩,⟨(R Z615 u92 92),(R (R (R u43 (R Z2225 u41 41) 43) u47 47) u171 171),(R Z4252 u127 127),(R Z5322 u112 112)⟩,⟨Z1095,(R u113 Z2551 113),(R Z4745 u72 72),(R Z5658 u112 112)⟩⟩,⟨⟨⟨Z87,Z7818,Z87,Z87⟩,(R u113 (R u65 Z1720 65) 113),(R u107 Z3041 107),Z4985⟩,⟨(R (R (R Z378 u16 16) u24 24) u136 136),(R (R Z2017 u47 47) u167 167),(R Z4052 u78 78),(R (R Z5171 u78 78) u127 127)⟩,⟨(R (R Z776 u95 95) u111 111),(R u60 (R u43 Z2250 43) 60),Z4341,(R Z5396 u127 127)⟩,⟨(R u31 (R u23 Z1163 23) 31),Z2628,(R Z4773 u72 72),Z5732⟩⟩,⟨⟨Z161,(R u43 Z1793 43),(R u128 (R u126 Z3186 126) 128),(R Z5035 u127 127)⟩,⟨Z478,Z2054,(R Z4121 u78 78),(R Z5221 u127 127)⟩,⟨Z924,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z4489,(R Z5463 u127 127)⟩,⟨(R u30 Z1312 30),(R u113 Z2714 113),(R Z4827 u72 72),(R (R Z6971 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z231 65),Z1887,Z3501,(R Z5075 u78 78)⟩,⟨(R u43 Z522 43),(R (R (R Z2099 u72 72) u112 112) u120 120),Z4195,(R Z5263 u112 112)⟩,⟨Z993,(R u113 Z2512 113),Z4652,Z5602⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z2783 u120 120),(R (R Z4858 u72 72) u127 127),(R (R Z7235 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z7645 u24 24) u28 28) u88 88) u92 92),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u31 Z1584 31),(R u60 Z2960 60),Z4941⟩,⟨(R u23 Z303 23),Z1979,(R Z3976 u72 72),(R (R Z5126 u78 78) u127 127)⟩,⟨(R u45 Z627 45),(R u107 Z2238 107),Z4265,Z5343⟩,⟨(R u30 Z1112 30),(R u113 Z2555 113),(R (R Z4752 u72 72) u78 78),Z5681⟩⟩,⟨⟨(R u65 Z117 65),Z1754,(R (R (R u60 (R Z3075 u28 28) 60) u64 64) u188 188),Z4996⟩,⟨(R u65 Z449 65),Z2026,Z4073,(R (R Z5182 u78 78) u127 127)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u107 Z2272 107),(R Z4368 u127 127),Z5432⟩,⟨(R (R (R u23 Z1171 23) u24 24) u151 151),(R u60 (R u56 Z2646 56) 60),(R Z4784 u72 72),(R (R Z5746 u112 112) u127 127)⟩⟩,⟨⟨Z177,(R u107 Z1827 107),(R u126 (R Z3209 u94 94) 126),(R Z5046 u127 127)⟩,⟨Z500,(R u56 Z2059 56),(R Z4140 u78 78),(R Z5242 u112 112)⟩,⟨Z931,(R u45 Z2334 45),(R Z4512 u127 127),(R Z5487 u127 127)⟩,⟨(R u30 Z1326 30),(R u113 Z2725 113),(R (R Z4837 u72 72) u127 127),(R (R Z6979 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z239 65),(R u45 Z1898 45),Z3632,(R Z5081 u78 78)⟩,⟨(R u107 Z551 107),(R (R Z2176 u41 41) u170 170),Z4207,Z5286⟩,⟨(R (R Z1040 u88 88) u92 92),(R u113 Z2517 113),(R Z4691 u127 127),(R Z5624 u127 127)⟩,⟨Z1466,(R u56 Z2795 56),(R (R (R Z4897 u72 72) u112 112) u127 127),Z7280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7431 u24 24) u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1510,(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z4910 u78 78)⟩,⟨Z262,(R u109 Z1930 109),Z3756,(R Z5090 u78 78)⟩,⟨Z565,(R Z2203 u105 105),Z4228,(R Z5302 u127 127)⟩,⟨Z1077,(R u49 Z2525 49),(R Z4735 u72 72),(R Z5638 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7669 u24 24) u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u31 (R u23 Z1589 23) 31),(R u126 Z2990 126),Z4955⟩,⟨Z344,Z1989,(R Z4002 u72 72),(R Z5139 u78 78)⟩,⟨(R u109 Z663 109),(R u43 Z2243 43),Z4279,Z5364⟩,⟨Z1131,(R u113 Z2603 113),(R (R Z4759 u72 72) u78 78),(R Z5693 u112 112)⟩⟩,⟨⟨Z139,Z1777,(R u45 Z3119 45),Z5005⟩,⟨Z466,(R Z2044 u111 111),Z4080,(R Z5207 u127 127)⟩,⟨Z894,(R (R (R u45 (R Z2312 u41 41) 45) u47 47) u173 173),Z4427,Z5448⟩,⟨Z1292,(R (R Z2675 u120 120) u124 124),(R (R Z4798 u72 72) u127 127),(R (R Z5856 u112 112) u127 127)⟩⟩,⟨⟨(R Z192 u72 72),(R Z1859 u164 164),Z3325,(R Z5061 u78 78)⟩,⟨(R Z508 u78 78),Z2064,(R Z4166 u78 78),Z5252⟩,⟨Z960,(R u126 (R u109 Z2363 109) 126),(R Z4552 u127 127),Z5589⟩,⟨(R (R Z1354 u92 92) u94 94),(R u56 Z2750 56),(R (R Z4844 u72 72) u112 112),(R (R (R (R Z7108 u24 24) u28 28) u88 88) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7567 u24 24) u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1516 u94 94) u95 95),(R (R (R u56 (R Z2865 u24 24) 56) u64 64) u184 184),(R (R Z4920 u78 78) u127 127)⟩,⟨Z292,Z1950,Z3774,(R (R Z5097 u78 78) u112 112)⟩,⟨(R (R (R Z590 u16 16) u28 28) u140 140),(R u43 Z2222 43),(R Z4236 u112 112),Z5316⟩,⟨(R Z1091 u87 87),(R u49 Z2530 49),(R Z4742 u72 72),Z5655⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7748 u28 28) u92 92),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u49 (R u1 Z1688 1) 49),(R u60 (R u43 Z3009 43) 60),(R Z4965 u127 127)⟩,⟨(R (R Z351 u72 72) u87 87),Z1993,(R Z4024 u72 72),(R (R Z5147 u78 78) u127 127)⟩,⟨Z724,(R u43 Z2247 43),Z4325,(R Z5372 u127 127)⟩,⟨(R Z1144 u88 88),(R u113 Z2616 113),(R Z4768 u72 72),(R Z5724 u127 127)⟩⟩,⟨⟨Z158,Z1784,(R u126 (R u109 Z3141 109) 126),Z5023⟩,⟨Z475,Z2049,Z4100,Z5213⟩,⟨Z921,(R u109 Z2325 109),Z4480,Z5456⟩,⟨Z1305,(R u113 Z2708 113),(R (R Z4808 u72 72) u112 112),Z6911⟩⟩,⟨⟨(R u65 Z225 65),Z1884,Z3359,(R (R Z5068 u78 78) u112 112)⟩,⟨(R u43 Z516 43),(R u56 Z2068 56),Z4189,Z5260⟩,⟨(R Z985 u87 87),(R u113 Z2508 113),Z4628,Z5599⟩,⟨Z1360,(R u126 Z2777 126),(R Z4852 u72 72),(R (R (R (R Z7228 u24 24) u28 28) u88 88) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7575 u24 24) u88 88),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u30 Z1536 30),(R Z2942 u105 105),(R Z4936 u127 127)⟩,⟨(R Z298 u78 78),Z1972,Z3854,(R Z5119 u78 78)⟩,⟨Z618,(R u107 Z2228 107),Z4254,(R Z5326 u127 127)⟩,⟨(R u30 Z1100 30),(R u113 Z2552 113),(R (R Z4746 u72 72) u112 112),(R Z5662 u127 127)⟩⟩,⟨⟨(R u1 Z89 1),(R u113 (R u65 Z1723 65) 113),(R u107 Z3045 107),(R Z4986 u112 112)⟩,⟨(R (R (R Z379 u16 16) u24 24) u136 136),(R (R Z2018 u47 47) u167 167),Z4056,(R Z5172 u78 78)⟩,⟨(R u96 (R u80 Z809 80) 96),(R u43 Z2251 43),(R Z4349 u112 112),(R Z5407 u127 127)⟩,⟨(R u31 (R u23 Z1165 23) 31),(R u60 (R u56 Z2633 56) 60),(R Z4777 u72 72),(R Z5737 u127 127)⟩⟩,⟨⟨Z165,(R u107 Z1815 107),(R u128 (R u126 Z3195 126) 128),Z5036⟩,⟨Z488,Z2056,(R Z4123 u78 78),Z5235⟩,⟨Z926,(R u45 Z2330 45),Z4491,(R Z5476 u112 112)⟩,⟨(R u30 Z1313 30),(R u113 Z2718 113),(R Z4831 u72 72),(R (R (R (R Z6972 u24 24) u28 28) u88 88) u92 92)⟩⟩,⟨⟨(R u65 Z232 65),Z1889,Z3601,(R Z5076 u78 78)⟩,⟨(R u107 Z542 107),(R (R (R Z2100 u72 72) u112 112) u120 120),Z4201,(R Z5267 u127 127)⟩,⟨Z1018,(R u113 Z2513 113),(R Z4656 u112 112),(R Z5603 u112 112)⟩,⟨(R (R Z1409 u92 92) u95 95),Z2787,(R Z4868 u72 72),(R (R Z7238 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z7646 u24 24) u28 28) u88 88) u92 92),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u31 Z1585 31),(R u60 Z2962 60),(R Z4947 u112 112)⟩,⟨(R u23 Z306 23),Z1981,(R Z3984 u72 72),(R Z5127 u78 78)⟩,⟨(R u45 Z628 45),(R u107 Z2239 107),Z4267,(R Z5351 u127 127)⟩,⟨(R u30 Z1113 30),(R u113 Z2557 113),(R (R Z4753 u72 72) u78 78),(R Z5682 u112 112)⟩⟩,⟨⟨(R u65 Z125 65),Z1768,(R (R (R u60 (R Z3077 u28 28) 60) u64 64) u188 188),(R Z4997 u112 112)⟩,⟨(R Z455 u105 105),Z2032,Z4075,(R (R (R Z5186 u78 78) u112 112) u127 127)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u107 Z2277 107),Z4421,Z5437⟩,⟨Z1254,(R u56 Z2647 56),(R Z4786 u72 72),(R Z5806 u127 127)⟩⟩,⟨⟨Z181,(R u107 Z1828 107),(R (R (R Z3232 u47 47) u64 64) u191 191),(R (R Z5050 u112 112) u127 127)⟩,⟨Z501,Z2060,(R Z4144 u78 78),(R Z5246 u127 127)⟩,⟨Z932,(R u45 Z2336 45),Z4520,(R Z5494 u112 112)⟩,⟨Z1341,(R u113 Z2726 113),(R Z4838 u72 72),(R (R Z6980 u24 24) u88 88)⟩⟩,⟨⟨Z247,(R u45 Z1899 45),Z3635,(R Z5082 u78 78)⟩,⟨(R u107 Z554 107),(R (R Z2177 u41 41) u170 170),Z4208,(R Z5291 u127 127)⟩,⟨(R (R Z1041 u88 88) u92 92),(R u113 Z2518 113),(R Z4692 u127 127),Z5626⟩,⟨(R u31 (R u30 Z1467 30) 31),(R u56 (R u23 Z2796 23) 56),(R Z4905 u78 78),Z7287⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14460 ok14460)
