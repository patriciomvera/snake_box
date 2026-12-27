import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s18465 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822239229252087496734) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1360147563424301070) (lf 129757942218856) (lf 1360147563424301070) (lf 1360147563424301070)) (lf 104576584825608356753915930) (lf 3228003)) (node (node (lf 1946263563) (lf 927836087681400876) (lf 1946263563) (lf 1946263563)) (lf 94905178124558541550665754) (lf 15369543845) (lf 810734798842003486)) (node (node (lf 2080579607) (lf 122605076463630) (lf 2080579607) (lf 2080579607)) (lf 8560262142083443769480) (lf 202317388120144) (lf 13087260768)) (node (node (lf 8412490009117514285188) (lf 738671706776043540) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6510223433) (lf 3440925) (lf 927828389891653660))) (node (node (node (lf 1409359877) (lf 927828391100006430) (lf 1409359877) (lf 1409359877)) (lf 8929043885775664726162) (lf 6510321749) (lf 3187075)) (node (node (lf 253967) (lf 7822320306140008218676) (lf 253967) (lf 253967)) (lf 34638576148511) (lf 7047028777) (lf 107212987940894)) (node (node (lf 10330573011789929414664) (lf 1826878) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 100344827939109294114947084) (lf 974903) (lf 711652312464211992)) (node (node (lf 57727112224777) (lf 765702100633337892) (lf 57727112224777) (lf 57727112224777)) (lf 102762974726248130400632852) (lf 3424567) (lf 954857684640038940))) (node (node (node (lf 2617319431) (lf 819747497601056808) (lf 2617319431) (lf 2617319431)) (lf 134702322573477) (lf 12986944728738600517712) (lf 810731500307120152)) (node (node (lf 149538950201352) (lf 918834385984782390) (lf 149538950201352) (lf 149538950201352)) (lf 97926681079912863791333380) (lf 16846250155) (lf 837768497676632116)) (node (node (lf 10478020865789331144716) (lf 9127297032) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 8707854107422429315212) (lf 16846315707) (lf 6862999526919656341528)) (node (node (lf 1053944578930204834) (lf 1071947978161750054) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1827033) (lf 3375433) (lf 954865381221548060))) (node (node (node (lf 110512261111943) (lf 6863008545114027376684) (lf 110512261111943) (lf 110512261111943)) (lf 1107986125593821334) (lf 1925283) (lf 86865915133980)) (node (node (lf 46731190509573) (lf 954873080621727816) (lf 46731190509573) (lf 46731190509573)) (lf 13490512007) (lf 8523735119) (lf 954865381221621818)) (node (node (lf 417827) (lf 129751768203276) (lf 417827) (lf 417827)) (lf 53331750412365) (lf 3350935) (lf 900803496814116888)) (node (node (lf 130303739125925) (lf 129754318340146) (lf 130303739125925) (lf 130303739125925)) (lf 5973385241) (lf 3539285) (lf 756691607272882206)))) (node (node (node (node (lf 1335429) (lf 7527109338470707314718) (lf 1335429) (lf 1335429)) (node (lf 32439284441139) (lf 97860696113202) (lf 32439284441139) (lf 32439284441139)) (lf 2056413) (lf 3244397)) (node (node (lf 5167751181) (lf 6863008549512073887796) (lf 5167751181) (lf 5167751181)) (lf 102816283967642) (lf 15638257863) (lf 878301993499017246)) (node (node (lf 10268893331) (lf 122605479116820) (lf 10268893331) (lf 10268893331)) (lf 7181279307) (lf 9224480056519836713138) (lf 810731499300290584)) (node (node (lf 88859811120682653817520134) (lf 9932603412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 14027440332) (lf 3408159) (lf 774711497837576220))) (node (node (node (lf 9463472261) (lf 86869875097630) (lf 9463472261) (lf 9463472261)) (lf 4094074931) (lf 6241820701) (lf 3383707)) (node (node (lf 113810124955787) (lf 918833288486420532) (lf 113810124955787) (lf 113810124955787)) (lf 69823216705567) (lf 128108541542600) (lf 819749693805658147)) (node (node (lf 1269787) (lf 15571083368) (lf 1269787) (lf 1269787)) (lf 130305886871693) (lf 16577880247) (lf 7822176175558769311768)) (node (node (lf 128104447385737) (lf 127554355527716) (lf 128104447385737) (lf 128104447385737)) (lf 9003002018649834406036) (lf 3391803) (lf 837768490630152220))) (node (node (node (lf 11208351879) (lf 837761896110571560) (lf 11208351879) (lf 11208351879)) (lf 134152566751396) (lf 942183) (lf 878301993096364056)) (node (node (lf 10403094675) (lf 954863183003811894) (lf 10403094675) (lf 10403094675)) (lf 125908377247941) (lf 7315742797) (lf 107214464335924)) (node (node (lf 10478164998020038557708) (lf 81373255860236) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 100948774286038799349235726) (lf 2007277) (lf 6863008534118911098904)) (node (node (lf 1417261) (lf 107763548586026) (lf 1417261) (lf 1417261)) (lf 1728711) (lf 3342667) (lf 954875276826345500))) (node (node (node (lf 900803497552822404) (lf 819749696624312364) (lf 900803497552822404) (lf 900803497552822404)) (lf 3691323417) (lf 7047258181) (lf 107214597963804)) (node (node (lf 117108257235091) (lf 112158642536524) (lf 117108257235091) (lf 117108257235091)) (lf 57729259987013) (lf 131407344877774) (lf 107214866989114)) (node (node (lf 1466531) (lf 1062926485121630220) (lf 1466531) (lf 1466531)) (lf 5436465225) (lf 3375377) (lf 927825092565123096)) (node (node (lf 129753983303844) (lf 15570108476) (lf 129753983303844) (lf 129753983303844)) (lf 729161) (lf 3359067) (lf 7822194193255813709854)))) (node (node (node (node (lf 1597575) (lf 837756400565698590) (lf 1597575) (lf 1597575)) (node (lf 100617462112403) (lf 1062947375842574386) (lf 100617462112403) (lf 100617462112403)) (lf 1728715) (lf 3441009)) (node (node (lf 94567463469188) (lf 819754096684089396) (lf 94567463469188) (lf 94567463469188)) (lf 1126002723126591642) (lf 16577781927) (lf 927848736225869854)) (node (node (lf 10671546515) (lf 14161330214) (lf 10671546515) (lf 10671546515)) (lf 15772262603) (lf 7852433461) (lf 954846689523630104)) (node (node (lf 1035920284480454790) (lf 129752305074196) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1745107) (lf 3522847) (lf 900812289282998300))) (node (node (node (lf 10000375941) (lf 774711501327269928) (lf 10000375941) (lf 10000375941)) (lf 4094074917) (lf 1810637) (lf 3506559)) (node (node (lf 113259295359110) (lf 954862085505450036) (lf 113259295359110) (lf 113259295359110)) (lf 8523341855) (lf 7449976939) (lf 94568939520044)) (node (node (lf 3959660571) (lf 15973736558) (lf 3959660571) (lf 3959660571)) (lf 130306155323533) (lf 1693418338862825560) (lf 6715389545532692463640)) (node (node (lf 127554691580040) (lf 801730897652367396) (lf 127554691580040) (lf 127554691580040)) (lf 974937) (lf 3350935) (lf 98964502642716))) (node (node (node (lf 1677795335) (lf 954855486422417448) (lf 1677795335) (lf 1677795335)) (lf 4228309043) (lf 1990885) (lf 900827138058944536)) (node (node (lf 1220629) (lf 7822338323837052616762) (lf 1220629) (lf 1220629)) (lf 8412670172895966150788) (lf 15906726061) (lf 927848737836482614)) (node (node (lf 10551960982613777399822) (lf 93467883945996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 131405532717199) (lf 14093884496544902529118) (lf 819738703521300504)) (node (node (lf 33538124898317) (lf 130853293113386) (lf 33538124898317) (lf 33538124898317)) (lf 1826967) (lf 3359055) (lf 116556688949276))) (node (node (node (lf 11476770955) (lf 837764097147093036) (lf 11476770955) (lf 11476770955)) (lf 434201) (lf 15906709733) (lf 113262784528412)) (node (node (lf 117110136283269) (lf 116556689047636) (lf 117110136283269) (lf 117110136283269)) (lf 99135754527527676485877768) (lf 131407344877774) (lf 112163273048140)) (node (node (lf 95119098552453) (lf 9529950222) (lf 95119098552453) (lf 95119098552453)) (lf 663631) (lf 3522833) (lf 83571340214296)) (node (node (lf 4228210727) (lf 13959299134) (lf 4228210727) (lf 4228210727)) (lf 14564368537) (lf 3375457) (lf 6862999530218191224862)))) (node (node (node (node (lf 1335443) (lf 7822338308443889827870) (lf 1335443) (lf 1335443)) (node (lf 102816619585683) (lf 936856480001851452) (lf 102816619585683) (lf 102816619585683)) (lf 1663131) (lf 3252619)) (node (node (lf 112161729912964) (lf 7822257255745224917044) (lf 112161729912964) (lf 112161729912964)) (lf 33538661785629) (lf 860263) (lf 89620801650718)) (node (node (lf 12282159239) (lf 14966734898) (lf 12282159239) (lf 12282159239)) (lf 42336231399437) (lf 16443547829) (lf 6715326495137909162008)) (node (node (lf 2751782921) (lf 1071938082557100052) (lf 2751782921) (lf 2751782921)) (lf 1744981) (lf 3227943) (lf 810742494416699420))) (node (node (node (lf 13221666949) (lf 7379508369780556333096) (lf 13221666949) (lf 13221666949)) (lf 7852171301) (lf 778271) (lf 878294296514854936)) (node (node (lf 1006739465) (lf 837769594705231926) (lf 1006739465) (lf 1006739465)) (lf 1630403) (lf 15906726059) (lf 819754091852234787)) (node (node (lf 12550660251) (lf 1071984262045827155) (lf 12550660251) (lf 12550660251)) (lf 8707854109071898132676) (lf 8523833403) (lf 7822194189957278826520)) (node (node (lf 102815948431499) (lf 11140562982) (lf 102815948431499) (lf 102815948431499)) (lf 581655) (lf 3260741) (lf 100064014286876))) (node (node (node (lf 4899282953) (lf 6862999537914772619308) (lf 4899282953) (lf 4899282953)) (lf 135801968418983) (lf 1892547) (lf 89620398997528)) (node (node (lf 29139004497941) (lf 927843786276061242) (lf 29139004497941) (lf 29139004497941)) (lf 4899528711) (lf 1067481769849749676) (lf 107214598307894)) (node (node (lf 1302681) (lf 9395748876) (lf 1302681) (lf 1302681)) (lf 8781650092566125265038) (lf 3195139) (lf 7822257240352062128152)) (node (node (lf 59927477723173) (lf 1062942977796046890) (lf 59927477723173) (lf 59927477723173)) (lf 9076798002143725928598) (lf 3375445) (lf 6862945487022662680606))) (node (node (node (lf 13624270987) (lf 900814491930394668) (lf 13624270987) (lf 13624270987)) (lf 34638710399027) (lf 16443613413) (lf 756691603313459230)) (node (node (lf 954862087049461892) (lf 14161117196) (lf 954862087049461892) (lf 954862087049461892)) (lf 8560262142083443769540) (lf 1657385143260479568) (lf 113262784921678)) (node (node (lf 99517413499013) (lf 134149948997646) (lf 99517413499013) (lf 99517413499013)) (lf 6510223437) (lf 3408153) (lf 819741997224149020)) (node (node (lf 7449436175) (lf 16375513150) (lf 7449436175) (lf 7449436175)) (lf 761883) (lf 3490145) (lf 6863008537417445982238))))) (node (node (node (node (node (lf 1106053) (lf 819742000042917918) (lf 1106053) (lf 1106053)) (node (lf 1360147564766511118) (lf 130857722298476) (lf 1360147564766511118) (lf 1360147564766511118)) (lf 1827037) (lf 3309923)) (node (node (lf 1946263557) (lf 954857685445673004) (lf 1946263557) (lf 1946263557)) (lf 94905178124558541550600218) (lf 7047274535) (lf 878300893987373086)) (node (node (lf 1677910023) (lf 14161182740) (lf 1677910023) (lf 1677910023)) (lf 8560262142083443753096) (lf 16577896691) (lf 711652306021744664)) (node (node (lf 8412526037914533249156) (lf 9002749779680795328532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 663625) (lf 3473693) (lf 954849988058529820))) (node (node (node (lf 4630585349) (lf 927828393113272350) (lf 4630585349) (lf 4630585349)) (lf 8929061900174174208146) (lf 6510321741) (lf 3219847)) (node (node (lf 5301854223) (lf 900818887963639860) (lf 5301854223) (lf 5301854223)) (lf 69823216705591) (lf 7047028777) (lf 810740295393411107)) (node (node (lf 10268893333) (lf 14161576004) (lf 10268893333) (lf 10268893333)) (lf 130306155323595) (lf 8523800691) (lf 6346436649659320827928)) (node (node (lf 7046766601) (lf 11006345252) (lf 7046766601) (lf 7046766601)) (lf 134704470204565) (lf 3178809) (lf 94564442800156))) (node (node (node (lf 9597689991) (lf 819747499614322728) (lf 9597689991) (lf 9597689991)) (lf 134702322573461) (lf 1585320401457348696) (lf 878300893584719896)) (node (node (lf 149538950184968) (lf 918834387998048310) (lf 149538950184968) (lf 149538950184968)) (lf 117111747322053) (lf 15772246187) (lf 837768491234181172)) (node (node (lf 10478164980977407000588) (lf 9127313416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 8707854109071898083468) (lf 16846250171) (lf 7822230218754297856024)) (node (node (lf 1053936882281627786) (lf 97867943788586) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1777863) (lf 3408201) (lf 102261024309276))) (node (node (node (lf 92919001325701) (lf 7379517379178834346028) (lf 92919001325701) (lf 92919001325701)) (lf 135252212498582) (lf 1990851) (lf 107212987154460)) (node (node (lf 46732801187861) (lf 109959619280968) (lf 46732801187861) (lf 46732801187861)) (lf 15503843527) (lf 1040495) (lf 954870335869190202)) (node (node (lf 1351843) (lf 130851279847436) (lf 1351843) (lf 1351843)) (lf 5436465229) (lf 3514795) (lf 7822338305145354944536)) (node (node (lf 130303739125901) (lf 507964) (lf 130303739125901) (lf 130303739125901)) (lf 6510288969) (lf 3359063) (lf 6641602572536254922782)))) (node (node (node (node (lf 1597573) (lf 7600896314765679738910) (lf 1597573) (lf 1597573)) (node (lf 92484965266054652776169490) (lf 1044932977064640562) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1810587) (lf 3309933)) (node (node (lf 42334217805837) (lf 7379517383576880857140) (lf 42334217805837) (lf 42334217805837)) (lf 137451504287914) (lf 15638257831) (lf 837756396002107422)) (node (node (lf 10671562903) (lf 14161313828) (lf 10671562903) (lf 10671562903)) (lf 5167996939) (lf 2007157) (lf 819738698689249304)) (node (node (lf 100616656707719) (lf 9932619796) (lf 100616656707719) (lf 100616656707719)) (lf 14027440328) (lf 3440927) (lf 810740295393411100))) (node (node (node (lf 10000343173) (lf 6641602578033813061672) (lf 10000343173) (lf 10000343173)) (lf 3557187621) (lf 6241755165) (lf 3408255)) (node (node (lf 113810124955783) (lf 7822347327737772490804) (lf 113810124955783) (lf 113810124955783)) (lf 4228309023) (lf 128108541542568) (lf 819749701120606252)) (node (node (lf 2080612379) (lf 15839420524) (lf 2080612379) (lf 2080612379)) (lf 130306155323589) (lf 16577781943) (lf 756688306724732952)) (node (node (lf 92919873962120) (lf 129753378816036) (lf 92919873962120) (lf 92919873962120)) (lf 9002984002601856041108) (lf 3195197) (lf 918833285130780700))) (node (node (node (lf 13356032135) (lf 837761898123837480) (lf 13356032135) (lf 13356032135)) (lf 134152566751380) (lf 106994141370981130044981282) (lf 837753097467224088)) (node (node (lf 12013707411) (lf 954863185017077814) (lf 12013707411) (lf 12013707411)) (lf 117111747289221) (lf 7315497005) (lf 878304194132918326)) (node (node (lf 1302559) (lf 7674512144379207122956) (lf 1302559) (lf 1302559)) (lf 100949364644900102929465358) (lf 2007261) (lf 7527091320773662916632)) (node (node (lf 33538124898341) (lf 114360618450986) (lf 33538124898341) (lf 33538124898341)) (lf 2023635) (lf 3391821) (lf 112158642372636))) (node (node (node (lf 5033271307) (lf 819749698637578284) (lf 5033271307) (lf 5033271307)) (lf 450601) (lf 7315693637) (lf 102265520603164)) (node (node (lf 99516071190661) (lf 954876377143345230) (lf 99516071190661) (lf 99516071190661)) (lf 57729259970569) (lf 16040935654) (lf 109964249792584)) (node (node (lf 88253503491431971867082756) (lf 7674728317161321299980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5436465225) (lf 3408145) (lf 927825094578389016)) (node (node (lf 1062944631225090188) (lf 15838576700) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 5973286937) (lf 3391835) (lf 774706003769131038)))) (node (node (node (node (lf 1204363) (lf 7822320294045380313118) (lf 1204363) (lf 1204363)) (node (lf 133602945179827) (lf 129749620342844) (lf 133602945179827) (lf 133602945179827)) (lf 2056403) (lf 3457393)) (node (node (lf 112159649513604) (lf 7379535397975390371892) (lf 112159649513604) (lf 112159649513604)) (lf 33539064504365) (lf 15503777959) (lf 954849988058570782)) (node (node (lf 12282159251) (lf 14966636582) (lf 12282159251) (lf 12282159251)) (lf 15772278987) (lf 16443662549) (lf 83569326391320)) (node (node (lf 1035927981061849222) (lf 130851816718356) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1728707) (lf 3195173) (lf 918826688060915740))) (node (node (node (lf 11074117765) (lf 774711503340535848) (lf 11074117765) (lf 11074117765)) (lf 4094074901) (lf 794719) (lf 3539327)) (node (node (lf 113260302033034) (lf 98964503003188) (lf 113260302033034) (lf 113260302033034)) (lf 565315) (lf 16040960235) (lf 94564442988588)) (node (node (lf 3959676955) (lf 16376291444) (lf 3959676955) (lf 3959676955)) (lf 130306960629957) (lf 2056315) (lf 6862963498122637312024)) (node (node (lf 127554691563656) (lf 9002812838871671652388) (lf 127554691563656) (lf 127554691563656)) (lf 729111) (lf 3547567) (lf 837769590141796380))) (node (node (node (lf 1677795333) (lf 954855488435683368) (lf 1677795333) (lf 1677795333)) (lf 3691405351) (lf 1876163) (lf 918841536568459288)) (node (node (lf 15944596496403) (lf 918836585008037946) (lf 15944596496403) (lf 15944596496403)) (lf 1630279) (lf 15906676941) (lf 954863182198259747)) (node (node (lf 10551960982613777367054) (lf 765688906493804556) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8781650092566125297862) (lf 14093884496544902398014) (lf 7379535382582227583000)) (node (node (lf 59927477723179) (lf 134151828045866) (lf 59927477723179) (lf 59927477723179)) (lf 2023623) (lf 3457359) (lf 8456503324))) (node (node (node (lf 13624254603) (lf 7527172396562072010796) (lf 13624254603) (lf 13624254603)) (lf 335897) (lf 16443580645) (lf 13087014940)) (node (node (lf 810731505810817156) (lf 14966390792) (lf 810731505810817156) (lf 810731505810817156)) (lf 99135754527527676485861384) (lf 7449976937) (lf 112163273293900)) (node (node (lf 125905692598437) (lf 9529966606) (lf 125905692598437) (lf 125905692598437)) (lf 53331750395977) (lf 3358995) (lf 756691601501437980)) (node (node (lf 2886000655) (lf 15570108478) (lf 2886000655) (lf 2886000655)) (lf 14564270233) (lf 3408225) (lf 7822230222052832739358)))) (node (node (node (node (lf 1597587) (lf 918821191845249054) (lf 1597587) (lf 1597587)) (node (lf 133603213631667) (lf 1044949469739221052) (lf 133603213631667) (lf 133603213631667)) (lf 2056347) (lf 3424633)) (node (node (lf 1171471) (lf 837768493180338228) (lf 1171471) (lf 1171471)) (lf 11658617006051033448476) (lf 860261) (lf 107212987695134)) (node (node (lf 1253401) (lf 1728572) (lf 1253401) (lf 1253401)) (lf 59928551661581) (lf 16443416757) (lf 6862900447727854010392)) (node (node (lf 7046766631) (lf 1098959680723976212) (lf 7046766631) (lf 7046766631)) (lf 64327135043605) (lf 3359023) (lf 819749693805658140))) (node (node (node (lf 13221798021) (lf 810740298346299432) (lf 13221798021) (lf 13221798021)) (lf 7852171285) (lf 1827023) (lf 774708756306296856)) (node (node (lf 5435940873) (lf 900819987475267638) (lf 5435940873) (lf 5435940873)) (lf 1663171) (lf 16846282987) (lf 819754092724666420)) (node (node (lf 12550627475) (lf 76974940848136) (lf 12550627475) (lf 12550627475)) (lf 8117504253868195217548) (lf 2056435) (lf 774702705234247704)) (node (node (lf 129205167038635) (lf 114360350015526) (lf 129205167038635) (lf 129205167038635)) (lf 974871) (lf 3293509) (lf 900822184887795740))) (node (node (node (lf 79791760605869319544422404) (lf 7822230229749414133804) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 100617260679318) (lf 1892515) (lf 107212585041944)) (node (node (lf 46731190542357) (lf 954865382027067450) (lf 46731190542357) (lf 46731190542357)) (lf 98531217785703672605851654) (lf 1957999) (lf 900827140340645946)) (node (node (lf 1294488) (lf 107761535320076) (lf 1294488) (lf 1294488)) (lf 8781650092016033906830) (lf 3252619) (lf 837753100017549336)) (node (node (lf 59926403915789) (lf 1071950177185005610) (lf 59926403915789) (lf 59926403915789)) (lf 6510288981) (lf 3391829) (lf 7600815249972386922526))) (node (node (node (lf 11476885643) (lf 7600977387255553949740) (lf 11476885643) (lf 11476885643)) (lf 34638710399019) (lf 15906676933) (lf 774706000279396382)) (node (node (lf 954862087250813060) (lf 14966423564) (lf 954862087250813060) (lf 954862087250813060)) (lf 7969930299079227113608) (lf 202317522370664) (lf 116561319559252)) (node (node (lf 125906229502117) (lf 1071934784022216718) (lf 125906229502117) (lf 125906229502117)) (lf 6510223437) (lf 3424537) (lf 837756396002066460)) (node (node (lf 7449600039) (lf 127556503011396) (lf 7449600039) (lf 7449600039)) (lf 1007691) (lf 3514795) (lf 7379517371482252951582))))) (node (node (node (node (node (lf 1138821) (lf 819742002056183838) (lf 1138821) (lf 1138821)) (node (lf 1360147564766478350) (lf 134156257230956) (lf 1360147564766478350) (lf 1360147564766478350)) (lf 1810643) (lf 3342691)) (node (node (lf 3020136461) (lf 954857687458938924) (lf 3020136461) (lf 3020136461)) (lf 102816351084699) (lf 16040927463) (lf 819741997224189982)) (node (node (lf 3691192343) (lf 14966489108) (lf 3691192343) (lf 3691192343)) (lf 1663051) (lf 16443662515) (lf 756688302966538264)) (node (node (lf 8412526040113556504708) (lf 93468420816916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 794705) (lf 3522845) (lf 86867861291036))) (node (node (node (lf 2483134469) (lf 954849988864278558) (lf 2483134469) (lf 2483134469)) (lf 8929061901273685835922) (lf 6510321693) (lf 3416479)) (node (node (lf 647183) (lf 900818889976905780) (lf 647183) (lf 647183)) (lf 4228341791) (lf 128108608430249) (lf 810740296400142376)) (node (node (lf 10268876937) (lf 14966882372) (lf 10268876937) (lf 10268876937)) (lf 114912724082829) (lf 8523800679) (lf 6715371531134182948888)) (node (node (lf 92919941079177) (lf 11006361636) (lf 92919941079177) (lf 92919941079177)) (lf 9003002018649834406084) (lf 3211577) (lf 94566456066076))) (node (node (node (lf 11208302727) (lf 7600896320263237877800) (lf 11208302727) (lf 11208302727)) (lf 134702322458773) (lf 1585320401457348688) (lf 819738698689306648)) (node (node (lf 3422724115) (lf 927841585239539766) (lf 3422724115) (lf 3422724115)) (lf 125908377215173) (lf 9224444023324234301610) (lf 927848737702264884)) (node (node (lf 10478164998020038606868) (lf 129751499767816) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1695823) (lf 2056437) (lf 810731502253277208)) (node (node (lf 8633913990596238000266) (lf 11408998442) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 2023641) (lf 3424585) (lf 102263037575196))) (node (node (node (lf 110512261111941) (lf 7527091331768779194412) (lf 110512261111941) (lf 110512261111941)) (lf 3691421721) (lf 8929278100447367282850) (lf 98966985670684)) (node (node (lf 83417800140907063963435012) (lf 954875277631717452) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 13893165191) (lf 909391) (lf 107214866743354)) (node (node (lf 1368227) (lf 134149814779916) (lf 1368227) (lf 1368227)) (lf 5436465229) (lf 3211529) (lf 918817893310365720)) (node (node (lf 130303739076749) (lf 13153894460) (lf 130303739076749) (lf 130303739076749)) (lf 794713) (lf 3424599) (lf 6715389548831227346974)))) (node (node (node (node (lf 1138823) (lf 7822257243650597011486) (lf 1138823) (lf 1138823)) (node (lf 92487031301390908245950482) (lf 1062947375842558002) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 2056415) (lf 3285391)) (node (node (lf 112711552835723) (lf 7822239241346715402292) (lf 112711552835723) (lf 112711552835723)) (lf 137451504287898) (lf 16577847527) (lf 837756396606275614)) (node (node (lf 10268893319) (lf 14966620196) (lf 10268893319) (lf 10268893319)) (lf 99740291179273090748661770) (lf 7852679253) (lf 837753097467166744)) (node (node (lf 127005875314855) (lf 114359142055956) (lf 127005875314855) (lf 127005875314855)) (lf 14027423944) (lf 3473695) (lf 819747494782369820))) (node (node (node (lf 11074084997) (lf 6715389554328785485864) (lf 11074084997) (lf 11074084997)) (lf 3557187605) (lf 14832804045) (lf 3441023)) (node (node (lf 86871016292486) (lf 927840487741177908) (lf 86871016292486) (lf 86871016292486)) (lf 8523341879) (lf 128108541313192) (lf 878301994438541356)) (node (node (lf 1946378259) (lf 15839518828) (lf 1946378259) (lf 1946378259)) (lf 114912724033677) (lf 135805928259766) (lf 756688308737998872)) (node (node (lf 127554691580068) (lf 130852890460196) (lf 127554691580068) (lf 127554691580068)) (lf 9003002017000365523092) (lf 3244349) (lf 954862082686615580))) (node (node (node (lf 7305658333200028598407) (lf 900812292907139112) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 134152566636692) (lf 1892581) (lf 837753098071392280)) (node (node (lf 12013756563) (lf 100064014630966) (lf 12013756563) (lf 12013756563)) (lf 8412634141899923931268) (lf 13429720636300764741676) (lf 900827140072210486)) (node (node (lf 10551960965571011592206) (lf 90169349013516) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 100949364644900102929432590) (lf 1941725) (lf 7822239225953552613400)) (node (node (lf 24741897609229) (lf 127554758180906) (lf 24741897609229) (lf 24741897609229)) (lf 1728663) (lf 3457357) (lf 113258154016796))) (node (node (node (lf 9597722763) (lf 7822257251347178405932) (lf 9597722763) (lf 9597722763)) (lf 450585) (lf 7315693605) (lf 107214866432028)) (node (node (lf 117108257235077) (lf 954876379156611150) (lf 117108257235077) (lf 117108257235077)) (lf 99135754527527676485877828) (lf 16040935630) (lf 109964250038344)) (node (node (lf 88255274414894044227608610) (lf 81373390077966) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 6510223439) (lf 3440913) (lf 954846690329395224)) (node (node (lf 129753983303820) (lf 15972810812) (lf 129753983303820) (lf 129753983303820)) (lf 729113) (lf 3490139) (lf 774706005782396958)))) (node (node (node (node (lf 1335435) (lf 900806793335734302) (lf 1335435) (lf 1335435)) (node (lf 102816485367955) (lf 130849266188348) (lf 102816485367955) (lf 102816485367955)) (lf 1728667) (lf 3482023)) (node (node (lf 112161729912970) (lf 7527109350565335220276) (lf 112161729912970) (lf 112161729912970)) (lf 33539064504349) (lf 9076870068535266164902) (lf 954849988058832926)) (node (node (lf 10671546503) (lf 14161362986) (lf 10671546503) (lf 10671546503)) (lf 13893197963) (lf 16443662517) (lf 83571339657240)) (node (node (lf 1384489) (lf 801722101559345172) (lf 1384489) (lf 1384489)) (lf 1990867) (lf 3227941) (lf 92365419511836))) (node (node (node (lf 13221601413) (lf 6715425583125804515368) (lf 13221601413) (lf 13221601413)) (lf 7852236853) (lf 778319) (lf 107212584484888)) (node (node (lf 113260302033030) (lf 7822257256844736544822) (lf 113260302033030) (lf 113260302033030)) (lf 581699) (lf 16846266603) (lf 107213927219244)) (node (node (lf 10671579283) (lf 16376389748) (lf 10671579283) (lf 10671579283)) (lf 130305886822541) (lf 8523833459) (lf 7379472332187444281368)) (node (node (lf 1400875) (lf 90164114718756) (lf 1400875) (lf 1400875)) (lf 680007) (lf 3178821) (lf 954863182198259740))) (node (node (node (lf 2751668233) (lf 92367433236520) (lf 2751668233) (lf 2751668233)) (lf 4228309031) (lf 1925351) (lf 927848735823216664)) (node (node (lf 29139004465171) (lf 918836587021303866) (lf 29139004465171) (lf 29139004465171)) (lf 5302198343) (lf 15906676909) (lf 954863182198366262)) (node (node (lf 10671579279) (lf 97865930522636) (lf 10671579279) (lf 10671579279)) (lf 8191291231262545068174) (lf 14093884496544365527102) (lf 7527109335172172431384)) (node (node (lf 59926403964941) (lf 801734196187250730) (lf 59926403964941) (lf 59926403964941)) (lf 1630359) (lf 3490127) (lf 6346436652957855711262))) (node (node (node (lf 10403045515) (lf 7600959372857044434988) (lf 10403045515) (lf 10403045515)) (lf 1405152774043533336) (lf 15638241477) (lf 13087260700)) (node (node (lf 954846693886673028) (lf 116007604027400) (lf 954846693886673028) (lf 954846693886673028)) (lf 128107132035271) (lf 7449976913) (lf 954876383787122766)) (node (node (lf 99517145063557) (lf 107761669537806) (lf 99517145063557) (lf 99517145063557)) (lf 5436448841) (lf 3178773) (lf 774706000279355420)) (node (node (lf 7449436199) (lf 15838576702) (lf 7449436199) (lf 7449436199)) (lf 761931) (lf 3440993) (lf 810734800788160542)))) (node (node (node (node (lf 7158066364012550996100) (lf 918821193858514974) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6863008549520194945170) (lf 1071971067906097212) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 9224371956932425629850) (lf 3449251)) (node (node (lf 122891) (lf 837768495193604148) (lf 122891) (lf 122891)) (lf 1423171021246464044) (lf 860233) (lf 86869874597918)) (node (node (lf 1677910025) (lf 1826876) (lf 1677910025) (lf 1677910025)) (lf 100344827939109294114947140) (lf 1103514964915290292) (lf 7822131139562495524888)) (node (node (lf 2751766537) (lf 91270471270436) (lf 2751766537) (lf 2751766537)) (lf 102762974726248130400632900) (lf 3457327) (lf 837764092583575580))) (node (node (node (lf 7231862348606289805445) (lf 810740300359565352) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 64325524299797) (lf 1826975) (lf 878296495538143256)) (node (node (lf 5435924489) (lf 900819989488533558) (lf 5435924489) (lf 5435924489)) (lf 1613893) (lf 16040943819) (lf 878301994975412276)) (node (node (lf 12550627467) (lf 90169080578056) (lf 12550627467) (lf 12550627467)) (lf 8707800064226900869260) (lf 2056427) (lf 774702707247513624)) (node (node (lf 129205167022219) (lf 127554489745446) (lf 129205167022219) (lf 129205167022219)) (lf 103367511432038938879508502) (lf 3342661) (lf 918836583665713180))) (node (node (node (lf 92919001325703) (lf 810742497369554988) (lf 92919001325703) (lf 92919001325703)) (lf 135252212596902) (lf 1990891) (lf 107212585287704)) (node (node (lf 46732801155093) (lf 954865384040333370) (lf 46732801155093) (lf 46732801155093)) (lf 13893181639) (lf 8523735147) (lf 927848738104918074)) (node (node (lf 303139) (lf 114358605185036) (lf 303139) (lf 303139)) (lf 1712209) (lf 3293443) (lf 837753102030815256)) (node (node (lf 59927477723149) (lf 1062942977796063274) (lf 59927477723149) (lf 59927477723149)) (lf 5973385289) (lf 3424597) (lf 7822176178857304195102))) (node (node (node (lf 13624500363) (lf 918828888426643500) (lf 13624500363) (lf 13624500363)) (lf 33539064487979) (lf 15906676901) (lf 774706001822973982)) (node (node (lf 1237015) (lf 116007872462860) (lf 1237015) (lf 1237015)) (lf 8560226109437932765320) (lf 202317522370640) (lf 116561319805012)) (node (node (lf 6641602578041397330052) (lf 90169885884436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 663629) (lf 3375389) (lf 900806791724777500)) (node (node (lf 7449403407) (lf 129755526299716) (lf 7449403407) (lf 7449403407)) (lf 614427) (lf 3539297) (lf 7527091324072197799966))))) (node (node (node (node (node (lf 1204357) (lf 7379535385880762466334) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 134156391448686) (lf 1466419) (lf 1466419)) (lf 1810635) (lf 3178861)) (node (node (lf 5167620109) (lf 94566456492076) (lf 5167620109) (lf 5167620109)) (lf 138001260109995) (lf 16577798375) (lf 819741998096760862)) (node (node (lf 3691241495) (lf 116008409333780) (lf 3691241495) (lf 3691241495)) (lf 5302231115) (lf 16846315699) (lf 774702701744455704)) (node (node (lf 1368103) (lf 97866467393556) (lf 1368103) (lf 1368103)) (lf 114912858317001) (lf 3359007) (lf 86869874556956))) (node (node (node (lf 4630618117) (lf 954849990877544478) (lf 4630618117) (lf 4630618117)) (lf 1482805) (lf 6241820749) (lf 3359103)) (node (node (lf 5301854223) (lf 7822338320538517733428) (lf 5301854223) (lf 5301854223)) (lf 8523341883) (lf 128108474212521) (lf 107213659029544)) (node (node (lf 972861642219094152) (lf 15570985064) (lf 972861642219094152) (lf 972861642219094152)) (lf 130305886871749) (lf 8523800631) (lf 6862945483724127797272)) (node (node (lf 128104447402149) (lf 114360215797796) (lf 128104447402149) (lf 128104447402149)) (lf 8117540287063797563540) (lf 3277113) (lf 819754091852234780))) (node (node (node (lf 10134610055) (lf 7822257249148155150376) (lf 10134610055) (lf 10134610055)) (lf 99517749035156) (lf 1585320401457315920) (lf 819738699561877528)) (node (node (lf 82814444134824463330082835) (lf 927841587252805686) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 117111478853765) (lf 1941613) (lf 107214464090164)) (node (node (lf 10478164998020038606860) (lf 8560226073697495678984) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 100949364644900102929465414) (lf 2056429) (lf 810731504266543128)) (node (node (lf 1053944578863022218) (lf 11409014826) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1777815) (lf 3244363) (lf 109959619084316))) (node (node (node (lf 110512261243017) (lf 7822239236948668891180) (lf 110512261243017) (lf 110512261243017)) (lf 450613) (lf 7315726437) (lf 107214463729692)) (node (node (lf 99516071190675) (lf 954875279644983372) (lf 99516071190675) (lf 99516071190675)) (lf 1646665) (lf 8523735119) (lf 102265521160250)) (node (node (lf 1400995) (lf 1044912086343712780) (lf 1400995) (lf 1400995)) (lf 53331750412361) (lf 3326217) (lf 918817895323631640)) (node (node (lf 95119165653132) (lf 13959299132) (lf 95119165653132) (lf 95119165653132)) (lf 6510288921) (lf 3539287) (lf 6862963501421172195358)))) (node (node (node (node (lf 1204359) (lf 837756398552432670) (lf 1204359) (lf 1204359)) (node (lf 102816619602099) (lf 1098976173398392882) (lf 102816619602099) (lf 102816619602099)) (lf 1826971) (lf 3375473)) (node (node (lf 112711552835717) (lf 819754094670823476) (lf 112711552835717) (lf 112711552835717)) (lf 137451504222362) (lf 16040911015) (lf 918821190502735902)) (node (node (lf 12282175639) (lf 122606552858660) (lf 12282175639) (lf 12282175639)) (lf 13893214411) (lf 7852564565) (lf 918817891967795224)) (node (node (lf 127005875298439) (lf 127553281785876) (lf 127005875298439) (lf 127005875298439)) (lf 696403) (lf 3490079) (lf 837761893560287260))) (node (node (node (lf 13221568645) (lf 6862963506918730334248) (lf 13221568645) (lf 13221568645)) (lf 7852171315) (lf 1810645) (lf 3473791)) (node (node (lf 927828394254614662) (lf 954862083492184116) (lf 927828394254614662) (lf 927828394254614662)) (lf 69823216672799) (lf 128108407095464) (lf 94564442800163)) (node (node (lf 1946378251) (lf 15973638254) (lf 1946378251) (lf 1946378251)) (lf 130306960662733) (lf 958569) (lf 6641602569237720039448)) (node (node (lf 1044928033423917192) (lf 134151425392676) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 729159) (lf 3277117) (lf 98962489376796))) (node (node (node (lf 1122313) (lf 918826691416653864) (lf 1122313) (lf 1122313)) (lf 1499191) (lf 1925349) (lf 878304192119652376)) (node (node (lf 7748434236364146507923) (lf 900822188511789114) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8412670170696942895236) (lf 15906726093) (lf 918841538581725238)) (node (node (lf 10551960982613777399830) (lf 91268860657676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 114912858300559) (lf 137455329968348) (lf 819738701508034584)) (node (node (lf 59926403964965) (lf 129753781469226) (lf 59926403964965) (lf 59926403964965)) (lf 2023647) (lf 3490125) (lf 116554675683356))) (node (node (node (lf 10403029131) (lf 837764095133827116) (lf 10403029131) (lf 10403029131)) (lf 434217) (lf 7852564549) (lf 112163272884252)) (node (node (lf 117110136316053) (lf 113258154164302) (lf 117110136316053) (lf 117110136316053)) (lf 99135164195684672269221896) (lf 16040902862) (lf 927853686511222860)) (node (node (lf 99517413531813) (lf 93468018163726) (lf 99517413531813) (lf 99517413531813)) (lf 6510223439) (lf 3457297) (lf 954846692342661144)) (node (node (lf 129753983254668) (lf 16375513148) (lf 129753983254668) (lf 129753983254668)) (lf 14564368585) (lf 3318163) (lf 6715425577628246376478)))) (node (node (node (node (lf 1597579) (lf 900806795349000222) (lf 1597579) (lf 1597579)) (node (lf 133603213615283) (lf 134148203724860) (lf 133603213615283) (lf 133603213615283)) (lf 2056395) (lf 3506545)) (node (node (lf 918828891447050372) (lf 7600896326860307644468) (lf 918828891447050372) (lf 918828891447050372)) (lf 33539064438813) (lf 1908841) (lf 954870333990141982)) (node (node (lf 12282224791) (lf 14966669354) (lf 12282224791) (lf 12282224791)) (lf 1679437) (lf 16443547861) (lf 6346391613663047041048)) (node (node (lf 2751782949) (lf 81368021696532) (lf 2751782949) (lf 2751782949)) (lf 1728659) (lf 3162407) (lf 92367432777756))) (node (node (node (lf 11074183301) (lf 6862999535715749363752) (lf 11074183301) (lf 11074183301)) (lf 3557072917) (lf 1040479) (lf 878288798956634136)) (node (node (lf 927828394254614662) (lf 837769592691966006) (lf 927828394254614662) (lf 927828394254614662)) (lf 1614019) (lf 15906726091) (lf 107213927465004)) (node (node (lf 10671579275) (lf 14965784636) (lf 10671579275) (lf 10671579275)) (lf 130306960629901) (lf 8523833451) (lf 7527046284777389129752)) (node (node (lf 3959791659) (lf 1098968476816998436) (lf 3959791659) (lf 3959791659)) (lf 974919) (lf 3227973) (lf 100062001020956))) (node (node (node (lf 4899151881) (lf 6715425585324827770924) (lf 4899151881) (lf 4899151881)) (lf 93696104730988573316399126) (lf 1990887) (lf 954870333587488792)) (node (node (lf 46731190509587) (lf 7822347331036307374138) (lf 46731190509587) (lf 46731190509587)) (lf 6912811079) (lf 15906480301) (lf 954870335600754742)) (node (node (lf 999886538786652302) (lf 9395732492) (lf 999886538786652302) (lf 999886538786652302)) (lf 8781650092566125297806) (lf 14093884494345342271550) (lf 7600896311467144855576)) (node (node (lf 33538124849165) (lf 8707664936990316838954) (lf 33538124849165) (lf 33538124849165)) (lf 2023575) (lf 3539279) (lf 6715371534432717832222))) (node (node (node (lf 11476787339) (lf 900814489917128748) (lf 11476787339) (lf 11476787339)) (lf 1531963) (lf 15638241445) (lf 756691601501478942)) (node (node (lf 954862087250813074) (lf 122604673810440) (lf 954862087250813074) (lf 954862087250813074)) (lf 128107668971721) (lf 7315726417) (lf 113262784675918)) (node (node (lf 125906229469349) (lf 130851414065166) (lf 125906229469349) (lf 125906229469349)) (lf 5436448841) (lf 3375385) (lf 810734797835190300)) (node (node (lf 7449600043) (lf 15972810814) (lf 7449600043) (lf 7449600043)) (lf 1007709) (lf 3473761) (lf 810734802801426462)))) (node (node (node (node (lf 872488965) (lf 7822347315643144585246) (lf 872488965) (lf 872488965)) (node (lf 8929061901273753084066) (lf 8560226106682844512324) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1810525) (lf 3506553)) (node (node (lf 122887) (lf 7527172400960118521908) (lf 122887) (lf 122887)) (lf 4228341815) (lf 860201) (lf 86869874860062)) (node (node (lf 1677893641) (lf 1728574) (lf 1677893641) (lf 1677893641)) (lf 100344237589254090412032012) (lf 1040503) (lf 711652310450946072)) (node (node (lf 7046766629) (lf 93469494558756) (lf 7046766629) (lf 7046766629)) (lf 102762089264516544363790356) (lf 3162419) (lf 900814488306286620))) (node (node (node (lf 1006706695) (lf 7822239234749645635624) (lf 1006706695) (lf 1006706695)) (lf 99517816152213) (lf 12986944728738600517712) (lf 810731499300347928)) (node (node (lf 149538950201356) (lf 7822338321638029361206) (lf 149538950201356) (lf 149538950201356)) (lf 46734412161093) (lf 16040943787) (lf 837768490630152227)) (node (node (lf 33537050976269) (lf 93467615510536) (lf 33537050976269) (lf 33537050976269)) (lf 8707854109071898132620) (lf 2056379) (lf 6715425574329711493144)) (node (node (lf 837764100167843978) (lf 130853024677926) (lf 837764100167843978) (lf 837764100167843978)) (lf 1777875) (lf 3293511) (lf 927843783054671900))) (node (node (node (lf 110511187370119) (lf 810742499382820908) (lf 110511187370119) (lf 110511187370119)) (lf 135252212596886) (lf 1925315) (lf 86863767650332)) (node (node (lf 29139004465157) (lf 102263037886522) (lf 29139004465157) (lf 29139004465157)) (lf 15503794375) (lf 8523735143) (lf 954865381221548067)) (node (node (lf 319523) (lf 127552744914956) (lf 319523) (lf 319523)) (lf 44535523156041) (lf 3326211) (lf 900803494800850968)) (node (node (lf 95119232770189) (lf 11945869362) (lf 95119232770189) (lf 95119232770189)) (lf 729173) (lf 3473749) (lf 756691605259616286))) (node (node (node (lf 1155085) (lf 918828890439909420) (lf 1155085) (lf 1155085)) (lf 34638576115755) (lf 16443547813) (lf 810734797835231262)) (node (node (lf 1677910035) (lf 14966439950) (lf 1677910035) (lf 1677910035)) (lf 8560262138234951729288) (lf 202317522337872) (lf 10939777120)) (node (node (lf 8412526040113757855906) (lf 6567779561946705330196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 6510223433) (lf 3391773) (lf 918821190502694940)) (node (node (lf 7449600015) (lf 134154378182736) (lf 7449600015) (lf 7449600015)) (lf 1007643) (lf 3162467) (lf 7600878300367170224158))))))
set_option maxRecDepth 524288 in
private def p18465 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd621adc43b06b5088e0b48222844b05a4112422182d2088210ec1690439288e0b48a2294eb059c53a4a5582ce295209ac43d0269055e21e815685bf0b7c1ec4b05861e0cfa56ac3910a2e2b52581c11704bd2c061cd893295ff0e0c17845cf8bf6173a57ec04f0185170e2e182ec952b10cc54a44438866110a57dc4390202053a57cc36715d92bde1bf84fe957f058c55f4af58a7a14ec23245c58816106c2a745b38c3a17122c2c5b30b090d7e1af887c8c4f18a421b86270aa52bce2f886290c4e2a4629c82a70bb710dc2ed45a98a7210dc15185270aa508262938209105a2a442d44a8f884a14e409882a9151e0ecc1d88830841314e4151820895e30f9429c82a9151d03be1f880ee905b14e421b882c873f0e3c1cf482f8a3e14e441743a5810e051a162c3a515120b1426c4aef80b2030a4c7c98f12be04fc4f44aed85aa0bc22eec42b0bb92bae15f82ec95d300dc07a455d800217bc2ae4ae7884a04ac55ac439156903be28d80ee94a3059c52843a9872210bc1d44865810e2192513c439055e289a572c38f01a20e82566c43915992b8e2bf856a8ae316cc2b845d18c521742242c48509d12b8629f8aa095bf00a40484add886e147c56e4a6382ce298a56ec4e309fe155c54d860e95b70ffc1fb8144955b0e3c1ef80e30a2210a41d04a8987222ab2251c39115110dae25183e900b20b541b582f095af09bc39146138c2a184a56ac2c5074929b61c8842f0a3629b2077c391085e03ba55dc62f0b3b18542ce4ab981b60512518c39101dd20ce1548831886e28c22c7c437014205442c785fb0c622ae2417c3e50866109422185f10c52189c41647238e4620ca3c4c43d022e04e40ab472390620f942198789084a110c2f886290c4e147c3918ad5105d20b615385528fab04c414a80d902891c8e3c48abb15ae1f54391482b87aa0f4c12f47d58a7e20b415887d502720a34107827110552b66217854e95af2aec0ac82b10fa91776043814287af0c3c20e425d81c610a428885dc84b7096c1eb825c95872b0c2984a319462053a56ac53909c61542569c40908160a3255dc51f10620f9421984251576110a568c6250b51178e31485e307792a5e1ff8a9687530fc41d44acf8c5e174e30a85d2905b20b43c48acf0faa161c4184acf82b209b43914587825610e41f28425088617c43148587159b0aac5134acb87ca1094221428b8866148429c82a30aa62a74221420984120a2a077c0ef07512b2621b82b10bb52b1e03f80be958b01cc00e4ac3876e0bc2560c05702412afe23b817e957b0f8c1c08440957717c431486271573138c2ab4a95884a2a5255bc4e309fd2ad654a81010bfa053c2c8c5b30b21168630e85a08af718742bd4a9f953e161a559c1f913d92ac61c8842d07512abe1c883a8955b0b0c1d24aab87220e922fcc5fb0bf12aa6065821c954f10e40508152954b136c27f45dd871e1772551c20f05112a86107828c951f10dc5474a9f8c5217c2547c4430be218a42c38627151d2a762f88a9b8c52189a54cc20f04bd2a5e21b8527055e154a54ac3e70885176e271855486030b7418045c38bb618942e14a93871e0f6c1d08a4714512a46312862a951f053c1dd85528bbb0e842ee861d0b020512546c5fb0b1d15fe312857e9517013c060461f8bf217ec30f4a89885a0b0c1d3449380e22942248c49309220f62543c4bf09d52a16038809094eb12e403881e3038918662458a74813301ec20e4095812a001404c45958c32165252dc4b90381090e0b482428b5f18342d742438196090c52d4a8380ee070a258c4b1099916ee2f785ba9503114422e84d894ff0ca419b841c94fb032c01880f294f7115c22884aa94f300e41d180f894ef04f409d801c94eb01240c94a7388ba13aa538c049038611540c94a6f82760a322acc5590001186630c85ac85a30adc19a82d094db0fbc1d4433386660c9c20e459f8c42167a535c44b0c0e18842ff4a53856e0b42302c049032116660b18a52843f058c10f45978c42165a2b0c4850955156e2ad8598896f112c2b08604896b12d425b841c94d3119400e818f08ca00742958a678232098a532c48b0955298e25c81c2841703141054a61856e00ec24082cc94bf0adc01d8481059d101e25c84d886870f1c131433d8686101c19e4a5d8c1613322dbc6190b6d296e282822294b3058c01d84810301295e30c859494ab130c03e81c494a711fc2828223000e0612300c55b0c02112a528c4bf0385087e10e821f000e11440c24a4f8ad202d63148586816702cc00680b4949b1414120851c949706c40d58477095112be03e841c80f301e420e44ad895e113425644bd8a8615042324303826a055c09b801c85fb0c0c1e182fc897712f425d841c94930fcc0934a478be6291631285da948710a41cf8a41828628fe2ee861d0b0128f62128143088228ee2bf86250be528e6183831e8bab0c541ad45638ac6175251bc43b05ba0c3c1c38354946b14fc2a744ef897e071a276c4ef08aa13b2519c439026614e40a88a318aa628be2c785fb0c610a2e098829505010a26145841b051104d6088813502ad28b623984a89457133c269846489ab134426a8464945310cc1ed84210885289e083814e944b10cc1c283e7088d10fe211843306f60f9c21f407380de01cc20e4a2381960882510c0310125) (ReplayFast.packedGroup 6 0x9ac3918aad0e5e09340bb8175027214fc1468215051e18f431d86ab0a5e1aa4030801d00e2263a354c1390a7e10f40d886a91722294c1e684310666153a355c731055a27e2354c1b1172a0bfa253cb8b145217d42bd838501b62e3c21485f3148a0e841cf846f056616cc2e5857f0be22a6c219838f04da1aa451e850d04e62c4c28f88570e46218c2538861026214e40a185b10aa21376043808109c20c3626f84dd0c020c32253c6ad0d56036c21483a10a1610f429f8139051a0a3c10b8215094e219407e8b9102ae06c403b8b7490cb0e3c09085e305a62d1a253c53f0d5a1aac25284a708ca130c25f8b45012a21942718962968f013c5a381b1172b0f1c5c84b93953610a41c781310a72050c2d88551010e02042afc4e109ba157a5c8c53f02720a3c0ab844780ee111a430c26d10c12e3e136886a96ff2dfc3f644b7896e01440004b8d8e762e2e1368868971328ec54a4acd82562b3405a85f115292a5e54b85f0970f0aec20e4b8580b203025c1c5fd0ae203025c0c42108812dfe54887e696f702840604b13870a2c4a553c2ab154d2c2615081330be202d45844b79898601f40e14a99878e0f1454c4b71854a054206ec7a316ce1c1c3d087a5084228a42f885f3153629140ad8b7116f20e8406e879916f62df609c8ae096f32de45bdca910f392de63d0850b15d214443cc4ae9841e2b84125824901922ba25bbc03303092dd6030806500392dce25284a708c92dc6136879a96df0ff41904b47809e047c5a34b6d8296056a5b5c133054a2bea5b4c1b305fe29344154b6796ce1ce41f3888296cf0f841ed873a859b11ec1664a278256289a5b2c12b029d296e0838a5a8b9f173c3184b49969205325b1ca3b08852d86036809096bf12245164ab185ba0d4a30dc42d15620e9c28582bd0c352d761fd832096b7172c2d9861a96b304ac0a24b578bf211125aac42107b60dcc15f86168b9b17341d04b53859e11ec19f4b338092064a185cb330a9d0c2618583090ab92d4654f844094d729ac2664b4f89ca13fa284c21b0a110f0e1e183d5024d157e2af8000954b026c552835a969b0c3c1ad4b4b8902294a5a3cb47073d2d261dc8348968f0af417f4b45886210741ca8b439456153a5a0c2a102662c2259fc34d06960ee41fe814c967b0b741c44b3b8966136259cc04503592c4e02b8b12966f136c2a84b35806a0b3258ecb1d0c5d2b3e1a38acf0aa10bce1f5850b075a0af429782f29667105c1a04b318136055a597c5d90bc22a6c2c2855107fe050a52dc13314b52cb60218068964f147c5934b2b8ba61632594caf508392b962858ae4964f13842a84b2580620242590c5d115362c82591c52904261422590c347163f0fec2a84a97816a2a6c54b8a268a8704e41078789051a0a242a18a82963b174c1a54b1b8a3e154258cc13902ad2c5e0158068962b004c0794a67803a044c53342ef87720bba589c3e7093a0bcc17883b9076e04841cd85309623131c27e4b0f8a72176a561c49d15852c361e3815696170c4420e45ff823217fa578c2b115cd2b2e080812b02992a4e05a85f1088529c6523839c8bbf1094221812b0be202d40a645cd948a17cc221431d857e0e7c18e85cd0bbd28f621085111479185e1cf8a450be611022e1c427057e170c1cf45638ac6185a088c1110039299e10880ce94b714e4150883094870ff41a44a3d8882291c1d04a338a362aaa2e4c3ad14c209322aec55d0b9120ce57d8629951a18c4312c4e30aad0b6e26e82db0b91188e27983468c43062c533461b8c3614c230ec03b0902061230dc3b705d9185618383468c1b083c12d460389c615422b2c4e3055a155a191c323083915662ac8564805f00ac01783a68bff044c00e42c587220b12181c43d060517ee1c78a428bdf10cc51e45ed82662bc22f5c421152517a61f2828a8bcf0aa451945e588662b2a223c16714e1082e0b38a5a82c30584105415188720542160c433088d08360b0820c82db0acc160415d82ba05b21a4c43506910e861c783a0873b0e3c1ce4445886611122a9c4370aa5053621c814c82a710e40a94555886e15522a8c4370aa10d3621a834c868f10d41a3434b886a0d2a0b5c15d02d510062fd84008ab3188c2ac45ab8c4616aa2c9c6230b25173630a85cc8adf18542b745738c3a15ca2e5c61d0c3516fe31285be8b8f18942e545b18c52171a063c629018d166e314859a8abf16c42af45bd8b6216f216dc5ef05b5169e30685a6889718842ff844a8b93180c22544018bda10022e3c5e9080116fe2f58400877b179c1de45738bca0ef2186c5c70619157e2e4830c85b716fc16d40c78ae6031a000c55f0001120e29c813310650626241815f82be062255ec43315792c26083814f8872053a220c43308812c1e009822295130fbc2168a888aaf10dc2ab4ad5885e2b52554c169155118660b286189507059c541460582ca1812249c1670925293623f8a4c8b3309042cc45d588761752277c16709dd06160b181848307058c0c142cf856e0b3a284c3950a11033e1cb80ce82ff058c0bf418182c606020bec16302f9064e0b28192837f059c0df419182ca06421d6c39107590e9e1c883a687570e441d542cd856e0b321aac43b06a9071e0b381c68383059c0e041c582ce07120e1c16703850d5e21d835686a710ec1a943598876)) (q (ReplayFast.packedGroup 6 0x1f623edc43b087a029405087da89df149c52d426188060f0411f8241155d07ee49881fb1241063e0c7826082bf01040af42918a3e2c8205bc43b087a02ca053c9210522103c20684ef051e0a3410780a704aa244c05b8bd111fe07fc49840a7887610f405387d70ffe20142738931090a2f440d640a7887610f415888c7014e2f62277cbd511f601c4277893103f707ec48980b703fe23fa5eac43b122e07dc2768930815f01b40574bd1887612fc5ea4485887612fc242429197a20a425edc07709dd2466095842502850a4647d81e517a605bc206840317b60a44422c2410a9d0a4648e840f081a0a4448c827d10892f6e21d843d17b302cc47f45e78a3e179a5ebc3e505812e061ed8b80908b10ec21e87d9014621125eac48f09e12f4e48b8bd183be23ea5e7c43b09d905ae2478604804b00940b540b7887610f403b8049016d2f361198237136d2f2e494819f12192f2615382b10fcd2f1e272836d06952f162828220965310c45944bc3874228fc2ee4bc187c60d9c2204bbf87c60b02590c3e305aa0d9c27382c1164217c25adc3e9093a2d6a5dec9571346076c4f54bbb8382071c03881ee977312e423e81e109b12ede0ef8033012d2c4e1f28b1305812ed630985f696272c4c2fb4a53885e10c45294015801200540484839893a20e24d7c9af03ae25925d9c9e91352072c4e64bb193d2257c0eb89a8975f127c3914bad849a032c1124bab800a004c07a4ba98006003c07a407582aa01d40564ba7893a1baa4d2c9a513ea07644f14ba588fa06025d1c6eb06d21bda5d0c5710bf920d624f8834973f021c0614b9d88fe05fa5cdc08501121ef25ccc03302f92d465a8814c972f01cc5924b959476051a5c4cb890fa92e4e00980f8972301cc4c7809084bb0f7c12e4b3388fa05fa0a4c48f166505060a083f902912e3e211844096eb108c1bc844096d302ac054801c96cf01c40494b47806e0eb25a2c03700760e9a26fc1070a420f9415784df152f2a5c2214b138c2613f2305c60b0be51b060b4816705121b0257fc3fb068d173e18384e10642173c2a84aa78272056a523caaf1556032c01c80f288131024205828e944f04d45138157060610641728354944f0f5408a8355062b0c5400e49fb86b20d5c1ea841902ad128e1f784a2931f00c401a83a68bf700cc2fd486582720a32431c3c707aa0bfa430c45d0a39216e0ef828e8b9b10842e648338a7e0a32311c0a1017d044608a8110863b0dd4183862306391fe608281010ef11fa6290851f0f711cde24e87fa839b1cdc0e689c503ae25420e6c1cb039a255a39bc9a3129a07444cf47358396073c4f5472f93de25940e889d28d5b00dc354c47f030918f615882a70ff118ee24e8adc8c4f0aac14f82ad10210bde1f282f68913155c54e844085ef0f7c1f6876c85eb0bdc17a83d8890f122424383d88c17171c19040fb81f611022fdc47d03ca06122f1c2bf073d170628f8521119515e628f85210ea115de28f85211199157e00281c283c7078c53144df87f20fdc41844dd83761192258c385088912be1f285ee894f0f945b142db884a179451d8b588207083c56940ff820e2a9a07dc6270be103de5238aac81bb03ec00380f6818f0dec04385ee817b122c0c9406b8a3e0ac441940658142179a028ca27151a18c415785270c49000606e8b670002220c21284430be22a6c0288867110a0194548886c80cb1ce403287e90a8609c442d4065910a2bc439c405184da1ce2000c06501ba10a45b380010e761cf451485f10be617d454d8a450b962ab4397805115221cca028c73d0a3e2ba41078a990a16096c1d0839d0a62034415e8497093a127c12387350e4606945b4400180ca03742148b6701b6056c25786af0d66221c28f827110ba150c4378a910c5615fc52283a10a1a143c2978051077203fc081811d017a04c421b8429028601ac04180010b822bfa05ec131086e10a41cf85fb0bb2178404185851725014606d84b10a7210a41c7812100a6014402b80c70afa176405e839e818f10dc54d85e30aa2138426f82da817b14e40988429071e05140a18087017a00040b685bb0c16129c3078a9b018e09e42a944b18a7204c421b8429071e15dc2bc8a9b0b6215fc2a884dd028512be06e8b6700ca056c06d8429145217cc2fb8a450c260e84556852f095e150c258885e895f10a406d8a290be629141d0852f095e28a42fb861309630e1455b44af8852036c51485f3148a0e841cf846f0bee184c2fa857b0b66172c2bf8871070a2c4c09881430106021c0b685bb0c16129e28084b109fd0006043808102da16f4000431980660242035c2b3153610a41c781310a72050c2d88551004e01ac18c855e80cb2d9c06e815b094e1cec398826b0e46148451485f50b9617cc5228aad0e5e17dc30985f1153618f431d843d0e7a16a4399853f02720a3414782150d52142c526854b0a62125c24e81ad03661cd45c8806100ca0f34257801c8d530e143548497156d1aa6556872f0a7e1cc41358723070a14843548735093a14c43568b550e6e10c42a784c709c613e2356c0d1073609340ba8177059e27ea354caad0e5e04e429f828d042a1cc413587230d5208fc07a806503651aa6556872f027214fc1468215051e1cc413587230c7a18ec12681750d520f5417081570d5701dc00e46a98e62) (ReplayFast.packedGroup 6 0x136c1698b4c9897028415884e3040531261588624988f2dc444e4c4596e22352621c26d11712cfe0518b3e9883013c4844ac380ae2b0a588c30f070e2ac419f84db162130fe05084e5167d2dc60998b7095630c3c1c38ab0987b0544101859d0b192d260518b4896e302845b84b63893e302a573c49d15cd0a0e141862a923310945b18918958b0f340868ac485c70b8c1ec40f781ee28a261dc531046a08ec0a243a181b60e82141cad1050511b606580f9806e03e20aec46d02b930e65fd88b295ef127457b4c37806e05f25ddcb231685039e0738bba986b0fcc076803c98672ed427f4c3181c21572284c5130a1101360c5804c985f127c27f489782d2059c1444895912a28dc44b4ad98a362b622e4c42f0b9130b61588150985711ec23c8aaa985300c407a45d78bae16440a64bbb82762eea5a9cb53067516fe2df8150984f0e0406142c985920eb22b1c4e50ac530960428146858f263c049403d858e00bc4c78b450079308e2cf8160983f17c460f883098430f2420e4c1f87f2110a2b1c4ff0ac60d3216fc52b05bd307647880ef1165276605082b113b1306e01781269833043c0934aeb821e28e60338a488503147c09982a90a72176c315862d15a2172c2988235045e0a021bac37515d50d961b28a38982f0ffc58d41af892e06ba527c37d0112132c19045bf949e02fa1dac3b50b7d305623884a89827145c55749dd816a2a6c4ee4c11893a0dd427f41838066060a5e6c19305c6123c1ad446388b2118c2968bcc981f114c22c84a88c3306ac30c81b2926f116415c845f057624da036c06d181d0aae15588cc981f010c0564b4b80762d2a606c26d116d302e2658500981300dc5f34c0782de09325d6cbad0491301606582229807132c044896098032a6c2b2407d80fa071a5ffc4b903892ff60b4821914d12fee13388cc97f32fe415482a111992fe646f82af116d019628f80648b93146c2e4483f836606ac2458a2c8e531ca4139826d107d2fde24e88e097eb05bc0f74839893e20e25f9c2670ea12fc625c81c68e531ca4135874c97df0f141e3825e8693028c1a44bed84da232241dc83b0e8a09bc395411384b6098c0898222808b06b402281b297d70f0420e4be988f211ec1d64b8f86c22e3a5f3c47d0309154e28f82b10aa52f960dc828e830711fc0c14be385620a9446f483b84e209cc41d4be18a3e2842034c06903652f7e1f284230a2229c259cc2a701f50d0e1e2834280d32ce40344bdd85522c3a59ec16f03590bf617f8b3d05f929c61b982bf14e211021abc35706b60b741c645c9955e0fbc2e44045808a064a5ecca9b10592186227886097ab058c1234bd38a220e825e8c49703612d760db828295f7153c162c3ef0589154e3ed85529427131c285854e942304042414a0d87ee2d724eec5db07fe2bea4ecc0b5153605441ff85da93af26ac39a89ce84fb05bc0d5427b84f62774508827d142509ee13d89d904f2275a13dc27f04f628325e7c1c5089e06125e6c2b907260f625e5c4cb09f92eee10a80ce92cb25941cd8948819f042406742e193ca27bc1cd8988809b0b840264acf82de141612682470a0a08922f1c51f0a7213845674427884e178a5dbc425152d0e9621583a4947b0f9451e45658a4e159231ec23b1799189e313863c96b310945ac4ba580e22eda56ac077037d185e1ed84210c2d1ab612286ac86b30fbc56a431586b20d5c172831495cf2af41bf85f70c261402480c20f02ee05d4480434786ce0b541a34ab5827210f429f843108392a8602b80c094b7070c1474a5788b2114c25545cf86c6173a49bc4eb06b524c615b82b907e60bfa496c2a90aa624a61dd814e92272eec0f4460b88460d84183860b1701243e1f982fa921b0a540988144921305bc0d9490184b6062c0c68a77097a0a322e1c16f04910c7616a842b07d60afc06d839f0b8617642e8831c91ff111454f81508fb70fdc1ff8ab483c7078c3ed892083c723dc201807103c60b4247bc91d121a072c48b42d1923a24340ec892c806b00d423d82d091e7117c0e147db804a10f447987ed0fb60a6c5e448f3804a0ac415282ab10e20a6c435484b854a1fb2422c23f05191f6e21e87ed055a1f922d2c1bf038200142d247d780e2078a2d5c0331749169622781808b2701c40df448588ee10360198180880723ec0fec90d03ae24720fcc477035207ce0168180816f115426c4025816e009447f80a7179e24c40f9892903f2245c0f084f3125907ce5e78931004a029c05b88ff03e606542458191008a23cc0fc80b917a507ce05b802511fe244c0cd892903fa07cc4988485122d0a6e207840d1541029e4868197033a06545e58913014e23ca0fdc0450321029e022848b03210096053807f004a05bc0f38bcf03f50096053840f081a10f43ed828d041e1f5c49b8025053616ac42a87e115ce1cb214dc43d0b26056a012c40d081e1f6c146820f0fae24dc1478277014e07241138403053616b452b8025121e078442245938392029c3ed8277081a103c146820f0fae24dc2c985a5044e10f408d82750b561e5426f87728b5710ec21e813f1212049405988f7017224022c9c2270b2616ac012829b121e04fc11f89088faf10f43eb843d0fc20aac42147d785620ab43eb47db909602dc3ed89009097296c15882a51095296e21e87e1054e))) (q (q (ReplayFast.packedGroup 6 0x17f42b885f30afe04c400d845908a60b541c4843109ae317c03f84af028e034414a86c9076a12ac57e8930876b2bac56742d587e60adc15c82f905f6019c52b411d823a1954380853909c22c9c31786310ba62a341b88b3f02b21a6a08ec6730262117c32a82b70016006c22c865b07da0ed427487010a72147c2708b270c5618b42bf8a45023a118c07a86fb01b60e842858999052e1ad4185807f06c904762d983ed0caa10d46078ba717461bac49c8aed05aa04742b943b58ce604c4378830706c610ac38084350a720ed2367c26d0d9d118e1f780f3885e0adc005801b074e2aac28d80f28217042c23146f78a3e14e41f28b388deb14e459346ef87b629c236ec9b3046a2f92368cb570b510c7633a86fd063a1bb2338c53f0ce11b1600b80110d2302c43c44671887a04e45c346558da21b1432a842f0dee19c407b86f48cab1b4436282b70dba19540ac86910dee0f9433880f70dea0fc455583a701a2246403f86ef0a92317a36ec6d104e21b12368c6f90caa1b7413686d08dbb1b7415b8103153228cc36e86710df219541f686f515d2036c28585cd0ded1be637c815901de1a4437b86f5191324a451446dd8dba1bdc33884250df22be628f8c888ddf002c00b80930dde021c37b837b071225721f1c3e315f1327635382730cb9326e1068440984b0a5c612434d97420d32598c129166132662178aaa992f0e145914a9d961e2a745124b1f81a2031a258c5390bb62a74258494d929e065c4a640bd835602f40d941938326292a1dbc4e1076d158e16a856286cf0df41b34aff85aa0da42708aff1635145628a8b1e992b28dc1ab4c938a52086c12f487390e62a82648c929178529ae27e85350a6e29aa2f1c0870c450ed62708b1b0bc60ed43154bc18b2218cc2b24ac187d62b0251dcb450d510d9e09580a106cd21ce51d83a485d7008c1754367810e16fa1b0c3b308810d7e1b0836706bd0d8643b836110e5057e1f88aaa818b03140af4b95885a0fea2dec00d0121159e2de856700b5022604480850e1d2d1e0e48094964710940988297010a2e542224ac98b2218cc2c685d3014613841a54a2f985a28bc56444b780a612da1fdc03b168d03ee1f2851f07f60fd407d4b1f8a762c8a1a3cbc109ce17c42e88a9b163e0d1a647c425191b02146404c8b81b60e7a644c4b117b217c2511c13908390e8621483a08773144c29f8a2305190d9621480db02850bce215808706c9048617980d1024214bc1dc4c87885e1072642c04f149130862188c20990702945de4c2d814230b25aec539105a2b46153862b15a22d72640c20d088931fe04280c2984f015c613430b8862135c1854aa9847e2aa263ec16902ca096a175c46905d531ee21682c306712dbe0438b6f0bdd31e652a84b9013207122b1c0a50ac52b164f984f393ee13cc4fa410982122b1239ac9a30e6a27125f2c22f047226c258ec01d14ee2f9230ac4e7014a2c742a843b78ba22a6c30a83b70aa131de28f861e96bb04c414b8b5c98eb2a54639cc010be12b6e56d8b1a98e3012c0c84c6f811a023c00e4be997d20eb4557833507de2cd2532c1c909b1094e23b8a6482bf094c0af40e5818a0392189c31306b51f262108423084a1f22341c68304ce1a22636c1e90a9e28d429e81c698d715fc2f9844496a304ac1f2842516a1177e1f285de91ff04ac47f459786f60224224caa1041b2e8405f415f8b2e167c0af8449041928c628f85211121187e1f2849d157a187c2984a0f955a038c2f085850281076e0ed8c6a87730fac1dc811d05e126de1f88a30807b0fbc01e44c1898207124d9c9b7136608c450749b7845208ac4db4bbd8ba22a6c1a541db83b625840eb8bbc83b707640ed895698d726ac4a681dd177931a626081c09693174405a8b489543108c1bd84448baf0e0c550434d87022a821a5c34d06960edc58f434986de175c2f88c690691007e00f846706360bae175816c98cf07845f34c5396ae1592541c4b9150517a621285e89787109422145d78ba202d459f4349888a0b041fa85d682a70dbc0a985f10691033e09d80ce89870f6c629442787ba109a03ec4c300f9186e1f4861a954b02ec552490182c624025c8c42917852cde1c88b90863b0d8c18e4b2b89420304178809b05a60edc59b835a925b04cc54d80b50a7224b2494c2b109c624a2418c07f16210fe62478a86875f041c418434981460dbc63382c107f20fd41d7815116560d222ebc3b30bad31a61fc84448baf028c2eb834a977f0e045df4c6786de11140a985f0925317c42aac0b5153615542ab83ff125131962f8844498c703fc54f844498c31ab4604854e85931aa4164818498bf0aec15b834097fb086c5fe4c5d872e0e541104c1f85620402418c52710612d5e5ab863094872ac43b041538ba202d4051815302a20ee45214bd381a22baa4eec3e517a51f6e033886282031f6c08083e50a3e277460f448d891a14b2431c3f310c6049a549ca9316e12eee5dd851508ca14645dd4b8787262e1a627c385189e18c2167ca5909022bac1674c5b870a0b0262cc07f15f9315e1a0833d061e0e2a10cc05d1831033e10c80ce97ab05a45ea405f80be292262ac4d70a9d2f4e2108bd298a710841ce4c51872e0e541124c21861e30841ad4c4f8bf20b021ebc43b07ad0b2e16583a6989b03fc45c4b4d8136) (ReplayFast.packedGroup 6 0x22fc3b788cb0fa22b3441348bf917e234463a8af110011d0e472874311ce26f613687b491cf31d4138888c8e871d34133874291cb1dbc4658265116123463da84df0f0522fe3a684df0e39226613888988f932bcc51247638ec6234447388e50f922be2453c3851252111240cc0850532051a3b1c8e50f920e1422285f10ec6229c4e788e711ca1f241c284450be2056440c47638ec6239c5be881993b22062375c5fd0ae21baa3b1c8bf137a20640ac826d0ec526f64de88e4939f09c43b149cb825630b24dec4df11cd26d62c981da843b10f4110821d18ba141c51149af839a079c39149a7935e27ba296c9cb134e072c4f345038a0614b249fc941039624fa4d5c949023e24ea4cfc2b905760d4c00d47358e6a26d44d581d3133d26d639a81d913ad085610a8a6e93672fe4401880f054620a243dc0710389157e2af818090eb075c4be435f86be220443d837310e9006660f87108013002400c80f517a9266615888f0930f26645f182a71051245e48b8233045a277a48bc9890452261a47dc91d11f6074448b49a98722321a42cc85d10be1e6442c8a8f0fc52676153899b853e23324cccbe3101d260e0db82a7138d25961f8895a850704c414149618a3e0a0e29c81b7054e0a0c416495b885e18744ad43ad885e0eb21e2c10f024e0f1412f495b94762aaa253c425094d121e05a8c2c832f124424381969297004c0038090807b10bc01e44a7894e051a49cc005172524de2278451160e0712498c02d02f9241e3098c2e8ddf0e1415286ee91ff0e145c18a24841b0e141068a24840706d410141fb892207ea47ac139051d212e22b8a728ecb24a42f246f98a7e1bce2188c548277106409d8a79068108e629c8a2e821b26d40868239046e285c12189968ddf02840998151153e2f5a086c9b50456282202fc10d00bd1bb626b843118ad06760ce89a88dd702145774361857a130a0a6c5690ade02d42fb8361029911ae2e585b30af60484298419f88d6067c013454181ba150412441c183862de40e0813d08391ba6095825c8dc710bc609402788d6009c0b640b7889a02da36dc431067d1b5e218833a8d9f109463581408d9b063413146cb800a2c52240c1630902297c362c2df08c911ce23a847315551ade2128b88869b0d3434846a1854a0d9a2ddc5bb0bc91a462128abc8caf08d411985ea8cab2f2442588708ca70f2c1e6825e8ca3059c1ca8393097211f4232464f835a065c3914643834a07ea31cc2e7095903e61c8839701f1182e20984050a9d174e483811f11e917361df8bea83ab17340ea895103a6255a0eac1dd03aa27122e6c961139e07444f5417b82f60922056c44d089e13aa008c011002e02b22ddca9f16e10c061f98067060116ae2d5863d130208e44cd400f801e004c05645ab8c7a08c411a89828ab7156c3044541819603d2284c96512b513e61ed85cc87c30f8464543a188461bba183c3e1074104662a08306809b04640264449926e006a21ac1e50b550ed62188bba86db0fa4561436b98fa29a21a4c42f15f50d1e1b88c3e859f00ec16742c9885a0b2218ec37d17950c1e2948508809b018402642cb86f611220cfc5bb14b9066e21682ca832f067c0cb819b1351067e4ce819f13790bce1c2837d0ec90b560bf817d089e00140e2411d884a23fa041c429010603840a140b1810a02fa00dc01b01621c04339812b0caa006c1b88ac9185902c600d865509ca0d2200dc11d003602c4372429184da1b62058c01b01620a4436c826d0cb50a4636283b4816305641da401b876a056408e80b10036147c374401b823a02c432a801b0db619b421283470dd102c600d865505760e4c00b801109d202c43c4843505222ad4379831d0ca215e4590865c812708fc12083ac80370dac274865506da0dac16a85d306d60b54005801b01ea1b1415d8393156a1b3c00580170126021c1c4894b01b613e216ac30706d6195400582bb0726006c00b836f09d2195c5c085f3156a171c329809301ea18d4179808707360b52183c36b09d20dac183860b0d8a13e2305c3e50b9a174e362826d0cd113e613686d6860f0dac15d8393156a18d432b83e50caa002c00b80110ca60c1c5c785f30126021c30584c70d2218d432b8a45155a190c2e384250c9209ac31c8bf5149e00021b5c11d09f20daa2e6c0db0b990dae327836b08c61b8a1b5c3e506d6173227cc463023a1b8c514864f0caa09b4365836d0bee184c08e86e90a16195435085d30836153c26384e10a5e13e22e9c117002e00442e946a1822e005c008840b0ba702c40ab44e9885e19c221ac6cd04da19421dac6630caa1a6c1b683e5084a11042f883b50d410f8e5de8c64876b1384641436b81b619b216ac3891295047632a811d05aa0db41b5838b8be22f5a1b5ca9b0dea19d216ac655023a0f94005801b026210941b684410be217cc54d857f148a1bd416a865d0faa0dac14b838b01ea1bf41d0850b0d921adc126816f19390e2e08e84250caa0f941b684410be22a6c37a82d50bee184c23186ed093a2d3a1b5c65d084a0adc1b581450dfa034421783ad0a361b221b5c42515710b5632a811d084a0f941b684410be22a6c37a85f50b662c8c35b82d5181e0e2c376849d06d60f8c50d86a7009e0a5448486c885ab195413b811d084a0f941b684410be22a6c37a8b230d6e)) (q (ReplayFast.packedGroup 6 0x6205fc067017901d65b381e880a724a4550401980a61c444de80750032014c30087108033014c3e880190f9d014e03a80530ede1db4004876308560de405f820718a61d3205fc0530eda15543b7405380ea056c0048763017e081c004876306f6021c54a85f70c2617f42b885f30b8e17c454d83e70856095c472860901b2099406386d50da60ff41ff812d025e138c55b8321041a030c2a884670992027c02985230a4a157212bc0090ec6021c54a85f70c2617f42b8842b139e0dec2718ab70e52030c18e8497009e242422242078f12026c165410586ae0e2205fc07502b614fc09c828d040e00243b188f1010e0df405f88c9020a149c15685650c5a18bc2d0856f0c2609a412b80c3156e21440c3804f17a102fe004876300ea056c1be808711e21e245be809b115e036427180bf0ad215ac54d857f182e1772165c08705950d2e20b8419051901d61a5875911320d2c03a87c10eb2237428f8a950bee184c2fe85710be6171c004876308460de41398847076621b455b849718822e7a1d9c763010e132c527831d016228342e7830509b6026c1ab88d6869701d417b80090ec60d2c5ba85f115362a443e8434b80ea0bdc004876306962dd42f88a9b15221dba1a5c07500121d8c17b8131018e02a61bc8a950bfa15c408f8b9e80eb236c05488f1054e01d2054c7cf00121d8c05488f106fa2a44153862f15ba15bc24b849f173e3104428424383fe13f211ccbd90af901d63b687cf01ba22bc14a80d9132d0026004831700ea1f3c035c159104a04ac478851f1332163a004c06b00120c5c03a88db02721db429f828d04da23241078271115d01ae18b807511e21f3c412812b00d61db2064c14115c6030a004c009062e01d4054c8f10f9e04c4441829712c1023629c8ad1152101a624e856280130c5c03a87cf001204c4478815904722092004c009062e01d45f6876c804b0e0c31d400986960c5c03a876d11e2147c50888250a2a135c21881170df6002413b806917520234054854f0826105c29e83b3022e00941c383391226120411f8bee8153135c2188009004a1514122824303de2fbc329808f05be03d41da80c91615023626b84310eda2c5c139885102de2fd441f808d18d901a6478876d0a3e284441286fb00d202a41d9c8f111d6138427680ab854e27da054c4d7061e0e1c51b86db02aa02ac054808f14cd01a628a84d70eda1bec139885102de301c5fa82470a32023c046821100d20dac22a8a2c86970d2c18b807504e21db21a5c317115e01d603a834b07651ade5848c5a8d2f0e1463143b387661a5c0ac87108d2f1f243e843b38fa21e0c1d8c92d0be2316c1d983b109050d2e03a834b02b220bc2dd88268bd304c4612434b8bd201d43b18697152a17c405a8a9b16d61adc1a58a91152a17f42b885f50b66172c21286cf192e2212367c11709ae1b3c20d815701360e140608c8100aa01fc5fa88528d9f1bf42188c7d022e135c2a7850b04e6214c5fa807f011e0e14106836d01362384026830286972a441a546b79522209a34bc4250ede2a4431885f905ee110a2f4c0750bd22a542f88a9b04da2a4446545e98e9a17a43b7434b91621adc3b74075869601d40ac87830d2b0f9462d85f113b21f42349c3e50c0f03fc54f8c5a80eb01d41a5860702b22032303c425114e23722e0c06303551116222888480eb1d8c1a585c100ea056434b8c7d021e1d8c29f882709c6181c3f9820f153218345708aa3053620ac3298491150e0ed40248313103e18a605289768c0f138c3498695070a179458985f10bee2a6c3098b1b156e30bc29b85350936127424c87dd0896204c3038aeb099a034404282990d9d01d62e08c7d021e18a41078a990c1a194c14d8491041e0a2429f8ae1009211241da81bb0eca1b7a024c04900e91b7e212888501420e1464646298eca04ac212843111620f942f285f10be617d42fe85f7016a17442bf85cb0ae2184c1c283470142188c4768b5100fe0eec5888bf718750c061c383008b8305642e088270b0e232a2e0c1590b82239c40045c18b8217942f88a9b18911826468888c888b2344433434b8e860d2c3e08711088a18065be82710f5911163e8801980321e0a1a5c4450e861d8c314834b11ba2a542fb86130bfa15c42f9857f0be22a6c37086df084a138c58d83ff0a6e14d41c28ab709fa126c24c86010c1213340428c7f0baf047c0a1434b8f122df404d871d152a17dc30985fd0ae217c454d85d10862109413884e30bae0e141a588a1190220c445546298c522374578880c8e3b09c44584629952a17c405a8629104e028456546298c522bc45708419041e096c2188515112e1a5c13987dd120206340c58247145629dc01c8031068118a657882710fe511163b187430eb21dbc29f8431084a138c2aa81390f120e14146809b088a17f42fb85710c2613f464080b1098e01fc39c8a35149a07ba2aac4e30e3a0ac42aa85f117860ecc1d8862916c91d0e3a188b50f821d6454a85f11536159446e47438e8622fc3da876f139f09b446547b585ee273c4eb87b513cf31cc62d49d7952a17c42fe85f7153615c43098c75070a1ca436986d50a7e04e414687630862147c2718ab70aa213f424b849b093214dc29a84c7089628d43038241099a06cc0278c7e939f1c443a688e7884a23461c28c52917f) (ReplayFast.packedGroup 6 0x184c09c853f16321dac63f828f07aa04540278b79179a2f44552408d8b0a10942b584e3087a109404681390a7e0a3c5bc89a905ee0e142f2855d18a617dc04d861316322f2c1e68ab50e9516f62718425070a179462985f7120e1c922c2cb7d0b0a1cf464b875c8b0b10940468af90e6502362718425011a02141c285e5162632042fb84cb0136029430987550eae2bdc51b8752817b05bc05e86190ad1160e04d8a8b0c3115b627f84fd092e131c0d98c5903dd0c6e16580c10ece0c6c5214351937e0d444dd456b91a21cc22b4c115163115762128085070a326a292cad50aba06fa1bcc3791815141e4358c970f710db64c889fd07362812090c38300ae172c2d9857b02420db2072c3070011008601080e48503127c14044e18f6209c438a43558972078423e855e85730ae415d8354899b12e4105853f038112ee00a8a2b0129123e0d38252890327a40d189408343268c4a081a113d111ee00185bc88d707240e141df80e2077c18c441784da1d12203c1c9012108b611b89b1045a260211bc22b046e26521fac71500ae1f1a088c11102ad06b60d6848f00890fb6143850704490fae52f834087d300cc01d834081cb047c072436988f62cd2177c4e3038d0bb627184e511dd0b8e4cd88de850712743be41c789ca1f320a5c4b900fa02640e3411980ae0fac2d9857b05dd01a6265896880930464034811b00920724459808512ae147c04a843102960fb4042898901b6002425188a300ae12741c180c308d615b212ec1c9146a153c260873482971b2c592411984e201a2064c0a706ad028e0e480a280d303242c28068819301240e4825d01920b8c0ac80690a3e1fd402480850192043c507800907e209bc3ef81190506203a08cc69b0d3210c40e481190b4228ac51a850b02950b8e064815909990b4e1f8861d1476057a064c0490392032412ec095088903265b6871f009202143a280c9141e0022064c39100d2147c02480c909c210c429f8aa70f120f5c04d84170ed103261c88431090214fc55383d70ed20da43af83ef0976128a051c1db039a30ac203406980d21dc402481c9010a028c04a89568147012409588b304ba00241f8808505c6142c64c83a915120af406888e302820fa41c1849d0b02160c05180c90b6615bc30988ef05da02c418782d315490b8e02481c9025622cc12e800907e202140a5c91d085e27bc4ab8545166d028e09580a3016215a42b58b490afe0fd440c4069905205643b8404980d201242c28886809301a402480090dd21614459404980d201240a582e2809301a402485248b9f13b42e1c38705f5012602485858562278a024c8b31872043c08c842f0e021bfc050826f10aa16844b889e309aa28d428b834508ca01240dd89b903e22712292cb6d00d10ebe15783ae89bb0e44292434f893a186a034c06909ba1fd44598585022e046c41d85a10b860d3c44d45c3916614fc09c828f150e138c4f6458584da223a2adc2a7109113761388068897b0c3c63d44bb81ba14fc14683b9148d0d1625e84dc85df0bbc56041eb8a52086c581406980d205643f587f5105207ac41280e3155a17642f08a9b0b0a138c56d41eb899a1fd40f582e3930e278a0f5c829085e138c08c83f10722043c34d8699068a20844f1843b05c613544f6826f150e13ac25d87df03d6271453b81f1031626e2266c7f504ce200a1a8c38709d901a638f873b0ee201a43ad8771069f0a9c4f140698e8a01a400480dd01c62622034c53f02720a3c0dd84e3027210f429f89a907220a3432c865b13c60ab43a78789022e086c034875f06b20fbc3624069870601a43b4834f06a228721a2c345014a02cc276897a831313342ad818889031dc4240874e8b4314ac366458f86b20fbc16f84c88a7b05bc29e43b3841e0eca2b1c17303dd157609b81568aab14bc4f444ab812a10b459b42cd859a07ba239c47309551386141875a85eb0bd4254436986d21274270453d8a82301a0d7c4e5035d01a61b8806889c3138427f860f0ba22a6c57f44c995ea132226ec4dd051d0c6e02b80590e590c564cf8314818b08b406240278636009a1f0c42907c1066e1f8819a82430fa409043b98a360ee21b6c38306d904261e88108818b0664062452788763082292c073058d06360c6825a89cf013c41f40e988e612a2067c0e9019d0b8e21d852b05c50f8e1b784e707c507ae4c78b4503d5148e28d8c068a33145c51a44c989aa2b62249c5c30de605a457a419b81da066a240c75b04121d121aac35500350e261c48248831f06ec0dc8465003a14ac0c7417b8a3205ea1b0c36106811116042895681d703ac0bc824686ef0ddc02c8b9e864b0c9404a442787fe177220bc371016213845de8568876b03ac0bc824c876705bc2e1838995ca091a1abc3d9092231c2190c8d5084e233a134c97115662712132c1e9030607b212bc49303b506be0528371040a030427f8187009e06ba103c0a5178d04be09580198562163a004c009003204bc0ac8782825f002434a87ce825b188c050814c80d714a412f400980d600640ac80090ec610ac096882706f204bc00c812d00121d8c03581590bca17dc30985f11536021c1bc882709c62c6c6178c1107fe1f744098bd3095d04b6004806b025a1d8a097cc53100104b6043837b154217f42b8862281b3127c56e406b80d6)))) (q (q (q (ReplayFast.packedGroup 6 0x10454a85f70c2617f42b888970152015c44886bd0d721aec1c284e3156e20d40a28313013605c4088408d80822a542fe857104da015c05480d3027214fc1468c5d0082215c1c280850162030c17b809b009e222c09a8221178a11741a4800901ba26ac06d808d1319034e020827100ae01040548425152a17cc2bf80d304da0b5a07bc9a910c203742d540a9808209c405481390a7e0a3410d828f0f1201dc04d88970082045c02b80f70b422a1c0a381bb0312002406e84f90a161be411d82cb115108ee06d820189c6264a0c4c4e9085e135428c8464828f010402b843d16f2298c0e189a90002218400480dd010a153c06d8431012a252207bc20100aa1a9435181448153010408b80570312168463e8a950be615fc2fa83e7084a034c44e86c9026217a41c2885f0152050c063807f115210c426b81ef03da05cc03e8af506821bcc15e861701ee002445283a3094502a654a85f501a2036c004842f0242229425180a91151034e54a85f70c2617cc2bf85f115360e1411d80d309c62a4436186bf028d034e11d8385152a17dc30985f11536034c2718a91156e1b0c35f849909362c6c0a2834d0a6e14d404e84b7063508ee1c28a950bee184c2fe85710be615fc21285e9010a02c417b809b014a138c4498bcb11290626020805703120806139883c83132a545798273106d015602a88fe828f2c6c213834c82330b0c16e85c281ef0e0408c404180ae010407b8bf30e8d03de02080f7027214fc1478057087a10942f283850be217cc2fb8a9b148a184c0a38aad001226a45bc81c918a6138c323864516360d341ff808710e608cc257414798a61cfa020c0f7027214fc02b843d0f12026c02087470bca17c42f985d1148a2ab40048391085e26a41828bc705961dac1eb8766808303dc09c853f051e10f43c4809b028e17942f98a45155a00244d48b79039217dc30985fd0ae217c454d859b049e06d41c284e3156e2c6c6178b1305960804060849b0a6e01040c4414781ee1e2404d80570c8218fc0a2c5e50bee184c2fe85710be22a6c1c280b105960d3207bc14701ee1d740a288e70e91051618f85e50bee184c2fe85710be615fc2f88a9b0a3e0f9408b864b0c9a10941c2823b064a051411980c7069b2adc271849b093229ac58d432587fe180a0a2c5e50be615fc2128873028a1d54068832509461d4a11dc819166202c20a3c0f7085e0c7c14a8131084a21cc41787670bca17cc2fa857f0bd224340a3873d01a201fc26b84a318ae1d8415e838104762d6a192c23b18ed03de18f80f700110c7e02b8747105e1d02184c42507b60b66579844285af22443ea88b880b70b2c130809f013a156402d42cd94c20b3215fc42516aa0afc1b983a105ae0b6406b831f0a1a143c184406b842601aa18dc43f1742098217bc6911742309a15cc0a506de323a130c37b173d08de1b183b6840f0f741ba41e38572289a0f0c231046d067e0778964831f0cd41b4417984c2078a0a5c167031d04ee205813a822b05e4126803103cd023604a83251569015e0468a950bfa15c40cf814b070a09cc02b8115188604e429f8897051e06e417b84e915b2081c0f085230b0603c408842f7801213e417b850b0a7a301c01580bc822b2a5413983850bfa15c42f9857f04ee04c408a80090a36081c0b785230b062eb4068844908a2115c13685dd0926230a103c26d1085045654a85f3148a15fc13680db09f20f841b285dd0a160af403f830b1185015e54a85fd0ae217cc2e3857f087a081c62181390a7e04541c283e7084a09b443580850aba31fc1b2809b014a015c1fe88c7117a293c51b88c2840f09b4283414b833e2a542f885d1087a2df408b831b029604a41fe813102ae026c10382cb041a0d3446c88d500fe233c21884d7070e2c120a5cc7d0a2a2a542f9857f084a11042d0816f0a0a0e44291842f01a2050c03f8bf503ce151c0a54505952a17cc2bf800909f20d94285807f0a7a2fd400584d488832a542fa82730d4e1104004842f0a0a04844264505872214542c74441952a17cc522857f01b613e41f083650bba142c15e807f0616213a18dc11716fa067c54a85fd0ae217cc2bf83e7084a0c6c4388385010a157463f809b02ae04a42eb431b952a17d41f38131192e000428d842f024221e4544887f163e1722189c3850ad9067e54a85f11536138c58d85370a660ffc54a85f70c2617cc522857f15ee0e1458984c715b2002406d83e106ca1774042819e822b045414742f784da09cc421411596f226a4004408d811a045417b87510bca09ac1c285f30bfa17dc396857f0ae2184c0b7856d0b06136c27281350ed60c4c3ae81390a7e02f4293804f173e1d9a189c16f04ee04c428280d10bba12bc3b3807f09ae07ba17bc42507ca16f40b784e3070a11042fe85f70ae2184c2b64115811a10945be8515022e31f408a865d0eba04c42f283850bfa17dc2b8861305ee05bc2d0856d09aa136c2728bf512261dac03f8c81095e030c04d80d1009e0c4c60382dd107d0bde2f285f70c2617f42b883850e5a127c617850109b61394263876b0636026c0ff815713f610642e2810506b62b145588b5e822b2df4271882f070a17942fe85f70ae2184c617872702de15b2046c4250b0a02343a8873d07ca110c1358c97070a15742fe85f70e5a1d7404d80a50ae2) (ReplayFast.packedGroup 6 0x27644b81ed03de06e40dd817108ca17fc2d04095912e2c7203acb7914a20d6a02dc1bd051d01661a4875c804700241ed8425088617f42b885f3148a17c42e880b500460e1402c853f155a016c03a80a1068e188c2ae82cb06ee01fc42f88a90de6135c218830f0a160d8203ac00907b61094221802300b604ac24385f080b70f6c21284430be6291455683850bee184c2bf85f115360104340867f0fee051428f84e3156e027c04e855115ee12641ff85370a6a034a02cc3db084a110c2f98a450be22a6c05a8041155a00fc4e58c46807f0dfc3f8402380120f6c21284430046010402c85f3148a0c6c01f8697070a00241ed8425088617f42b8823b0bc6230a01fc42500461a5c218800907b610940208059088617cc522831b004617c401f8385025617f42b880b505e21be426b850b09860af4311807f0dda0cf41a08387060a2d2461688c6807f008c0428425070a04ac0964023870a002421283db088617cc522805b073e0acc2f5850b0082016418d85c70be22a6c29f8023007e1be404a826b04da02fc1da80c702de01d42638381084a2dba063c0410fc219dc058409580821a140588804807f1094020800907b6110c2f98a45073e0acc3f6867b0161008e2f5850b084a0f6c22185f3148a0e7c2fb86130b8e15fc020808502860ff4527802307020afa011c425010a086c1ed84430bfa15c41c280c3007e008c04d81c90bee184c2fa85cb0862031c2a7826b04da148426382b915ce159c175405b8082016400483db084a110c2f88a9b0be6291418d80db017e051c06b80e101a217dc30985fd0ae2016c0a8826b0a4202540a480810fc219e4130408182de02020a4c4250082002406d80d701c20f6c22185f70c2617f42b885f11536052204ac42500820e140688373071a187c24e850b073609345a58a19143e04fc256896b180e02520a8c0410d0e054202dc4250082016400483db088617cc522831b070a17c454d80db017e051c06b80e101a217dc30985fd0ae217d41c784330392021404a80c3009e0afc135852105ae0b9c52480fd0ae60ad4468869d00b6207216bc385071a257215fc7fd100a138c18e42b98a62284c28041478012036c06b80e101a2109402083db00b2110c2f98a450636051c0e486f90a16130c15982bd0082109422185f1153602fc2fb86130bfa15c42fa85cb02a209ac29085310c3e125c1b987db0fc2098633b808c82a30104342808d1009051e06d80d701c203441ed8425088617dc30985fd0ae217c454d8041028e05263f6867b0cfa02320a3c3850082109422185f1153602fc2fb86130bfa15c4042821b0186026c02783c3018e234415c8823061e28dc552849d06e5031e1c28041100a0d4455b8a370e6d02fe15f87208103017c05f4059844e00241ed8425088617c42f9857f148a01640958083010217ac48c839f16b2031c285807f010a0af42378355053a16b42db816d05ce121c438830b06410206004805901020b5c1b4838501a204ac00483db084a110c2fe85710be202d4020836301422dec311810f02a20b2c2ae804f00fe195446a8a490dda135c52f81ee81030d5402cc1470392109400483db088617cc522804100b217ac1cf82b301021a2c40880b1870a109422185f70c2617c454d834d09c6305c0634081884a17cc52283db073e11bc15e82b30a1615fc2f88a9b071e010421981310286031c03f808106162074347850d0a721bd42d8830d163501660a381c9084a00241ed82d7088617dc30985fd0ae217c454d811b0082038406b80590d1a1a2c408808d870a0d3455b849f093a016a02cc2d7028e002406b80e107b6109422185fd0ae217d42d985f30b8e046c0208059011a0c2440e869f0d3a2014043826b0162016a046c05901a20e1400483db084a110c2fe857100820b64402808d053e09ac4f187e1027e301c0b780c30292139a02cc0d1001203841ed8425088617f42b885f50b6617cc2e38041021e0164184881d0d3e1a740438261009e292440b80b1893a02c2184c309001101661c2800907b6109422185fd0ae2010426b82d9011a01643f08c0702de2bac5fa8c59107d01661c28425088617dc3098041185e016426d8ab1102d051e00483db084a110c2f9857f0bee184c2f88a9b008210945bf80850bd220441c2821b156e138c0a3809b093a2f2c4058807146e2022192c3250fed0e06468881c86ff2a443fb437793b222b2069c4fd09fe119c22580d30b6a0e7c013814286a301043f282b90ffd0bc64ec886a84ab2a1c0f4414995620e1c51b84db02920d4412a89f0811b02cc41184ed09ca18a202cc381084a110c2fe85710bea16cc020805909420ddc5c2808d05e22d3440e437580b22caa1b9c7fb11a2205a1b7c0d119090da61ed8c9086c7110c2f880b513b231321aac00907b610945494349884a2a3c54b8748864b23443f7431f88622d0a18dc15b041e2a64306829b02062a8c08782c30ca60e2424882f786aa190c51a824518310b5e020815a8587083c1c48aa30766240400b88f2805700b4015824c857f159438c423b99120022110c0d100bd086e1c28c80840f138c2444147814a0f8a069c0d7186102c615f8206815305a40b1824880eb01d40f7408d957a0dfc2508c3280af10941c086eb157901060ac804104e2010413680d3027214fc147808d0372)) (q (ReplayFast.packedGroup 6 0x1d942f285f1153600fc1c285e50bee184c2f9857f0be22a6c21283e50dee138c345868d163602c41a683ff0299013e2f285f50b66172c2f9857f00460fc40778425009e1fdc4088295070a04c4486887301a22074251834f102d013e212802301de17942f880b50be615fc2fb86130bfa15c42e883f1085e0f940508b710bbe22741dd838501820d1c64d82cb009e236403f8c45024e2c4406888cf16b208d430f4081803202043c287c300ca1f4a040c3e5007202043bd8c4f1521020662d8061863617c201cc7870dde1f1200cc04502b6004400c8061017a02040878c93112e037c2d084d5013a01fc01c80090852147c17187f5155a038c2718b2e8073043c64988970b42135404e853f017e10bc1f880cf0072263c1638517012a03ac1b540df8a3e04bc3fa826f0fbd02f600c804502b6004405e882902560204459810f192614fc05f889701be15242a580e50b42027403f80e700120fc40678517058e31bc23280eb862208640c5805d0c4206ec26283a314960f4c2e740e788522ab40718a4081cb22cc137885481bf020445986f9007223a407d8008817b0044030c3e5070a008c06783f1085e02040878c930a7e02fc44b80390a92145c030809506d611540dd834503da099403f821901a204a42f74061968a263c0f74039819e10bc0878c930a7e02fc01c8a3506b230d4268836a8033011429f80610a3e02f43c284e30562028400c8557025218bc147859d040502f6022806102b601141f28c5b0bee184c2fa85cb0be22a6c1c2851f021e324c008853f017e072405e850b0a9214c424f89d90cbe19841418773069a019c524809d062e288205ec3e518b617dc30985f1070a043c649853f017e1be44ec84e3156e2c4c6178283098e1dcc0338a4914420272030c15b0022020408787870fa61ec41f280a1070a316c2fe8571158e0182040c10f1926083c55180e702f603ac0a540619926004444b826f0f2e168426a809c808b011404080e5020e03fc08a87b700c2147c45b882d0c5e184c2ce856f05b20b5c271802513c6210445d8295111e05bc2b681af06fa231446084d701bd018607f8107022a1b643db851f0a7e138c08d8273108202f4030850b0a3615240048bf501b610a4183807f165d01860b78215067a00ac0308094823709c444741158082289413984e30bfa17dc3c685710c260c2c18941078e1601043a740ff919a01043dc40e58102056a046c50b0a360392041c77100821c52022c26d0102056c041808d0ee2054416b8044811b14fc040815b02720a3c0dd889701061dc4389865b028a0ab427182e7057227dc133884b07f21d145b98b3c81070f9462d80410be2300438a4081811a020c0ac8803055620a413587df09c600944fb88151242247c276884b07e60b74133848d0fea0f64091808081f70f7c28880e31721020e07d812b011a081c07d812b02b202341558107029e1644319852101060e6407f862517f503fe3128c1c810702340ac82ab01f604ac083814f0b2218cc2908267010609ac07f811509ae028400c885512e605bc5fa806d0c3103fe44d82611165020e07d812b02b202341558107029e16242bf80090b2218cc041842904ce03fc08ac52106ce189447440ff871e041c0a7859107be10e429083bd04ee162c2e58589148a072418b86f90a160e7429882e908d205b42dc85af053a278a07dc08d0f6e056407f8784811b056408a81c901f6008c21280ef064a0234133880481f71de407d8786822b046c08e81150bca17c405a84250d2e27645b888b8829b08cc1d2411d81420fc40778385022a04ac2128b51059604740a68697190203f415880c100fe230c02784d70df2049c09d83b88237008c08ac69306a1023e32d875b054e03641ae837105e61da426b86db011e2da2022c4e30e260ae4395875b04121d140b78115092e14bc02281ad140e11542a48912822b147c312862f0c26138c56e84fb06e20bcc263876901bf28dc15f81e881ab0e1c25e408d87ca046c07780fb0ef21a1c34287ef0bca02c42f885fd0bee037c06a8a9b0ae2184c04640fb8a3e0f941c282ad04d6045431d80fb15ba0fdc21284230efa185424b87730efe0c043c043518f6e1ee41a4c9d9070a0e2a07fc6930fa62f0407f42078aee00644664115870a081a065c16f049a032c5d58541185204545f88bf486130c243d342af8f4e0abc3bb433d849a00ac58b8b2d0ad10c861368770813b158c04e4249882e223a065c24d0196092218ec6d10ef10c6e05a89d916e21f12060c38501810c3613887ae822304441ea82e5060504462ea835b08320442185c16f04e21e9a184c26d0e110bae136884085cf0564020872a85c704ac28f801885b30a9c17142d784e60512166c15910750afe5ed8ab0857b1ea45ee877685570ab4155882885731dc4012875e80b31d6c38d83e500b10ad63828be10ee50ace3f487790ff2120a154c049052a22ca14fc049052a1fd2130c53902622a3c02483af052a223a10dc7c50f861ecc26f877a837b0aa415187788373052415387b882a30ab41714149853e0ab43e24147981a1d6a0a2c26b0e9d04b63d782710e2500e629f86f3085e057c1d48a35031e00e416640e18f161e543c98bdf0f21035e38280d384e21e2a063c2b1055502fe00b800d000a004c04a409f9576312a008c0110891) (ReplayFast.packedGroup 6 0x117429d851303420b1464c818f135e100c63c405d801e2b5c011842f01de003c1698299016e00bc28981a10c7a0b6c3ec40558f8a1dec60f870c8097273429789d2801b003c006854302b6083c3298103053618345518a9901de043c004849107b6108451485f3148a0b0c17b8388801b003402a88970a7e012c0078aa702b60a3c21e81170f1207ac2d0807700ba077c5bc8a63038626a422f886100020c7c05f800d00aa056c21e8aa70a7e003c14781eb022e1684025805d16f226a444b878900ee070c22f8861063e000453181df180609c4387405d82b61e2404d81170b4207ac5538897001e01743cc86670e12165c10687ab00fe28ac0ed405d8a7e0a3c3c48077087a003c5bc80f703850036025805502b20034007819f001228a42f880df145217cc522819f021e324c2d088970a7e00444ee8511070a03445758917149a0c7c1c689fe801b0564025800d0f620d243bb400d80aa043c64981590096003c02e87a5001a0e140048a3d084214440688c7715d61e7a02ec00f0146002451485f3148a27740688aeb0b56152441f806301a50156025805d02b61e2404d80750f160154384407580ba012c13780d680bb225c29f804b001e043c64980a700ea067c5ce893102fa05fc55f8c3700122924005844d00ba0c7c32b848101c1029e0ac804b001e1e943ba800d047501d60878c9302b2012c05b8009145217c406f8009145217cc5228421001e277428880d10b5615240ed80d30052292413780c080bb1ec4333878b070a0f9428f849f17ae17d42fb85cb0c2614c4059850b063d016e0e889c6809701040ad80230082038c006c10f085e02f4007819f0a7e324c63e80cf07e200342d080110096049402e86e314ee007402d8464809731f40d981ab01d22dcc0c58a7700b60072006c10f085e067c29f83f107221c8c05384ab032e11cc3278191019218140fd800d00960964093834b05120a342668a8700ea28d41d1813b05fa04141af8baf033a251a05ec3f10179038e011810f1926010407180a3821e1684007819f18fa0fc4017812701da004405180d281c7008c0878c93016f10bc007819f18fa0fc40878391005e049c07680d30a92057c15b80a3016e14ac19a826308060d5a051c42f097628ac051402f885e067c1f88125005e0ea42a480d281bf1ddc4ec87b081ab0a145bc85cc81a7076c5428734809b045c02684490605032e4da87348187095c39a40c18f2e31dc3c840bf98061eaa05ec0ed183502ce3cc83790f5502c615a878e815b06e40a487b281570ac4153877a812b09b4381408d914a28c430f4081884a09c42bc861f0ec101f60de87b905421e1a036c26d0f71013e1368704808b0784119822912fd00fe33a80230e010096381871500ca1c32007c07d007e0114007804f18fa045c0ac80250a2a01b42d0816f012a02040ca8227011a138c0554095950e13ac26881e8811b072437284e309aa07a454389ed140626b414e859502b902060b787d30e02237c26a813117ea244c03f844f099200240658365147e0232036c02500fa00fc027808100da09cc424855b09c62a444fb862b015a29142b0808d011f27cc29789f88103013c01f827310a901b61398794804b01f401f8045001e013c63e811702b210f403685a1061a0204047842f04e2226c36384e3054e00944fb88a309da212c0568a8707de135457a81ed01aa1372047c00901ba036c138889b054e262a036c06d001d020615488de80fb14fc022800f02720a3c0dd81eb16fa00fc0278c7d022e056403e85a109d6062400480dd025a036c1008271116501f6022800f16fa01b602782cc807f0114007804f18fa045c0ac87710cb61c4c271803f0eb60a9c15c89e3052a1d1428a806d0b4205bc4fb84d504a901b60ac87710eb60a9c3898c7d05ce036417983710ed20c3c51b8ab1011e05ac108825a807f05643b884e30e26196c08b853f02722df443280bf051e01243a281bb00da168401f8a87046226b2036cb7d0599013e022800f0082045c0ac806d0102025451285f10bfa17dc54d85710c2601f4139809d02de013a03eca250bee184c2fe8571070a145463e867504e61e5c2d0816f09aa244c18981ef03d212fc0e3807f00fa030c10683f50136325204ac159008228942f88a9b012a09c454887a8813b2a443c7409580821382040c15900da28942fb86130bfa15c43c4809b0102015429f8139051e06ec05f886516fa010406982710cce00fc027408196fa010413887b080db0f9402080830c6a0e142718c5b162617c42fe85f7098e2a6c2b8861315222c6c617870d0a661c1409c81eb013a216c027c4e3062500fe0b9817117f900661f28c5b0be22a6c00c826f057900663c7892d0ee5003e040801902b6011401f804f0a3e10dc4c3815b021e0b8c4078625004a04c429c829f0c5618bc318881501de15fc2b78009071e10a42008305001e206c1be85dd06de2e7a007c6990022135c0368095146e0e1c00786db00fe31bc1108142812b02cc4b9406d8136029451b8820809f00640ad8081007e237c15480ef11be20a45b8858d0b3a0aa409989870d4223a441480a112e602cc18784d70862028402785bf13e201fc1c383eb03dd013e26b89f508620d7427b84f50db60ce44f9820513ee01b423a818704fa158201fc045004603bc08781c9009e))) (q (q (ReplayFast.packedGroup 6 0x28d40058ba50811020e2e28083001e296400080870a7e2b64422808d81020022043c00f0b4a0092041c00f16662e6404182d50049020e007817d000a05fc2278b330b8a14fc52d408181020b8200cc72f00320b82040c36d03ba142200cc0190a110046008804b03a615544f7407d8a7e23d203cc9b3009a01de03e821a80eb031c3fa400b80160c7a035c00b021101a6005890080cf002c5944065801629da031c00b06d501860058464803b002c00e40118022280202eca0113d207744af40578f6e0a5c45b4055855e1ec2029c00f01960002028c00f09b1011e00583d1079a011c53b8079003901164918b01120500fe007859280730114116402f83d21cd4000401582ce05a41448015001e00040178039053219aa01cc16702d20a24373846108b613ac01c84e313b500e60b3816905121b9c230816508b613ac2718a1503e22702017c015001e00040b3816302d20a4c01780391362073c13d85490db900e60178015001e0004149816702d20a240b1827f021900be00a800f00020a4c0b3816302d2275411589a0802b1b040078001036e003c00081670cca005414b808512a5006e00581670d55005e007800100920a5c44d400b803610ec005842f002e19cc33a800d0cd200bc33186710cda16a431885f9144a18d41f8810a805f005c339800d0cd2137c33a4017801610bc15b803907e20e9c068802f001600e40778017008200343414039802e0104006803900a2002c15b803f01a20eb428d8017001a0f945db864904e21af2028c00b056e00fc06883ad0a36142c2318017084a0034040808c807f00bc00b8041001a00e6344826d0c6d00be00b83e5001e00040428918802f002c00b86e5005e03bc079865b15320a42017c00f00021b1c14c8048802f005c34d800b0e02003c0008be1052e196c0778048802f002c21787010a3e003c000867116ba1b92008c52f1409002e008801b056e002c15d8393002e1164229800f0002002401f809100720104042802f156a1b5c3728387052e2e9c2548966805f003c00080850082117c22986f1005e1b9414b84d900d100be007845f002e00ba01cc00f0016005c048845f0ce600343348039170217c454d85a90cda00be29f802e80730adc15d835d06f61b5c337402f838623d2012c1d503da0006000802f110e147c0978001004a1faa000c001005e010400680390fca099c3f14039805e003401c83e517860bc42f840398b0e00ba000c00100722e3401c802f00a201042c3826d0e2d01460178039008217942f88a9b00021cc43f2855310d500e6000802f007221a4026c0ef004500e601780ef0046221c011815900a21faa000c00d009a0004006804d0e7600e44378be1110d013601c800d10de05643f58065110d000600087ea8073003455181b50a861fac443851f0562027c312402f8f4600bc006879a805f1e8c1f280250c0e1dd2012c1590003000401787a302b20034012402f8082056439d802f04e22172017c041087a0e4401783ef0072045c2a1806b05be21bc029804d10f9014e28d8a88809b04c402086b10d6a10f41c88087085629b41ac842f0a36221c06880f108ca2bd42a78539028612cc25a857d02aa08dc0888880807301040ac8b8c805f01040ac873b10ee2e2c02088870a3e150c4378131005e21f42e480d104721772017c887085e1abc3598317070604843168611069900963cd826d0e0d00660e8898507362722006c02502b60034011800f033e10bc08780bd0032009401c85a1005e034c0d980a30a9230545448a80801b00e4012800d009a1e1c3e2813300c606dc15280a10be230f40a98597177e136c3e687cb15621f1a026c00d004a013402a800d004a01343bd80190156054c4ec80530f7e17c43de8a29177e00243dd83f100ce0462026c2a7161e18c42fc83e518b500e6007802500721dd4006879d00ca1e9201cc025001e003401c87ed0b7621c201cc025084a003c00686550962229c3f34025801a003c020802502b200e40ac80250032045c63e8041001a003c2928983009a1c3413887a8809b0f942718983070a316c58985f7098e184c39a81d515ee05d43dd8b61009900e63ce87c90e0d00960ac808300820064006800f09c228942fb86130f4a0e143e281170b4231f428a802502ae106c09b81bf036e25bc4e389c503fe090c13c89d1098e270c06185c515b22932012c7a50cea026c106859700fe1f2c5158ad503a9006600c8041004a1e5c0ac82730105009600c8159008200340128a250be22a6c139809c804b01043868705054e0e1406c401980ba015c0068061004a00e41f28539003203bc0048421145217b42f885f50bfa17dc1c28773153616cc2b88613185e2d8c37a84db0efe1e04558830f06ea1df2031c31b0f0d00960308057004a1e5c1398714804b015c00680b1004a09cc3814025801a2f84012406180ae00343e2877b00c21c34055810080c3015c006878f00c209bc3d44061801a1dec077800900c228a202ec00f00ae1dd4006879d0f4a1c8c2f684210f420f945f0870701de0a0442c405782b6008c217810f017a0fc4077800f05a6003403a805d10b202dc069806308ba144c14b82c5106e015c449407594f611cc295848b02250176011842f021e02f4007800d00ba0a5456b806387e203bc007842f05a60e4405b802f01a6) (ReplayFast.packedGroup 6 0x5a40008027005e0b440a1807100560a14033846a8057009c01f802e804f1524010c027009600040108391085a00ac21e803b01460cd45f4803102262aac065841b161900ee015802700960084216800101fe00ec55583c7020100ae0108027005200ac01dc00101fe012c2168391066a0c9c201841d050e0142015c029000203c40108027009610b455583c1000200a425c8391021d00860848027009605a4000810b0fae01241268bab0a82040c0158287042e083c01d800b091606ac010894d00ba008c027878c8093000400480dd0b56044400687af0e8a036c4a488750091044612480230611040608081568217002408480270096000401480a3066e0ca40b0810b185209340b2821d001a1ebc3a280db12fa072c4c24109804e1534000810901460444078c28701e104460138109014612e40008403013e043a084c0270fae056401440ff8836103c20a840b050a0422013c0ab0002009c2188b4681f31b2c08f893881bf1f0c1f287c5001a279c3d940d7846a08bc4ef40c582c6059c01740bd8a7e03ca039c0730221027e47c891b03ae242a044c391072e056407a4035813e02f4000808907222d2c2088405006a077c2a4833e817b0004044839116960cb419580a6813f02f41c880891696104c305809f0112031401a84a50ca100d61c88915028a00d406f40bd926614bc493408981120002053c8f9123607744954089814e035c06f89150112091405e8413080a2ee42a740d7817a2d1a044c0bd0002022408c804b028902260448001017a23e406f81dd122a2ee4495408980020f3406b8a49017a022206bc00101f204fc23f80bd07920f2c09080d7034a244407f892f092a19440fa8914827f000448d892b028a077447c8119817a2e9207cc04507220022053c3950722029c23f851c814f029c07c83911206246c47c8045126608f409f87ac814f17ec05e839507222d1c08c80a70a3a182a08cc5fb0306182a05ec001017a0e1c20883c9079610141df816f068211f408c82ff0242037c0d289150ca213b424a411988fa037c48a86510972129408c416f800202f419881df028905b648a80df91f2074448d40bd88220f2420283bf06720cec17d82f901ae02f2028c0df0001012e025816d00a20004051847d016e15342a48018809705b40288171000205cc0b7854905121cbc0478b9b013a012c2978a0a809709fc025409d84f202720b7c16d00a205c401081730002028c0d3816f00b6278a0b9c0a3000208fc2e48009169602420b7c28904b605bc05640918122028a0b8c00102da01444ac817101fe25440fb896282e311f4028816d014505be042800080a312e40b6805108fa11c423c803b8002269c2978bb08033028c00083fb007600dc00c800882db2d1c0004029805e15240008083014623dc017815b029e00040518b4706620cd40148031078609342d5816d121e12b460a848b0b8105b60008bb310c606cc41c416b8a9a12d4532854714fd05960518009006a0b820b0c2270dba29f42d540a58a7e021a050c0a1014a20820afc0170f5d05763138c430eb9054e4ce8151815222da0a7cb47080e0cdc2a3807281132d1c47e85d30111053607680f1013202ca0a5c11b000a319a033c44f00cd034e14380d28153093c0a840a3839a028a00ac0a9002902ae0ed80aa829324fc49e4145922a246c0e9892a82230094088802e81c308fc07041439216246c0ec892a82770cbc1914139897e02c2099c47701ee009204dc9e3013627d2097c501176a0b02033c4550622019a096c86108d5021e0e4808681ab072429240d383920352007c1c901a5000600780008257072456f4129839211ea091c1c9099904860e481f2823f07240cf411d83922c9208dc1c914c504660e4855e822b072449b411383922e5a088c1c90631043e0e481c0821b07244ad410b8392252a084c1c918f104160e48592820707245ff410183922a0a07fc1c9167503ee0e4861c81ef07245bb40f383921302078c1c918d103b60e48b7881d7072416740e983923182073c1c9059103960e486a881c707245f340e18392302206fc1c9041503660e48bce81af07240fc40cf83922942065c1c916c103260e486ac818f072422340c583922962061c1c914a903060e48598817f072410f40bd83ca000205bc1c9030902ce0e481be812f072404b40b183920712055c1ef0001029e0b980008147079c000409f8de60002048c241047e0062046c00f00020eac046408788f602440328071051d020e48a891b0396242a013c25d00e200ba010c00f0002009c0eb801f121601fc010405d85d61caa013c00f000201fc00f891b004307340ed81fd0a9a133200fc00f01061ab423f8b9d0a3629340f9840d044e152404f800f0002008452c89e313be26244f2894104a2047c00f85b50b7203142d389b904ea094c240401f93d6007c013863900b90086007800103ba27844a28991027e27d40438020813f020c007847f081a2e7428d8a4d12aa020c2a4800f08fe10345ce822703e61ab44ab800f000226ac49d894912b209e412881610b3e168c13a81a303320174129894e813b25540e889c2810f094413c8c230ae9020e0078a59010611f40c08037075a001421a80010012298c00c4083801e0004041840d089e1134228808710f61214008409b83a6271a043c1630a7e)) (q (ReplayFast.packedGroup 6 0xa22001c01f000a00040128007027a1714001812c80130154011807480071714072802d0006102c29f80e9004a0a1420780a7021a00f45f7810f08aa064a003c025000a14fc00080fb051a00242368006801310bc069810c800f00040048a4d0101001600380150002007c00580c1000a02fc554817702ea0034082801107da004c05e401180022b642a7800914a60202006c005002200540008025013601fc00680ad052e04c4253400d8002001400a81530135001600a80070002002c06085c5003e00340028175002e009c4c3809a802f00340028001020a005a002c00502bd005e0068015000e000400580c10b8a007c0bb8175047e009c00b83f9091e261c562401780020d0c01540118002005406f8011013604140144011800e002c06f80050022005c00f8175002a000406085c5003a009c4c3402b811a294c55780eb02b5009e000811702ae03540658024803b0544008c0df002a001c000800b001a010401180bf023e2b6402c85330bca17c41368a9b1172189c2ed400b800e0054000801d006e03242e2800b005e00940658027006200ac0084031930e055c08b8152804f0004003801d006e00540178025019601fc0058027019217140688297028216042bd8031130e056409a8157168e012461480fd022e2a240838ac1117500c60988001052e129a017c027000200bc14b800703be1112017c027000e077c0178445000100be00080150016009c003801d0192171401b801f018a001401881770056261c21e815901121d6c601826d11a6015c033803e8057002c013800d008201340ae400b804e001c000802f002a000404d8027000e007406480c5005602c4079845508ba002c5d2895913c6022c14b88d28057009c00a8001013601c4014c08512b1009e003801d006e005400080df004e1f4c153809b0052004c0388921005603d41c8842f029900ae0ac81250f0a179c4ac80b9128500a600a800101be007401387d3054e02cc04d4027800e00dc00a80010052026c01380f901b1009e00a80010052026c00680df000e00dc015803502b2077c1f2808900760a2c20f802680772a743854035801a00d40778009070a0ec4210831c806b00d4159870a806b13bc04a402b801a1ee41f2802b0d6e1e1a015c159008900a600680ac803b001c00a8005003a003401480ad001a00040118425085e00ac07d8031021a0eb44f583ef002228c428584cb006a187c44f4029803a001c0028015000200a4017c0410046047c0ad402b8a36092a014c00d01be00a43d887b90496146c0048a290be209b405a8715168205643c3402981be000404d802b020a00a2015c41f096100a600080a7004f009c000401d800a0054000802901be1ebc3e9824b0a72147c285854b0a36151400e8009004a029c1ef80c3054e24842ed841d0c5a01ec2e5813909e614c2014c001002a001400b824b003a029c2a58025004e261c21e814c804f0094490814c803b000408285450a96005400081450136261c21e8072800f00540294005802a0004002802f0156008401c80710239001600e8227000203ec00280b701ca11440038c05044604540098025012e0b840738008800f089c00280e501ae27ba002c227000a001c0198037004a02c422e8223122d007600082930532037a00ac04b000210c42a38015005229d408180c3013e100c04c40158a92005400c804b09a6133c000801f00a200ec0ac803f003a013c015401d82b210f400c800101ee009c1c8801c809f131c000872f009e0f941c2852f025d013e0008147013a012422287b680930a8c190403f822e063412f852900c100ee02885470a92006401f803b001a261a01fc04b0862134c000802b01ee092c48f89210226000201dc549009600044d98077004600fc5ca80e280630a5c44e889b001a01041f28889176e1fc2014c02f000210c42a480290a8e23dc051803b0106047453f8331066a04ac5f4800902aa14b40a480bb006101163e98715001a01b201dc07100de23dc0418a7e8037059c1a9831505ca006a01ac0c301f60fa41a0807101b10046012802f006603940998010804f000401984071756092a00ec033029d006601380cd00420064019816900de00740948000804f0064000802100961524070833717d20cd421a847d004e00d4004804502d500d6025833717d20cd41e78621087610f40578009001a02840184027804e008400c803308fa05a400080a502b6314421e816a806325e44ba839b12d9009e00c8021000200cc025854901c20cdc19485fb086a05a42a385cd00d6049c0ac81a9010e01e404740198002008400c814b0a9a000401080e1003203fc0258547003e15240ba8031006a009c004803b008a04ea01dc00101da1b5a01ac32706560ccc4d4803516a500c600080e1087a0f440bc80090062297c51c815a8063241449a839b12490066000802b0042012c2a4816d11f6133c2a3854d08fa0064071803106560ccc066803b0092084c0068063026e261a024c0cd000200ac0b4822508ae01240aa81e309e202b413480410152015a024c001005600fe03c815a805700ac4f1403b800205b42a388fb009600842a4854d0032038c018833306560c9c070816900fa01940ad805f136e2d4a018c001004e0244004402b80b62562013c42d0125008601080270a9202aa013c001168e) (q (ReplayFast.packedGroup 3 0x14144883300f6046c0028003004220cc553828900f614fc4328001015626940078b47023a04ac0cd824700720f140044003800a000c0198163014a0002001c00b0006058c00280010a7e007c0bb817500d20a24569834b1066085420a840f00ca00440098123021e153c003845505de140c0064013827a033a008c003003e05d40b18005001620cc032813d081e105429f821506962b4c144806902ee0004091810f019e153c56c84550046140c00682ed000d003600d82e506b6011c063804305ea06c2005c003000a007c0ba8177047e14fc12080190021001e4f6800112c607745014003800a000400180190296) (ReplayFast.packedGroup 0 0x80030042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18465 : (runProg 6 (evenMask 217) (s18465,get4 s18465 0) p18465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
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
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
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
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h8 h16 h23 h28 h56 h60 h64 h72 h78 h80 h87 h96 h120 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u56 (R u23 (R u8 Z1211 8) 23) 56)
  have u92 := (R u28 Z1413 28)
  have u32 := (R u96 Z1625 96)
  have u95 := (R u128 (R u96 (R u80 Z1661 80) 96) 128)
  have u94 := (R u128 (R u96 (R u80 Z1667 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1671 80) 96) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s18465 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5252,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u23 Z1171 23) u24 24),(R (R Z7678 u24 24) u88 88),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,(R u45 Z2312 45),Z3769⟩,⟨⟨(R u8 Z249 8),(R Z5489 u112 112),(R u8 Z249 8),(R u8 Z249 8)⟩,Z1489,(R u113 Z2558 113),Z4203⟩,⟨⟨(R u43 Z519 43),(R Z6140 u95 95),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1888,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z4708 u112 112) u127 127)⟩,⟨⟨Z932,(R Z7193 u94 94),Z932,Z932⟩,(R u8 Z2067 8),Z3454,(R Z5066 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5293 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1304,(R u45 Z2330 45),Z3866⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z5619,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,Z1584,(R u56 Z2647 56),(R Z4252 u127 127)⟩,⟨⟨(R Z587 u16 16),(R (R (R Z6464 u24 24) u88 88) u95 95),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1967,(R u60 (R u43 Z3009 43) 60),(R Z4936 u127 127)⟩,⟨⟨Z1005,(R Z7414 u94 94),Z1005,Z1005⟩,Z2178,Z3575,(R Z5096 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5358 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1342,(R Z2457 u16 16),Z4071⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z5682 u112 112),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,Z1754,(R u113 Z2725 113),Z4426⟩,⟨⟨(R Z692 u16 16),(R (R (R Z6820 u24 24) u88 88) u94 94),(R Z692 u16 16),(R Z692 u16 16)⟩,Z1994,(R u109 Z3150 109),Z4980⟩,⟨⟨(R Z1090 u87 87),(R Z7536 u94 94),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u107 Z2227 107),Z3652,(R Z5142 u78 78)⟩⟩,⟨⟨⟨Z177,Z5443,Z177,Z177⟩,(R Z1410 u92 92),(R u113 Z2517 113),(R Z4123 u78 78)⟩,⟨⟨Z477,(R Z5806 u127 127),Z477,Z477⟩,(R u107 Z1819 107),(R u56 Z2795 56),Z4531⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6978 u24 24) u88 88),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2051,Z3328,(R Z5028 u127 127)⟩,⟨⟨Z1128,(R (R Z7639 u24 24) u88 88),Z1128,Z1128⟩,(R u43 Z2246 43),Z3715,(R Z5207 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5260,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1255,(R (R Z7697 u94 94) u95 95),Z1255,Z1255⟩,(R u109 Z2316 109),Z3813⟩,⟨⟨(R u8 Z263 8),Z5587,(R u8 Z263 8),(R u8 Z263 8)⟩,(R (R Z1513 u94 94) u95 95),(R u113 Z2604 113),Z4208⟩,⟨⟨(R u107 Z542 107),(R Z6204 u95 95),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u45 Z1898 45),Z2942,(R Z4908 u78 78)⟩,⟨⟨Z960,(R (R (R Z7229 u24 24) u88 88) u94 94),Z960,Z960⟩,(R (R (R Z2099 u72 72) u112 112) u120 120),Z3462,(R Z5073 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5306 u112 112) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u28 Z1308 28),(R u45 Z2336 45),Z3881⟩,⟨⟨Z341,(R Z5631 u127 127),Z341,Z341⟩,Z1588,(R (R Z2675 u120 120) u124 124),Z4321⟩,⟨⟨Z618,(R (R Z6476 u24 24) u88 88),Z618,Z618⟩,Z1979,(R u107 Z3041 107),Z4946⟩,⟨⟨Z1031,(R (R Z7429 u24 24) u88 88),Z1031,Z1031⟩,Z2204,Z3591,(R Z5116 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5368 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1355 u92 92) u94 94),(R u49 Z2496 49),Z4076⟩,⟨⟨(R u65 Z437 65),(R Z5693 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1774,(R u56 Z2737 56),(R Z4468 u127 127)⟩,⟨⟨(R Z697 u16 16),(R (R Z6905 u24 24) u88 88),(R Z697 u16 16),(R Z697 u16 16)⟩,Z2018,(R u128 (R u126 Z3195 126) 128),Z4991⟩,⟨⟨Z1095,(R (R Z7571 u24 24) u88 88),Z1095,Z1095⟩,(R u107 Z2232 107),Z3670,(R Z5166 u78 78)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5449 u112 112),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u28 Z1421 28),(R u49 Z2525 49),(R Z4144 u78 78)⟩,⟨⟨Z489,(R (R Z5831 u112 112) u127 127),Z489,Z489⟩,Z1840,(R (R Z2834 u120 120) u127 127),(R Z4552 u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7005 u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u56 Z2055 56),Z3392,(R Z5037 u112 112)⟩,⟨⟨(R (R Z1143 u88 88) u94 94),(R (R (R Z7655 u24 24) u88 88) u94 94),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R u60 (R u43 Z2250 43) 60),Z3733,Z5216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5267 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1283,(R Z7708 u95 95),Z1283,Z1283⟩,(R u109 Z2322 109),Z3828⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5597 u127 127),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R Z1517 u94 94),(R u113 Z2616 113),Z4228⟩,⟨⟨(R u107 Z551 107),(R (R Z6354 u24 24) u88 88),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u109 Z1924 109),(R u60 Z2962 60),(R Z4915 u78 78)⟩,⟨⟨(R Z985 u87 87),(R (R Z7234 u24 24) u88 88),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u109 (R u107 Z2129 107) 109),Z3467,(R Z5079 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5322 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u28 Z1318 28),(R u126 (R u109 Z2363 109) 126),Z3885⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5642 u127 127),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R u23 Z1592 23),(R u49 Z2682 49),(R Z4350 u112 112)⟩,⟨⟨(R u45 Z628 45),(R (R Z6484 u24 24) u88 88),(R u45 Z628 45),(R u45 Z628 45)⟩,Z1985,(R (R u60 Z3073 60) u64 64),Z4954⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z7435 u94 94),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u43 Z2213 43),Z3613,(R (R Z5126 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z5403 u112 112),(R u8 Z146 8),(R u8 Z146 8)⟩,(R u28 Z1361 28),(R u113 Z2508 113),Z4088⟩,⟨⟨Z459,Z5726,Z459,Z459⟩,Z1782,(R u126 Z2769 126),Z4488⟩,⟨⟨(R Z748 u16 16),(R (R Z6959 u24 24) u88 88),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2038,(R Z3232 u64 64),(R Z5001 u127 127)⟩,⟨⟨Z1103,(R (R Z7575 u24 24) u88 88),Z1103,Z1103⟩,(R u107 Z2237 107),Z3680,(R (R Z5182 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5463 u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u60 (R u28 Z1429 28) 60),(R u113 Z2549 113),(R Z4164 u78 78)⟩,⟨⟨Z505,(R (R Z5856 u112 112) u127 127),Z505,Z505⟩,Z1862,(R (R Z2839 u87 87) u127 127),(R Z4632 u112 112)⟩,⟨⟨Z921,(R (R (R Z7109 u24 24) u88 88) u94 94),Z921,Z921⟩,(R u56 (R u8 Z2059 8) 56),Z3399,(R (R Z5050 u112 112) u127 127)⟩,⟨⟨(R u23 Z1159 23),(R (R (R Z7661 u24 24) u88 88) u95 95),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u107 Z2272 107),Z3758,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5286,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1292,(R Z7776 u94 94),Z1292,Z1292⟩,(R u109 Z2326 109),Z3854⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5602,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,Z1536,(R u60 (R u56 Z2633 56) 60),(R Z4234 u112 112)⟩,⟨⟨(R u107 Z558 107),(R (R Z6452 u24 24) u88 88),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1950,(R u126 Z2990 126),Z4925⟩,⟨⟨(R u28 Z997 28),(R Z7262 u94 94),(R u28 Z997 28),(R u28 Z997 28)⟩,Z2155,Z3501,(R Z5089 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5343,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 Z1322 28),(R u45 (R u43 Z2395 43) 45),Z4060⟩,⟨⟨(R u8 Z354 8),(R Z5662 u127 127),(R u8 Z354 8),(R u8 Z354 8)⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2714 113),Z4421⟩,⟨⟨(R u109 Z660 109),Z6677,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1990,(R u45 Z3121 45),Z4960⟩,⟨⟨Z1076,(R (R (R Z7503 u24 24) u88 88) u94 94),Z1076,Z1076⟩,(R u43 Z2223 43),Z3637,(R (R Z5137 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5432,(R u8 Z160 8),(R u8 Z160 8)⟩,Z1401,(R u113 Z2513 113),(R Z4102 u112 112)⟩,⟨⟨Z471,(R Z5737 u127 127),Z471,Z471⟩,(R u43 Z1793 43),(R Z2783 u120 120),(R Z4496 u112 112)⟩,⟨⟨(R u96 (R u80 Z809 80) 96),(R (R (R Z6974 u24 24) u88 88) u95 95),(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,Z2047,Z3319,Z5006⟩,⟨⟨Z1113,(R Z7601 u94 94),Z1113,Z1113⟩,(R u107 Z2241 107),Z3707,Z5197⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5480 u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1467,(R u113 Z2553 113),Z4191⟩,⟨⟨(R Z510 u78 78),(R (R Z6054 u24 24) u88 88),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1884,(R (R u56 Z2861 56) u64 64),(R Z4672 u127 127)⟩,⟨⟨Z926,(R (R Z7116 u24 24) u88 88),Z926,Z926⟩,(R u56 Z2063 56),Z3433,(R Z5061 u78 78)⟩,⟨⟨(R u23 Z1164 23),(R (R (R Z7665 u24 24) u88 88) u95 95),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u45 Z2301 45),Z3762,Z5247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5253 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u23 Z1172 23) u24 24),(R (R Z7682 u24 24) u88 88),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,(R u109 Z2313 109),Z3773⟩,⟨⟨(R u8 Z258 8),(R Z5494 u112 112),(R u8 Z258 8),(R u8 Z258 8)⟩,Z1490,(R u49 Z2579 49),Z4204⟩,⟨⟨(R u43 Z521 43),(R (R Z6186 u24 24) u88 88),(R u43 Z521 43),(R u43 Z521 43)⟩,Z1889,(R u113 Z2921 113),(R Z4904 u78 78)⟩,⟨⟨Z933,Z7200,Z933,Z933⟩,(R u56 (R u8 Z2068 8) 56),Z3455,(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5297 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1305,(R u45 Z2331 45),Z3868⟩,⟨⟨(R u8 Z309 8),(R Z5620 u112 112),(R u8 Z309 8),(R u8 Z309 8)⟩,Z1585,(R u60 Z2648 60),Z4261⟩,⟨⟨(R u80 Z592 80),(R (R Z6466 u24 24) u88 88),(R u80 Z592 80),(R u80 Z592 80)⟩,Z1972,(R u43 Z3011 43),Z4937⟩,⟨⟨(R u28 Z1009 28),(R (R (R Z7425 u24 24) u88 88) u94 94),(R u28 Z1009 28),(R u28 Z1009 28)⟩,Z2201,Z3581,(R (R Z5097 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5362 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1343,(R (R Z2458 u16 16) u64 64),Z4072⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z5686 u127 127),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,Z1768,(R u113 Z2726 113),Z4427⟩,⟨⟨(R Z693 u16 16),(R (R (R Z6821 u24 24) u88 88) u95 95),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1995,(R u109 Z3151 109),Z4985⟩,⟨⟨(R Z1091 u87 87),(R (R Z7567 u24 24) u88 88),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u107 Z2228 107),Z3653,(R (R Z5143 u78 78) u112 112)⟩⟩,⟨⟨⟨Z181,Z5445,Z181,Z181⟩,(R (R Z1411 u92 92) u95 95),(R u113 Z2518 113),(R Z4124 u78 78)⟩,⟨⟨Z478,(R (R Z5810 u112 112) u127 127),Z478,Z478⟩,(R u107 Z1827 107),(R u56 (R u23 Z2796 23) 56),Z4532⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6979 u24 24) u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u56 Z2052 56),Z3337,Z5030⟩,⟨⟨Z1131,(R (R (R (R Z7652 u24 24) u88 88) u94 94) u95 95),Z1131,Z1131⟩,(R u43 Z2247 43),Z3716,Z5209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5261,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1275,(R Z7700 u94 94),Z1275,Z1275⟩,(R u109 Z2317 109),Z3816⟩,⟨⟨Z267,Z5589,Z267,Z267⟩,(R (R Z1514 u94 94) u95 95),(R u113 Z2605 113),Z4209⟩,⟨⟨(R u107 Z545 107),(R (R Z6302 u24 24) u88 88),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u45 Z1899 45),Z2946,(R Z4909 u78 78)⟩,⟨⟨Z970,(R (R (R Z7230 u24 24) u88 88) u95 95),Z970,Z970⟩,(R (R (R Z2100 u72 72) u112 112) u120 120),Z3463,(R Z5075 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5314,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u28 Z1309 28),(R u45 Z2338 45),Z3882⟩,⟨⟨Z344,Z5632,Z344,Z344⟩,(R u23 Z1589 23),(R (R Z2676 u120 120) u124 124),Z4322⟩,⟨⟨(R u45 Z622 45),(R (R Z6478 u24 24) u88 88),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1981,(R u107 Z3045 107),(R Z4947 u112 112)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z7430 u24 24) u88 88),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,Z2205,Z3599,(R Z5119 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5372 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1356 u92 92) u94 94),(R u49 Z2505 49),Z4077⟩,⟨⟨(R u65 Z440 65),(R Z5697 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1775,(R u56 Z2750 56),Z4472⟩,⟨⟨Z724,Z6911,Z724,Z724⟩,Z2020,(R u128 (R u126 Z3196 126) 128),Z4994⟩,⟨⟨Z1100,(R (R Z7572 u24 24) u88 88),Z1100,Z1100⟩,(R u107 Z2233 107),Z3672,(R (R Z5171 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5453 u127 127),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u60 (R u28 Z1422 28) 60),(R u49 Z2528 49),(R Z4146 u78 78)⟩,⟨⟨Z499,(R Z5838 u112 112),Z499,Z499⟩,Z1853,(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z4604 u112 112)⟩,⟨⟨Z904,Z7016,Z904,Z904⟩,(R u8 Z2056 8),Z3393,(R Z5041 u127 127)⟩,⟨⟨(R Z1144 u88 88),(R (R (R Z7656 u24 24) u88 88) u94 94),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u43 Z2251 43),Z3735,(R Z5217 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5279,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1284,(R (R Z7772 u94 94) u95 95),Z1284,Z1284⟩,(R u109 Z2323 109),Z3829⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5599,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z1524,(R u113 Z2617 113),Z4229⟩,⟨⟨(R u107 Z554 107),(R (R Z6356 u24 24) u88 88),(R u107 Z554 107),(R u107 Z554 107)⟩,(R u109 Z1930 109),(R u126 Z2978 126),(R (R Z4916 u78 78) u112 112)⟩,⟨⟨(R Z988 u87 87),(R (R Z7235 u24 24) u88 88),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u109 (R u107 Z2139 107) 109),Z3489,(R Z5080 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5326 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u28 Z1319 28),(R u45 (R u43 Z2383 43) 45),Z3886⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z5646 u112 112) u127 127),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2708 113),(R Z4351 u112 112)⟩,⟨⟨(R u45 Z634 45),(R (R Z6486 u24 24) u88 88),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1986,Z3105,Z4955⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z7442,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u43 Z2214 43),Z3620,(R Z5127 u78 78)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z5407 u127 127),(R u8 Z152 8),(R u8 Z152 8)⟩,(R u28 Z1362 28),(R u113 Z2509 113),Z4092⟩,⟨⟨Z460,(R Z5727 u112 112),Z460,Z460⟩,Z1784,(R u126 Z2777 126),Z4489⟩,⟨⟨(R Z749 u16 16),(R Z6962 u94 94),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2043,(R Z3234 u64 64),Z5003⟩,⟨⟨Z1104,(R (R Z7576 u24 24) u88 88),Z1104,Z1104⟩,(R u107 Z2238 107),Z3684,(R (R (R Z5186 u78 78) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5473,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u60 (R u28 Z1433 28) 60),(R u113 Z2550 113),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R Z506 u78 78),(R (R Z5984 u24 24) u88 88),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1863,(R u56 Z2841 56),(R Z4648 u127 127)⟩,⟨⟨Z922,(R (R (R Z7110 u24 24) u88 88) u95 95),Z922,Z922⟩,Z2060,Z3401,(R Z5057 u78 78)⟩,⟨⟨(R u23 Z1160 23),(R (R (R Z7662 u24 24) u88 88) u95 95),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u107 Z2277 107),Z3759,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5287 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1293,(R Z7782 u94 94),Z1293,Z1293⟩,(R u109 Z2327 109),Z3860⟩,⟨⟨Z300,(R Z5603 u112 112),Z300,Z300⟩,(R Z1540 u32 32),(R u60 (R u56 Z2639 56) 60),(R Z4236 u112 112)⟩,⟨⟨Z565,(R (R (R Z6458 u24 24) u88 88) u94 94),Z565,Z565⟩,Z1962,(R u126 Z2991 126),Z4926⟩,⟨⟨(R u28 Z998 28),(R Z7263 u94 94),(R u28 Z998 28),(R u28 Z998 28)⟩,Z2175,Z3536,(R Z5090 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5347 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 Z1323 28),(R u109 (R u107 Z2419 107) 109),Z4062⟩,⟨⟨(R u8 Z360 8),(R Z5675 u112 112),(R u8 Z360 8),(R u8 Z360 8)⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2718 113),Z4423⟩,⟨⟨(R u109 Z663 109),(R (R Z6719 u24 24) u88 88),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1991,(R u126 (R u109 Z3137 109) 126),(R Z4961 u112 112)⟩,⟨⟨Z1077,(R (R Z7506 u24 24) u88 88),Z1077,Z1077⟩,(R u43 Z2224 43),Z3639,(R Z5139 u78 78)⟩⟩,⟨⟨⟨Z165,Z5437,Z165,Z165⟩,(R (R Z1407 u92 92) u95 95),(R u113 Z2514 113),(R Z4104 u112 112)⟩,⟨⟨Z472,(R Z5738 u112 112),Z472,Z472⟩,Z1807,Z2787,Z4520⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u78 78) 80) u112 112),(R (R Z6975 u24 24) u88 88),(R (R u80 (R (R Z825 u72 72) u78 78) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u78 78) 80) u112 112)⟩,Z2048,Z3322,(R Z5007 u112 112)⟩,⟨⟨Z1114,(R Z7602 u94 94),Z1114,Z1114⟩,(R u43 Z2243 43),Z3708,Z5201⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5481,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1468,(R u113 Z2554 113),Z4193⟩,⟨⟨(R Z511 u78 78),(R (R Z6056 u24 24) u88 88),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1885,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z4676 u112 112)⟩,⟨⟨Z927,(R Z7142 u94 94),Z927,Z927⟩,(R u8 Z2064 8),Z3434,(R Z5062 u78 78)⟩,⟨⟨(R u23 Z1166 23),(R (R Z7668 u24 24) u88 88),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u45 Z2309 45),Z3763,Z5249⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5257 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u23 Z1173 23) u24 24),(R (R Z7683 u24 24) u88 88),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,(R u109 Z2314 109),Z3774⟩,⟨⟨(R u8 Z261 8),(R Z5498 u127 127),(R u8 Z261 8),(R u8 Z261 8)⟩,Z1509,(R u113 Z2602 113),Z4205⟩,⟨⟨(R u43 Z522 43),(R (R Z6188 u24 24) u88 88),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1890,(R u113 Z2928 113),(R Z4905 u78 78)⟩,⟨⟨Z934,(R (R Z7215 u24 24) u88 88),Z934,Z934⟩,(R u56 (R u8 Z2069 8) 56),Z3458,(R (R Z5068 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5298 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1306,(R u45 Z2333 45),Z3875⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R Z5624 u127 127),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,(R u23 Z1586 23),Z2664,Z4263⟩,⟨⟨(R u80 Z602 80),(R (R Z6468 u24 24) u88 88),(R u80 Z602 80),(R u80 Z602 80)⟩,Z1973,(R u43 Z3016 43),Z4940⟩,⟨⟨Z1018,(R (R (R Z7426 u24 24) u88 88) u95 95),Z1018,Z1018⟩,Z2202,Z3582,(R (R Z5101 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5366,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1353,(R (R Z2459 u16 16) u64 64),Z4073⟩,⟨⟨(R u1 Z414 1),(R Z5688 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1771,Z2731,Z4444⟩,⟨⟨(R Z694 u16 16),(R (R Z6825 u24 24) u88 88),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1996,(R u128 (R u126 Z3185 126) 128),(R Z4986 u112 112)⟩,⟨⟨Z1093,(R (R (R Z7569 u24 24) u88 88) u94 94),Z1093,Z1093⟩,(R u107 Z2229 107),Z3654,(R (R Z5147 u78 78) u127 127)⟩⟩,⟨⟨⟨Z183,Z5446,Z183,Z183⟩,(R u28 Z1416 28),(R u113 Z2521 113),(R Z4138 u78 78)⟩,⟨⟨Z480,(R Z5823 u112 112),Z480,Z480⟩,(R u107 Z1828 107),(R u56 (R u23 Z2797 23) 56),(R Z4536 u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6980 u24 24) u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u8 Z2053 8),Z3352,(R Z5031 u112 112)⟩,⟨⟨Z1140,(R (R (R Z7653 u24 24) u88 88) u94 94),Z1140,Z1140⟩,(R u60 (R u43 Z2248 43) 60),Z3719,Z5210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5262,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1278,(R Z7701 u94 94),Z1278,Z1278⟩,(R u109 Z2320 109),Z3823⟩,⟨⟨Z283,Z5592,Z283,Z283⟩,(R (R Z1515 u94 94) u95 95),(R u113 Z2612 113),Z4211⟩,⟨⟨(R u107 Z547 107),(R (R Z6304 u24 24) u88 88),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1913,(R u60 Z2949 60),(R Z4910 u78 78)⟩,⟨⟨Z971,(R (R Z7232 u24 24) u88 88),Z971,Z971⟩,(R (R (R Z2101 u72 72) u112 112) u120 120),Z3464,(R Z5076 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5315,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 Z1310 28),(R u109 Z2360 109),Z3883⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z5637 u127 127),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,(R u23 Z1590 23),(R (R Z2679 u120 120) u124 124),Z4324⟩,⟨⟨(R u45 Z625 45),(R (R Z6480 u24 24) u88 88),(R u45 Z625 45),(R u45 Z625 45)⟩,Z1982,(R (R Z3047 u124 124) u127 127),(R Z4951 u127 127)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z7431 u24 24) u88 88),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,Z2206,Z3601,(R Z5121 u78 78)⟩⟩,⟨⟨⟨Z139,(R Z5389 u127 127),Z139,Z139⟩,(R (R Z1359 u92 92) u94 94),(R u113 Z2506 113),Z4079⟩,⟨⟨(R u65 Z449 65),(R (R Z5701 u112 112) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1780,(R Z2759 u62 62),Z4480⟩,⟨⟨(R Z746 u16 16),(R (R Z6934 u24 24) u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2021,(R u128 (R u126 Z3198 126) 128),Z4996⟩,⟨⟨Z1101,(R (R Z7573 u24 24) u88 88),Z1101,Z1101⟩,(R u107 Z2234 107),Z3675,(R (R Z5177 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5458,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u60 (R u28 Z1423 28) 60),(R u49 Z2529 49),(R Z4148 u78 78)⟩,⟨⟨Z500,(R Z5842 u127 127),Z500,Z500⟩,Z1858,(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z4620 u127 127)⟩,⟨⟨Z905,(R (R Z7041 u24 24) u88 88),Z905,Z905⟩,(R u56 Z2057 56),Z3394,(R Z5042 u112 112)⟩,⟨⟨(R (R Z1145 u88 88) u94 94),(R (R (R Z7657 u24 24) u88 88) u94 94),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R u60 (R u43 Z2252 43) 60),Z3739,(R Z5221 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5280 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1286,(R (R Z7773 u94 94) u95 95),Z1286,Z1286⟩,(R u109 Z2324 109),Z3830⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5600,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,Z1525,Z2626,Z4231⟩,⟨⟨(R u107 Z556 107),(R (R Z6402 u24 24) u88 88),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u109 Z1931 109),(R u126 Z2979 126),(R (R Z4920 u78 78) u127 127)⟩,⟨⟨Z989,(R Z7239 u94 94),Z989,Z989⟩,(R u109 (R u107 Z2140 107) 109),Z3491,(R (R Z5083 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5340,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u28 Z1320 28),(R u45 (R u43 Z2393 43) 45),(R Z4052 u78 78)⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z5657,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,(R u49 (R u1 Z1694 1) 49),(R u113 Z2712 113),(R Z4352 u112 112)⟩,⟨⟨(R u109 Z657 109),(R (R Z6488 u24 24) u88 88),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1988,(R u45 Z3117 45),Z4957⟩,⟨⟨Z1042,(R (R Z7453 u94 94) u95 95),Z1042,Z1042⟩,(R u43 Z2216 43),Z3632,(R Z5132 u78 78)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5411 u112 112) u127 127),(R u8 Z158 8),(R u8 Z158 8)⟩,(R u28 Z1365 28),(R u113 Z2511 113),Z4096⟩,⟨⟨Z465,(R Z5731 u127 127),Z465,Z465⟩,(R u43 Z1789 43),(R u126 Z2778 126),Z4491⟩,⟨⟨(R u80 Z752 80),(R (R Z6971 u24 24) u88 88),(R u80 Z752 80),(R u80 Z752 80)⟩,Z2044,(R Z3235 u64 64),Z5004⟩,⟨⟨Z1105,(R Z7579 u94 94),Z1105,Z1105⟩,(R u107 Z2239 107),Z3686,Z5193⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5474,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R u28 Z1434 28) u32 32),(R u113 Z2551 113),(R (R Z4188 u78 78) u127 127)⟩,⟨⟨(R Z507 u78 78),(R Z5994 u94 94),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1869,(R u56 Z2843 56),Z4652⟩,⟨⟨Z923,(R (R Z7111 u24 24) u88 88),Z923,Z923⟩,(R u56 Z2061 56),Z3412,(R Z5058 u78 78)⟩,⟨⟨(R u23 Z1161 23),(R (R (R Z7663 u24 24) u88 88) u95 95),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u45 Z2299 45),Z3760,(R Z5242 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5291 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1301,(R Z7784 u94 94),Z1301,Z1301⟩,(R u109 Z2328 109),Z3861⟩,⟨⟨(R u23 (R u8 Z303 8) 23),(R Z5607 u127 127),(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,(R (R Z1541 u32 32) u62 62),(R u60 (R u56 Z2645 56) 60),(R Z4249 u127 127)⟩,⟨⟨(R u28 Z573 28),(R (R (R Z6460 u24 24) u88 88) u94 94),(R u28 Z573 28),(R u28 Z573 28)⟩,Z1964,(R Z2996 u124 124),Z4931⟩,⟨⟨(R u28 Z1003 28),(R (R Z7399 u24 24) u88 88),(R u28 Z1003 28),(R u28 Z1003 28)⟩,Z2176,Z3540,(R Z5091 u78 78)⟩⟩,⟨⟨⟨Z87,(R Z5351 u127 127),Z87,Z87⟩,Z1326,(R u109 (R u107 Z2421 107) 109),Z4064⟩,⟨⟨(R u8 Z366 8),(R Z5679 u127 127),(R u8 Z366 8),(R u8 Z366 8)⟩,Z1731,(R u113 Z2719 113),Z4424⟩,⟨⟨(R u109 Z664 109),(R (R Z6781 u24 24) u88 88),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1992,(R u126 (R u109 Z3139 109) 126),(R Z4965 u127 127)⟩,⟨⟨Z1088,(R (R Z7507 u24 24) u88 88),Z1088,Z1088⟩,(R u43 Z2225 43),Z3641,(R Z5140 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z5438 u112 112),Z175,Z175⟩,(R (R Z1408 u92 92) u95 95),(R u113 Z2515 113),(R Z4120 u127 127)⟩,⟨⟨Z475,(R Z5742 u127 127),Z475,Z475⟩,(R u107 Z1815 107),(R u56 Z2789 56),Z4528⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6976 u24 24) u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2049,Z3325,(R Z5011 u127 127)⟩,⟨⟨Z1115,(R Z7608 u95 95),Z1115,Z1115⟩,(R u43 Z2244 43),Z3710,Z5202⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5483 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1471,(R u113 Z2555 113),Z4195⟩,⟨⟨Z512,(R Z6066 u94 94),Z512,Z512⟩,Z1886,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z4692 u127 127)⟩,⟨⟨Z930,(R (R Z7190 u24 24) u88 88),Z930,Z930⟩,(R u56 (R u8 Z2065 8) 56),Z3451,(R Z5064 u78 78)⟩,⟨⟨(R u23 Z1167 23),(R (R Z7669 u24 24) u88 88),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u45 Z2310 45),Z3764,Z5250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5259,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1254,(R (R Z7685 u24 24) u88 88),Z1254,Z1254⟩,(R u109 Z2315 109),Z3810⟩,⟨⟨(R u8 Z262 8),(R (R Z5502 u112 112) u127 127),(R u8 Z262 8),(R u8 Z262 8)⟩,Z1510,(R u113 Z2603 113),Z4207⟩,⟨⟨(R u43 Z531 43),(R Z6198 u94 94),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u45 Z1892 45),(R u113 Z2937 113),(R Z4906 u78 78)⟩,⟨⟨Z936,(R (R Z7227 u24 24) u88 88),Z936,Z936⟩,Z2076,Z3460,(R (R Z5072 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5302 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1307,(R u45 Z2334 45),Z3880⟩,⟨⟨(R u23 Z320 23),Z5626,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u23 Z1587 23),Z2670,(R Z4312 u127 127)⟩,⟨⟨(R Z615 u92 92),(R (R Z6474 u24 24) u88 88),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1975,(R u43 Z3018 43),Z4941⟩,⟨⟨Z1019,(R (R Z7428 u24 24) u88 88),Z1019,Z1019⟩,Z2203,Z3585,(R Z5115 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5367,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1354 u92 92) u94 94),(R (R Z2460 u16 16) u64 64),Z4075⟩,⟨⟨Z429,(R Z5692 u127 127),Z429,Z429⟩,Z1772,Z2734,(R Z4452 u112 112)⟩,⟨⟨(R Z695 u16 16),Z6869,(R Z695 u16 16),(R Z695 u16 16)⟩,Z2017,(R u128 (R u126 Z3186 126) 128),(R Z4990 u127 127)⟩,⟨⟨(R Z1094 u87 87),(R (R (R Z7570 u24 24) u88 88) u95 95),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u107 Z2230 107),Z3665,(R (R Z5164 u78 78) u127 127)⟩⟩,⟨⟨⟨Z187,Z5448,Z187,Z187⟩,(R u60 (R u28 Z1417 28) 60),(R u49 Z2523 49),(R Z4140 u78 78)⟩,⟨⟨Z488,(R Z5827 u127 127),Z488,Z488⟩,Z1837,(R u23 Z2807 23),(R Z4550 u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7004 u94 94),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2054,Z3359,(R Z5035 u127 127)⟩,⟨⟨(R (R Z1142 u88 88) u94 94),(R (R (R Z7654 u24 24) u88 88) u94 94),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R u43 Z2249 43),Z3724,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5263 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1281,(R Z7703 u94 94),Z1281,Z1281⟩,(R u109 Z2321 109),Z3826⟩,⟨⟨Z292,(R Z5593 u112 112),Z292,Z292⟩,(R (R Z1516 u94 94) u95 95),(R u113 Z2614 113),Z4221⟩,⟨⟨(R u107 Z548 107),(R Z6320 u95 95),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u109 Z1918 109),(R u60 Z2960 60),(R Z4913 u78 78)⟩,⟨⟨Z982,(R (R Z7233 u24 24) u88 88),Z982,Z982⟩,(R u45 (R u43 Z2103 43) 45),Z3465,(R Z5077 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5316,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z1311 28),(R u126 (R u109 Z2361 109) 126),Z3884⟩,⟨⟨(R Z348 u72 72),(R Z5638 u112 112),(R Z348 u72 72),(R Z348 u72 72)⟩,Z1591,(R (R Z2680 u120 120) u124 124),(R Z4349 u112 112)⟩,⟨⟨(R u45 Z627 45),(R (R Z6482 u24 24) u88 88),(R u45 Z627 45),(R u45 Z627 45)⟩,Z1983,(R u60 (R u28 Z3067 28) 60),Z4953⟩,⟨⟨(R Z1039 u92 92),(R (R Z7432 u24 24) u88 88),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u43 Z2212 43),Z3602,(R (R Z5122 u78 78) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5396 u127 127),Z141,Z141⟩,Z1360,(R u113 Z2507 113),Z4080⟩,⟨⟨Z455,(R Z5724 u127 127),Z455,Z455⟩,Z1781,(R u126 Z2768 126),Z4484⟩,⟨⟨(R Z747 u16 16),(R (R Z6947 u24 24) u88 88),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2026,(R u126 (R Z3209 u94 94) 126),(R Z4997 u112 112)⟩,⟨⟨Z1102,(R (R Z7574 u24 24) u88 88),Z1102,Z1102⟩,(R u107 Z2236 107),Z3677,(R (R Z5178 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5459 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u60 (R u28 Z1428 28) 60),(R u49 Z2530 49),(R Z4160 u78 78)⟩,⟨⟨Z501,(R (R Z5846 u112 112) u127 127),Z501,Z501⟩,Z1859,(R (R (R Z2838 u87 87) u120 120) u127 127),Z4624⟩,⟨⟨Z920,(R (R Z7095 u24 24) u88 88),Z920,Z920⟩,(R u8 Z2058 8),Z3395,(R Z5046 u127 127)⟩,⟨⟨(R (R Z1147 u88 88) u94 94),(R (R (R Z7658 u24 24) u88 88) u94 94),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R u107 Z2270 107),Z3756,Z5235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5284 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1287,(R (R Z7774 u94 94) u95 95),Z1287,Z1287⟩,(R u109 Z2325 109),Z3831⟩,⟨⟨(R Z298 u78 78),Z5601,(R Z298 u78 78),(R Z298 u78 78)⟩,Z1527,Z2628,Z4232⟩,⟨⟨(R u107 Z557 107),(R (R Z6404 u24 24) u88 88),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1943,(R u126 Z2989 126),Z4922⟩,⟨⟨(R u28 Z991 28),(R (R Z7257 u94 94) u95 95),(R u28 Z991 28),(R u28 Z991 28)⟩,(R u109 (R u107 Z2141 107) 109),Z3498,(R (R Z5087 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5341,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 Z1321 28),(R u45 (R u43 Z2394 43) 45),Z4056⟩,⟨⟨(R Z352 u87 87),(R Z5658 u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2713 113),(R Z4368 u127 127)⟩,⟨⟨(R u109 Z659 109),(R (R Z6572 u94 94) u95 95),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1989,(R u45 Z3119 45),Z4958⟩,⟨⟨(R u23 Z1044 23),(R Z7459 u94 94),(R u23 Z1044 23),(R u23 Z1044 23)⟩,(R u43 Z2222 43),Z3635,(R (R Z5133 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5431,(R u8 Z159 8),(R u8 Z159 8)⟩,Z1386,(R u113 Z2512 113),Z4100⟩,⟨⟨Z466,Z5732,Z466,Z466⟩,(R u43 Z1792 43),(R u126 Z2780 126),Z4492⟩,⟨⟨(R Z776 u95 95),(R (R (R Z6973 u24 24) u88 88) u94 94),(R Z776 u95 95),(R Z776 u95 95)⟩,Z2046,(R Z3236 u64 64),Z5005⟩,⟨⟨Z1112,Z7584,Z1112,Z1112⟩,(R u107 Z2240 107),Z3688,Z5196⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5476 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1466,(R u113 Z2552 113),Z4189⟩,⟨⟨(R Z508 u78 78),(R Z6000 u95 95),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1880,(R u56 Z2852 56),(R Z4656 u112 112)⟩,⟨⟨Z924,(R (R Z7115 u24 24) u88 88),Z924,Z924⟩,(R u8 Z2062 8),Z3432,(R Z5060 u78 78)⟩,⟨⟨(R u23 Z1163 23),(R (R (R Z7664 u24 24) u88 88) u95 95),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u45 Z2300 45),Z3761,(R Z5246 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5292,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1302,Z7818,Z1302,Z1302⟩,Z2329,Z3863⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z5617,(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,(R u23 Z1583 23),(R u60 (R u56 Z2646 56) 60),(R Z4251 u127 127)⟩,⟨⟨(R u28 Z579 28),(R (R (R Z6462 u24 24) u88 88) u95 95),(R u28 Z579 28),(R u28 Z579 28)⟩,Z1965,(R u60 (R u43 Z3005 43) 60),(R Z4932 u112 112)⟩,⟨⟨(R u28 Z1004 28),(R (R Z7411 u24 24) u88 88),(R u28 Z1004 28),(R u28 Z1004 28)⟩,Z2177,Z3553,(R Z5093 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5357,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1341,(R Z2456 u64 64),Z4069⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z5681,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,Z1742,(R u113 Z2720 113),Z4425⟩,⟨⟨Z688,(R (R Z6806 u24 24) u88 88),Z688,Z688⟩,Z1993,(R u126 (R u109 Z3141 109) 126),Z4979⟩,⟨⟨(R Z1089 u87 87),(R (R Z7509 u24 24) u88 88),(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u107 Z2226 107),Z3649,(R Z5141 u78 78)⟩⟩,⟨⟨⟨Z176,(R Z5442 u127 127),Z176,Z176⟩,(R (R Z1409 u92 92) u95 95),(R u113 Z2516 113),(R Z4121 u78 78)⟩,⟨⟨Z476,(R (R Z5746 u112 112) u127 127),Z476,Z476⟩,(R u107 Z1818 107),(R u56 Z2792 56),Z4529⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6977 u24 24) u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2050,Z3327,(R Z5024 u112 112)⟩,⟨⟨Z1127,(R (R (R Z7634 u24 24) u88 88) u94 94),Z1127,Z1127⟩,(R u60 (R u43 Z2245 43) 60),Z3712,(R Z5203 u112 112)⟩⟩,⟨⟨⟨Z247,(R Z5487 u127 127),Z247,Z247⟩,Z1477,(R u113 Z2557 113),Z4201⟩,⟨⟨(R u43 Z516 43),(R (R Z6124 u24 24) u88 88),(R u43 Z516 43),(R u43 Z516 43)⟩,Z1887,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z4706 u112 112) u127 127)⟩,⟨⟨Z931,Z7191,Z931,Z931⟩,(R u56 Z2066 56),Z3452,(R Z5065 u78 78)⟩,⟨⟨(R u23 Z1168 23),(R (R Z7676 u24 24) u88 88),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u45 Z2311 45),Z3765,Z5251⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18465 ok18465)
