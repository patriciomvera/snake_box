import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s31557 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 130854635749518) (lf 8855355984270085161004) (lf 130854635749518) (lf 130854635749518)) (node (lf 990906280989769924) (lf 1153029265873731592) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9224444023324234301610) (lf 140750105313316) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301854223) (lf 1144021519279570988) (lf 5301854223) (lf 5301854223)) (node (lf 9076626847213796245654) (lf 9371954901322555981888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728659) (lf 855785088431357964) (lf 1728659) (lf 1728659)) (node (lf 1153054011731837160) (lf 1153055656971763762) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10551960965571011592206) (lf 116559775957036) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691405471) (lf 116009618112550) (lf 106115691405471) (lf 106115691405471)) (node (lf 1827019) (lf 936830091722522644) (lf 1827019) (lf 1827019)) (lf 1144052310303654074)) (node (node (lf 101716168335497) (lf 8264898036627138740254) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893181639) (lf 639585914816921608) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 1044932980823097394) (lf 7315726437) (lf 7315726437)) (lf 3211569))) (node (node (node (lf 7158066364012550996100) (lf 10603487262) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837769598262853778) (lf 954863184882860086) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131405666967695) (lf 855761998686830604) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057627309) (lf 140753863868452) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5435924489) (lf 918841539252813888) (lf 5435924489) (lf 5435924489)) (node (lf 94905178124558541550665754) (lf 927853681746493516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974937) (lf 140751447654412) (lf 974937) (lf 974937)) (node (lf 16443662549) (lf 8560172059089269456956) (lf 16443662549) (lf 16443662549))) (node (node (lf 8191210140077751713934) (lf 109963645616186) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551833759) (lf 116011093688356) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305045) (lf 6936804515414115024916) (lf 15101305045) (lf 15101305045)) (lf 141304358985919)) (node (node (lf 15772000427) (lf 7527136360068471586846) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 666607514057605128) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1098981673909780540) (lf 1892455) (lf 1892455)) (lf 3227973))) (node (node (node (lf 2617368583) (lf 13423370312) (lf 2617368583) (lf 2617368583)) (node (lf 4094107669) (lf 8265060181606887161914) (lf 4094107669) (lf 4094107669)) (node (lf 62128917192783) (lf 104464342564876) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058063) (lf 1153052357631524902) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3691241495) (lf 139651063988348) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150620029082) (lf 122604673597448) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728663) (lf 140747018108942) (lf 1728663) (lf 1728663)) (node (lf 16577896681) (lf 1153055657777070142) (lf 16577896681) (lf 16577896681))) (node (node (lf 10847144912192706764834) (lf 112163608428616) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 869299194305118368) (lf 950362886877184042) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1585320401457348696) (lf 1153035863748902932) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304358904001)) (node (node (lf 59926403964941) (lf 1008893186271871006) (lf 59926403964941) (lf 59926403964941)) (node (lf 7969930299079227113608) (lf 846751500763168776) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960349040712) (lf 828753594659684388) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473749))) (node (node (node (lf 92368171745412) (lf 878304192522305566) (lf 92368171745412) (lf 92368171745412)) (node (lf 93696104730989123407855638) (lf 900825486912454720) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085573321) (lf 134148203511820) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211049) (lf 7674674294856513683506) (lf 7584211049) (lf 7584211049))) (node (node (lf 12550627475) (lf 102265856147496) (lf 12550627475) (lf 12550627475)) (node (lf 12685107373) (lf 122607894986764) (lf 12685107373) (lf 12685107373)) (node (lf 1843417) (lf 1153055654555844622) (lf 1843417) (lf 1843417)) (node (lf 1153056760913526968) (lf 1153052362329145452) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 57727112241189) (lf 13825441870) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713432342661) (lf 1062972119954849848) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 129753110380580) (lf 1925349) (lf 1925349)) (lf 3440927)) (node (node (lf 129754989961386) (lf 7527172394363048755240) (lf 129754989961386) (lf 129754989961386)) (node (lf 59928820162629) (lf 9002812823478508863496) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789159081) (lf 936846584397053988) (lf 132506789159081) (lf 132506789159081)) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 7583834157) (lf 7084387493895012302902) (lf 7583834157) (lf 7583834157)) (node (lf 1062970472298815684) (lf 9002947931467330224136) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68727060930605) (lf 936856480001851428) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671480967) (lf 100066497888310) (lf 10671480967) (lf 10671480967)) (node (lf 4362543159) (lf 7600977402648716738632) (lf 4362543159) (lf 4362543159)) (node (lf 102762089264516544363790356) (lf 1098979471933243404) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153054011597586640) (lf 1153024871048380472) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 86441664369572064459407374) (lf 139649520484396) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200686117047) (lf 122608164274236) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056403) (lf 140747420762132) (lf 2056403) (lf 2056403)) (lf 14020088513050675216444)) (node (node (lf 101166412513416) (lf 6715389548831227346974) (lf 101166412513416) (lf 101166412513416)) (node (lf 13893165191) (lf 846751500762972168) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 846777895753318456) (lf 7315693637) (lf 7315693637)) (lf 3359031))) (node (node (node (lf 4630585349) (lf 11275624488) (lf 4630585349) (lf 4630585349)) (node (lf 8929061901273685835922) (lf 7600923351756606799930) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191291231262545068174) (lf 140747017928716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855504637150434525356) (lf 7674674288259443916838) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10134659219) (lf 1080969474624847936) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 9371954907919625748556) (lf 103916399648939) (lf 103916399648939)) (node (lf 778263) (lf 140753863868428) (lf 778263) (lf 778263)) (node (lf 8523800679) (lf 1153035866433257532) (lf 8523800679) (lf 8523800679))) (node (node (lf 123158188531870) (lf 123157785346106) (lf 123158188531870) (lf 123158188531870)) (node (lf 4362592317) (lf 122609505796132) (lf 4362592317) (lf 4362592317)) (node (lf 1810645) (lf 1153022669609173012) (lf 1810645) (lf 1810645)) (lf 140204578889919)) (node (node (lf 15771984011) (lf 8855301933377975222302) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614601) (lf 1153002877594271752) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 1062963872007028816) (lf 16040927463) (lf 16040927463)) (lf 3424585))) (node (node (node (lf 11208302727) (lf 15033720928) (lf 11208302727) (lf 11208302727)) (node (lf 7852204053) (lf 8855364999165921312826) (lf 7852204053) (lf 7852204053)) (node (lf 62127843418185) (lf 130852622024716) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 9002839863767970807850) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282224791) (lf 102265185058846) (lf 12282224791) (lf 12282224791)) (node (lf 1548349) (lf 950362884595482632) (lf 1548349) (lf 1548349)) (node (lf 2023623) (lf 7674674275065304383502) (lf 2023623) (lf 2023623)) (node (lf 16577798329) (lf 8707908152260916215888) (lf 16577798329) (lf 16577798329))) (node (node (lf 11342766215) (lf 131954818023496) (lf 11342766215) (lf 11342766215)) (node (lf 1153027620096901280) (lf 950360688390766642) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 123709622460577) (lf 1153051256911921172) (lf 123709622460577) (lf 123709622460577)) (lf 1157564758318907584)) (node (node (lf 4094009357) (lf 8264961092519480180776) (lf 4094009357) (lf 4094009357)) (node (lf 8560262142083443753096) (lf 1071931485487136776) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960214593576) (lf 1098969576328445988) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3391835))) (node (node (node (lf 109962438189188) (lf 1080971123556745246) (lf 109962438189188) (lf 109962438189188)) (node (lf 135802102669491) (lf 918839885421969472) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178579145) (lf 828755793682972684) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584161873) (lf 7010609522600271380530) (lf 7584161873) (lf 7584161873))) (node (node (lf 12684845205) (lf 113260972589096) (lf 12684845205) (lf 12684845205)) (node (lf 35738356244535) (lf 17181597708) (lf 35738356244535) (lf 35738356244535)) (node (lf 761883) (lf 846764700808478740) (lf 761883) (lf 761883)) (lf 1153055660596461752)) (node (node (lf 31338833174537) (lf 14228095060) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377247941) (lf 140751649865788) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 801732003874881574) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 16040419495) (lf 8265069178910537269288) (lf 16040419495) (lf 16040419495)) (node (lf 100344827939109294114947140) (lf 8560117987306438590472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8255283307) (lf 846777889042399268) (lf 8255283307) (lf 8255283307)) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 925737) (lf 7379562420672666271798) (lf 925737) (lf 925737)) (node (lf 100949364644900102929465358) (lf 1153052355618258952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016382146554406048989228) (lf 1071971067906097188) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 927828394254614662) (lf 918841538850160698) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12416639145) (lf 8265069196502723313736) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206549) (lf 1062952873400696844) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 1153035866164822072) (lf 16443662515) (lf 16443662515))) (node (node (lf 105014166282391) (lf 112162400469046) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819325111) (lf 122606686879780) (lf 12819325111) (lf 12819325111)) (node (lf 2056347) (lf 7674611227969055965204) (lf 2056347) (lf 2056347)) (lf 2089087)) (node (node (lf 1044936279962468488) (lf 8264961087021922041886) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874309) (lf 140746615259144) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 1044936279357980728) (lf 6778560549) (lf 6778560549)) (lf 3391803))) (node (node (node (lf 2483200005) (lf 12215148598) (lf 2483200005) (lf 2483200005)) (node (lf 7852204083) (lf 864793391358541882) (lf 7852204083) (lf 7852204083)) (node (lf 1712209) (lf 936830091722391564) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 8560136018197622521894) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 1080976073842098252) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393259) (lf 1008919574550937678) (lf 138001394393259) (lf 138001394393259)) (node (lf 103367511432038938879508502) (lf 87970459975694) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023655) (lf 1153051259596275772) (lf 2023655) (lf 2023655))) (node (node (lf 1368227) (lf 109964048269376) (lf 1368227) (lf 1368227)) (node (lf 106115691421881) (lf 129757338239012) (lf 106115691421881) (lf 106115691421881)) (node (lf 1040479) (lf 9002857866071852417044) (lf 1040479) (lf 1040479)) (lf 9445881521099733975230)) (node (node (lf 4094009387) (lf 8265042151815214858270) (lf 4094009387) (lf 4094009387)) (node (lf 114912455598217) (lf 846764700003172360) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 1071984265401319528) (lf 16577847527) (lf 16577847527)) (lf 3490125))) (node (node (node (lf 13355835527) (lf 1335420) (lf 13355835527) (lf 13355835527)) (node (lf 7852040213) (lf 1008908579434659898) (lf 7852040213) (lf 7852040213)) (node (lf 7583965261) (lf 93461307228172) (lf 7583965261) (lf 7583965261)) (node (lf 17114718439) (lf 1153025969620500522) (lf 17114718439) (lf 17114718439))) (node (node (lf 3959676955) (lf 113260301500446) (lf 3959676955) (lf 3959676955)) (node (lf 8389107771) (lf 116008409006092) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 1153025967741452302) (lf 1777753) (lf 1777753)) (node (lf 16443580633) (lf 8781713142954398154832) (lf 16443580633) (lf 16443580633))) (node (node (lf 15503646887) (lf 116561923440716) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 1062972119552196658) (lf 1663171) (lf 1663171)) (node (lf 8302034753247350751392) (lf 93469226123300) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178765)) (node (node (lf 59927477723173) (lf 837761897989619752) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772262603) (lf 7674593206973476683784) (lf 15772262603) (lf 15772262603)) (node (lf 128108608430249) (lf 846770192460890148) (lf 128108608430249) (lf 128108608430249)) (lf 3440993))) (node (node (node (lf 11476787339) (lf 1144006675268616232) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 927847084676726848) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080978823360118984) (lf 1098971775351734284) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107217) (lf 9002866889763781591090) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14832607381) (lf 11275305000) (lf 14832607381) (lf 14832607381)) (node (lf 69823350956087) (lf 116008409137172) (lf 69823350956087) (lf 69823350956087)) (node (lf 614427) (lf 140748226986004) (lf 614427) (lf 614427)) (lf 8389615723)) (node (node (lf 7046766629) (lf 139653010145376) (lf 7046766629) (lf 7046766629)) (node (lf 7822338331541218279556) (lf 140752455237700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 846770199171924010) (lf 1990891) (lf 1990891)) (lf 3326245)) (node (node (lf 12819161231) (lf 6863008545114027376684) (lf 12819161231) (lf 12819161231)) (node (lf 100344827939109294114897932) (lf 7674692286165279014920) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 1071957873766367268) (lf 16846266603) (lf 16846266603)) (lf 3342701)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 3959873587) (lf 8265006136212335362102) (lf 3959873587) (lf 3959873587)) (node (lf 131405666967755) (lf 765690004797243404) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873069) (lf 140753058463780) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 122889) (lf 107214866972730) (lf 122889) (lf 122889)) (node (lf 34638710399027) (lf 8855446071655795523656) (lf 34638710399027) (lf 34638710399027)) (node (lf 9003002018649834406036) (lf 140750239547404) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 7674701321951836094524) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191075032088930599054) (lf 131953610063926) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 116010422517796) (lf 17114325179) (lf 17114325179)) (node (lf 8389402717) (lf 7674647256766074994708) (lf 8389402717) (lf 8389402717)) (lf 14093884494345342271550)) (node (node (lf 10994736881380184383522) (lf 8264979101420431556638) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 99135164195684672269221896) (lf 6936615357632695353352) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 882808891795603516) (lf 16443613413) (lf 16443613413)) (lf 3408193))) (node (node (node (lf 13221568645) (lf 13087752250) (lf 13221568645) (lf 13221568645)) (node (lf 3422855189) (lf 8265042167208377647162) (lf 3422855189) (lf 3422855189)) (node (lf 5436465229) (lf 93469226123276) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735787) (lf 9002947947960004640806) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295408787) (lf 1144030864524427348) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 9372026969911710318676) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023641) (lf 801718802353258510) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 1153035866567475262) (lf 17114783975) (lf 17114783975))) (node (node (lf 3020201989) (lf 123158187999296) (lf 3020201989) (lf 3020201989)) (node (lf 106115557171361) (lf 17181696036) (lf 106115557171361) (lf 106115557171361)) (node (lf 2089183) (lf 1153025968144105492) (lf 2089183) (lf 2089183)) (lf 17249067249)) (node (node (lf 24741897609229) (lf 8265069173412979130398) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668971721) (lf 1098966279136378888) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 1099008062188847212) (lf 15503777959) (lf 15503777959)) (lf 3539279))) (node (node (node (lf 1122313) (lf 878296495940796446) (lf 1122313) (lf 1122313)) (node (lf 34638307680295) (lf 7527172407557188288576) (lf 34638307680295) (lf 34638307680295)) (node (lf 7584096337) (lf 107756703219724) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 1153035865225297962) (lf 1974385) (lf 1974385))) (node (node (lf 1532059) (lf 10604216350) (lf 1532059) (lf 1532059)) (node (lf 68723839311917) (lf 14160265228) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101272277) (lf 1153035863346249742) (lf 15101272277) (lf 15101272277)) (node (lf 17248886969) (lf 8781713156148537688168) (lf 17248886969) (lf 17248886969))) (node (node (lf 1384489) (lf 139651667968076) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 140752455090226) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 104464342564900) (lf 876645) (lf 876645)) (lf 3326221)) (node (node (lf 12617883818) (lf 8265006128515753967656) (lf 12617883818) (lf 12617883818)) (node (lf 8634004080183119200394) (lf 7674611221371986198536) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241449) (lf 140748897206308) (lf 15638241449) (lf 15638241449)) (lf 3539297))) (node (node (node (lf 909820593553129611) (lf 927848737165393964) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 135802505322675) (lf 954868682440998976) (lf 135802505322675) (lf 135802505322675)) (node (lf 696403) (lf 1062947375842476044) (lf 696403) (lf 696403)) (node (lf 132507057856721) (lf 1153035865762168882) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120958896832666) (lf 105564659515436) (lf 120958896832666) (lf 120958896832666)) (node (lf 69823216705567) (lf 1004417076045676564) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810643) (lf 828743699055018004) (lf 1810643) (lf 1810643)) (lf 17114816747)) (node (node (lf 3825541129) (lf 6715371534432717832222) (lf 3825541129) (lf 3825541129)) (node (lf 1630279) (lf 140753327775852) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 846774597218435122) (lf 1990819) (lf 1990819)) (lf 3326247)) (node (node (lf 104465014505614) (lf 7600959372857044434988) (lf 104465014505614) (lf 104465014505614)) (node (lf 130306155323589) (lf 7674701293364533772296) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 936852081955274788) (lf 16040943819) (lf 16040943819)) (lf 3441009))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 4362444841) (lf 8265069181109560524844) (lf 4362444841) (lf 4362444841)) (node (lf 1062963875027697860) (lf 8560226073697495678984) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941613) (lf 936853181466918948) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 837769597188259894) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651826838) (lf 1080969472007602240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 936849882931986444) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587536) (lf 7674692312553558081592) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551960982613777399830) (lf 123156845821996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117051) (lf 116009886548010) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056415) (lf 1044916484390027284) (lf 2056415) (lf 2056415)) (lf 68727329366077)) (node (node (lf 128105521160359) (lf 8855193846986918133790) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503794375) (lf 87970057125896) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 1062947379332612146) (lf 7852597349) (lf 7852597349)) (lf 3326257))) (node (node (node (lf 1089541) (lf 10940039198) (lf 1089541) (lf 1089541)) (node (lf 1089973376620322978) (lf 9371954895824997842998) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131405532717199) (lf 936826793187459084) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307497500845) (lf 1153014974235623462) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 663565) (lf 927847087293972544) (lf 663565) (lf 663565)) (node (lf 94905178124558541550600218) (lf 9371873843126332932172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 729111) (lf 1099008059235991564) (lf 729111) (lf 729111)) (node (lf 16443547861) (lf 1153029269363392572) (lf 16443547861) (lf 16443547861))) (node (node (lf 12953329823) (lf 112162668904506) (lf 12953329823) (lf 12953329823)) (node (lf 17114325151) (lf 122608163455012) (lf 17114325151) (lf 17114325151)) (node (lf 15101305037) (lf 7674674278363839266836) (lf 15101305037) (lf 15101305037)) (lf 141304358953199)) (node (node (lf 129204227498123) (lf 7600923336363444011038) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595147973) (lf 6567707497755597504520) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 140750106132540) (lf 7449944167) (lf 7449944167)) (lf 3293509))) (node (node (node (lf 2617434119) (lf 13691805772) (lf 2617434119) (lf 2617434119)) (node (lf 7852236857) (lf 918836586887086138) (lf 7852236857) (lf 7852236857)) (node (lf 6510223439) (lf 114359947362316) (lf 6510223439) (lf 6510223439)) (node (lf 16175194343) (lf 6789203553321033809962) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671546515) (lf 92369580261406) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150619963546) (lf 1004393985495842824) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827015) (lf 7674611224670521081870) (lf 1827015) (lf 1827015)) (node (lf 16577896633) (lf 9002947964452679057476) (lf 16577896633) (lf 16577896633))) (node (node (lf 10847144904496058220550) (lf 113263120072776) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1153027620231151800) (lf 1098994318964588586) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348688) (lf 8781695095570539806740) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 17248952545)) (node (node (lf 4094009381) (lf 9371954882630858309662) (lf 4094009381) (lf 4094009381)) (node (lf 8560226109437932765320) (lf 882780298319003656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040680) (lf 936839987327189028) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490133))) (node (node (node (lf 109960357789828) (lf 878307491057238046) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015777091763) (lf 7600977398250670227520) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178595529) (lf 17180164108) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211025) (lf 8707691962986127622194) (lf 7584211025) (lf 7584211025))) (node (node (lf 12550627467) (lf 105564391079976) (lf 12550627467) (lf 12550627467)) (node (lf 12953559213) (lf 116011093688332) (lf 12953559213) (lf 12953559213)) (node (lf 1777865) (lf 87970862628884) (lf 1777865) (lf 1777865)) (node (lf 1153056760913395896) (lf 1153055660998295662) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 3825541159) (lf 139651802185806) (lf 3825541159) (lf 3825541159)) (node (lf 125908377215173) (lf 1098994319904112696) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 130852622024740) (lf 1990885) (lf 1990885)) (lf 3473695)) (node (node (lf 15839232173) (lf 8265042157312772997160) (lf 15839232173) (lf 15839232173)) (node (lf 44535388872717) (lf 1153019370268934152) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638012073) (lf 1062947375842476068) (lf 15638012073) (lf 15638012073)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 925741) (lf 7822257256844736544822) (lf 925741) (lf 925741)) (node (lf 1695823) (lf 1153035862943596552) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 140750642249764) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124955783) (lf 1144021519950659638) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825655849) (lf 8265060189303468556360) (lf 3825655849) (lf 3825655849)) (node (lf 102762974726248130400632852) (lf 855787287454646284) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 7674701319752812838968) (lf 1990771) (lf 1990771))) (node (node (lf 88521357615247) (lf 102266795671606) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575583) (lf 17181179987) (lf 12953575583) (lf 12953575583)) (node (lf 1728667) (lf 6789149498030877360148) (lf 1728667) (lf 1728667)) (lf 14020088513050138345532)) (node (node (lf 127555698237606) (lf 6863008537417445982238) (lf 127555698237606) (lf 127555698237606)) (node (lf 15503777927) (lf 855758700151930888) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 855785095008075832) (lf 7315693605) (lf 7315693605)) (lf 3408183))) (node (node (node (lf 1409392645) (lf 13087604776) (lf 1409392645) (lf 1409392645)) (node (lf 4094107699) (lf 7822284280641524072506) (lf 4094107699) (lf 4094107699)) (node (lf 8781650092566125297806) (lf 81366276538380) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218401956012) (lf 8560118003799113007142) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10403094675) (lf 1080971125838446656) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 8265096221399022469198) (lf 103916399648923) (lf 103916399648923)) (node (lf 974919) (lf 666610812592488462) (lf 974919) (lf 974919)) (node (lf 8523800631) (lf 8781695117560772362300) (lf 8523800631) (lf 8523800631))) (node (node (lf 303139) (lf 131953878499386) (lf 303139) (lf 303139)) (node (lf 4362592313) (lf 127557509644324) (lf 4362592313) (lf 4362592313)) (node (lf 1810637) (lf 7010609506107596963860) (lf 1810637) (lf 1810637)) (lf 140204578824383)) (node (node (lf 8633913990596238000266) (lf 864777998195752990) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147913) (lf 87970057322504) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 1098992669026058320) (lf 16577798375) (lf 16577798375)) (lf 3457353))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (node (lf 4093943829) (lf 927843786141843514) (lf 4093943829) (lf 4093943829)) (node (lf 5436448841) (lf 134151156957196) (lf 5436448841) (lf 5436448841)) (node (lf 140203773485263) (lf 7674692304856976687146) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282159239) (lf 105563719991326) (lf 12282159239) (lf 12282159239)) (node (lf 4362575931) (lf 950373879711924232) (lf 4362575931) (lf 4362575931)) (node (lf 1630359) (lf 7674692289463813898254) (lf 1630359) (lf 1630359)) (node (lf 17248985321) (lf 8781695128555888640080) (lf 17248985321) (lf 17248985321))) (node (node (lf 15503532199) (lf 13422788680) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 950362887414054962) (lf 565315) (lf 565315)) (node (lf 141302345441441) (lf 1153052356423565332) (lf 141302345441441) (lf 141302345441441)) (lf 3187075)) (node (node (lf 7315365933) (lf 819747499480105000) (lf 7315365933) (lf 7315365933)) (node (lf 1663051) (lf 1098953083654012936) (lf 1663051) (lf 1663051)) (node (lf 16175145191) (lf 140748628738084) (lf 16175145191) (lf 16175145191)) (lf 3318163))) (node (node (node (lf 1006739467) (lf 89620801880094) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091751) (lf 9371864829330008408128) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353741) (lf 846770192460890124) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992464) (lf 8707709977384637136946) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12684894357) (lf 116559507521576) (lf 12684894357) (lf 12684894357)) (node (lf 35738356244511) (lf 17181696012) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007699) (lf 855771900063236116) (lf 1007699) (lf 1007699)) (lf 2056315)) (node (node (lf 57727112241161) (lf 139652204838996) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 140752455172156) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 1098969579281874982) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 12819193999) (lf 927833890537193512) (lf 12819193999) (lf 12819193999)) (node (lf 100344237589254090412032012) (lf 8781478916191355863048) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 936849882931986468) (lf 7315742763) (lf 7315742763)) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 925761) (lf 7527136373262611120182) (lf 925761) (lf 925761)) (node (lf 100949364644900102929432590) (lf 1153055654153191432) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623630434348) (lf 1098992666072973348) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1006739465) (lf 954865386523361338) (lf 1006739465) (lf 1006739465)) (node (lf 12953526441) (lf 8855365006862502707272) (lf 12953526441) (lf 12953526441)) (node (lf 134704470204565) (lf 1098981670956531724) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846348531) (lf 1153049060304551992) (lf 16846348531) (lf 16846348531))) (node (node (lf 105014166282383) (lf 113261912113206) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911309471) (lf 116009885581348) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956932425629850) (lf 6789203541226405904404) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544902529118)) (node (node (lf 127555698237576) (lf 9371765731446508404766) (lf 127555698237576) (lf 127555698237576)) (node (lf 44535120437257) (lf 720654014831771656) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 1098979474886524984) (lf 15906709733) (lf 15906709733)) (lf 3506491))) (node (node (node (lf 4630683653) (lf 13087719478) (lf 4630683653) (lf 4630683653)) (node (lf 4094058533) (lf 9371810782835944980538) (lf 4094058533) (lf 4094058533)) (node (lf 44535523156041) (lf 1062930883167813644) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574799) (lf 1153024869840420902) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7748434236364146507923) (lf 112161125793868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276715) (lf 9371954909019137376334) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777875) (lf 846764700405825550) (lf 1777875) (lf 1777875)) (node (lf 2023607) (lf 1153052359107919932) (lf 2023607) (lf 2023607))) (node (node (lf 1400995) (lf 112163071557696) (lf 1400995) (lf 1400995)) (node (lf 106115691421857) (lf 134154579509284) (lf 106115691421857) (lf 106115691421857)) (node (lf 778271) (lf 1153024868632461332) (lf 778271) (lf 778271)) (lf 9445881521099197104318)) (node (node (lf 3020251149) (lf 8855337962174994251806) (lf 3020251149) (lf 3020251149)) (node (lf 128107668906181) (lf 855771899257929736) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 1099005863165591656) (lf 16040911047) (lf 16040911047)) (lf 3359055))) (node (node (node (lf 11208417415) (lf 1597564) (lf 11208417415) (lf 11208417415)) (node (lf 11363716799950966112276) (lf 9371954898024021098554) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 62128917192777) (lf 97859890610188) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911055) (lf 1153029268155433002) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302683) (lf 116558836432926) (lf 1302683) (lf 1302683)) (node (lf 68723570860077) (lf 122605478772748) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510288981) (lf 8781532962685419290638) (lf 6510288981) (lf 6510288981)) (node (lf 16443580601) (lf 1153051260938453072) (lf 16443580601) (lf 16443580601))) (node (node (lf 15503515783) (lf 123158993305676) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 1098994319501459506) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191840) (lf 97867272699940) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195149)) (node (node (lf 59926403915789) (lf 9371783751342576058408) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 8560036922513145774088) (lf 13758980235) (lf 13758980235)) (node (lf 16175145189) (lf 936842186350477348) (lf 16175145189) (lf 16175145189)) (lf 3473761))) (node (node (node (lf 13624270987) (lf 878301994438541356) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 9371873836529263165504) (lf 135802102669479) (lf 135802102669479)) (node (lf 1080987069898670284) (lf 140748897206284) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192074449) (lf 1153025970157371442) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 103364831690900) (lf 139649252048936) (lf 103364831690900) (lf 103364831690900)) (node (lf 69823350956063) (lf 950352989795991572) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007643) (lf 747678904554389524) (lf 1007643) (lf 1007643)) (lf 8389615675)) (node (node (lf 31338833158153) (lf 16107143280) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 1098994321514725456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 855777398426681386) (lf 1925315) (lf 1925315)) (lf 3162407)) (node (node (lf 16040583335) (lf 7600878308063751618604) (lf 16040583335) (lf 16040583335)) (node (lf 114912724082885) (lf 8560136001704948105224) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 1098979471933243428) (lf 15906726091) (lf 15906726091)) (lf 3162479)))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 102816619585683) (lf 864791192335286326) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858300559) (lf 801718802353078284) (lf 114912858300559) (lf 114912858300559)) (node (lf 130307900154029) (lf 1099008059235991588) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5435940873) (lf 1144016570873266234) (lf 5435940873) (lf 5435940873)) (node (lf 34638710399019) (lf 9372026963314640552008) (lf 34638710399019) (lf 34638710399019)) (node (lf 9003002017000365523092) (lf 140750642249740) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 9002866895261339729980) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843104918) (lf 12214829110) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551866527) (lf 122607492284452) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820749) (lf 8707664924895688933396) (lf 6241820749) (lf 6241820749)) (lf 115457101795695841518534718)) (node (node (lf 10994736873683535806474) (lf 8855274911780210950174) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135754491495030974873608) (lf 7010402333927667777544) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15906676933) (lf 936852087324147772) (lf 15906676933) (lf 15906676933)) (lf 3506497))) (node (node (node (lf 13221666949) (lf 12886237248) (lf 13221666949) (lf 13221666949)) (node (lf 7852154917) (lf 8855337977568157040698) (lf 7852154917) (lf 7852154917)) (node (lf 53331750412361) (lf 97867272699916) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090831) (lf 1153035864956862502) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295408773) (lf 1080987068958376032) (lf 14295408773) (lf 14295408773)) (node (lf 138001260109995) (lf 1144030862041382996) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777815) (lf 828740400520134670) (lf 1777815) (lf 1777815)) (node (lf 17114783927) (lf 1153049060707205182) (lf 17114783927) (lf 17114783927))) (node (node (lf 88255274378863047984037892) (lf 131954281152576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728441) (lf 1004403883113906214) (lf 141300197728441) (lf 141300197728441)) (node (lf 1826975) (lf 7674728321559367811092) (lf 1826975) (lf 1826975)) (lf 17249067233)) (node (node (lf 59926403964965) (lf 8855364983772758523934) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013001) (lf 140748226887688) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 140753327358060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375445))) (node (node (node (lf 4899282953) (lf 819744752982736926) (lf 4899282953) (lf 4899282953)) (node (lf 65425170161703) (lf 7600959383852160712768) (lf 65425170161703) (lf 65425170161703)) (node (lf 114912858317001) (lf 114354578292748) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946281) (lf 1153052357899960362) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671579283) (lf 139648580960286) (lf 10671579283) (lf 10671579283)) (node (lf 8389107757) (lf 14965571596) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 1153049057485979662) (lf 14564368585) (lf 14564368585)) (node (lf 17248755897) (lf 1153051262549065832) (lf 17248755897) (lf 17248755897))) (node (node (lf 2751782949) (lf 116562057658446) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115943859833552900) (lf 1004407182856798264) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 107762877497380) (lf 876647) (lf 876647)) (lf 3522833)) (node (node (lf 129754989961386) (lf 8855301938875533361192) (lf 129754989961386) (lf 129754989961386)) (node (lf 1679437) (lf 1153014972222357512) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 828760191729549348) (lf 128108474212521) (lf 128108474212521)) (lf 3162467))) (node (node (node (lf 5167751181) (lf 1008913530458210348) (lf 5167751181) (lf 5167751181)) (node (lf 7010591510958326464662) (lf 9371900858127027437632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1745107) (lf 1098976173398310924) (lf 1745107) (lf 1745107)) (node (lf 141303419347153) (lf 1153049059901898802) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 120958896783508) (lf 109962706092076) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823216672799) (lf 140752454844436) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810635) (lf 846758097832935444) (lf 1810635) (lf 1810635)) (lf 17114816699)) (node (node (lf 7046897705) (lf 6862945487022662680606) (lf 7046897705) (lf 7046897705)) (node (lf 5302198343) (lf 140753462091886) (lf 5302198343) (lf 5302198343)) (node (lf 1597603) (lf 855781796473192498) (lf 1597603) (lf 1597603)) (lf 3162411)) (node (node (lf 130854635782310) (lf 8265042159511796252716) (lf 130854635782310) (lf 130854635782310)) (node (lf 130306960662733) (lf 8560145008904202862600) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943787) (lf 1044938474622779428) (lf 16040943787) (lf 16040943787)) (lf 3482023))))) (node (node (node (node (node (lf 548875) (lf 3375485) (lf 548875) (lf 548875)) (node (lf 368681) (lf 8855446056262632734764) (lf 368681) (lf 368681)) (node (lf 1062970472298815690) (lf 8707800026287440527368) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727060930661) (lf 1098982770468175908) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 113810124955787) (lf 878304194132918326) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653868811560468630) (lf 9372026958916594040896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 1044936275599491084) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837136) (lf 8707709980683172020280) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10551960982613777399822) (lf 131952938975276) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 122607493185586) (lf 12953575607) (lf 12953575607)) (node (lf 1826971) (lf 1062930883167944724) (lf 1826971) (lf 1826971)) (lf 14020088513050675347548)) (node (node (lf 128104447402121) (lf 756691607138664478) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490512007) (lf 765686706262343688) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 1098976176351641650) (lf 7047258181) (lf 7047258181)) (lf 3424565))) (node (node (node (lf 872488965) (lf 10603749406) (lf 872488965) (lf 872488965)) (node (lf 1089971177395601554) (lf 7379562422871689527354) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405532684431) (lf 1062927584632881164) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218402152652) (lf 6789203551122010554406) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 663561) (lf 1008911880586788928) (lf 663561) (lf 663561)) (node (lf 105016045559987) (lf 8855446073854818779212) (lf 105016045559987) (lf 105016045559987)) (node (lf 680007) (lf 140753326931980) (lf 680007) (lf 680007)) (node (lf 134706416615636) (lf 8560226102284798001212) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 15100813471) (lf 113262180548666) (lf 15100813471) (lf 15100813471)) (node (lf 9371810785588751548574) (lf 122608297689124) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1843421) (lf 8707691946493453205524) (lf 1843421) (lf 1843421)) (lf 141304358953151)) (node (node (lf 12550758539) (lf 7822284265248361283614) (lf 12550758539) (lf 12550758539)) (node (lf 110514274869385) (lf 7674512142180183867400) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 1098982773421408318) (lf 7047274535) (lf 7047274535)) (lf 3342661))) (node (node (node (lf 9597689991) (lf 13826023502) (lf 9597689991) (lf 9597689991)) (node (lf 3825508373) (lf 9371864826031473524794) (lf 3825508373) (lf 3825508373)) (node (lf 7583965263) (lf 127554087092236) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735759) (lf 9002812842170206535722) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282159251) (lf 94568603549726) (lf 12282159251) (lf 12282159251)) (node (lf 9224218816401005428890) (lf 950360685572194312) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2023647) (lf 6789203537927871021070) (lf 2023647) (lf 2023647)) (node (lf 17249001705) (lf 1153035866970128452) (lf 17249001705) (lf 17249001705))) (node (node (lf 88859811120682653817520134) (lf 116561655005256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231151776) (lf 140751649718314) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1585320401457315920) (lf 1153049057888632852) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 17248952513)) (node (node (lf 3020201997) (lf 9372026940224896368670) (lf 3020201997) (lf 3020201997)) (node (lf 8560262138234951729288) (lf 936823494652755976) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 1044926379994693668) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424599))) (node (node (node (lf 900812293645844612) (lf 918841536971112478) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101717107957927) (lf 8265060184905422045248) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353743) (lf 140748628738060) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194665) (lf 9002839868166017318962) (lf 7584194665) (lf 7584194665))) (node (node (lf 10805797013) (lf 109962437656616) (lf 10805797013) (lf 10805797013)) (node (lf 105565801365676) (lf 122608163454988) (lf 105565801365676) (lf 105565801365676)) (node (lf 761931) (lf 801728704534691860) (lf 761931) (lf 761931)) (lf 1108019664322756792)) (node (node (lf 2751782921) (lf 123159530176596) (lf 2751782921) (lf 2751782921)) (node (lf 117111478853765) (lf 140752455139384) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 134151156957220) (lf 1876163) (lf 1876163)) (lf 3490079)) (node (node (lf 12819194023) (lf 8265060171711282511912) (lf 12819194023) (lf 12819194023)) (node (lf 59928820162573) (lf 7010591485112017682440) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855486620552901755048) (lf 1098976173398310948) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3228009)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 532521) (lf 8264979114614571089974) (lf 532521) (lf 532521)) (node (lf 100949364644900102929465414) (lf 1153049057083326472) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792429645) (lf 1044949469739221028) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13892706439) (lf 878307492936286266) (lf 13892706439) (lf 13892706439)) (node (lf 4362543145) (lf 8855355999663247949896) (lf 4362543145) (lf 4362543145)) (node (lf 119311307415701) (lf 936852081955274764) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 8781587028970692018232) (lf 16577896691) (lf 16577896691))) (node (node (lf 105014166282395) (lf 105565330604086) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114341567) (lf 17181597856) (lf 17114341567) (lf 17114341567)) (node (lf 2056395) (lf 7674593213570546450452) (lf 2056395) (lf 2056395)) (lf 114852565098911132447113276)) (node (node (lf 127554691580040) (lf 7084369466302363254814) (lf 127554691580040) (lf 127554691580040)) (node (lf 8486430125394151096454) (lf 882780298318807048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 882806692772347960) (lf 7852564549) (lf 7852564549)) (lf 3424567))) (node (node (node (lf 2483134469) (lf 11544059948) (lf 2483134469) (lf 2483134469)) (node (lf 3825623077) (lf 8265006138411358617658) (lf 3825623077) (lf 3825623077)) (node (lf 8781650092566125265038) (lf 765693303332175884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1067481769849749676) (lf 8781478932684030279718) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013707411) (lf 107215269625920) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393267) (lf 8855392031758801862734) (lf 138001394393267) (lf 138001394393267)) (node (lf 581655) (lf 6789068429939049660430) (lf 581655) (lf 581655)) (node (lf 2023667) (lf 1153049060572987452) (lf 2023667) (lf 2023667))) (node (node (lf 319523) (lf 12483264570) (lf 319523) (lf 319523)) (node (lf 4362575929) (lf 127558314950692) (lf 4362575929) (lf 4362575929)) (node (lf 794719) (lf 7674692292762348781588) (lf 794719) (lf 794719)) (lf 140204310388927)) (node (node (lf 1417261) (lf 9371810767442782191646) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 747685508200841224) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 140751448309840) (lf 15638257863) (lf 15638257863)) (lf 3391821))) (node (node (node (lf 10134610055) (lf 16107462768) (lf 10134610055) (lf 10134610055)) (node (lf 7852236837) (lf 954865383906115642) (lf 7852236837) (lf 7852236837)) (node (lf 62128917192781) (lf 17181179916) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718443) (lf 8707709972986590625834) (lf 17114718443) (lf 17114718443))) (node (node (lf 819742003734659206) (lf 109961766567966) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 68723839311931) (lf 1004417075240370184) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023575) (lf 1153024868229808142) (lf 2023575) (lf 2023575)) (node (lf 17248985305) (lf 9003056057440805912656) (lf 17248985305) (lf 17248985305))) (node (node (lf 100616656707719) (lf 139651399532616) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 1004407182454145074) (lf 1614019) (lf 1614019)) (node (lf 141302345375905) (lf 1153055654958497812) (lf 141302345375905) (lf 141302345375905)) (lf 3252619)) (node (node (lf 7315234829) (lf 7084387486198430908456) (lf 7315234829) (lf 7315234829)) (node (lf 5302231115) (lf 140746615455752) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 801734195516096548) (lf 15638257865) (lf 15638257865)) (lf 3375457))) (node (node (node (lf 2885787659) (lf 107212987924510) (lf 2885787659) (lf 2885787659)) (node (lf 105015777091735) (lf 8265069192104676802624) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353737) (lf 936842186350477324) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 9002857882564526833714) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14832378005) (lf 123156577386536) (lf 14832378005) (lf 14832378005)) (node (lf 69823350956091) (lf 1071972719321268238) (lf 69823350956091) (lf 69823350956091)) (node (lf 679963) (lf 936836693356052500) (lf 679963) (lf 679963)) (lf 8523849851)) (node (node (lf 3825541157) (lf 131956428636256) (lf 3825541157) (lf 3825541157)) (node (lf 125907840311429) (lf 140751649882174) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892547) (lf 140748629737510) (lf 1892547) (lf 1892547)) (lf 3227941)) (node (node (lf 16040583339) (lf 8855446054063609479208) (lf 16040583339) (lf 16040583339)) (node (lf 100344827885064449117683724) (lf 1153022668803866632) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960491) (lf 1044936275599491108) (lf 7449960491) (lf 7449960491)) (lf 3244397)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 1369155863667114024) (lf 7600923349557583544374) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 100949364644899552838074382) (lf 666610811518697484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623227781164) (lf 140751447654436) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 122893) (lf 1008913531397734458) (lf 122893) (lf 122893)) (node (lf 105565532897448) (lf 8265096218100487585864) (lf 105565532897448) (lf 105565532897448)) (node (lf 9003002018649834406084) (lf 140750105313292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 9003074058645175894072) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421577519247) (lf 116560447045686) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551866551) (lf 122606955348004) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321749) (lf 6936777493816350752788) (lf 6510321749) (lf 6510321749)) (lf 14093884496544902398014)) (node (node (lf 1400875) (lf 7084387480700872769566) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 6272532570977943535624) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 140749837697080) (lf 16443580645) (lf 16443580645)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 12482723875) (lf 4630814725) (lf 4630814725)) (node (lf 4094058517) (lf 7600959380553625829434) (lf 4094058517) (lf 4094058517)) (node (lf 53331750412365) (lf 140747420631052) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503584177088541573222) (lf 1153025969352065062) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1220629) (lf 112163273277516) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 1080977168588996686) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827033) (lf 936836692953399310) (lf 1827033) (lf 1827033)) (node (lf 17114783987) (lf 1153055657642852412) (lf 17114783987) (lf 17114783987))) (node (node (lf 1466531) (lf 113262583201856) (lf 1466531) (lf 1466531)) (node (lf 141300197744829) (lf 134155384815652) (lf 141300197744829) (lf 141300197744829)) (node (lf 1843423) (lf 7674701299961603538964) (lf 1843423) (lf 1843423)) (lf 9445881518900173848766)) (node (node (lf 7315234859) (lf 8265060166213724373022) (lf 7315234859) (lf 7315234859)) (node (lf 119310502109321) (lf 936836692550746120) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 140753058922600) (lf 16040911015) (lf 16040911015)) (lf 3408207))) (node (node (node (lf 13356032135) (lf 17046986878) (lf 13356032135) (lf 13356032135)) (node (lf 11363716799950965997588) (lf 9372026955618059157562) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 6510223433) (lf 101158828146700) (lf 6510223433) (lf 6510223433)) (node (lf 17114718415) (lf 8707800044979138199594) (lf 17114718415) (lf 17114718415))) (node (node (lf 1269907) (lf 123155906297886) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 14161281036) (lf 4362575917) (lf 4362575917)) (node (lf 5973385289) (lf 8707800029585975410702) (lf 5973385289) (lf 5973385289)) (node (lf 16443449529) (lf 1153052360450097232) (lf 16443449529) (lf 16443449529))) (node (node (lf 127005875298439) (lf 131955086458956) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 1099000916571226162) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005126304) (lf 101165807632420) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244301)) (node (node (lf 59927477723149) (lf 7527136365566029725736) (lf 59927477723149) (lf 59927477723149)) (node (lf 15772278987) (lf 8781397851398063046664) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388457) (lf 1062942977795899428) (lf 132506789388457) (lf 132506789388457)) (lf 3490145))) (node (node (node (lf 11476885643) (lf 900827139401121836) (lf 11476885643) (lf 11476885643)) (node (lf 105015642841255) (lf 8265096213702441074752) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080987069898670280) (lf 828760191729549324) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363537) (lf 8781587025672157134898) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 120957017735316) (lf 100067101294636) (lf 120957017735316) (lf 120957017735316)) (node (lf 34638576148511) (lf 950357387842568212) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825608356753915930) (lf 765693303332306964) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523833403)) (node (node (lf 57728185999397) (lf 139654083887216) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670170696942895236) (lf 140752455336016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 1062942981286101034) (lf 1925283) (lf 1925283)) (lf 3211559)) (node (node (lf 16040386703) (lf 8855256905078282829868) (lf 16040386703) (lf 16040386703)) (node (lf 130306155323595) (lf 9002857859474782650376) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 140749836845092) (lf 15906726059) (lf 15906726059)) (lf 3211631)))) (node (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 133603213631667) (lf 9371810780636921724982) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405666967751) (lf 828740400519954444) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057823949) (lf 140753326932004) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 663567) (lf 1144021520219095098) (lf 663567) (lf 663567)) (node (lf 33539064487979) (lf 8265069198701746569292) (lf 33539064487979) (lf 33539064487979)) (node (lf 729171) (lf 1062963868517138444) (lf 729171) (lf 729171)) (node (lf 8389566579) (lf 1153025970828460092) (lf 8389566579) (lf 8389566579))) (node (node (lf 8191210140627843104910) (lf 139650191573046) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819292319) (lf 116010825220132) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 9002812830075578630164) (lf 8389369941) (lf 8389369941)) (lf 141304358985975)) (node (node (lf 12550774955) (lf 9371783745845017919518) (lf 12550774955) (lf 12550774955)) (node (lf 99135754527527676485877768) (lf 7674485120582419595272) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 1044938478381236284) (lf 16443547845) (lf 16443547845)) (lf 3522881))) (node (node (node (lf 107762072748165) (lf 13087801408) (lf 107762072748165) (lf 107762072748165)) (node (lf 7852154901) (lf 900822188377571386) (lf 7852154901) (lf 7852154901)) (node (lf 62127843434569) (lf 101165807632396) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194347) (lf 1153049059096592422) (lf 16175194347) (lf 16175194347))) (node (node (lf 116558232961156) (lf 131954482577520) (lf 116558232961156) (lf 116558232961156)) (node (lf 7010609527555859234970) (lf 1080987064193646688) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728711) (lf 936826793187639310) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 1153051259730493502) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368103) (lf 12885917760) (lf 1368103) (lf 1368103)) (node (lf 141300197728417) (lf 1044957720237375526) (lf 141300197728417) (lf 141300197728417)) (node (lf 1843297) (lf 8560226080294565445652) (lf 1843297) (lf 1843297)) (lf 17249067201)) (node (node (lf 33538124898317) (lf 8265096195010743402526) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107132035209) (lf 747672307484622856) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 140753864228980) (lf 1908841) (lf 1908841)) (lf 3391829))) (node (node (node (lf 110512261111943) (lf 878301993499017246) (lf 110512261111943) (lf 110512261111943)) (node (lf 93694038668630720082395158) (lf 8265042170506912530496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085573325) (lf 127550328438796) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211053) (lf 6936804531906789441586) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671579275) (lf 94569274638376) (lf 10671579275) (lf 10671579275)) (node (lf 106115557187757) (lf 122606955347980) (lf 106115557187757) (lf 106115557187757)) (node (lf 1777877) (lf 1153051256509267982) (lf 1777877) (lf 1777877)) (node (lf 15638143161) (lf 1153052362060709992) (lf 15638143161) (lf 15638143161))) (node (node (lf 31338833174565) (lf 123159127523406) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747322053) (lf 1004417078461595704) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 114359947362340) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)) (node (node (lf 15839109290) (lf 864783495753891880) (lf 15839109290) (lf 15839109290)) (node (lf 44535388921925) (lf 6936777487219280986120) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145161) (lf 846774590507466788) (lf 16175145161) (lf 16175145161)) (lf 3195235))) (node (node (node (lf 9887797121270128132100) (lf 1080971124496269356) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653869361651925158) (lf 8855446067257749012544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728707) (lf 140749434142732) (lf 1728707) (lf 1728707)) (node (lf 141303419314385) (lf 9003074055346641010738) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 120958896832660) (lf 112161729380396) (lf 120958896832660) (lf 120958896832660)) (node (lf 106115691405495) (lf 14161281060) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056413) (lf 855765297221894164) (lf 2056413) (lf 2056413)) (lf 16846315707)) (node (node (lf 7046766601) (lf 7084306415907579953182) (lf 7046766601) (lf 7046766601)) (node (lf 6912811079) (lf 140753864646772) (lf 6912811079) (lf 6912811079)) (node (lf 8929278100447367282850) (lf 882803394237464626) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244331)) (node (node (lf 130853293572238) (lf 7600977387255553949740) (lf 130853293572238) (lf 130853293572238)) (node (lf 130306960629957) (lf 1153025967338799112) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 1062952873400696868) (lf 16846250155) (lf 16846250155)) (lf 3252619))))) (node (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 532525) (lf 9372026947921477763116) (lf 532525) (lf 532525)) (node (lf 1062970472097464516) (lf 8781587002582412951560) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930637) (lf 140750239547428) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706443) (lf 918841538581725238) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 1144019866925105216) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632900) (lf 1062950674377408524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731804368) (lf 9002857885863061717048) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10551960982613777367054) (lf 11543740460) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691372703) (lf 122607895838776) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728715) (lf 1098959680723779604) (lf 1728715) (lf 1728715)) (lf 14020088513050675347516)) (node (node (lf 128105521160329) (lf 9371702681051725103134) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503843527) (lf 828737101985054728) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 140749435043890) (lf 7047258149) (lf 7047258149)) (lf 3522869))) (node (node (node (lf 2483101701) (lf 13087522846) (lf 2483101701) (lf 2483101701)) (node (lf 1089973376418857106) (lf 7527136375461634375738) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8781650092566125297862) (lf 1098956382188716044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152620) (lf 1153019372282200102) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1225023080049508360) (lf 1008913531800387648) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 105016045559979) (lf 1008918475039309900) (lf 105016045559979) (lf 105016045559979)) (node (lf 679959) (lf 140753461166092) (lf 679959) (lf 679959)) (node (lf 2023543) (lf 8781587031169715273788) (lf 2023543) (lf 2023543))) (node (node (lf 15101075617) (lf 116560715481146) (lf 15101075617) (lf 15101075617)) (node (lf 1581121) (lf 116012436029476) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 9002839851673342902292) (lf 14832804045) (lf 14832804045)) (lf 141304358887615)) (node (node (lf 15772115115) (lf 8265006123018195828766) (lf 15772115115) (lf 15772115115)) (node (lf 128107132035271) (lf 9002677715489687502856) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 140750240350270) (lf 7449927719) (lf 7449927719)) (lf 3375433))) (node (node (node (lf 10134560903) (lf 14228676692) (lf 10134560903) (lf 10134560903)) (node (lf 7852204069) (lf 8265069188806141919290) (lf 7852204069) (lf 7852204069)) (node (lf 53331750395977) (lf 129753110380556) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114734831) (lf 1153019372550635562) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671546503) (lf 100066161770526) (lf 10671546503) (lf 10671546503)) (node (lf 9224227823600260169882) (lf 1004403881100640264) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826967) (lf 1153019370671587342) (lf 1826967) (lf 1826967)) (node (lf 17249001657) (lf 1153051260133146692) (lf 17249001657) (lf 17249001657))) (node (node (lf 12282306727) (lf 123158724870216) (lf 12282306727) (lf 12282306727)) (node (lf 1153027620231119008) (lf 140752455024682) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345441489) (lf 9003074038853966594068) (lf 141302345441489) (lf 141302345441489)) (lf 17248821441)) (node (node (lf 7315234853) (lf 7084369471799921393704) (lf 7315234853) (lf 7315234853)) (node (lf 8560262142083443769480) (lf 1044909887320260616) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960348811304) (lf 1071947978161569828) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3359067))) (node (node (node (lf 109962438189190) (lf 954852741804097566) (lf 109962438189190) (lf 109962438189190)) (node (lf 101717107957911) (lf 8855355995265201438784) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 801734195516096524) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194641) (lf 1153022671622438962) (lf 7584194641) (lf 7584194641))) (node (node (lf 12684894363) (lf 112161460944936) (lf 12684894363) (lf 12684894363)) (node (lf 1564735) (lf 134154579509260) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 828750302298963988) (lf 1007709) (lf 1007709)) (lf 1153056760108089528)) (node (node (lf 7046766631) (lf 131955623329876) (lf 7046766631) (lf 7046766631)) (node (lf 125907571875973) (lf 140750105501756) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 17181179940) (lf 1876131) (lf 1876131)) (lf 3522847)) (node (node (lf 11476983951) (lf 918826691282436136) (lf 11476983951) (lf 11476983951)) (node (lf 59928551661581) (lf 7674674271766769500168) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 140749434142756) (lf 7449976939) (lf 7449976939)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 7583834153) (lf 9371783759039157452854) (lf 7583834153) (lf 7583834153)) (node (lf 100948774286038799349235726) (lf 1153051256106614792) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 1062963868517138468) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13892837519) (lf 900827140340645946) (lf 13892837519) (lf 13892837519)) (node (lf 12953526455) (lf 7822347338732888768584) (lf 12953526455) (lf 12953526455)) (node (lf 134704738771093) (lf 1044938474622779404) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846332147) (lf 9002947957855609290808) (lf 16846332147) (lf 16846332147))) (node (node (lf 88521357582479) (lf 109963377180726) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200686117023) (lf 17181696160) (lf 140200686117023) (lf 140200686117023)) (node (lf 1663131) (lf 1153012774004375572) (lf 1663131) (lf 1663131)) (lf 14020088509751603462204)) (node (node (lf 1044936279962468488) (lf 7379517371482252951582) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1646665) (lf 936823494652559368) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 936849888300892216) (lf 7852564517) (lf 7852564517)) (lf 3359035))) (node (node (node (lf 4630618117) (lf 13087637548) (lf 4630618117) (lf 4630618117)) (node (lf 3825623061) (lf 8855301948771138011194) (lf 3825623061) (lf 3825623061)) (node (lf 8781650092016033906830) (lf 882786895388639244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994217999302828) (lf 7674692302657953431590) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12013723795) (lf 1144021520621748288) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 8855446074954330406990) (lf 103916399583387) (lf 103916399583387)) (node (lf 974871) (lf 8781316789903305113614) (lf 974871) (lf 974871)) (node (lf 2089207) (lf 9003074060844199149628) (lf 2089207) (lf 2089207))) (node (node (lf 352291) (lf 139650460008506) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 129756532932644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778319) (lf 8560136008302017871892) (lf 778319) (lf 778319)) (lf 9445881521099734106334)) (node (node (lf 3020251173) (lf 7600959365160463040542) (lf 3020251173) (lf 3020251173)) (node (lf 128107132035269) (lf 828750301493657608) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1062977066146562152) (lf 15638257831) (lf 15638257831)) (lf 3457357))) (node (node (node (lf 11208351879) (lf 16107724912) (lf 11208351879) (lf 11208351879)) (node (lf 7852236821) (lf 8855446063959214129210) (lf 7852236821) (lf 7852236821)) (node (lf 6510223437) (lf 91262015537164) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452495) (lf 1153024870108856362) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269787) (lf 112160789856286) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 140752454746120) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002143725928598) (lf 7674701296663068655630) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248985273) (lf 1153049061915164752) (lf 17248985273) (lf 17248985273))) (node (node (lf 12282290311) (lf 113263388508236) (lf 12282290311) (lf 12282290311)) (node (lf 1630403) (lf 950373882530496562) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191888) (lf 91270202834980) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3350935)) (node (node (lf 33538124849165) (lf 8264979106917989695528) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 6789149491433807593480) (lf 13893214411) (lf 13893214411)) (node (lf 15638257833) (lf 828755793682972708) (lf 15638257833) (lf 15638257833)) (lf 3408225))) (node (node (node (lf 2885804043) (lf 1144021518340046878) (lf 2885804043) (lf 2885804043)) (node (lf 135802505339063) (lf 8855365002464456196160) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008921229322191048) (lf 1062942977795899404) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303419363565) (lf 1153024870645727282) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14832607393) (lf 131952670539816) (lf 14832607393) (lf 14832607393)) (node (lf 35738356211743) (lf 140751649488910) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007691) (lf 1098966279941685268) (lf 1007691) (lf 1007691)) (lf 8389615731)) (node (node (lf 2751766537) (lf 15033401440) (lf 2751766537) (lf 2751766537)) (node (lf 8412670172896167502018) (lf 140752455188542) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 801734202898137130) (lf 1892515) (lf 1892515)) (lf 3309861)) (node (node (lf 16040419471) (lf 9371954888128416448552) (lf 16040419471) (lf 16040419471)) (node (lf 100344827939109294114947084) (lf 7231970428395444469768) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 1062950674377408548) (lf 16040960235) (lf 16040960235)) (lf 3309933)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 7822284278442500816950) (lf 1466419) (lf 1466419)) (node (lf 114912858300615) (lf 87970459795468) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057873101) (lf 1071984262045827108) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5435940877) (lf 1080971125435793466) (lf 5435940877) (lf 5435940877)) (node (lf 1531963) (lf 9371900862525073948744) (lf 1531963) (lf 1531963)) (node (lf 8117540287063797563540) (lf 936853181466918924) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315699) (lf 1153055657374416952) (lf 16846315699) (lf 16846315699))) (node (node (lf 105014031999119) (lf 123157516910646) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325087) (lf 97862105317412) (lf 12819325087) (lf 12819325087)) (node (lf 6510321741) (lf 7010564470111323176980) (lf 6510321741) (lf 6510321741)) (lf 14093884496544365527102)) (node (node (lf 10994520700901422022666) (lf 7379535385880762466334) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 57729796874249) (lf 6789041405042750504968) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 855787294031331388) (lf 15638241477) (lf 15638241477)) (lf 3375425))) (node (node (node (lf 10000343173) (lf 12483584058) (lf 10000343173) (lf 10000343173)) (node (lf 7852236851) (lf 7822320309438543102010) (lf 7852236851) (lf 7852236851)) (node (lf 62127843434573) (lf 10737713164) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503521126143666995278) (lf 8560226090190170095654) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5704425477) (lf 1144026468625399884) (lf 5704425477) (lf 5704425477)) (node (lf 138001528610987) (lf 9372026966613175435342) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777863) (lf 140748226936846) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 9002947961154144174142) (lf 16577880247) (lf 16577880247))) (node (node (lf 3020234789) (lf 116561118134336) (lf 3020234789) (lf 3020234789)) (node (lf 141300197744801) (lf 17181597732) (lf 141300197744801) (lf 141300197744801)) (node (lf 1827023) (lf 9002866873271107174420) (lf 1827023) (lf 1827023)) (lf 9408965512754617893054)) (node (node (lf 33538124898341) (lf 8855355976573503766558) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 1044923083607834632) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1071986464424575084) (lf 16577781927) (lf 16577781927)) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 17047249022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1499191) (lf 1144016568390221882) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 103358119837708) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762366017742) (lf 9002947950159027896362) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269899) (lf 131951999451166) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 14966587404) (lf 8389140541) (lf 8389140541)) (node (lf 6510288969) (lf 8781587005880947834894) (lf 6510288969) (lf 6510288969)) (node (lf 17248887001) (lf 1153055658985029712) (lf 17248887001) (lf 17248887001))) (node (node (lf 8486322021408760414342) (lf 13691224140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 140751649783858) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 103364830920740) (lf 843877) (lf 843877)) (lf 3293453)) (node (node (lf 130304812884139) (lf 7822284270745919422504) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893197963) (lf 1153012773199069192) (lf 13893197963) (lf 13893197963)) (node (lf 15638241481) (lf 1098971775351734308) (lf 15638241481) (lf 15638241481)) (lf 3514795))) (node (node (node (lf 13624500363) (lf 918841537910636588) (lf 13624500363) (lf 13624500363)) (node (lf 105015642841239) (lf 8855392024062220468288) (lf 105015642841239) (lf 105015642841239)) (node (lf 1080987069898653896) (lf 846774590507466764) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419347177) (lf 9002947954557074407474) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 990895282853200020) (lf 102266124582956) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 69823216705591) (lf 950362885400789012) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827037) (lf 801722100888141844) (lf 1827037) (lf 1827037)) (lf 17114816755)) (node (node (lf 57727112224777) (lf 17046683772) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 140753059438696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 828760198708920370) (lf 1990851) (lf 1990851)) (lf 3227943)) (node (node (lf 16040583311) (lf 7527172396562072010796) (lf 16040583311) (lf 16040583311)) (node (lf 130305886871749) (lf 1153024867827154952) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 855787287454646308) (lf 16846282987) (lf 16846282987)) (lf 3342703)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 133602945163411) (lf 8265069186607118663734) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858267791) (lf 846754799297871884) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823917) (lf 140753461166116) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 106505) (lf 918839888039215168) (lf 106505) (lf 106505)) (node (lf 34638576115755) (lf 8855365009061525962828) (lf 34638576115755) (lf 34638576115755)) (node (lf 729159) (lf 1098992666072973324) (lf 729159) (lf 729159)) (node (lf 8389566549) (lf 7674728343549600366652) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191210140627843072142) (lf 105565599039546) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325175) (lf 122607894986788) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 1153019371074240532) (lf 8389369933) (lf 8389369933)) (lf 141304358985967)) (node (node (lf 11611234443) (lf 7379562407478526738462) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485861384) (lf 1152999579059339272) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1099008067021611204) (lf 1071960076145508412) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 13423108168) (lf 2617319431) (lf 2617319431)) (node (lf 4094107685) (lf 7600977394952135344186) (lf 4094107685) (lf 4094107685)) (node (lf 5436465225) (lf 103364830920716) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735783) (lf 1153051258119880742) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 1144046259834699888) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 9372026976508780085344) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023635) (lf 1098956382188896270) (lf 2023635) (lf 2023635)) (node (lf 17249001717) (lf 1153052359242137662) (lf 17249001717) (lf 17249001717))) (node (node (lf 10846928731713944436742) (lf 139650862661696) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 141300197695649) (lf 950360687853895722) (lf 141300197695649) (lf 141300197695649)) (node (lf 12986944728738600517712) (lf 9002947938064399990804) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358904033)) (node (node (lf 59927477723179) (lf 8855446048566051340318) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769540) (lf 801715503818375176) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 801731996492808228) (lf 62129453998121) (lf 62129453998121)) (lf 3424597))) (node (node (node (lf 110512261111941) (lf 837759151492251678) (lf 110512261111941) (lf 110512261111941)) (node (lf 93696104730989123407855654) (lf 8855337980866691924032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178595533) (lf 129749620129804) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913489) (lf 7010591508201761865778) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550660251) (lf 100066832859176) (lf 12550660251) (lf 12550660251)) (node (lf 12953559227) (lf 116010422517772) (lf 12953559227) (lf 12953559227)) (node (lf 15101272265) (lf 9003083042754686468110) (lf 15101272265) (lf 15101272265)) (node (lf 1153056760913527000) (lf 1153055660595642472) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 22542605918217) (lf 131955220676686) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840344261) (lf 1044957721445335096) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 127554087092260) (lf 1892581) (lf 1892581)) (lf 3408159)) (node (node (lf 129754989961386) (lf 9371810772940340330536) (lf 129754989961386) (lf 129754989961386)) (node (lf 42336231399437) (lf 7674647250169005228040) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145129) (lf 855781789896425508) (lf 16175145129) (lf 16175145129)) (lf 3309923))) (node (node (node (lf 1171471) (lf 107213927448620) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 1008911877969543232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990867) (lf 846777889042399244) (lf 1990867) (lf 1990867)) (node (lf 9445818464107210014928) (lf 1153052358436831282) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1302559) (lf 113261241024556) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 14966587428) (lf 12953575611) (lf 12953575611)) (node (lf 1810587) (lf 882786895388770324) (lf 1810587) (lf 1810587)) (lf 16846250171)) (node (node (lf 57728185999369) (lf 7822176178857304195102) (lf 57728185999369) (lf 57728185999369)) (node (lf 6912860231) (lf 140753864745076) (lf 6912860231) (lf 6912860231)) (node (lf 1876069) (lf 936846589766008882) (lf 1876069) (lf 1876069)) (lf 3326251)) (node (node (lf 130854635782286) (lf 8265060173910305767468) (lf 130854635782286) (lf 130854635782286)) (node (lf 8707854109071898132676) (lf 7674728314962298044424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 1098981670956531748) (lf 15772246187) (lf 15772246187)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p31557 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128440487cf0a813e4606886f30a66030410c82f505421e44404875f02053e3e1c083c69f1b3c243844f8b9012201a7c4c53305d603440814f878a4a1d1c2a94f858f861f5c40787089f071c247848ee88f7f1ffc3df4f8188f2134c24585c91dd13df629886ed180a1c547bdc8071012205a7bbc103095e1c527b9c3190e610c0e37d86af0a721cf418187309e133c244034f638d5e14e42e5857d0df218e43974f3788f61a8c786857c9e630a241974f258d361c223b2c7d70ec93c3e1978c078eba20543cb4c058dda1c22317c5350c5d300e26e86e2827700d409d4bff89b614a424b4bd98a4e0d7424b4bd18b7216dc2674bc58df62e9635d8730973b04c42dc8f0e971f15c42ba80b1044d2b365668197832e2fc2566c00517be08cc5e24197800a2f7c5e28239032d2b2e0eb82e48fb71664316407580ea144a002c00517ce2f1411f8bf1176a2f1412287da8ffb3cbc28947f18ae2189a3edc0eb17491f2e09a87f08f4701342674781896e12e4792477b8d66138c2f186e48eef02f43b9c52901f11db67a487688dd304d434882248d1704d434b82248ab71f2c3d142699eba1da20cbcba501d62ed20a0c38500410156036807c800b2f14002815b17a20564132813502e2300c2d7815700a601540098acb159a3dcc1124005826a2f14095814104ca1ddc14b826917b206bc3c087fd02ae060c3b98c03032e1a2c2ad876910021dec3ed8f7f000a01bc3748c068ab72f14095855a832f2f140d7813502562f0c3b68ba5180e00c40fa813b173a1da403788010ef6065a3fecbc50ad616d42d78c071806161c3b64781852e013c5c78b9d0d221e04604426982821ddc1328135178a2b2c56681e903ca0aa46038bf917e2070c13486611806302c0c18f628edb04d45e2812b035e17b40cc877d0ffa1db409d803117862e925c7c265026a004c1124781978a163c09581af00de065c3be87fd0eda156a002c5ed0b4600123bbc14104ca04d45e2822304421a440568c0904a22e92134c26906521dac3c0821482832f14095814110021da43bb855b0ee72f142c7877318111dde5e281c5171d1dce5e285870eed09a65e2812b0592070c1268c0904d230142c5855b8ab604ea134c1350d223ddc5e2812b15962b342cc877302763cc42c8858717862ffc6018269069a00ec2498f1906e91dce5e2855b805a2e3a0a0cbd11e6e1dec3b98bc50256095c0a0813f0ab6169c0018041180e2e747be819b1ef53df65e281af1ef707bc5ec4f3797a204d45e28f7b044208943488c091e6e2f1414b812b1efa2f64154824d17e13df63bd87730332065c2ad800302853dee3bd8135178a02b45d28f7d1ef62f147c08f37838606bc79b4f81852e2f1409581991f013df65e280ad0ef61dcc5e8812b0ab6050c0018f7d052e3dfc7c0cbd905523cc27bfc12b035e065a7becbc5015a2e9409a8f7b84461a441288c089ef319643124141978a04ac12b826517a2056c0a04f7784ce02bc1124f7589b6133a7b9c6950dba133a7b8cf190bc93dbe33685e49e1f01540ab47e580763c3a374c1f517391b8637084b90dd100160cd80050ab9038e3fe87e481c3038c07080209edb19bc313475390061d4a7b5c5a31ed319842e1458d86961634242835a9ecf0ff41fb85129ecb14342024f638b5e055c02980550dae1b142674f6180a2133a1bbc34d06ed3d7e02a84ce8f03200c3c047f1815a3d023a7c74f0fe13d7640087728eef1b4c601474b8e961dca3a6c74d0eed10961a78051084a16cc1c64f379e6e2f627adc5eb03313d663128f578be217cc2894f5581e2144a7a9c57d004205542be80210d7a032c141474b8e961f842e14f5180da06cc0cb4f4f81b20b027a6cf490ea13d2e09681409e9320043bd440989760a0a201c40909f6100a7a3c7bd01f51d5e3e587569e8b136c7a1c52909311e863aa87fd0f413d0634882269e7f1fb479ec7fd0ed93cee2ff807703553ce605686910552089a79bc2a917e13cd63a8807c8c5f148426c85508c5718ac2b0862e9e6720543ae4f31978a2fc41258ba49a5f34bc7988a8d08722a4a798c451088a2a22797c13501aa03641134d2f88ae112c21f8a9e9a0734bc681824f1bf534be12682511a5d3cb625a84b31e57035c794c0770a253c9e03985129e4b14d42a585490e5e143421347ab8ff61eaa791c53508f613642674bc782ce056c5e34f218a6a13843a1855297432e845d3823917952e8611e823b17413c7e29a845d079e10a278ec0d302313c6e29b8f009e330ecc1d184ce9e2f3c3432b4f15858a3c4e37f86fd0af93c4677881210793037401043c3879212dc1e14f0f869a124c2ce83769e1b17e42fb85128f7b035406b80208b931f3c2e3c8090f79155e2e485570b8d3c2e06e80789e1320243e743eb879a0faa783c3d7085d3c1629c84cf0e3a144a394c539099e1ca428944a9895e12a438a4f038a6e0e041e7845b08513c061c0842c9dff1bec3994efd8a6a119c291854e9df71bec34b82269df31c5477bc7650fae207277ac6bd0af93bce2ff8512857f0abc03a81aa857b0afc28882bc9de3030c06d81209ddf037c08d4eed85120ba410c826084a7086416582529dd70bbc7724ee98a5a134c28a85409dcf034c08d4ee58182040a5e1c0ad04492e36095813a804b009401680271719009662c80251785) (ReplayFast.packedGroup 6 0xec1b94fc1828e09ea7c1c3f50a253e0635986e49ec70e041df4f5b80ca3d4601b8039092d3cde02584ce9e230da47e54bc78b32166c36f84c9077d2056062802090131a8479b48038a323e0a400c52d1fbd1d76296875c8fff14ec78847fb8e723d8a3fbc5151f01094e14482528fe7093c81a47e988c63f6a3efc52d1f8104ee2c8813a8f3f05945e34545825e3d4209fc12f1eb504162998104825b04b409f452f8a5a15120a1c12d0285066e097819a833304bc0cc435786960d5a1acc34b06b10d6e1a5835a881f14bc207448b88f2122a243c479090d150e29685428e2b14c438a41098a660422080c5330201041e29981068e2f14c438b47138a621c4a38dc5310e3510562978414882714bc209440d8a5e1032208c52f08211e1e3cf87868f8f200c3e3476b90061daa3d7c7fb0f5d12c63ff84b08f0b1ffc3c247c590121f123d6c8090f5913d640a84f48f1f20543c747958f2a1fda3eec7950fd11e963ca87a48f9320043f9455d8fbe15723e3c7dd0ab913d63e384f48f8b1f2427a44b18f8a12c2808c6f501a240420a2c12d0289414e06081038a66040a29fc52d0a7d414600c8226a05b1a4405782670449125626d852709291c6629887189dd714cc7754fd988c640b27e3c1231fb13d0609a8fc697ff11ec5ff458d806616323bdc2910ef53c7629d8f1c9e0f04d47a04eff8a723bfa77dc5371e0d2f7e09a8efa86df0d341b74375869a0dd234cc47f0d310afe09982be8167120405941578262055a2aac5350aa9154e29a85528aa314d42a8454f8a6a153a24dc47b0935125e23d849687b30d441ec4371869a0dc21b9c34d06e510a629b8428871b0d3c1c641ab826606aa215c5370855109e29b8426885b14dc216442f8a6e10ba39bc5390e6d1cbe29c872e8e6714e43994005800a2f7a113c135044d08a609a8228844b04d41124221826a0882111c13504452f0e09a8bc2823f14ec08f4ee78a763b9a08cc53b02313bbe29d8eee823714ec08d411d8a760472398c5390e611cd629c87348faf137c3eb500f8626403a183c123060d3f5635a8fd49e7704cc79d4efd89be3bf2778c53b1de1413e01c8400a09b0024048504b89c61774372504981920c74090c53b0241411e1c184cea08b14ac07a5043889a181c7695041879a0fa281fc03700ca40f600980bca0770f3c202503982a216ea81bc5370702133a81ac24904a237a27b9c5390d5e3dca3ebc5350a46119c2a847b1901e1f5c3d847c38f86203a235c53508d540ce3578739206314e47b9c6fb1ee515062968540a05f0ea403347a98ffe1ea2816c6491e0140ae21989fe9027205429888130e293ee629c8fb8a053205440990278dea14c417b86ab0e293eb67d690258946128477c4ba58a760c845d24f018a76023c780448988f21222811c6af0dc53b9629982fb1dc92f1629c8bc482ff05fc5e64fdb87023f6a3e1c7d70f851d6e3cf875a8f6720543d95021806e018280fc5a90cad407636f8fd51ec5125623d849497b311ec5ec501b8976133437150198d62172c36f5017899e1b7c2ee838ca02b369c1948da29e1f14cc7874c07865e301c7c450139f161e62808c2f91df314c477c4f978a623e5a807c53b0192037c090500d879e144a7d0c52d0a321bb47d0427d85a2368a13dc27b099a09f277ccef90205402e27e84ff05813e6629d8f98a0130b341974bc5862a2f123c5c0d10f153d1623d8f448f170984150878b0f2320243c8500788f20d542434789902a1e22326c64d200b1ad435c857ca007048c29c8fd9061e13343984f4388f63d0a800c4f31f353ffe29a846d09be153a7d3c2331aa91e763cf879c8fab1f541668fa69ffb206c3dbc7fb0f6d3bde29982fb1ded3e8638a8fa10a813fee29d831b1ddd3fce29a81251fe53fe629580f89fef0bf416f8340860f034c1834ff588fe144a7f9c0c9063a3b9a7f8c08300413fbe35986e29fdb1bb47cd446b8a4611ac2a74ef78dda3bdc7724fc189ae115429f475d8f2e1e6c40a87d70eba1f547e081028ecf1e7c3b34da19b1236841238d569fd709346f34fe98ec23f9e130878d8ffe1e327f2c6b10d5a15f27f1c4e11fc314947e84f77865e1bd40688797102a3dda77bcef71f353c3e78781029f4f3e9c1974fdf8f2e1e6c40a87d70eba1f5408184e90a813e561788f951f393f7629d83171ddd3f6e32284269fb314e41878ee69f633ec43ae4fd78df21bdc2be4fd588fe1bdc34c4fd38a721bec18d8736893311ec29384989fa311ec24c449586ba12527e7c3cf08013f362c98626865b0cb46c54fcb88f612527e4c7d70fa93f1e05682209f8b14e419186470e6901a61c284ce80cf019c00380689f871bec1724f638ba63d8a7b7c5a90b263dba7e0c4a30a813efe10c8e6e9f7b1a843518fbb8c9a19442be4fb98c8e1cba7dbc32b1b113ed637982cd0e113ece31c863f0af93e0e16b8f829f5b14c47d64fb1902a1f327bbc5311eed0c1e29d83070192046a7d7c2d10e113eb62a087cd102a3dde3ae88131eed201e29888069f573ba47d4c32f0faa3e9e3eb879a9f4b138c2ee86e69f0f14d42708f869f471bb47748f9b1f431f347cfc81510253e7629886ab05e21c527cdc5310d560bec38a4f99862603247774f87824e3e1a7cbc7151f2b204c40a8797065d3e4e1798533100f14646028f7d100e)) (q (ReplayFast.packedGroup 6 0xe0421083c6a37b11d45ec8472a3773bc48dd81210ffe143c1c48428a377132c063842907ae00828dcc42d0856132c287812097b3136c5ec51b78be60f6207ec529017603f28dac0d301f142c616190b105791dce3de87728793466408f811d018e0f228d9d0050e6946c629480d301e903ce07984ff01f946be7eb864d8e62193439951ad88e636b28d5c09f194146a616f8344a08b034c82251a78b8a46963ee8770a3471bd440951a181be04728cfc4bb09960f127d8cfb120a5467622c892a9f0b46747c28239046a355a8cecce51af2092c6a94fa18d563e827c8c2d11f211fde34f87f684c308dc130519ba1f60d5a059c0db016546660618ee6a32f06740ef5195923608644965193884211ca8c8c3cd0821463e0ce82bca31b14343995065818e41928c5c2331a2d462617f8344a14f13fc27e830f214e0c3c39851878c8e1a028acc2dd22b1461616486030e15460e30386f30e154606047811ca2ff03541ec8512a2fb0354110513da27a04228bdc0d501ed45e606c82df01ed3e16674823319c5122e7c2848aa2ef06ac0f791758df21cda8b9ced71cf208ec70a51719e7a1d528b7c60f0e1545b68b681af038a070c635516da2da31440e48dd0a2db06cc0d88c5698e306bc0e28c70a2d702a4066503d800e40f28b4c009003202f28b3c03b06ed0ee62738540874f0ee41d384cea2cb16b42d584cea2c7134c26a8946a2b71eb41f7412f825e06bc09d4feba2b6458c7f58e6ea2c708dc11d8e00a2b738848ad8eb4a2c31aac409c8130a7d457e05680bc89130d5424447c38f8630123dfc7bf10161c322aac4650aa9457627484e71df1456e1198e80a2b30bfc8abc19d058545560ce81d8a2a71aac7f388189727305c04f8b92a2a311642a1514f85de0304400832ea29b0d9405d8bfea2970a3c359912e9027204c3e65149811e3c0a8a3c4e30bba0efa8a2c00900c53fbe1478feea28701c40105141811e10ba23cc8f9024e11e289fc4650c921a1a89ed087082544ee3238732a27340043e65137889e11544fb511f978603ea886c3510a25442e3238734a1fb191c77f447991f2048c87e910d1202240c4838905118a14543a2847912123e8c47a9117051e44c447b44798e8a1454357830311ee034437984792216447c47a84e3061223ec39a84550fbe18c432287cd11fe1ecc1bd8081082511e629c85150a5a11e43af8f330f8a1f341e5912b0fbe110c47d87e911fd44d622f8686a1ff0a3c87f51338e8a0a3c898c2df225944be3a28fa4a25b0bfc1a1512b8a2a14fa7d8cfb11dd1443647c8127221944a634f8faea2173e8c861910b1211449e18686550e6944962d48fd6a24713340905121829e008288fc82f105a1cf4357830311ee430c47a830922230a3c39887352222447637386f90dee16a42ca857ca2373f5c3974ee590323b9288cc8f7222f034417c86f51f5944560a3818a8bb7017c01045d18ba2176c2be51138bde15f2886d10d1201444639e9022a21b241c47c851d0d3e240c77487cf1f163ebc47b90fd01b20b7c2e3848b016a443448486ed0e0a181c47e910f8a5603ea886c51d0d3e3ba43e78f8b1f5e442e18188f69f5f1bcc7d7455d8aba156c1ab435f8bb60d7c1df5109801214ac7a350bd810242f420851078bc61b9a882c6071d8d440e0d382c2a20314ac28950ff860a0d0a87ec90109a6240a87dc7a50ee1193e2ef86e08c97193c325857ca1f3166c1b950f78f6e103a877c72f0e6218c417390ef0825037606e8085023143d61c684cea0b7030482d50f3900a1c12835c08120e50fae28d83eb20d6121a878c6f309e943be3dc8767020943168628100a1db16741b750eb8e76408a874c3d3080d439e58784cea1cb1bec39b418f828e063a871c381084d438627783eea1bf3f242a146998d5a1a6286ec0810209436e1bd8fdea0cf1454269844706aa419a86cc3750b36101286bc12121ab020c0448020a1a71ce435786e6a1a3052402b50cf8d5e1cba866c21d0d31432e3559062a19317642be50c78f6e1f4a862c4ad081d430e17a80d120a5430631990bf8826104425690bd89e2040285dc38108e542e67cf87b30dda18cc38984ab082542de024818aa16b132421750b38642046a858c697178542be24387c30e0942b62068ffd0e2542ae7a88192a153149407c50a7899a046a852c46d0a4a137c2a850a381a64286064831d0235427e0648f1ca13b00ec07a509b81921aec190827ea133143420350978d661b9a84ac03900c5424e26d86a306c63f2a848c07f0241416e068905aa11f0114031508d8646422e37d8730a0d3036437d9068a1131cc439782e70c62041c20890878f6e1d8a034c04d00d142163768712a107132437350818072100a81ac31d206941fe2778712a0fb13cc38a50019e663e7c772d0011dc941ee35d831f0e6118ee2be83d50c76109a83cc0df024141de01b8062a0df0bec8378f9a88473c3421183d8a0eb0f4c200507386f6103a1b8c03906e141c62cc8626902b032c40a506f903a1d94083506d89c21d0c2a745c98b92121a835c7af0f8141a639784190a25419e24485c70f9e14fa832c0c30041418e3768714a0c316741b9505f879e109a82ec4e10a4a154282dc6f505ea3be282cc3cd081d415e278840e8167030c0595055828e080281ac14705053f7e1e6840c9fb7) (ReplayFast.packedGroup 6 0x4aa63038706a54f0c6437d92a581b20b848ab52a381ae03e2950c34f08fa133a8bfc019090245fa868c38521a14a7e27e851101e90f5e06b83d700f130ce61981c71855264e1758992a53b396473c829d1d514a6e06a8135045215dc3de5299902e1e4415052978c92438a878c0d121e14a560438efa90bb216c42e8020a5270c5c8d052918c923c6a947c63321594a3625b85508913146c244499385d20bb44c94f3f83a63cfa8c1c51f230545de0389176884713ec211506f818241ba5e3c593178d200e34f8802932b0bc44ca52138366484a549ca891525482e220920aa437092490d511d8b3a4472945c6ed1f3947be29191eea1d7011c8b5408587ae021283ac52b20e942ce27090ea8fd30324859413b8a721fa2095c12b02753ce609a8f38a4bb136492e52758dda0bcc7d6479385421e4c3c88765102e49d27d9c6b90d6a3f5c7d987329eeb11ec7ba528988760dec20644f59e6614cc3798f8901a2129c27a52878a26108e0398422a423012c1d2838ca3f30f349084eaf8dea47e274ac2cd23050cb6194832c9d0b1d141a448b59d2a22d4121824d1bdd22d67428eaf048e37f243fd28310fe22d430588bc9d2b3a5470d823f1d5d122e34f848aa50b13748e65283a506181c307887ca50722c43048876a50314ac203527f85ce0d0293ec4d90a423f2a43cc879110218cc43e527b8a46154a93cc30d068d49de38085129d970d341a884069d933b2432e8eca977b477c693822d1a0d1e7e5de879f1b8a05bc5e9527581a249ce17c92718e2a49be257810283a331ac0e88c2e856b0ad428950dd85f24372936c0d30a251f4e3d787d2a28f0d341a79146a4d71374934c529092d499e26e8496a4cb0334267526399ca08ec67152618e72433a92fd2090c4a17c43974f6388c63d8a92ec521092d496e0a38311050544762498374a193173c86445f78b5217dc2be470f89c21cec35790eb0e6a447439847078e0e139c38749c793be25f417d89c6a4b3112c52e463d8c8618f42be5257828e0a0292ac13502660b12300c6010af9494e0248060a4a304cc0d585730041493e0948b0ea49b145c88b524b968e06e45755249839a2d82923c4c50a7214d425a87490cee1b92591c1eb05892b965918ae503862b6a591c1c503922c8a920c5df0e9148f60c29240a47306840cf923d2472055a922c5b502ad2c7e1e686ed23f12b0658f817902da2b0258fcb1f02de2b1a91ec56d02a60082890c049008a07f24d2c19f2241267e4d28355133d2cee29c853b247a2cec4ca9243a46226b259dd23d0a7214ec4c68a1d14130be45044b11a4862c440b68b3aa487058c0ad8b1ea48316bc91fc04902ad2b0e561815b02ca2b02561cac302de2c4259ec5e70c212cb65968b1102e22cf2596c16702b62cb282dc6ab20b548f629d923d13170bcc17882ed131548f629c853b247a283c1758992a47b14e429d82e905de267291dc5390a6a1d2291cc0170af948de17c89dea46b0bb44c3499585f60bdc4ca5233807e488a918c2f5146501be037819aa45f00fc0a2522d8bda066a915c6610b461712159c2b3064948a6020922293a70bcc4e952278082050a912c5a90a6e14e42f7866d0cad488e2d38142a4431964904521f8c3615f290ec0410b4a050a895c4d322552d7e02280908edb1db40cd425f84be2d7c0b88b1ea43709041228dfe84bf05b40bd8b2c84bb097c257825ca433138c0324f3f8b16485c79f8610a34f168c2c391a7242f00b45c6521586e600e40c9521380da066a689d2131a26092c6ed5213846a08cc67c521186f610ec207520f811e403a730d20f1a4637ac11c8e6095272a4c546843b153d483e9078d19048a3782907c22d045e3402906d20d048a08bc6f1520d9bde08e47314a89889a2a22905c437087a2a2a544c44108a62a22549c435088e2a4a904c5ef0c49481e6a08e15048a3a42902c047039d19063208387084d0ffe29383cf08be18741b483fe810b02147855203876e165c01c8374a403164c2cc86dea3ff135c21d853ea397135c8e551fd89ae14ba8fdc931092a24ca8fcc4410c6647dc38984a1095614fc863840ca3ef206c40e87b71f92103424f853ea3eb14a407a51f38072165c1db83729b6336dc3328db0977b05c40b3817d1779393672691ed9c02071464a4e4d838607246314c8f9c9a37ec0e28c8e9c9b07240e18c5c9ba319142378688839f00dc03241bd837a376463981cf1c9d06f66e881bd036e318a6e8d1ed1c0131ae7268dd118d606ec62b4dd183823742726cc911bfa06e47264c2f985e06f40e78dd4985f31bc0db8c5e806300c401a802d185d47c614e8e50a3df11742a751ed992a06e472751eb9bf207146464dd183a637428f4cc61039a386a8f3c23b1a99479663181cd1c39478e1168d66a3c3362c1168d58a3bf477c8f08de5049233da8f0c247048a34728efce651a2609446ed51dd836606bc6294c6798ce07146e651db889e11644aa51d9824646d28ebc41109ca14fa8eac7330e6a1ae47eb51d38a2e14fa045c08b010a00828e8c099196d473e34484210d0147362948fcaa27344e42a0515ba2b61f3a8e5c5190a7d3bfe32a8efea393036407c51c7823e143c265842ea38b00dc0c651b184461a5c34a87309fe346648d88ee701a6047405d80c71fe1470e27e84ff058547060a585baa37f))) (q (q (ReplayFast.packedGroup 6 0x39e29f9c4cb05054fc6143827ea7df4a9447c53ed87a601e2886c47d22194fae28c870a95774dac7748abaa7d3020452553e788b214ba9f2d38d12c14f8e42883ff12c14f8616b8ea8a7bf110c52d53dd88aa116452f53db880e100c1e78474a62319ec98842cf859e28c29ecc519180916762ce840688570f3c215535181b24d429ebc6f30a324dac9eacf090e154f4e28a8486a6f30f3c9bc842ea71f1bcc304938e93eb084c10389f4a62b05440fd4641817202ec40a931487ff11ec29b83cf08be19041ff53cf8dd643144b1900d8a6e4032862c44301021ecc79984f309de431294bc3cf252d4e361e7845b2719430604090c0a593021c96450bda79e110c85e53d1810242fa9e7c4ad08254f3631181e2a09f413c07d53cb879e116c8714533863219321ffc3ff0a653fd62be8f131fe94f26274853ea78f1aec1848734a78b1434217538d8a564e328ebc7631e661edc3e691d6a6574cac20053bd88a64ef29e1c44114b54f061c384ce878300ec1e053bf828e06229dec43b14dd4eee2cd8376a4ab036492a5231941248c450e53b99ace056c6b653b786aa259288ec03b22394ed6229852ea76707bc34153b18f2a1de24e9c2eb13a54ebe24b90611fa14b4618892d0a61f4c3c49153a381820bbc08340ab815602b49d153ad826a04c4142499385e6264a7a2d2ab1e894eae24a8922a7530cb46cb53a7826a04cc15e53a589fa1cc29d1c6bb062a439414281e9058d4e861bd843307314e7e0fd81ff273b013c0ab539b8b3616647e541018f721d9c08053998b36189a9cbc7bb090d4e562b48626946b28d4229843b149128d651a844114754e4e2fa82bea09f14ac287904f0f794e4628780f8a7170b6c9c5538f85a61c2a9c6c35d08011e8e02887a2a70f030448d50d9a1b210029b4c6fb26d14ce699c87cea1bb034486e436b86d64e1a9c5c6090e0d4e261b293879ea200f22aac5550c8a119427d84fd084e132439750db8866436a9c2cfbb26614e0e0a386bb063e0a0a9c0c92b26ff12944af537da07a41da9bdc2cb14a14de625e8512a6ef0d745ec9375a0ea4c129b9c51d1f694a36291845d251a417a9b8c45d0aa14dbe1e5840ca60b453498292aaa6db1884202536b8a3215029b4c64726614d9e222845712854d964a4843f12bd4d8e20e84cea6c3195499850e18c1e01ec870916ea6bf147c38584ef07d14d760ce81dca6b710d482c53598cde43929abc0c126ab0dec95d4a0985f6282299dc3cd26751f163e28512a6a70c4482a533f8d7a411a95dc081079a4cfa4f6c20d13d9042679980c101a20bd4878810907964aea9a8c2e101f54d3e35d831521c94d362cd836ea6970c44952516f8a3e0b648b753498a3e3ed29a3ce731a7208e4703534584620a829a1c14703194d0626f84610a9d4cfe08390872675404e35d831f0f013ca67da9013065d1f1637d8f29058617fe2ff83d88a673c4c28944a7925e0b8448444a581020f3428f853301a20bac3798105094a1d7c25387c4a67b18c4872533b8872103a835c44b079a41aa87ec31921f905061a78140a6733e2c38353378c061c1a99ac07b19494cce2cd8593077d4cc635d831f0e6d4abe35d831f22151e0639f910a8aab1cfc32284650aaa1e042a744a58a660f340408439255e040425287c50ebd4cbe39f8ffea65b1aec18f873494671bb43798a32a64f4c9c13d52bd8a3e4af2990c4fd26414cae28780faa6530e2c2dd5327828e23b2992c0d70a254c8e9918a2d05e6294a991c2eb05f22a02990c51101f54c7e30f81dca60b2054982531d9d0e092c6f94d139a2637a472e82391a414c6e5e88156a5eb157c97a52778aee15cc1a89276a63310bc33a8428a62f08e47385315850609ec35b8226a6272ce457d823916b14c46338872ea61f0d54493530d87120082985c0ad044d497685b805d03253f8626c8fe120c24972984c3b11ea20dca983c2331be94c161c28f74a6073cec28953018bea06aa97fc13303b14bf61198df287e30b8c31543ed87da13941f852fb81b21bec16152f98b3617cc31252f78bea189297ac5690c494bce8e88bbaa5e31a3c38052ef82920632976c081081d4bae0228060a5d309ec14180c5044d4b9e0a78282a41b1bcc3768a549a4b48346928d05045a346a972c27904ee133a971c6bb0e6943ce37990f121e54b8637986ed14a54b7e25a8512a5bb16642cd849aa5b7158c2b88624a5b30b4449450f18a6643c293cc74124f1474e21a91d2a5af06748584ee58c1e0b6c38347618ec23b9296ac389085d4b4e2948512a5a306740ff52cf8a6e0e047ba52cd833a07ea965c07104014b260468020a16f42dc0c952c79e123eba948c46325214b161c185ba9f673ecc88552bd8de64af2961c6190af9102625c8408a16f42dc0314dd19ba21a02960c30d22154afe1828340934b08044d281fea57b0b4c8b743ef8c1e01ec1f7529788c64a5a85dc3c521760f0a95dc07f085d4ae62cd91668b93111c1aa85c90a7d4ade2cc9175a41245d431252b58a263c3495a4f298a721bec79482c2a56b19541ec52b380be00f2507c4b90976496a4cec0d905c203e24c9c2ef05d6283a4c5c98b13262672958cd970a9a3a62745cd8b0a9a3a2a3fac20d040e23723e3c7c70fe94abe1e680810202421c20750e189ce4382956c22705094aae05c80bb0041) (ReplayFast.packedGroup 6 0x50443e78f8b12ee146437982d1271e1c2c484860305c6078a510d11724e614643e694111295116e5058369144224bc27180ff0a7a04a41b48a37124e24ac26985151dd2116489c87cd12163ccc3d9828f2182249418282111e064f2c1c0845b11c207d43bd835f04f62a5e34886a4946f0da49c68a371256249449680810a3242e48f64a3788b2110c5244a2186d224bc1b48a0b284a2884493851509a61f3c7c585c70a7a14ac49686ed0d3e4f4c9ed870494430da4505892f06d22884a1287cf1f161f343d98f3301fe14f409490011256242c8608925079e24b4147852b0a321bb4a0188f705c628dc54b928515770fe40f14a978d361c1451dc60303c528de20286030e0a1c2ca0b824d1bd5288622c84551475282e07f853d0252282c3e68ee9146e2a5ca13914b1442128c250901112d52886774936b1442416c55d4a97946e282c3e694111fde445c28c894a946f282c3e68ee901fe14f40948369284a509c4934a0b81fe14f40948f331e4a282c93990c3146e452c48e4a37946e3ba4a088a96946f1f3c7c5896b0a2a44a44bb4a0b9e4a0da451b929714163ba44934a0b88d21f3c2e3892f124e134c07f853d025224b4a028fa30672138c2ee8745225e1b8426486b30d360efc9e18a0a946f3c941b490c51dd2504451b50c586d203fc29e81291e4a431422f87cf1f1624b449789270a2a1d14800890b0dda0a3c1828649068646143425083896e420a862c92f284a1f3c7c58927125a501428a82c90d3e3012792c0ff0a7a04a43a2836909ba509ca1192731fde3c9422f9429129a25dc16884551d513fbea08894c9e4b3ccc86192730f9e3e2c4b1891d12ee43141688fef0a323c92a13c4dd0e8a11a42ee835d17b20f0c1df84c900961b9c1499020a84703fc29e812906d2508ca13942988be0f3c23d852b01d6039c24c900d080a185c97854278e8a24bc80090ff1215508e1b49423284b5044490542386d224bc07f853d02521f3ca028f8b059203ac24c869b27b224b2a02d0010e8a242c492828f28020b9c1a1527381a23e7c79986f524e54fee0609404a5db020422193fb0a5e13a4272849f020a421c9764b2396460b02080c4a3020150862748542820302040808410a83f1f643ce8f30a7b70d4c30193daa83b195494750bd8102110c9fd854305ce1f3439b8f330f6618c485e5419a00247b2a0ac105020e13cc254541188aa47f2a00c44320ad4fee221854320ae1f329fcc67d0cee100a986c34f26194f3e06c82e1221d2a3e26b84d3151d453e144914ea52b1374267528f863243928cbc64724c145762ef86e686d30da429e80ff060604a21b4c53d01fe0da4400c32702511c667998f9f0e2e1c64279926e87730bcc3cb879b10023e7c7e483b909513d4e37682d719170a247ca483f852250021b4c36901fe14f4094436985be20fca0a8369191625cc9fb820b08f1322e8cb915508f10da616f8c8b12ee25cc22c915d1ea61f348aa83689ea714bc2a191fd093e128427384e512964e34947896086d31acc14782fd12e6214442984dd017202ec23d80d90a563ccc3d990c112c214dc1e7938d0a261bfc37e93fb250a1b949fc83690bee17947a983872529457648d93870d560bec80087cd22ba150a645c47b01b214ac28c8c8b12ea45443e687cf279e3e2ca0193f71211500e16d94029917322c9fbc2df22a94b5e17f92d69917146423d82df01b214ac64593f7120a20bc22c85430f9a1f4479987b30f52430447f8537079e4e349fc851311f6237437f84d700b616fc9fd839f280f0d4c94253f785be0bf49d386b30a32501c9fb884f0a322b94a03880f1f92150c3ef843126ee2522a03c2db0dda30143859419048e4ff60e68c5699171464645890527fa23d2645c6ed05b6501c48c8c8b05f60bfc74e54078dda1464304870b27ef203c7e4915099170cdc48c82fb20de025464551978a32465c3e78f8b27ee25ac4ba938b8d3e4e2a9fbc6ed05b63014385869f0c12259a8cbcee927ee150a41fc2df282a02d441f941d280e0b6c8cb8478a80f1fdc4b58745192a1bb49f1912d0dda1464a038915103a41bc7e480970a854f8e28c84d3091520fe16f80d90a5644b441f891b12ee214c9f182fb0102110c837905709ce47b63e68542907f0b7c8cb82df225a1d1441f890905b647b241fc6ed0e8a0b7c06c852b2822135ca0f8495121e20fc420906f01020ffc4a1541f8dda146426e80b901761a6c249941f1f36205c40e8f8b1f921c142a186030862100aa0fc831121e11a42ee83bf20ea0502a08c6ed0a324dac89c87cf11ea3e2c16d94110e1550764b484d30a2a44b44bb913912354fee24993faa83716643525419a8320cfca085419838e37a2a0bc70504861c2aa0ac2df01b2443aa09c6ed0e15308e04f8c22a32f18848cb5411838e3802a07c69b18095036240847f0449408e39c86af20461b7ca05c5df052950262ef9114a80f24547f6896aa7870d4c9e953bd879e4b5252fd3c3277a297a9e1c453278544ee3a0913aa80b1aac77c54038c121c2aa00c6b30bbe283c372449989ba12629ffc5dd07854fe61e78537051e0bf416f80d90a56051c9fc818aa7fb3fb422c90dfa1be20729fdd071080d4fe69d385cf0bb23c4c8818ff4a7ef11644b3512d8e8a0a3c89650578f663ccc0408107020a12b482b53f58456)) (q (ReplayFast.packedGroup 6 0x35460e281b31aa152b62b8862ca9530e3c0314d759aea52a2a55c697044d35d60e681b31ae952a662381b51871529e0a790f4a5634ac474e481f85e61c62208c767103e1d8c3db80810c661042254c8170ebe1bd42548f88a94b138c3598291220d0d662c8835921f743ec09554a3a0ee03d2a50d065099d0fb603d860f07d9104e1bd843f0825527e3858f7b0e2d527637a871687df0f341f7501d8d5e4072a4dc6af0e72515436f54998d660a023d8c7b10e15525e06f8512a31b1b7c37190c9052928de8c68a36a92b1abc39d908ca92718c438b5491a2ca17922fcc5f907b1523e7d78805101e3ccc7e48f8909464daaa46c5970dbd522e2af85a90d4a1b7aa44c4e3206d50ee295943aa90f138c1e3499d8a562672a42c52b2722101aa41d1c323914e9635793a5271d09ee09a813104f5510606f86fb06360b0a3a5c5a70bda5102014c74b028500960148024a903164c312467fa8aa19faa3fc5370a564de2a3ec323011e1cdc2868511085e132c090524198064904372547b9e7617d403a81aaa8f311cc24a8474a8d308b473e476d8bd651a4036876ca8ef11fc11354758fea23e4102820b13b51e863d0807ca72b157c9ca5473899e51c61d4804b07194c76098813303f94ad629c871f256916ae2d591651e323efe26e83749a430b447df47f39a421fcc98e546f849a376aa36c2371cc9397672e8231048e377272ecde904763972a35c0ad17860bf411350b7806e42da89ec37b087e020489e46738ce65152917c027245e09a45c654698b16074c90b4fdf8f663e7c7ef84ab0e254dc62919370a8cf0c2c1a254658f621c32a31c30b02460d023c9c6f501a20be43c954618dea0bdc94cc2192532409aa2fc08f07b14fc63e68f3301a20bac7c480bf27e15176232906ca0631abc39d9030a8b71d0ca2b545989c2515e29281250aa551563fd86f724c1514e1449008a8a30c7c3874c078596301aa27c1f70d0d41f60948da687731e5c1dc875d1f3e128483e544d81924f22a1bc31d286d409681292730f99512e05480bca247448c39b54498c3a15f29d4cf51275d3ede2908f511fc115762c986e086970d2c2ae432da7520cb47db544785fe06aaa22c6af0e69180623e847f0a0e1424300406f8bd601ba314c1ad0c5139b625d8271196d37fe11c823d1ac935c66b98d9705320a7c6b84de5a85e359a6b9c299053a35ca68ec5af196f2e740ab8053099d31ae6f28c6b196e09341198d1c9bcb39b46f28dff047a37726f2c235049e3792736ccf719f608dc6834cb798d6345411d8d3098d7094412582391cd930be65b809518990756008800900c106fe6358c2f03aa06fc62854438cba2cf2a20c1430006066aa1fc511024150f60608106a8770b8c8ec51818616460208cc2ed0e2d036e06d8118a873339c7a08d76a86f0324047943581a60482a19c263044150c6a1882450472399aa18cd29045a347aa17ccf10472361aa16d3e5217611daa15d42b285a342411a8de6a85b092c1198d1ea857380469982391cdd50a65fb83951d45509e1c183c4a7cb138c270847687ab0f542174ee18cc2199477053d185fe4f428adc3cd086a181c8ad85429b2336449f25425901e3f2489554238cc6198476754218d22088a9b6c52b079e117c9b6541583d60762648c4432535072e64881caa7134a1c89152cba59606aa97ec4db27113a1e2fe81aa9ccb3a1c6f28e6d047e3992743d2fd1bfe08b474352fd84564bf2a02c53b01a64432a01d40d16ad4fc63e687d90f1e1e74150832f042e4fc292dc6b30522496a888c3090d761cf426e911099ff1384292854e8067499c352403182e2485a015c031005630ac0198c58805700ac0178cfea7fb37b40b38dc0a7cb35540bd8d5e99f333e411e8df29bfb034c08e4c91838e070c0e28c90839737f40e593fc9bfb317c0e48dfc9b2305c40b68d90a7b7359467184851ab543d65e890f4a7a718f434053d185ba0d02963c517089e150a83fcd4d1d2e0914710471b88f611fc35244158d761cda208c413082212ac83f410188864b043e69421020104160838105095a12bc27884f3082a3ff438d51d7888650048eb87cd258d4f260928ee6a7871bec39753998016001c112856b02ad0d2614983489a4f4f7452e845714f934866908d27049a33e2804c2e920114e3e270873b0aa5122e24584a11ef94bb617992eca71b1a6c7d753859fae4e1297cc5d70b9a3f5a812c0d10dea409429752ed9f3e3ccca0a52c7820e041425193c8a5831ecc79993d0a3af1d8c8eb87b7093e104a080c5430a5e1394080529b8a32150a85fc0811e661ecc82b82e70e6a18c485f529785e649d62219239a0ae1f3497651eda1921b9a8c2c04d22d53c4635184dd1e21434602e90d09327036494d498b9326262a211c50f08452f1e2718bc6a2770c3489d50cd8d6e4332862c3f725f1122626a8488a02f406480b50c1826248e2834c53720d13cd60178f34a173146493a477381fa1dca74ac51f1d2942d69cc84009fdf1abc39e92c0946f42d439a4a21870e10ba505c68707f21a0222dc45b144228dc4bb8a0b08b6288451b897508b23fbc4b58fa39f463ba27f7c4950d3625dc28c92c70a853e8e28a87cf1f1644a2792c519258e4daa51bd11705f249cc28c85150f9a4bb49f28968944303fc29e81291416116c5108975129a) (ReplayFast.packedGroup 6 0x404173933c90ff2194303886c90fb0204434821310c51c0e2b285730c4a14f42398017003a0244422844323f21c0c3a4904319b2020443448798a7a11cc00b801d0122211422182530ae615b443b83030cae21e4040886510d221bc58f886c90f315942b986250886335466b887f0cba21a445f88bd0dda41bc968891890ef15942b986251122226443088970102181c66a4497908e125a381c8c10e92458445e449790a64a842b28573092e189429e8473108a110c43b8f991b524a0c38188790e9236b243cc0df23fd1c0e16e8d9b0e064f446d686cf1b5521de0918877092e146442288a111562c7c8ad88af00f61bec19193ee90ef15cc24b853d08e62114221856d064e32443e787ad1f1621dc870887d0cae1d2476a887905c24f8243ed2a7042621f243bc8b123f24a9c1058876a3f322c43a49161116d125ea02883d108a094c41c8519088642342a187cd0f6647e424b541f89c60f128fcc84529e2403c271807f108647e44205405a5420b7c9f1c1231d9544c610087450ada005c16f9131225a44061498156963f145c58f4ecb8e8a519a1bfc2db27c50d2e1bf834a908f211422192a12202215c765884722561f3c7c588532202215c423800f003e02f434f93cf27b20b6c4174ecb8a560d3426e8fcb10a61a6c28c86ed0a861f3c7c587050c063b2a9f8c919117e22f47a988aaa543094c41c51ff833a0c6437d8577003e47fa24bc853092e20cc42b87cd1f3e4a2a846c6af0e724232880c6fb0a720d4423e80d9220147fe11282c6a3bf392c0e18dd2a3a7048ca3351cb89b6473267cc0c928691e1e72781b51d61094e129883d19f21abc29c87872542137442291ff088650123c3c78719f247fc8ef86af0e7a4fc48e984bb0dce18c4007801700c6211422188531082507c2ef8475159a472c04c87cd0f66104aa0fc56d0aca3fbc2f251d3801e005c8ef8063108a47fc2218cf90f0e0a4c420882b00b6474aa02c853284a211a9f8c01f002e4f1c39a830f0199477e67c86af0a72138c950873d23be441c42782111055441e2719106a3ff1e1c42551078526441a8efc4e3069a003c1a7912f0bba0a4ca5a83c4a3a73fbca7d45c989a617228b0c8450ae615b432c86330cae11cc76a4d739b2e35cc6bd4cf9908a1e1c42b82970ae615dc42987011096110c28c9117104e5094a028529108d2ef65de91df046208ec67c514785a2460a0e8c30d068506fe0e881bea1e73994879946f1cb943ce73282431cb9437e365942a9eab03a47aa50b9a1be409a848c2451aed3c3e34d90f28f0f094c7c3883c84a7214c1298787104e2114252884308d63bae109884e84a7094c425478784a60a5c42584e10a7611f429280d328ae1cec93b475f8eba1d7c19784a326d61f343e7878f0f0d204ea0f8c908ebf146416686f305d603447878f890ebe1e443c3cf8b054208c47da425384a6211441380d110a61bcc16685192172215c35784970f9a1e1c7998eeb1065125e8ff84970a851e1e18f93f084a7211440988530a761bcc166851904a620cc06494f5108e1e1c3e78f8b0e16180ca7c9091109d094e28c82cd0de61abc12988470f0e1f3c7c5870b0c064244a7b884ea1230d341a88e952502210a3c3d1ff2256125e42084310882451c4274253869a137494285290d36125c05a8fb504a61e1c4084813852e21142b9857710a61bcc28c870110ae0bb406994050a5214ac423884309a610d41e691d322c2204c3e6883309560c743d9909088d713843a1846aa123103c0649090a06b0a4481a54fb88ea2b32a7cc6af29ef1ce47e24e5f84320ba472f510d8a6a149406c910ca9eb137435992a0a9e703641924df38dda200a5ded1df177a08bc11c8df2a9e31acca7843098e7a0a3c1848342a9e314ec06492a0a9df142428184cea9db0b7c15e4a5585d62952a75c5230a9d53a626284bf01de039c7ab52c38c3e4b0aa73cf571f995396270873b0dbd3bd634894211e0e4ba400f8ef4a42717ac90954258a32509489454e3812a2e0a634cc55035e31a2a70d36b0942418a0a0c3c707860d840a0515d8d660a448ae54c58d66177c14886e68e7f0c2435d828f0e7a531439845558e7e1552872c6af21c9537e39c92aea2bb13843a1915ca9af1114a6b54dd8e863ffaa6dc4dd1e8547868f08d7aa9b33e1c47c54d785e6104221bc4370c0e1bb4a0986331fbe2012208c6330822020408254d5811e4a4a81ac0c90d6640d29d0c0932741534e34d9396a1eb005400d809126393d7e7af90f49de73bcc1634e259b8208e471254d18d62172c3734e29a9a238a40ad8deaa9a305b40b18dc2a99f02d407954cd8f123bb27d3cd771f4e3622a65c6b50445532600b801f019a4a82a63c4dd0dcd531635784e325f21b9aa61c1711c5544963579445224a1cc2a60c50b01f152fe18f830d052952f601b80bc87ff149c1ff51a9824646a2a5dc12306163fc2a53c8f501822312815c27104e6529a3c5c2190f1527ee4fd843b205527ee4fd843513ed197e2c9866d0c4d170615282228b0b16141c8865f0b820d5a3e4c7c90c6d52e61248d648b83156c3f385c0828b00fc2d2816b028952de3018d74a96b011c03052338b4a0104014426984d248caa59c5a5005152c69858f2f01e952be2b8859905ca1a9429480d91ead354635682249873354461c81af186d)))) (q (q (q (ReplayFast.packedGroup 6 0x3f2a6f6c17902de37b2894c4e10aa1444e26e8f80a21b1bec16351099f3e3f24a704e5f8512397a880d4391aaa08ec6c950f3845a08c471042bf857e4c0a866c0eb1dcd42d625f9388a1234a1c090475d81a20bac3ae832ea087032418e90d6a04b12fc7868fe4967b196c59e50178b1200bc1ab4bb5976a027c62150078b0e05dc5c64ffd8e361b7a7efc5272019395613684ce9c1f395464e81b91c1d3f4e12991af0cad3ede37b86f91f7646ca790c7f326163092737cd711af10a7e74e829f1cdd3c46098813303f50a7e14f8e4e9cd7181c7354ed39bea08bc6f340298b4a161c0144e6d9f222462732c4dd1baa1a8c36f453fa7aa14fa71bc455284938ae9cd86811bab165c2ca8fca9b8b16543734dc18afa05449744b459f7a1b3c9714b41a16a18aa595c48128ed2bb6937906294132824576437187620dc2308c65d0bce0f9c3084b1382b62c4a3bfc167243918d62f6922d0cc2168c3bf87950c692c4e0b38b2a95e72bcc5894b3f80724eea2e2c58702c216942e24b03871e019a23ec5a908f92bce59f825115e609345818b40968711ec24094bc967f2d0c6e08b3f0d9e2d1223ec47f08fa164c8894dc38a0e12f42a6846f263211da6e0c23f048a2d045798b0381d62c0a6dbc4b325bd36c629584049b5f169c91493b10c6d306660c809b18d931be63781c5039a06cc6ea4c6f98a2317c0d78c6e98a306d40e38c50965f07140e68b2e9b53091ca344d3185ae201a683c5990e352a3622a84591519335e23d92d299ab13548034c6988a21164545472d89921cb421343e187c2326c76283e51d8d0f861f08ed307c632921f0c3e107ce32823f9c7f317a6486c67d82471a6130966128e5d1cc93096a3690f297a71fcc90d823f0486341a5e7c5a7245d28de1c790f89413179c79f42b5856e0ad2297c52f0a324f524d2cc69038a06cc6e748c18522088a45fc36f21da52321dcc2f3077122f62668e6c8a671bec299488785d6409201ac035110d0fbe28f83ee86b300d41ac48bb89b23eda018c1c50061172628b85c8913b007444e435b8b220d6a037c1b500dd22de35794e48cbf17bc32f45c184c61702012c0590049108e28384228bff075c9c9407780ee17fa458c5271e2122be1299016915b4c744d240ab815202aa455c00724b9229e29b937891434d9c9b2489d8036442244cc51d2251225e26b93b4912b0bcc504435b806a0d6a389c7131ffa104a448d4c70d49223e0a88282911b1bf4866488b8a5614a41bb48878b22466c09548858b162e32058c2ab01623c1a440c1c7039a30da43fc239047a38821b5c52706d521f6238927b08e921ee43d815b02ce383243dce3702e2370a43ccdef039a31520b1c16310f205ec0bc8bd290f3058c5e7817d1c55058e0b1816502ce2fa243ac87502b6058c9fe487590ea05b4a6148759b8205ec6e248738a76144c260811a90df17d43ed486da3ce3422434d1db12da11444a948658266002400e807107912186227844b128d0fbe21c83ee90bb36c432e86611b5d2116202847506c2101a40ec23921211d967fd84cd1fa51c7632a947c8adb0c8c32a808f146e51f438e9122892f46641108d7a84a7094c2b6882684a7125c129883c892f3e1c24b425384a620e43b2881d10ad1d96129883910ba0bcc24b87650ada211400e8017012202041888cd10e86213a42ed4d710891d963b2883288231114208481da062125a3b2c4970ada094c42e886111322274177853508fa4a2c40e87650a4a49dc067905290c3138429a86af2991217624b903110a63d4c42b4497892e212a2b6c4970ada212a423c07b193915b6092856d108e215c39d83232749211e27094f104261c4419385251e424fc22b6c8471f0e216412988450ae615b42b2888d11560494456910d0df622bc32b8633041623e44ce88a10c4a181c6db485989c2516a423c497114e048c24b8253112a211c1298497112a0c0418185730ada195c3a291a8908f0c047cc884710f6082c45d82df1d95211e2b6801727a24404966480d8a2e5062381c07f26a5125e4238253108a007400b849701221c0c40688590c622174080886090bb18c4422844310ba1abc39c908b05ce475c432886d2322431c648485d8c622114221810110ca21b443786ed10ed2166221885910da226443188c110d244c445682f32471216642c885d10c221bc431c6af0e724f0a42ec8630a32110c93a929b0f9e1eb442e486988860b9c91c4863912240cc45b485d85ce0fbc42e886305de21a444294df113921a6819888125a2222a431c88d11f24a9c457485d9fde07fc44e819d1101216628c880d08861bb442c9239253641bc17382f30f9a1f3c3d987ad10ba41ac43181ff033a223c442914b1119217642e889090c741ac1f7887510e6452c47c485d888648e417988872266228242cc5730aca2194430885d10b218b4307807b18492036221808110ca218443690330a2e21bc376886910ee18c442e885907de183c03d87af194a20343a2916f10c521de28b83cd23ee3f7c38987cd094214fa434c08110da110c2b985650c5a21a442ec19d001e007c00e801725a207fc42e82e7219620747e48c9090d319c4337809519411c0e43c853d08e6005c00e8091108a110c12985730aca189443b87030d5e1bec43e8cd510fe21a44588517217921fe221887f2472) (ReplayFast.packedGroup 6 0x28c2a8dc2f305f2289aa8cd3892967049c6d15389a966180c9c48c950146025404f8ea9199a2fdc23b9193077a3acc3308eaca7132afc5528a4f137e2af428f9273271152ce75881e30c114d964df8607136918263048abd26ca2a9a916c1291b453d367a6922c940b19944ffc581296518263048a050c0e27fa3f8c5630fe1545e2fe8700933f267c4d0544787a23ceca23930eaa2b07146ab46098c12183c552551389223d5aa88d39b28dd05960b28dca9bdf07146f754ad8ac652b2447c6bd111d543ea8789730c1e2552a87c6090c16255a62fcc5f047631e29fdd3fb0c12182c53453fb9506183c53350f3833e43cc0ff52cf85f64fea31dc4630c764b3a8e3c30b2302023c8e3550d8cae10840fc550b8e8a0d0aa84c607126537a60e28de8a12314ec8485507a1f2078aa82c14b23cd540e02d88f2a9c7016c4704877886a21da21bc51f086d530616b89068cff1ce433f522f82be48baa46c4bb2919392e0478e4a967b160459e476d83761db2628c1cd18a12f4e1648bd2a7ab13e4a6048bd898222f28bbc1eb22ed4a0e1a79282a00f1bec9ea4027804e401a80bc3e7202d21be0eb886e8063161c018489d80222272211c501084518e631f86390c8a094c2be464184f619023c5c2f50f1516ae2af85aa8cff479433f501d8e724072055c6fb015512a617c84a897272e4c04c94e2aa0324bc17588daa9ff2f448f3463b89921adc31d4b9f812a2e7aa7ec3230c9953ee04a8cd0a78314dc35e93c0a8b7107c2675073879a41ca941c5650aee516a7dbc34f06a24a0a326cfb70c9953de1ae8402829b032c0a682809f830a447e04ef39e263bcc2be418f9ea2063a6accda51ab208ec6bd50db9556436c54a54f5854a3d02a78c20d11e153962279418a0e710cc83954e19ea62462a66c32513163a729d5c31f266209ec7dd48978a86225c22693ab124153267dd928ea98f1abc38e54c38f664cea4f6c21313d9525e7ea8fbaa4c319149304fa99f524b1a920c6b309ba0a44920549188f64e6c7ac548d899a406c0c186dea8fb10a41295477826204cc0fc546f9eae189aa36d2c327a551a615382a904fd519e35886ad2585283617882ed1419516e31e83512282094aa24c5dd1ec550fe25d84cd0dbd50e62ee84e31ec550c6148864e9e2f16cc78b5405841a23ba9fec45d20bd4fc6047842aa2af037c18b915695db3ccc7cf8aeca43f188c90f432b9d3a0cac744503b88ba40ea9f7c59b07854f9e02f818c823f0c8c08f919904a646ba08fc3230e3a023c266811e8e6b0c8c10047338e6a1ccc266943ea7c30c8c0ff53d58636037c16345858b4616129e8c289122d3e367c6936a9f7719541298fba974b3f5c8674a398b2e3c64a4847e9974a14443f44a35946a293c51a8a39146a10f452353c3887625229dac4e30dbd4ec60a58fd6a74b1edc83953938d06153434050dba1b625429c4c80528254de67e492c6a10f41ac84390dca6cf30a404e8ca0a6cb182c483533d8d5e4c66900925ea61f143428782c083a31cf40e853038dc21ab435252e381020dec21f90eea5bf40d403347138c661c4a29fc5190de60b4429f5011a4e61f349f384a309424042969c3a908e94ab627e850d08014a8622c90b8955b110c55652998c2e5122941c42f04a549ee30d81a103bd49de3108680a4df1abc39b525d811e07fa91cc361233d487617c80d10dea48727fbc28f1fed48a67548e91047e385290ec2d12531486e25184a1299a1e5a8a5d14b11c93e6e0f181d927364bda3c6c0770569098637686ab01820bec7cd881710323e2c3c687050e16505c13050fb85620abc03b851286b743ec1ad4f6d8aea159c7b651df8a760894110940d0d2e525a8dcc44723f9392e18b8e4a9c4b238c14488de9a1738946854e4b8c9246e20dbc4ff058906c68ef81b1036e392a0d8c1b11bf136a690d91dd038e36a290dc22d046247a274bce971cce379c1238e80a3ff2bc458c823d1665477662981cd1bc543ce92281f899e336f41288cf09d2f43cc6fa823b1d2d319e8ee8c66a3f312dc25c85baa3ef13ec27f8078a3cf18f40fd4179a3ce37d40bc8bcca3cf05bc0b68bec836306c48ef4e4b835e392a8f2c34f06a2109c1294cd5830e1a02501c63d0d0d27f628d8cd493f74c3c49049f993f6280c4fe844713f1475e21a887a8c7b1924129863ca367087c1424e638ad61af49564ddb9bb6071c73151afa1aa0f228d4c8811ac20714623519b88423f4a639c1af038a31ca769cc610366375a5a8d19b16a22b6a5b0d4311da634225a8c1c716a208b45b0519ba492466c598c1cd1661466e11681d316a146461188b18a2df318c0d98dd89cdf2cac7375161848a2b6a83fc339067a34a26f7c1cd1bdd34a683f8d29048e09246844d299a5209446fa50518ac2158c82881aaa2b746ac6054fa7844608842b88019035539be05885129847029404c8c229b4347940e381c51949362606c82c28d73194435c928e9af31bdc34687369ae735cc12187cb19d135ce7d38d731af208fc6a94d73845a08ac6ab468b857a1a2c1614ce99ae636246ab824519d135ce6b98d550496339a6b9c23f0482338a121cda11ae609341218d549ae7364c11f8d649ae335746c7822d1afd35be6b98d711cde0a6c6b747318d5e1cc28a5c8e706aa23aa899c50d0e5610ba898c52709ba)) (q (ReplayFast.packedGroup 6 0x325409f83b106f9038e1be8c9480df3acc0718e4e80d704fc64a81df071e01bc29e8e010b2201ac75880a31d520ef4756803102e21dc43ee809524563334759832b8ce2464a097c02f0f420d5a035ce01005e0e3c097901703a6156c3d287ef0eb201f4036806b1c9e3334195837d81463aa2195c3bd03de3ab459e8eb283bf325409f81df1d4600e404a908f1999077e195865903be325409f8e011c9a16441a487710fba028c75486790ce23ab475981710b46170a1a4ce01025600c40b6815b1d5a3a24719923d04ca1b4c7f541df8656077c64a813f00b201bc0f18eb107ce07344fb84d70cb23aa42c4853d08de0254a08840b199a1f4421091cf0f523acc2de85e70c220e743f5837d0f910cae0ef8ea900de14f423b41df814632520edc1ad0c550666312948127dd04be1f283e71d520ec475140e383de3332037c1db00de038c09785251ffe019c09fcbf7013e3252097d155296651d2071c1db00de04fc071812f0692393447c412f80de076c09f80e302b2149406c829716d22dac0ef8f570656393c316859b1d46380409781990ed10cae29280d916d22dac7ab862d0baa166489f80770a260aec7f541df83b601bc09f852502b23ac42f081df065605642f08c95012a333404f81ef19aa2fda2f0ceb11c9e38043b68c9483bf2da45b5878d081618220cccf490a8a3252071c19d1c9e06b40ac829719fe177c75681df1d6219c475985a30bda06643be80e31ed2161c700413f83b601bc09f8127231104fe09f915511f218ac9fd8eb0827f04fc1888291065504fe29280d916d22dac09f8e9d040e1f149a085e122aa1e1a3e2c13f1d3a081c4cf91551dfe1e1e4fa821305e2281a09fc1590a4a0a5c5b48b6b0f8a0e3c9a0878d1c9e178c75681d90c563ac43c3813f0cca1df407185568f8b05644cf840b22aa18ac75886090f0e1a2e10989048c1307ac0f68ccd1d66197430441df8c06077a304c1ed03ca3acc71985e71b5d178637d87c48693049c1a441db8c12273c037868b060e24e40ed87f506264e9c8ab819d0dfa0af41958265263e479a0edd20f0626095c32c8159028e38cc0ed89f9071e178475685a51e961de43ee85c51c0127e62378ea9040e27e20edd3a72506455c0ce92cd0dfa190c96181da93df179c31b468b8c12273c03791d30d1624e24dac38f08dd1a2e18b8e9d21fa245c17889708c13273c0378609241e26d2304c06f139e18244da80d9062e023c0ce8ef10d15273e03789cf245a43f417f8e9d11aa44b44b882fb122d273e03789cf245927b64f68a7d042227624e7d0ff0c12067417f8799a9da03648ac86fd2386447a399c3230c8e1cca037c06f14a601bc3cc8a0d063a3a748e98939041a40d44f782ed139d28363cc806f171e283474e8a911e53333404a8c94971f368c09189389523044c6d1479980de53e43cc4a8583de1a02535d4291d591e66037879914a704946d14449a4162a442248a9c9447067c8fb4799936a01bc3cc94c7144629f45278abf05da3a7418e8a4f157e1bd453e8c8b1231288e3cc8213127128365068a5305d2288a4dac4731d5226d45528439155d26d62398ea908a22a123ccc1231b4501be0378a6b245a14947ff8799136a2e3c7948cff22ba11940338bf71f12540c02d94e311d2421c4734f89841a2392794c5251ffe45740338bf71a5f24c402d88e2971f14947ff915d16cf019c5fb8a55919a016c46149b58f32404c91647998f32533452a89b48f3348b42928fff1b461554323825309c251141738b67171e43d4a2a949b21a64e4c34d82870c060cbc3cb87991e663e2c38393871f124fa40834b8f96ce191ca2282e70aaa24c4499890d26ae24d25b3c647288a0b9c2708555119623241298647119e208c46c851f28aa526c8698abd8d360a1c7944aa792a64edc4a34a8b945a28647c88a7e94d729ac54590ff1f0e24a44b8905b122d2a2e7c388d494d73fbc0374a55864a48c474e49b5935a0c944c689951d391d365c7851287bb1a7c75a406f9b460f743a6806f024e27044df89b526ca29521eec74d00de0f746d146098c56182475843dd824e0f7455e8aa708a23aa4357912708e50f764b683dd1482181c52ac4511d623aa435793e526310f765b38a550a3e181c8c18eb1100a43c4357925f2402166c9f28ea307ba3aa252aca6b14a92a162398a9d088a3aa2535c6af220e08444f24a5588ee2a2c22b8ea89463233c469835511991d36037874d1462291610988d69463084c4b989ab05d624aa4d5c92b1d3a3e444d549c5842625524d5c31f12311d3691689330e9a24ea4cfcd2f08e23aa23a6c93d0c0e3ac435784e1263101bea8c93891b4601bc4cd821300de266c64a8525146226844d6821108a2027c04a899512fa3aa45fb8ccd131a1524a52908f00723d444cf8ea280df3a740378eb1192a18ac04a9415199906d628f9412825b49cc48f406f80de266c4e282131342181c4d5406f9d3a01bc46b893b12ea24ac30180d10dea12a43c882a3032a06d40ef890480df0c9412b865d1d6607dc0f981ed199a38cc727804100de1df43a682110259265e52288cb132e0bb4a804997a9c6265a522ca3105e65402518c93f05f2247a4cdc99b2a3a295454249c5938a181c5188976938b546c53582eb1489266e4d489c505da266aa8ec2f305f228ba518c2f905e6) (ReplayFast.packedGroup 6 0x646a3b90f3004101ee0c88f870e8624ec39d807b024a3e1c0c882c90822413c5f2c2e109e3247c49f90991279104682782e11f0e01ec092852517ca0644164891f127e24f4465879324e610441188805266e40ea03dc73b1f0e06443a1893b03223e1c27890f500f60b24170891f127e24f44999183100a3e7c8518d8a80f706447c388f909e21d0c8278a6700f623e49fd862b188d43d67c381910e8624ec39d90f509e23e1c0c8893d03223e1c49f81911f0e0b84164891f2133426446550ad8516286a278cf8703221d0c39d90f512760b8427093710a4a44a421887d7059243f47f9893d127e28cc48f8931126a24341bd86330d56518427890aca1fb0b8438950f59f0e06443a1904f12751c4e49f8f65127e247c37a8712a13349cc49988050369362e48f902712192f9639d8be49813327c04f8c0897f71d0c49d4be597ca06443a18f8712752f967c38d8b17ca2fec09286d91f0e064449f90f52132513287acb93052a06340f88f69176537fe0f281e71bf910467b28410988337fc6c282511aa52fee82782e117ca3e1c36c81911882153449f8f6517f60c9484cc26b052242625fdd0f117f219a45fd50f1813e029464b4c41a09e0b845f28f870db206446208291127e3d945d9826b21331e7c471509781d25242620c325112a2ece620809f1765421e4be92371399413e0c88f8719013e9628f826097cb3e945f25017aa1224f27d2c1251319362e0c88e8a97cb06447c38e8b17ca3e1c192819104224efc47144119196104449a4713919624c449a8d8b010212bc3894d8b923e232c06888cb126224d4319913c97cb3e1c0c88e8b17ca3e1c0c8893f289a04946c58f69923e0bdc4864be59f0e06445f28e8b85c2320610588f897cb3e1c0c8893f1eca3a2c5f280a11901225644a9243143930f623d9510931b2ebc04f8c3c912b22544c64f65923e0be44654f61900a12aca614f4d83de46824cad199235d26364ca898c8d731ae418c8f11251e1ad490f935c97731b3c5dc4eff8f5a3e2c9af41918426064274fc69b280d06460c887430e7625d20c8c191174f084c5d341b58c0e06d25d3c2e10e86081c48241918426064221bc8d1086e233a0c8ce830e8606444cdcf531d3d06461938e830e861c444cd8ba71256235c164921d123208343c9927311de1e5c1488147065e064411886cb1772027c6254ba79d061d0c164854d01d63d4c48c8eff050e0a3449588d711de1e4c0a38191045e08c43658ba69dff0c9c388899b065e1e5c495927311ad3bd618c910c9d4306b41724e9f9fe62462741c7431cab084c4b9484784de3952305c4510c16211a5d3cd3f014a2e9a661c8c91256535c492463b86c618ea60cc51f12a12e0604e80a317012a2660c80930142330a1c9c393151115a62af856884e709c41394e2b897238aa546c55d1fca3e9252dca5b14c915a62b4862c94b72a34223843514b5393e2ae8ba49c6312dc26492009bf710e42278a6c9bbb091474147c98caa094c09987c89b5f36641ac8d5695272a4c54c8aa508662aba68ad44b099d33ee35793b499ab02bc1104bf19f2224aa544cea517e20e5474f4449951211225c7c06725d6138c01c83be96d32da45c74cb38a564caa634c4dd0d421b7a06dc0c301b52fce06994f297df0d3c1a8947c971f2e3c60f4029808200a25c7c09d19192dae00891448837106c03b4b69814602546654b3d8a56413a548cb21038a2b8a503ca0701e51cb6213872d070e446a546ca5d086629b22f5d0050bd5168e2d185ba8abb16642ae45ed806e17b2503c0fb01a604a230aca071761184e30985590c29294e1ed8476941b0e3c23b4a07987e024c65949ff808e3cda01fc03f13fd27e627e8f6493ef13f484c49f58a5640324e7c45718d10e4e1c98ea1072e2fba1c9c39107262fca4cfc44b089e278a46ec8911bba08bc67d4891845a091468a47ef826a3bd22d2c5a50b0e170c8d292168fc7335c35247e188f64a523e4c1ed0c991f163508c028f4b15ac2d8948a8f4315aca45478d8a7652823c5d0651e391e1e83281208efb0a1435b863c84530aec34b82288edb0a4484b476b902a0a023acc6b305291d5e038874b8122169c7b0465f897e1424397461181821e2a304d03d243117b681e80608bd716ec88d45e18bc22e2404a8b988bc3026404f8c1e8bab035405e45c58dc2433c35786f71121169e02680908b4712dc36f4591822604a22c4cf490e950f961f28bc102fa37ea1f2c17102de2fca1cec38f08e10d262d185a71c6106e61c7837280ab06e40168054827f0ef403340e3835a197a035c06b01c501be0368f4d00f901ae037806b192a0fe4751813f1c9a0e743aa8f3d06910e761f28eb300de01ac7268c9507f23a8c01783db012a01f4666806d07390f96037806b1c9a380464a83f91d4600bc09f83db06921da43b78f5d0eae025403e8ccd000601b472781e71c66056c911439d83de393a0b6c167246501be0718eb11c0201ac1ed8c9503c601bc719816d1d5a19940b88f3f0bce17ac75981e91c9d01be01681c70b1601ac1ed815b110a1da43b88f490e9e484c037416d827e0ef470081c7009248f40c288dd02da3a2413281cf285501be04a944300dd00062c385a50b8a1f843f18f5d0ed6050c0008b8c86fb18f4962427384e6133a0efc44f151901ae0358ea303be))) (q (q (ReplayFast.packedGroup 6 0x1f4c1f7434d8c8e0c3478887410c8e44ec186910b0c9a13f471541058bde105203dcf87020a0b241f584ad00f60f7c499893b126224f449b90170f4e306434f891f13fa1bcc3df407b80f6041467f83eb095a11c42708437267a14949c780eb0d5e11ec73292691fc63f84834834d0d420034172864b219e51145d2850d070e1ed421743df820a129460c84f3086e1abc03d84ad09c222fc67f83eb08e24cf429284310a360fb43038ca516f23b1c83483df13f63a5427a880487db041460c807b086e25244b384d506aa1a7c24387c10f5e0fb448282e112563e4448c85558caa4cb228dc10507d62712279c4370d5e01ec25684e1020a22fc1f5933d28ae236451888d7220a233a256c525086e4e3c07582c900f6041467f843107d64d042aa84e1127a1d9c2568fe30d5e49a41d786e70a6a0e843f080bf0d36399412984f30a3e1edc30387ab1146146a3dbc2c900f6041421b84e119fe10c4292938f07d64d042aa893d0d5e1d9c25680eb24d20e841d786e71fc6399412988a90a3513ce21b86af059201ec0828cff086214949c783eb26821554270893d0ece12b4075926907420ebc3738fe31cca094c44f851a895b1abc60c8933127624d449b9017010242fc34f88050f561c3425684f30dd643ba3d5c081217e0f3440290890dd61c323b3c07b09c2515c46585558aaa1294292807b2682041421b83eb2062271410993808aab01ec27083eb28ae291228dc6af1f7a19348678ba5297e4ec42dd44a59caa0fae2928437271e03ac03d8cff08621384a2b86af020a14d42aa8fff04a60fac2528555127a24cc4658c190d5e24c449a8937217e1a7c1aa84d5272d0fae21b855504a601ec2928fff271e03ac27094570d5e041429a83eb094b11ec73292691fc63f8445d86a1000e003400587fb1f661b9c3db94be87d701ec2928fff086e155467f843109c2515c082851b07d61eac3f487bb12b641ac25280810f72249c3b38bc5274624523ddc7e90d3e0d544fe87bb0f821ebc21b855500f633fc21886af217e0fb447f82e1124a3e444cd47e980f614947ff84370aaa250c252892105c2081c47d47ab820a01ec270945719fe10c421b85550a4a3ffc1f58c190d5e25444a789410d3e42fc26a87bb041a121c8a594c512223e4410389fb05c223f21f5c8cd119e28c446888d309aa1a7c4fe83eb0f761f043d987ab274241ca28dc55504a610c4357896912962364428895712c2146c1aa84d50ce642fca6988b68faf04943f447b583d607723d3c7d7086d129e3038904886f3e1c3d384a7109e2e9c253884f086e1ed2427c07b09c2515c08282c912762f944c5443780f61384292855301d6515c16484372682291442782130a3e2524495841324e6259c402940f1fc510de03d84e128ae04141648437109e330c109937e886f10dc46b47b59caa24f2253c07b19fe119427094570f6a24fc4bb896311b6081c25284a68f6b01ec67f84650a4a3ffc270945717f6338449888cb126a41ac1cc87b51eca1eb417083ef11f1338603d8cff08ca14947ff84e1040e33841798e8b05c23c7c1068f5311d253144894f1f85e612941cc89209d1723ec1cc88fe99c301ec2708c81a8ae3d4c463915d041a230a5fdc8d9127a252c4b082f306f64aec106938722ba23c2209c51f08252e7e28f946507d1262e47c862b27f64cd2427c2e1209d206e5cf8b908f6f53142ef818d019a48543618f5e8f4f04143db893312b23d4c48887a722ba1f0e10688e68f4f04143d347b7820a255a3d3c9c51265104e1aa84d50d3e1f0c243439986f641ac95d87b7095e206c83141059f0e213c49e884f00f633fc22e893508623bf4498846b09c2515c291810511961abc85f87a706f620ec41e8f73123e03449718f91121a2254a288e6524020a4449b89f711c613541a9805b073104164658935010224ec49f863308261ee43b381051d163d92427c213131601ec77e82c919fe138423586af08621174a2b884f109a25244af88d7217e1e5c10688ef0fae24ac06882eb25c60cbc37b86f9050e47b24cdd0131225262e4c5807b0592516467f84e108d610c422e897312ea235c4af86ed05e60204837905712321e5c40286b3065e081c14389050dc60b8434d892b1f6a437427293a50ec5262e03d8efd08d6252244ac31f0c991f5e03d8f728e8f02546704713812a028c66c44f193162252096cc9901463ae203dc73b0592266c3a3893f00f624cc49e8bfb036a20147cf812d05c2362c7f984f0825b1d1c4cd8c8080f71cec09687d70a4a138403d8f5121e603fc4cd874717f643d4031908f0e26012c78f412da1e6266c3a382c9127a24fc49b851d0d3e3014402812d21eb1d1c4cd8e8b17f543ce4cd874700f643cc4654c198a3a30623ebcbd901d61f5a879c525024a1f5c7ba499b8e76266a741c4d91ea240ec0314ba7842625d24cdc2130e86266c4ba43d7833e0f5a4cdc74313362e9c03d82c91d0642641768a4524e61e4c82d8797100a0cbc1098287042e13842928535109e246442686b3041a08c444c88ef2692259c0a689551ea2018c2339376a133084c495499ba13201ec29281251eea4294109899aa1330494292807b1eea429472a504f840e1a2a81dc04700963c8a7bac0d31eea005ca514f7581a6528c5b58007002a01143c54c478dd60b1a208c3a51ee9) (ReplayFast.packedGroup 6 0x74c62642ffa7162462171c4fb272109f651192a28457344c4488241045633da0efc5d1032622ac2ed41d189ce4b3a093c1df1019033e13e81d1019e0b8c09392be83a3033c18382ff03a2236217fc0cf05fe09f417183052a150bfe0e880cf060e23540e88f090a32033c18388d708b24a6c3e78f8b05c6033c18388db0dda4fdc46482d114761c2a0e8c2ff03a225ba406c9cf1532112c552434584f6370217fc1d1019e0b8c13e82ff060a542c4b693f712524b6418287930422085c9934343828e43240c542ff868a074617f81d10e224fdc1a1880d222e24b2406c51712ad0d0e067830705c609f422d8e8519c225ca0e8c2ff05c607444bb42ff819e3c24171827d060a4afca85845b0a32476c94d87cf1f160bfc376911722aa24ac49186070e0a1a7c493852909ba3e6a17fc95912ea45548a3892e85bb445c46b40cf9f0e3a54067891b019e245c0678f0905fe146416e89190e8a0d0c463911712150b7616e8cc285ff033c784891c819f033c4b78e95019e3c2417f874512e223541a1905b12510bfe0678f09101a20a446a86ed05c620ac17f918f042e3bdc800895312da31c427488050c0e505a415c9bf243a2fbc520482991aa2c7c1718ed2901b033c1a2cf0912e1033e74a8345019e23621a2c2dd019e0b8c13e8345101a1d14a858e8505ce048c7d088c909a23bea406ce95068a0b7428c80cf11924a845f84345819e3c24171827d068a3a1409188da868b0b740678f0905c6236c29d81232876034c1a2852909ba5244652892f12ea256416882191cd50d164978869284a25aa1a0c6071169033e067880d1e1203fc41440cf901a3c24171827d019e0d1474240cf901a3c24171827d019e0d1493f8a4e819f1464171827d0a56116c7fc8341019e143c1738ef720a63ec479987cd0fbe150c218845908022ae41ae8a9a901b3c24171827d01b22f941a182ff22b21d143758869105625dc4068956905706745f280d90a324a6ca0c87cf12b225d47c586070e161c1434d90b117a50d1641583449e130b8c0e8481b9036026404f8c289df73a4c6904ed381b24b5c9e74e9585c609f4a3148299052246a749c22328421a543714e8b984a3d043f94e55a6061b9a715c0a9099d31ce3e286a328d91ede3db88048fff31cc26583890ffd31ce77d842f0a1e1e1a5e7c46929ed0d0e13e8342905325dc496905b11b11ac627186b083a309f40e8479980ce4bac81092fc85f33864749817318190bde28b851512a109f617182f727c61e64143828f04fa20a449688d9270e25dc48d82f90d56430c8ca8fe890533fbc17b427d85ee09f47f7882905c61e6446487451ca920a67c3828f0f3220a4415cb1f179e116c17c8a4e90533e1c1478799068b2c7c22d882a84fb0bdc3a282e30f3220a41a2827d11910d163a2834505ce3e1c1478fef149e2c7e4948971243a245a527c51910561bcc0688fad179d20ae28c892f1216539449148298c42078a17bc79905260bdc527943b11e223847c388ed105620a44349425297623aa527c2f70f320a4c478828f0526237c63988e085ef293c7c3896f1c56293ca1d81231f0e0a3c1718799050e24b448d895710d2465428b8e9512ee1aac81382f71da5293e715943b05c61e6458f8a4f1f0e25b40918f8725b23c244a991831d2a20148148970949f2c7c3cc8f870422293a58fc28f163e3a2a784c28f1d152c7e715943b1f0e21a458f851902460b8c1438e95042225d4355902705ee0864769d1a310323b1e2518fe6963f034ca1d81230f3224ac4918ec7125e2c7c8c089249d8f0b8c0918e9581a61cf485380f89d17084448c4e5585a201aa715c28f0f32084448c8bf112e52afe6528d20937f26fc527921d157d2fc65f888d699c325bc49688d9202225da661c917118e2474808890a994b3d048bd8220936f113c4db46118dea1aac3084c739f22230a634d1f11ce50f7616883dc982731a45d5817d1abd0596639816f02c93006a0680910e96004c6a84bfd97fa027c64c4ba9982630042428ba898e72f340ad8bd68f330a3c16ec2ff05ba06743cc4c7181820bec8a98fec98d305c40b78bb697f737dc11c8e6897df181c7d24be586d226725e7cf9112392e9e6a9822f1aa92de64479384936f11644db434385fe0d0a5a2c24719c522b696488ac952711549ef4a59888629ba522c6d90f3d26568f18d8686170c2c4ca4a3183161b2c61246b18d62411a4fecbbb013e31324fdcef1044d0d0e16e8342938b11ec7ef47658eca11049e1476592be114c4a145a58eca3d34a20416182c216924cdc3d3288d00060b0800080df06cc03748a9897e22a24c5d30906e1256e5f791ba889311245494891847e2242468c6ad18d11f1635687c4917b131c45e48bf8af64a0a45dc31f168922b67db88ac915312cc7fe489f8a7642d244ac4c52049213e68394ae8fd301ec95847d398e23b4a3e0c15f179d1efe86486e48f77023c12990d48dff1bfc88147b9a2da4c040e543b985e60ee23dbcf9f29251ed62218a628f5f06b461c930123511eae3b394128f4f31cc8b74767900a44244074741838a30b21dcc79707723ccc7cf84e909ce49c228dc4d309e513d623f8fba89e714647c644ad89ba1b7a252c8950aaa094a238d2c10f9910de9638f09258e113c3e787ad21c10fb622a844f14b10fae1908cf887bf)) (q (ReplayFast.packedGroup 6 0x200c06c8c468037006c17382f310aa214c39c86af2215006e09a857310a2212441782c910d6215400d883690d70ee47c9832f10971a6c1438bbc80371bec29c852901b2335c06c86fb10a615cc2ba801b01ea0da493083d8905f21442b98853105e20e44118837026604d4425887f10aa1ce41908d21106120e609a8849106d20be2b9882f1072495437593a705ce04cc43f886b11660c2416a8c8b111122ce5f288b30a2e113ca0c88898622222243fc2d710fd20e641c8854917f0c74142487f8ece1464a09886d8c06078242bc133026a3bd2429c2131099212e17482ed10aa0c8441848498eba0a1c166830f0d3608c41238e5d177a03ac6a94843826a21066b38d87047636f241ec131026a20c4064949886431aec09881350642032414248398df64952419c125271d20be18b93a6904f032435993ac900304cc61c474790fe21b22bdc0eb066915dea1586cf18d515ce424807b066908ae11588dc866b04cc97f916d061106fe0df8573066a033c09981310aee3db40fd4577819e0c240998c6e8ae7033c18481330f4d06fe06783090aea04cc2b381bf0c4e1d140678309026606f22b2d2a506110f9e0078133228505ce5ea8e2d02e6371a1a8d2011f750d3e170830884a71d1c654410987ce254200fc0cf061220048d4400f90a615cc413800f107a094c00f845f1096042442b820706124db442192c70f9a4bb4324807f1f6d0426129801f001e117c42585190ae6209c09483510aee15ec1a785650e7204ec93086391616210437d932d282220e441981090f9915ce45f801e88bf1494a2e401f801e3bac41e401da2e2015200bd4370251003e067800f003e007400b845f0ae6494416f81ca8ae7033c637830888bf033c2b985650c5a117c313482d80f642a2400c33d1b411fd695383088faf00bc03741cb83960c223eac3250e9213c46d3477b8d3e1722345c2f70a85117e129845f0c92479228ac50f09fe119c20041e183c206fc18443418d5e5322150c2e904320cbc3cb879b0f1e3f241508540861314541a0830911f2241c48488f70e7a1a2c47a8f91043223140918fc719aa361a345c82d105e0d0448487d722221cfc4808e3711f50c2628a8309064e0b92315c0e91ecd14561a089090a2a231435786fb0fae241c28c90bd0c55145628a830905be23e4846868a8c670a4431945a585224efa187c519291d0c261a08909061e23e4184821329f22412187c34112120c2409183071f8e0c3c26680c31bfa16948bb88f7044235ba315d41d11fd0c2631583090a2a231447a94a705de0a24603821311ee40cc482470585ae453a315c515061223e418188c511ee23d47c8890686131454184862b298223e2315c303120e0b4447b43098a2a18ac18488f88c570c9c28a87d70a7a18ac48087f502b20a440948da3048633a46ab87050e72124c6d78d99071e294c1ad47058fae14f419381290a2a1abc29c877b0e0a23ec22a8d9a8ef70c9c3eb853d0ef644dc0948d9a8ef70a443eb85150a52241c28c84dd21261dec2f1869b0d42434c3ea87cf1f161c2437593aa8fab1f5c963915114011c165ec835d105e20b49ba462b8fae0c9c29e8129120e533c3fb45158682242223cc7d526d5116e29488091e850d0628a845b068211e448085290fae241c28c911711ee0b7c8e4451591f21f5c23c89010e2214f43fa85150d36241c9208f5311e9145647c845b05e61f5c6988906894f0ee4179832e88b7145446243418a2a231448387d70e22200447c83410d36116c3eb8519222e1bb447b88fd05be113c96394190f9e23d47c5912d094e1c121a0c7d70e22200422d8479120214a426e8fd101d623e428c911711ee23f4227941911ea0a3c896862b06822412400c7d70a2a14f440045158a2a240c47c8a9311e91456481851511f1240e23c8b1f12011efe09180d32302094ca5d4633911a283c3df447988f223e43eb8df3120d145681a87f488f3120c1938479120623d43eb84d30a2a44e44628907131227c43e68f9f11ea1aac16f90850c62471c47f86331d9624124f8cee90fad262647b8bd313e21f5c28a91171312034c8c089f30886509448349039fee0c1c46287d70a2a44623ebc90329b2240c3eb8a990d161384292874308d641b42328fff157e53143fa4abf85e603fca5388fd11fe4d5447d4a9992062afc4628a99120530768cc87bb1bf91f5e3eb8908957f049446247d792061cec4818525120e01ec63888f7183a23143eb8125157e23d260ec90318e223dc60e88f9120e0b5c03d82eb1d3a3e4418f88f498e3307447c8903120e0b5c03d8bc5292a23d446282ef06323a7260ecf8712052916522816497e30bac0608289180d2fbe37a82cb19152f4e81388171f1622644834b45824616921a1c2fd051e1bfc1a1475d8a320b343ae42a189d2139c1504141a102050258fc82f105a52ea55cc52529b92a6e0928a998a4a01ec8da4a939ea6241a52dcd670d9e3552527c369258e254245ac8b50ccd28ee1d283b5099d288e3a48dd8939f162c3e0415582aa4ca24dfd4231dba19a476a46679d92198c3338ed8916b19843348ed09123224404a809d1905224666480a3183920ae5498a5a9053492c59c480d968a339a1e8c3d10809176e11d8d548ba330fc0e18c368a371a7c28d41058a7230f49cd8511020a189a182cd671b76) (q (ReplayFast.packedGroup 6 0x77a456c00f11590d16007834496bb003c6394b53801e4b223ffc00f0ffd022e007808a8617003c1854b49801e2de25a3c00f27090d36007834c8d73003c35c463b801e18ea0c8c00f03212cf60078e4e8bd7003c2f54a8d801e2a32396c00f0e592cce0078b3c965f003c9d84b1f801e47523b5c00f0ed51e36007878c8f17003c3c54787801e1e1a58ec00f17492c5600794fc9617003c7794afb801e519a57cc00f243d2bae007929895c3003c7f24add801e410a44ac00f11292b4e00790d6957f003c7d9464d801e193245dc00f11752af600792c28e7f003c39f4aaf801e4492552c00f1f792a7e0079064953b003c7a24a99801e526a549c00f203914ce007853294fb003ca2a4673801e19ca52fc00f27a5297600792f894a7003c7fa43ff801e0ffa320c00f0c81293e0079304946b003c9554815801e20522fbc00f0bed283e00790c88e1f003c3874773801e1dca1e4c00f079128060078ff08c97003c3254809801e20223fdc00f0ff5272e007900492f3003c7eb4909801e3d1a3dec00f0f7921fe0078f128afb003c78a42f9801e15f2010c00f004105fe8138f7b257905d617c817f02ea05dc5f6417f82fe37d2413c82723d11fbe2af85610fdd213e0078fb30abe158432392cb0fdf06ac0088156898f01ec3a441cb83c6072a0cec19d06110a2e712828b051a2432170c38f0bc9038600784c7098201340708f2700410a0616d82d513b903160078529273611ec199801b00f649ac862887f0e9248ec42782e1050250847838e6f018a1be43908fd717a21fba140c3330a524e6c43f923b109e0a04507949080d3003c294847b275e01a43de484f909e189a140c00f24d60fe4730836b17b221fc199923b0d7e01ec3a490c50d421a6c294847b00360b840eb921f050228042658a4f0b6a014c82f87bd146a335c07a8721121227240a589789393297c52e8a6d087a29f24bcce5f1232083c4e589c9061e25e2527c4cb0d961afc2dd871f19ae283e073881c9403003c23d801b0fc22f442d9838b0f7a335c39081fa85030dac03d874908f6426c5008bd105012806007807b0a52006c06587bd13e704a407a487f96c21a84797926b218a14a400d89f305c2508478386b3018a1b9c43f8989292121fe007847b243e16a48b2850310fd27ce414830893e31d245b0434180360d024c4cb651672091457d4909801e133c3c6810f1e1520364068909048a52e2484cd9304a2355240ec909103a2e9a484cce519ce08b4671480d901a33ba483c599152d23de47b8b64920b1d2474b490392062c745b1823b1691240e48191911665240e116824716a524066839513283523fe199807b0e923a5ca0d86d10922524447ecb65167208b45ac48f79672091c5bf44a19c2a091c76b4333819e0ccc19e88f71f9a17d425048fb83662b6a47bc8f7019e0c24199833d187123e68cc8f99044a401a47bc333019e1fc400f85f520e21cf42fa80cf0a560b7c98087011e5a1b9425f84c5057d23d647a8c89047631d247ac22d048e31ea199c0cf06120ccc83888dd8bea1e9a462c513201a14e432b433385be0ccc1a380eb1a5122ce59c81c515d50cce00f80cf0a561fc418483330f4e17fc45980f49173003c8328ee691674c2c74b4829a73630f431385f51051226e8b08ad29127319c4d2822d045e216a3a6cb2b0e9922264448e49045a3912444c2470476390a441c33b052921fe1ed8cd7221e2ce45758b7b03ae00b40378b4690e314dc239880116e921ae00794d125850b9618482e522d9219e00785710036506c955885690bf2b740e28b1490b733d40d98c2a8aeb003c9ca86270aea17bc5d248578ae249ac3524855a3ba071463c485388ee049c730441189ba49ac20893ae90a32d741228af8909707146194849a4922b82413c1c5104d210e27b850501e90fc67aa8b3115b5007e1f8801e907b2c9c5948512907734140e68c329073144c6db84bf1b8a1c6a41bcb2f15b120c619c91a8905f071441381c718bd209e0e38ca2904736a46ed8def191208ec62a48079bc2384c1188dea9003201c400843908862a92403c44508a2116454e4801955e113c54f4579909e1f6a2b9c01b219a02cc3dd43c1806e0f022b3d09d08051506007918d0037006c0dfc1bf1075128e07582e1094330e41844479850e300a00dc57308f220bc428882310720b84417801b01d6128223cc479003620bc07582e1094320041844479803620bc07580e908f242844184479905e21441648573106e0a2412b82e908f10c860b08e268037214400d832109420b9c42a8f531062209c41141dd83ba0c22250c3210ae6214441782c9026a128c25085410dda34c44258f968a830c8442a44a38a320b2409881350a821f643ce832f050e0a345de8b610d361b2c403818b10e10c8600d857310a2146441782c910a6159c2bc86f31006210c1908479050e0a2441e4479865e11e43cb84a309421e247768830908704d443384dd0e723d0c55e8b608af3006c2bc885f01b2215a2bcc133026a401c41b456785ce21fc2b394f910bd159e17494f929be216a00dc851105e0b2442985730af2159c09a884900361a945de828710d6210c17382ef10fe537c441487f826604d406c910c90873eac19788930f361ce47e48a4f108521ae09a887f10d6215243fc133026a0b9c17988b91136) (ReplayFast.packedGroup 6 0x20cc5f8884d1f56249c39c801b0d5e3ee437b87fb0df213f403d84dd1cca434c4bc8639052a052c2f58dcd07060e1c2378686909b2fc4103834f213120ce419807b1f2225ba419c07b040e0d3c49448138c8e2a62308c207069e0a2403d82c9102618442538f5314a1204e103834f051203041778c07125d18fe26e801b0a7233dc86790230c7e20223f4c4dd10123d0a3efccf7232d1efe3df832504011efe0fe82a704011cfe1758f76827704ec28692608e7b006c0eb93151579199e28e8c048aab02ec23d8a350f1601443c6447989ba3d0c238c0eb21450f7e07580b90f763c721b5c0bb06d50ee62fd81aa86ff004c56e8220868722d43328666861f2b843f0430b8b760be2183cc7d186a08f465442fb833e01e215bcdd30366316a0bfc97302fe1494294852b12da259c102892b10d25092102c2b705f505fe0bf820512d90b6626e949082ff063c46b817f106625d2102c2b7019e063c46b82d904090c0e3f0903c85b30adc0bf897506060adc067893b12e6063c46b80d305b205fc4ba82e90ada204c4af42b7831e235c0bf8975109a034c15b807b040e24ec0918fc7003e12ec266852b0e7a400c58a830b0ada14349008844856f0c1c16c818f11ae05fc4ba8123056e0c060698ff885b3063c46b817f12ea0b24187897305a60b64495893b06022d12187c17f12ea033c49d82cb06071fd449542fb82fe1fd44ba42dd9dd21a7c99c42b783b6543c39e8eb0831f0adc0c78c78856f24ec0bf8975031e25b415b82eb206224aa15bc97305ae01ec0bf89750e7640c44d5418f92e603fc0bf8975109a14f415b893b02520b743fa892b05d63e44187875d031e49d448c82310492259c4af831f1af633ac05d8655015a22b216ec307056f05fc4ba89730a322134181873d12563e4448c93c70e7e155431889491142257c23887de831f3ba43e78f8b0f9a1e3c06882eb059a1bcc3ae934526e505fe15b88d712e605fc495905b1232063c28e82dc82ff25cc0bf893b29c225cc0c7851d02fe24ec15b88d705e60b5c6f9869f12da30147be8805095e3ccc1888107013a1fa216ec6ed056e235c0bf893b20b612a416689191f161c2434f818e856f0b7417d82b702fe376215bc2b712560c5c0698343069e33240ce90b0868705fc183c20712750bee0bf893b12aa4b1c3e68f9f05f6246417890cb12e50bee0bf8c7285bb2a6c4b642b782fe24ec5f7820598e624620bfc97318f2033c376817f0a56081416e88d706d20adc8bc82fb016a24641bf818e85bb0b7c29591d8856f05fc10282df01b214ac63c85190dda033c1b492750ece257c9ea82db201a365c38582b7296d081663c8519019e24ac16982051232409c40b8f8b180a213434f921d12ce1efc46b4205925631e428c830705b905fe63c817f1232063c26980cf2a1e1bb48ed82db0a5d05fe4aa80cf040a05fc495420598f214648ed820518f2476c1a1895501b2033c42687bf2302259c4af83df22550d0e63c851902460816a0c88d6831f08144b68c7912e61bb449d807b05ae2a6c46b82f3031e3a74188892b01a21e4c93984a90f2e20143c8832f054608c40ca886d0e0d063e102896d12ce213435983431fc61b3c1dc818f000e004c065814f17ca3c1c3b5418f840a25b463c896706863f8c36586cf1276213426c852500f624240c7940487732134292807b002200244844343840a25b463c893b00f60d0c103819f03b10d0e102896d18f2259c05d893b109a1acc4b982d700f628d440a903b1e4601442f04205840a259a17ecf9307720bcc34d8479065d08164b985191bb20c1c46b91171256036416f86b305fa213437f820511de0d0c3508632840b08140674dd992e61464388853d12761d2463988d70252445c1798da7062224aa639c93b206a50120d6c1ad18e51fbe0d687ee909f06b4427486b835a52b22bac1ad0ae90c26435830885cb06b41724579835a15e2414c1ad10510f5e1eb830884fb09f418447b9835a1ee2456c8ad061104160d6810496bb2d741844dd7a31e0c2255dcabb0611033e06783089b9f541c1844569835a15a235cc6b9061130f60d68c3c83230644184499b835a266a3f8c1ad0fe1373693b83089b8f4d741844afb95f60c2257ccaf9061137160d6946e9b83455c1844dbda4f60c226ddc1ad20a136be0d68fa6857f06b415f4da9835a51ea6c3c1ad1f992d060d68b409adf06b4a3a4d55835a4c02690c1ad29cd2af655e83088fb706b43ed4cf7835a3f0a4cec99d061133a60d68e8699cf4db41844ce5a59a0c22671d415061133860d6907099934f3c1844cc3a6a20c22652d2d10611328e9e6830899174c7c1844c89a1820c22641c1ad22ed31ee0d68f3a8c37186c18441d783ae0c220d0c1a10611067e0cf83088347068c18446198c320c22310c621061118b60d6862c835706b40d541e383c60c22311c6230611187e30f830883b307641844627835a189a63ccf8712d931d6186864c98e74b2c0fd4c71946a3d0a62fc7bb0f15311e9a5830897cb0c44973448b8a3a1a7c17986ed09152f56470805b12412f4e06791a906112e9e4068f07103922264448dcd1bae08c46e745899eba16225d2c33d1ae92d960678b6506112de62fd82f896cb212c6844b6383d21a1222dc6b3102a0a0a007c00f08b518ce00786328687003c1a141df801e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb74513895127ae2a7424e8f0e840b0bfc6938205060a4f2c22c8a66860b0c9c52c420592da29949e583268233081408c8649019e0c14329843100360c541e78af90a5610041a593dd016e0c1c1eb80f501a610ee22c845513650f5e29583cf0076436405c8b5307ae4c342144307819e0464324801b0ca62be4295847f040a131c07380eb201a1a5c34780a3060d0d2e23f852b003601ec7818361011a2d4c3de900d0d260d2c8a489f2869702a4a4443158c92482403d84c708622f1c09343058232192403d8869019e10c408c807b040a1924164834f098e194c318860300360f3c57c852b08020c1453f8a81145a28cc18a89a72646487438b8a19102e3e2c38388990d3629d4468849524823dba18ad1491a4d0c161e78649098e0c148a4808f08520e2484a881a860b02dc318860300f60b244e0899913864b841768717102e3e2c3858707113213a434d89bd28c21f14468849513220a447b742ff889e11444b64119840a18c430180cf02320d3c17f844f0f6a110c164844f15422a8c51f85190dda0c5217fc34f040a046417f86310c0601ec16480cf12da19b43378305087229b45588a471566147c970831585da527a182c43100f62aa45208a6505da04b4a2780a326cd0bfe2f7865925ea195a08cc2050c4201ec06786310c060b241a5896d069e0c1490685190e1620147cf844314de292408c8ab6840b006c32a8647040a1c7c17f8fbb24120d2c18a436980f6260405b89d886971164222834180f62572193c459088a29b218ac47f0a72180c295831509ba1a847e8862b1f950c5603d896d060a2ab403d896d05920b72182c44315690bfe03d862310010816323865500f6081431185990b2633ec22442058c8e195400d807b019e12942998b15040a0bfc1828a2f1cda2a0a182c07b151611045388a291f22285217fc9a7134611044d44205819e1954323801b162a01ec05b820505471164104c445031d08164b684431375065603d89c9016e06544b689b3087626ea0cac07b032a063c21e89b0832b114c22089ae831f01ec4dc80b714d9053603d87491bc9041e1548dae82073724679823d1b7d04065d08bbe817f32b465d8239198902de3088101123602dc14b83271d42040405f82eb24ea084c0c7896129be339c4bb924d12ad040605f80b701a20bac16486f30a321d7a05fc07b017e084c4b640bf816e01ec16480bf020225bc081897109161cfc11787928207537c182410180f6259205fc30529be02dc03d896f0de613742948327052e3a8418286b301a20bac00d82c912e21cfc3c9927309520a1c1468217046220143c888ed180a4d2438382a3029a177c92b90ab09ca254c30181950f7a02fc40a8ce7179e040c77c93ed12ba251c3b184ab00fe10fc87b40ff8cee131a05bc0b701fe04041a781070c220b2448a8969040a25ac7c9820904061a6c0bf883f11d508165e28739040904061a781070c223ba43e78f8b04060c54080891d123640cc17f4101820e0d3c7748203062a1f3c7c58101271605fc9b488f30bbe134a080c977269e1aeca0e86310202258218acee90f9a184417987191be64bb4318891b0e0623c2083c07b12ca0d3c182807b059225bc34f851d062a0bcc0838c04862b01ec1a7830506d2082c4b640ff816e01ec1a080ff062a0d2c1798369a6d225c21a5c0b700f60d0407f831512de4da44b8834f069613a41b48aed0f2d0da603d82c9065e080c143940911d90d2e03d834112de03fc18a936912e21bb41a782c906961a6c38481079efa20142578f330e32041c318820300fe4d4c476434b80f60d3c1939241040623b218ac341060b1844082c07b122d03fe1a0861100f6245c03d80ff064e04a41a7852909ba036403d81050e9220a41824105869e14a418a810523510d061a0834b12ee0d3c23d853901b214a4308891b269e3c3435d801b040623c4552863286970d0430882c9094e0a1c146891b11e20d3c104940902fd0d0630882c9069e0d2c34d8f930682247410284ef1dca1c1c4ac8369296e0a9c1548fc111e604dc1468a5a89df1844164869b1f2624744078fc926d6135c4a685dd040623cc269c29122290816104820486830d2c35186a106810d2e26e8529069e0364308832705923d0c07584d30c0a13bc29c834b187a46a2277c4ef069d181628c82f30f5513be193807b123a490410188f289a713747a180eb11020d3a243cad7038a2bfa206cf570b3618b21a5c52901b20d3c39c93690c7d02de16486390ff602dc1a5817f125a248c303844d25361f3c7c58eff1d3e4aa21a5c0b70ff618e449582fd859224b449189270c0e0b7205bc7fb0c72184416483db121605fc41a892d0a320bf44938df309a63ba440182dd0fee1a7c49787cd0f9e13bc37586f10dde181405b87b30b8e4cc424386310caa24948ce92890696103217ec7fb125a146431c861112161d94308890b064e1fec49686b30c7201ec164874905fa24ba3b2c4dd08f605fc295801b0a720c7c41993310c622a9432a88971fa212543b289250f9a3d54490837b0f664dba419c6f90dee1aec00d88b11f762d1c326834502a222ec36c85bb0932132c05c8e628c731fec31c8611064e01ec164890b125e24b42538f931be60a3434d8927248223823fdc07b125118e6a6f890b0c230c9c164825705de0a24103834f0c22) (ReplayFast.packedGroup 6 0xdac1ebc3d703f90dae06782950036052c0c08abd0d321b3c40d425d85ee187c30c813d0a76075c00d80cf04ba034c077829506d6104c0a58181157a11fc34c85130d9e0f64039881a882707ec0fc91e708fe4a1a1b5c2f7019e075c09e861f052a177c00d8afb069e186432c808706d607ec1ebc66f0ce20f067678ca11c2a058471d436ba9f24bc414a818102920dac0fa866f291a50d21b5d4f90e0215ac97880eb04ba14ec00d81ff021e15cc01e832b071a0e8421d432b861e53bc271934c85ef075c18e825d0192187c30c813d023214ec0438603003601ec067834f01a603bc07594350112020c1ec82f70e7a07ec2b5847f0d6e051c28986eb12f24bc413988af0656138c237427380fe14ec16486db1e8609cc34583790f9a1f3c3d98f8b27d60dac1068a7120b229a21b5c9e7267627aa195c6870dba22ba17bc1f50ef904f60eb801b078204f418e80c904ca07ec17b861f0c7a11fc34b80ef06d50bde03d813d063a075c1e0826503f607e4195810b0106023c2f7808725b64bd490486570b320d3c595930b01de4ad412a413d8782046404381d7019e0d3c09e425d8c92497209ed40d050e085c29d82c9284208847a0822319aa03bc005857125b61a5c34a917f29f25224324808f21f250d40fe849b05ce04f417b85430f9a1f643c4879d04ba0cbc5098a1d1436285c2098a10878314ec0eb80cf07820d3ca1082211e82088c06980ef0026002c2b5857125b61a5c8bf8649011e15b494881fd00c6055c0c980ff1a510f061a7831d0192223c29d8087003601ec59580d301de03aca1a8f57286e020c1ec85130d2e089c38082f9157a002c9c1859908e64bac21d436b83f607e4085909084ab385476b82511a8108261288d1e840b310c04a8cb482330814301811906460c7412a411986d604641028209069e034c03d808f08de020c29d808707822cac1eb80c9214243340778f5707b2144c34b82270016423c21dcacd1812027c62d825118610f5e301825504461bdc8d892db0d6a19bc39b43c186d6033c10280d300f6180c00d83c12146046c12a84bb152625b4109813a87830f041b58119040a08241a780d300f6023c237934d0a76021c0eb860301de03ac0878e610ae600f4033818103f617bc21183d707da1c7c70a8ed7085708ec1288d1887db144c41e8b4f04762dca1ebc0d304aa1c0444f828487830dac08c820504124d343018fd504aa0324866857325be00f21b5c119040a082406980830112023c9a6853b0c06506c683859910ce4b6c34783d929f2144c12a80ef21410826069904901a60d3c1028119010e075c301807b04aa0c8c2b6820927c204840fc8dfd08de031c66a924501d6214c1acc1810697308c566425580f6033c4b78c1904a9081626e81d7069e006c2948119040a0d2c191847b0a76034c7ab949106b203ac0888f43275e4bc40048cd707b219240fe8bd10d422af21accf7517250d2e069853b003628040ff812103f203ac25d85b5001d081623d853b019e034c2948f570036075c03d808f0112020c51a83d901ea4b7466b8591021e189426e847b1e861a3c30f94ff15790666284940d058d04661028087019e0d3c08c834b0a3e138c1a5807b033240d44f6419981a64b6c301807b04460954191856d08e60d6473082950d5e45d42b093330332132c02f857328690d66191801b01d6433408f84cb07810d0629484db29210466102811906820d2e03d896e86833f6430180cf0a3e0d04a7c82548683033c30181d7069e147c1a0807f063a0d2c32393310dee1cf21a5c07b1272147c03d82c912ba24a44b289710d3e0bb4a098f611ef90d0606982092092095603d82c912e204eca0988051f3e4a2c48b413b80f624e208ccfd90c32034c1a7820503ae006c03d80cf09b6453408c813b0022006403c8add079624e40eb8209010e01ec9e8896f069e01ec970851f229a136c241838f0c060b241a0869b173e1c341a9880b17fe1e1405a80eb04aa0d640ac806117250d0628f85290c060b247e583530f620fa2104c64727c104ee29480d30a76006c3c583d90f0e03ac66b832325e23f4208cc53b01a614a426d949108f63d5c047808901060f641044087810e04ec08c8204841314ec069801b08f6453454e8cd7153e1a3c3588abc840b01ec4a941198276081405b8119086201ec067862112da115c222834104124f2c4d84341a7e20d0218ac01b09b60dac1ae8bd920ea03ac183c0b918bd04ee043813b08b2063c17fc62102fd063e221894e8277021c08c843102763c04047842b08aa250209dc205016e046409d843b279626da09dc087040a02dc31088ce810f113c067807b08a225b417f8439010e04eca7c818e810f033c03d845112da10e410286030592021c558818f1566147ca0988051f3e4a2c50f9035041a27a2043c2ff040a02dc08c84310c06006c03d82c91e36438c1c08fd9010e141c4e089c30a3e504c4028f9f15f6138c2ee94492912521c9458039102a264217fc07b10c1081603d80cf05fe08142279258840b0bfc067807b02320814218801b089e29fc2ee843914da3c6c87183811fb2021c28389a7069e28b457d84e302765124a449487150200e440a921d14310bfe067807b0232081431084310c06006c1648a6914ca14641f6844314c63c6c8718fd9011a021c1e589a1069e)) (q (ReplayFast.packedGroup 6 0x385433b8087023219dc17ec08701d636b212ec087021a09740758d5c84bb021c24e410b8696316c6e98e0d1c2201b431a4069810e042c034825d05fa10fe36c86d322e50bf6034810b010e033c17e84c7087e32847678e150b3205c4018858724121dc476a87dd1ed50bf617e825d00d2042c04381d70e2214e4224810d22e612a45938c5b1ba6383403686351c221c7c7aa44a9810e042c034825d0892127608680eb0695112636786d526790bf6034810b010e033c27d85070a02143c7ac8599087e0bf4086443f898e45ca17ec10b0a1e13ec28385011eb216640348085010e45cc16c82fc86831e7c22942fd8a1e143428384fb019e45a41a792b526620bf212ec0690216021c12e8d7080d34b6c0858069290217c42f98341089203a447f85391eaa2404481434180d21b4c06786d90216021403d830382522102034c069087e042c042808703ae033c181849d06820d3c25480e909ba14a403d8871292112a62558209253e1b548678291095112ae294847b01d6039c96e93131eb112a619284f10a524d1c5b79096893b033c0eb8087010a042c21f806906064b6ca0d84958412122e0758840860701ec26386af251e0c0c0fd9175256e051c23b859b23960bf2181c4c70a720c7c18186cf0db60bf47a1852901d20b6217ec48b016e04ec0bf890d05fa3e4449e448b80f6232446988d9284a2352181c6af0a724b6c22480f101d20b64a0d93e50dc901a621f92f525b6042c0eb80cf00d207fc0fe848b08920d0426387250a720c7c0ab8b9d00a60c0a245c26b05290d0696d88fd08921b842ae80f101d2341c7ac4069887e042c04280cf068201a2229c36908a602dc4ee89d7284a2732229c98512fe50944bd406980f611dc96d812900d20a542244069a53e4b6c99884c70892082436a86c325b6006c421929f2662131c104941b23ea4534034444996c22ef436680c528350d0603d847701d201ec239853706824ae42f6942c8883033c263834f087908263a38208887f10ac9048599021601ec067834f089210fc2208746887f17bc97a92db087e131c32b87010a6e10645868f54889348242cc85ef25ea4b6c224843f098e195c3808b5916ae10647aa443f80f610fa224c07b04121106263843f8caa11ca104cde704123a0221ec4f1064a3b04703823b1ce510ee2d485af03f50f5e1eb8e05047a377a1ebc251262d0dae68b8cfd047634da085c34f06d610ac1a7808503ae033c96d930b1e5e47d494f890707ae41ec08543d7a5b63cbc98591f5120e0f5c1138019253e210c59584c70d66105432a880d04ca1b6c3a581f888570214209c0cf07d905f60be8dec87db01ec09443d7863e098c2638d290b322a5c26e80c486d74b6c11142f789e20b1e7608e0704a234e2085c4c701b733c46b34085810a042c06d92db069e428c11140db8216021406782c70cf219ec1a78b2b214650841108f41044600648cc80db0d2a07c404782f7052a34a2163c085010e36b433b8659021602141a78087214650841108f412332036c0f88d5d07da09446868c3102c234f2086c3d71c26378411e8d0082170434085808f010646dc042853b010e075c00d80cf06d60c5c06f910d058e3e6426384fd0be21bf430f867b14a6479c6b883c182960a521b5c0cf010e0214086810b011e020c8db853b06d6131c30c867b0782341c36792f11eaa39821f6cc9f1d9a058471c43d7885639dc11c8d3e8783021c1ac436b810a021c085808f00f60c8ca7c86af08e64adc1accd5d069735fc11d8daa86572d8474b92f11ea9043600d80cf010e0214085832b0c3e18640478083236e075c03d8afb021a138c2378dac821b0d2c851810d2146006c58a853b052a177c45486df25e23d546f2434b80360c5c06f82c71f32043437e887f2a0a0a52195c08f00f646b217bc18d003601ec23793e709c604f61d4878c8217021429d81d7019e427c94980d31e3a37f425d84cd0646042c09e82950bbe0bdc36f861925e2033c14a85df010e075c195867106d607f2195c6590d0e07cc1e042f7819e021484f813d03ae14ec0698f1d1bfa0c8c08582950cde07f40c08b92827b033c0eb853b010a427c0698f1d1bfa0c8c0858087027a19ec6b8413d810a033c0eb853b213e034c78e8dfd0646042c26684bb010e043637386790bbe0a2c748410b898201ec263810b120a2d842cc80f11eb1042e96d84cd098212ec14a92011eb2482429481fd28365232042c53b010e075c00d807b019e04f408692db0216039c82482f701d611dc23980b3068202142b6941b098e2ef414a85e327ca1b7c26694e915c243442cd802100be42ea17bc25d01d60cac19182f68657412414a835903f10bde26382739c2a04666a082391cf1042e0478083236e021c09e810d00f611cc12e810b021e044c08c853b03ae033c1a780ef01d609cc1f68d070a2509ce2b9807b011e11cc04192db0a76180c28486eb0be23d64380859b0b3200f413981fb256a45ca139c08f03ea060414a8273265909760758e60821b043409e808701d6398433d8b60821b187c30c813d0a76021c0eb801b019e0bdc12e8323062e0444086811301d60a540598afb0bbe104c28692f100f20f5c0c08149004200f419584b70dbe19ec1a543d784ba0bdc08980cf052a177c32c808703ae0f5a209c0cf052a177c32c808703ae) (ReplayFast.packedGroup 6 0xf6c04381d7003601ec06780c511122414a4b8fd515f210ec073880711ea00b40378e8d045a39d2073c07b120a14e448180e905fa1c8474b40c581d203ac595930b0d2e031426388f705fa0c22062cb2b0a720bf46d58d8f048e3572042c0690c36188c3108087019e02142638539018a1b643658bbd08920d3c59580e70036272c37b8721068a088a062c01b00d2188c30d80cf0c42021426389cb0a72021c097834f02fa341c36680c528362a5c3478e6101cf039c17e417d8a56131c29c8bbd08921b9459583f5097605f4390831f0556144a0becbbd165614e40be86970a26039e06a80e7174d05f600d8b49044504be00d80690c46186c0678621010a131c4e5808703ae1b3c36d849902fa0c7c09783fb07ea0b1c0fd84f5043d0b1e13281511faa2be210fc31f0a72006c0fd871f1f76194432a94970a26087413384cf01a651c40a6412f819e01a4310808502fa0a44263831f0d9e126436d801b0c46186c4e5853907b6021c0eb810d04ca099c13a81f910f63eec23f821d043e133c22984250f760e3c1b0812e82fb033c0348621010a1b6c367801b0c46186c26389cb0a720f6c04381d7058e1c7c7dd86510caa525c23f82ab1ece0bf41a082f7052e05f21a0c1f5196e4fb40c08149007a0f0c01080af1ebd0bf61fd8f8282fb00ac43d82fd02fa161c5c687691e920d041288c9f0a8a395a1a0cd11186201b47bf42fd98b6374c704806d0a8a3d2479a42f7819e01a43108085098e14e400d8623058e3eec23f871f0d9e525c1558f670caa194436d861b13960f6c04381d7044233542958013099e144c1c683f5071e21ec097c2f718b6374c7068e131c1201b42c1812e85ef00d417e8d3a858f01a40678621010a1b3c24c86db0036188c30d84c7139614e404381d700f61ae416381fb03fa1c84191814d05ee0d041a5810d083e4b4a1a5c52b055650cc806801918010d0600d82f70b76133c57c8cd50d310bde25e847f0b762be2163c069019e188404284c70a56006c311861b139601ec16385090a161cdc07a832302510b1e03480cf0c42021426386b90a561b6c367801b0c46186c4e58539058e132c2dc8b9d15f225e40c086990e6e0aac0f888a70a263d9c7af83f507850b1e03480cf0c42021436d86cf0036188c30d84c7139614e42678cd51faa2be40a5888282fb3b341288d3c82333984a108448810b01a430d86230c42075c00d808507f20fec1fa811902fa0b1c69482f70ad611fc34b8341118a0aae155917c83ef07dc8cd434184ca1294131950c85ef01a404283fb07f2188c310811902fa0b1c24d801b15f2194c2d8807b0f42138c23a42c78d2200ca0bec3f507f60fe410493131a0e00cc347851301ce37920a6c18d06810466034808507ea0fec1fc86230c42033c08c82092626341c019868d0d1e1cbc28980e702990466034808507ea0fec1fc81d7019e04642b5847f0d2e1a4434a872f1a5209d40be81fb03fe0b1c027939d030200f417b89930a250bde067834f167505f617b853b24d90466034808507ea0fec1fc862303ae006c57c80331a5209d42e08223087607ec15582ad0b6e36dc36f408580d2186c311808703ae006c9038e1516ea350412882391dae39e454b902d0d220c3c57c85c10b6616e40fd4069810e006c034861f02320214337863d0ce21a440be825485fb0944761417d80d20214338866f05f902160be811903ae09d4042834f1e8109d6132826303f509be1288cec810b0464137869700d20214067919704ea0bde152832484eb0464137869100d209d433d80cf0d2e465c042834f05ed09d6034811904de1a5c8cb8691010a021c067834f085509be0be811900d2187c0eb801b019e2af42e091e70e7a0f020bec11900d2187c00d817d04ea2a5c348826f09ba2af431e8afb0cee0d2c3e594210a52054496293a8869701a408c827504de19ec00d861f15f61a4431e8abd152e021c1528ce50e7a16e45e18225015e1f844288b2884eb04640348087069619ec3378449015a09d41138bc3054a1cf213ac17d03ae01a41a5866f010e19ec2248119019e491c1a78274889311246808e13049237aa224c4491a7e091c6914449848a0944747442b89e20c9475b8d3504a2380a13ad121003602b401b827500410d2e0be811900d2021c0eb801b1a5223dc18480ad006e19c48908021069e4c2c13ac69708fe3d047aa807303fe09d40fe417d823201a4043817d0cf219dc137830989423a42137c61f00362a5c34884dd061105f608c821700d2187c04280870036064c137867b0cde001457d817d1a0e2a5c34886cd157a0d2c3e594211e0e49ac0a8800b258a41821a5c06900362af408c82a519ca1cf49cc8b9d02a62f0c11283c7015e4ebc27b931a82fb033c37284dd02fa0d3c229426f823201a430f801b15f61b9c37084dd152d046603481190cf609bc2158de484df033c0eb808500d2186430f8119069e09bc075867b13f909be075867b0cf219c48909021006e006c1a58b43030207ec0fe908f07760ea42f5832504da09bc873434b8036062c88a825d09e20c948f0425d93962cbc39741198232021c1a5842b19da08e46bf4119810e0d2c730806904ba04641a78d070c32316c59486cf0d0e191c9788d5d01ce03bc943809519790d2e07580871b5a03ac12e80870d9e35c208cc0870cee))) (q (q (ReplayFast.packedGroup 6 0x834a6288e68933216423588ce859b1bb4179894f010233348378cd1059a24441888922891f11f455e81e0836f13f40db414190b201ec3a1845f09c2050416b8f53131e53145b341418dda250c040906f121e53147c4400d8012003400581408917028c5c3447d8ad6157ca824449834a0082220c2bb2a2d10fe290906c840b01141f3409d840a02740518c168833308c20c8acc887b41dc07d443b8ba20724a8a44338b2618b2215c07102660f9c40a91b282b72eb40ad8baa883b1a040bf441998462e021fdc5a916f10a8616582a087c710642fc43d78b960be21e0c2b119d108c61188247045a2d52118cb3504622c6a138c8f504e10dae6128bbd01d60f041b583c1184a2ef40758d64878330945de80eb048e08b46c2436b8462354a1adcc25177a03ac016434b964a2d341168b5a868b1a8c52f434195fe2c1c1168b04865726546ca4321a6b22afa184c0c919a9060e70381831d750bde14a86e0858f25445558433152901961c7806484e3314c1188c6084d30f8c2c2421f81920c4c14241f792f21cda0f9cd7d045a36320ebc1810785066e0e792051e6d060e71a8161193105f60be8c351a8a0584687417d847231f41908e7a825f0f5c1b540e7a05a1a4405885c102350316620926319dd02160429402810f12cc68386de810b2cdc11d8b7c80df528c02580470fc101a603d8937127a247ca12893880ab2cac481402d9b26176c6bb40258d2a4c2a00ec069018a00741fc8085005a00dc04380bd01ce120c1a78b43004a0fd430d862307b6075c00d91310d422be402a92f11eaa2ce45bb806f16e101565a18037003614e402a932d162a448487580210d622daa073c6cf2261021e04280e9018a00b45a18069003a0fd41fd8621019e004c0548087098e1b6c78283a920ed021e04280b9018a00b45a1802500d200741fa861b0c46006c067808713960154397932d0dee25e414a941b0302168a043c0ad01d60d3c24a92f1161e3d52037c17106b500d65bd866116ed00b60128085010e033c01a802d069e03ac0379343025d01be04280e901d60d3c012801d018a01a4310801b019e0a547a0818d02962be40378fd5098e10f4a468f1d03e24332037c47f0d9e1a3c58782fc805b0094034801d07f2031400d80cf005a0a540c6913102961a8457c402d805a0094034801d07f2186c3118621003601ec570913109ba1a8457c81510b76509c1c38474806b021401280eb182500b6012801d018a0214034861b0c46188400d80cf005a0154263829500de1e7c0f985b504ca09c47e98af9006a1b5424a406f818a033c0168085052a01a400e83f9010e05f4898848f00de09c4016807b00d2188400e83f9004a039c32985b3283e11d20bec0cf069e05be075812fa146114a073c0c5019e021414a80690c42188c30d801d00aa131c012808703ae006c57c865703ee23440fc94370622114a037c0cf00d21884311861b010a007402a84c7004a0fe41ed801b15c21b7c683806d0cae16cc3d084cf09062ce41ad8b7080db14dc9b1405587ea006c29c8fbb0ca225e423f8f54806b11fc29b841d0d5a133a016c025268606340f985b503ea006c0348af908fe00740628623005a006c29c864d12f21b3c17e82ab292d00b6067808500d2188403d834f01d637f43ea402580d200741fc80c5010a186c311862103ae006c06786d901ce2b8436986dd226200d401287a108fa195c91281f7083a07e4267826d29ea122a012c01b00d2031400e80cf0c421b64311861b010a039c57080350da61b740eb81fd03f6009414885e329ea1104075808f10f9009600e808503ae009489083bd039d009600d8069018a007406786210db201ec311861b010a039c570803507f20f6c0eb80251446318c70f87d71c1500960b2802518222f6c5c8802d00dd0096012806d00aa326c6538c65025616243b4406d9ca6396c71182690255015603680550eaa1d4479e8f49171a15640cd403587f2188c31083db0b5e060c57c85e5117a11fc1c783bd074e2b3c59c8b7102de00d2085cb59167208ec5bf40e7803614cc2528f4113961b4c36e8fd50a810076062808701ce10fc034862107b6021c0eb80cf0216131c70a8ca11cb20074767410b810a03ac0438dad003601a43118711010a03ac07380c5010e075c36794970215039e04280ad018a01a430d86230c42021c0eb801b019e0d3c29580eb01d22cac3e5930b1e8250cc2b5869704ca09d4851900d1fa6195c36c85390db60a4443d8f671f96114a062c08500d2188404380cf069e03ac0738d710f96031200ec01d0061039e0348621069e021430d8087019e0fd407384c7025e031474b412f898e341c3e5817c81cf01a41fa80e7010a03a4075852b069e186c31181d7003614e44e5812f043e341c36682fd0dee25e4390871f283607fc0fd83450172280402780cd17a1087e06780690c42188c30d8085069e14ac07383f5025e006c4e5853901d203ac05a8087018a525c7ea89030dca2be417e84b7097616ec3908b4902960a2c880412f81d2006c252864d1e823a5c29c85c50e5620e2073c08500d203a41a7861b0c46075c00d80e71a0e1f2c36086cb025e0fd40be8539094a2c5417e86f712f217dca0d85ad0b5e1f848c281fc82fb23f4195412f810e0214075834f01ce1f2c6b840e780d218841a780850c46) (ReplayFast.packedGroup 6 0x11ca0ddcc5b193a06ec63641a98a6a493a00cc1d504ba1b0c3678f7307e20a4c17287b90396320c00480190352338439981290eed0a4e0ea837b0da61b3c0ea801b052606840cf868f03961664a0d864d0f9225e451a81e5071617aa1f8c1d50a220a4c1bd43218b32272c29c8ce11b520c6419043b98f921cba149c6cf0e6207b486741f9906e0fc20eac63906620a4c2518037019e018497581d5009207e410082df0771128e31c86cf0672128c00f80cf01e2167445985888b3b141c38d8d070b39162607480f1019e16245e944a38c721b3c36983391726128c329865e894718e436786d3019e0ce429d808317a6341c11884a3078317fc1e081ef05fa1a1a32fc0cf17262f4c61c81ef00e2024489a82308ca7033c00882df0f5d18fe0f38b928c7303ac31c86d30d9e007424c8c2f03de079c6268db51ace21740b08d6c8c7303a407580f10da61b3c36a8ea10f4e368445982b110de341c31c82fd0d0e07bc61746398b321fc441486a48b1316646e244a3803a162400e84a31d4106ce57981af03662b6231bc86f055203bc07880c4846f006c35086a3061e0e2c17c42338466381411b8dde846709341198e708c6b18d45e08bcb046e2efa31ac63517c209345ee4635846608ec5fa462b82660782314c4410a251846a6882f88c1b2d4c96a802081c31bec18d8ffb01c237f2302c07b13e117ee03d81290bee2b340518b828bef34bc05b8a548be704a45dd45e58e7251122edd5031299175e0698adc8ba3278c22789e0897312e425b90388b9f1924047842c8b8b1ba411545b597e603ea2d4c2d5059d00a66668ead005238ca140c2d505b642b414042ef85e20bbc4c344eb905613aa2d1c2a91d4115d6850829489d7019c6978acc82d738646e5816b1799131e26e86df0eb21b8222dc74d057d07066e981c118b50b3e16d82ce845708ac689435189d60d4457a824b16310d4611a823315e1097612e807b039509762d4825d0e7613843579201003652fc326425d8e76138422d801b0b460d4403d857503b24cf477e85a90da617d435792010a721f2412e84c7264206344ff90768b5301ec2ba81d90e761384357801b0dce1c3c0f585a903da2cf42e780670b6916a600d870f09c21abc39d86e714ba16a22d7c2d70b5d17062db8a6105a228922dbc2d7059628f22dac73b103516be165892c86a31cec32f84e1003611fc35783508aeb1cec27086af2402116c2ba45678ace072454845a983da131a2d1d0b3116e006c22d873b0d5e138403d85390b4616a42e785d905222abc58e85b5141e40c423f8fd5044215b4009838d03da47bc2d745b58bf617bc0f045afa67a07822d4c07b0e7622dc2d185a9297e42ca2d4d4451ede072a2d1c45b116e175c2e6801b0e762abc58e81ed09c23bf499e807b03c113ae5a58b2104722bda22dc73b19fe006c33988b709d61384292932f0d5e465c3238781297e1bdc37c86812402506c12e845b0319160e34f86668ad3142c4ff87bc86b70b9c86642718bf61a0203cc079004109a65688ae7047a2b7a118c2690bea033c138801f05be21bc435862d1aaa166c6dd823106720cc419d835b2a2e0314004801901e23cb48e680bc86b704cc06792af0526213a118c26904e20b7c06785f50c5a36ec63d886b10de007c1ad8903177a08c47aa80eb24f2545a2b3c583152109c613882690bea033c43581db0c5a1664a8585670fe50d3623d80cf1b520d34a8b4271819e3934067833f087509a61bd80cf04d21f4c13885690b4609443a045a3819e168c67a4569819e03ac61c4269819e0a3c435839904d203a44804271819e06cc2b480cf051e21ac16f8ad90b5203c4074930b1eae0e642c482708b53033c1348c2b0fa6168e12489a50b130ce461c4569835e033a147c85f035e23ea134c0cf10d6506c29483990bde16642b482df003e00cc134833929d2224c897822700160dca134c52905be033ca58889305260cc4147939e805f00bc134427184e223d462a458383862b622bcc579039237a22bccc7f038631521b5cc4b186e08ec61d402d86d600b22b9c265247d15be35e93f30b7515b636e84cf04ce33522a7c54f06f5159ea358c248a9f153c19d85598e8a0cca2a7c0cf174a07822a2cee70996034c29583cf20be1c7c43943c9a332022c1e445339dde219454f45318bea189a290c9ff00c113d6674851289df03cc7fc80370f7910d621a904089db11f443f44eb8e721abc29284e120da19cc37344e58bea18a2269c6070bce18343e386368283498428687390c8a19fc2138e310281131e39d90ce88b71484741416782ce281213dc27b08b512be29585668957158442b44a9863623e223ec56f08f9129609984a4894315e400e449d9336033a220c69708810fee09983fa893331bc0ee446599c200721ccc7db00390dee8b681d8843b0c449d3887f05821bfc10e82f8859b04d434882f882831cb458f40c18182050442c88d881830304166814122ba246a060c2f302821d0c292846b01820dec268849f0a9e11944ab92bb12c10dee060839902821d0c2928fff08be252c1bd896087330e6427684eb259d0e6629886ab09621d82166d4f102831d0c2928fff02820b3424c82f30732117c24d915d1ea6244a24dc20d11d11266270874319010b363a184e108be1bb4235807b09320b3403f906f1222)) (q (ReplayFast.packedGroup 6 0x45649f893d121a1aac03d89390dda0a2c00d82c909ba045438a88171f164f6434d86e5239a536c266803b07bd045629484dd08f6034c29d801b05ce3da41a78a01031622ac0c990ab01d6052c031926b0fd20d741d8840d0d05013e18e804e81874b1c4ab4073927e247c37a893d1d4200740348937086222643db8682809f1acc06480d3001e14ec00d827f05063b9c8669435009e03bc061834f28d2086c15684990366144c0398021206a0384935803d120e412c03340e19ece1032061c6b301920a0ca1a81e71d4202fe00e81dc80831ce4007c0c300f61d2429d801b015e034c0708ea1003a045407780410862003c25d84c1099604441828513017e403420183d30f0e0d8445040bf88622004093895b077e00e47c74041808201ec3a480c3022a03ac0708ea101a602bc1919435061202fc19186af0e3a007400d807b0d9e0774086819f08e611d43c38361256502fe25d83231de21abc38e801d003601ec37281dd1cc2062c0cf81a103d211d46bc81de808301ec3a480c307d6045407580ef01c23a8406980af0516220c1919435018e0c241918ef10d5e1c7400e807b03220104891850d108a11cc7304041803a49146928d0b017e01040b380951909045603d874901860c8c6fe40e1869e0c6c00f91a08187003c08b810f00f61d2400d80af022a143467b801d01c2030c23a84770792411401d92808187045c061810f003601ec08c919f023e0f24239929f06ba02f208fc03b253d046600e850d003601ec1d8928108e60f2401b929e81c301ec3a4811519ee007438f84fd001e030c08784cb09761abc00d80af01c23dd45c783bf00be4a7c4fc80bd0fca424c3728979030216ea070c00f01c2043c5da411581c2003c08b81150186032408784cb098212ec03d87490d5e14ec00d80af0e6e04641a78309023e14ec2108475232614ac822851300e60fcc45c8037283d047e60e807b0e921abc39b801d095e108c7aa810d0d9e398208cc6af0e6e3a840f790070dd21b9414a811f0842046208fc01b00f6047c08c829300be11d208ccea109521fc40dd40e1801e045c08a80c3021e132c25d807b0e921abc00d8431060a1cdc08c8801064e14ac75081ef01c212a43f884ae823310c400d80af00f615141e48127023246fa193c01d08620454087801b00f6200429584af080a01cc54f4305886201ec3a4850d0e3e33dc213801d13f2200208cc05f171d003e03d87490d5e1c7403d874906ae003c1bf8069060a0c9c4b6400f80f61d241ab8ea1003a034c357853b003602bc29484dd0fc20c8c8668f43001e1b3c35187370a1a25e41c385b9237a15bc20288010231003e26e85b3001d0dfe109817e86af0d3c00f8ffa8333142c0cc424983ce3bc20e6c1cd18c22b6c41b8c51185608f41248c5286970d2c1ab8e7d0472351a1abc2510476346a1a5ce1b1a0a08f46f142b388064a1c34142a5a46a25ea124c2a918f6116a123c2c91e610746a0c84e903a107e629c853b16760c941a540af8d9602ba045c08b0f1502be36c80af01ff03fc5de415f82be2faa07fc0eb005902be36580af019e0cec16f82b301fe31ec08dcb2b104e046c98586971eaa07e4123884882370dfc43c8249107503fe05782b3067a35d406740e38b2e3dc2057c0ff0db21b2c08d80af01c620340568bdf266109de02883a7083e0e32071c0af01c60d3c36c86cb1e822032057c0ff01c60d3c08d80af04461a5c1ab832307d902be07f853901c60d3c595811b015e1b5c36c86c5003601ec13b86f70e42297497480171ebd09de07f811b266102be0578cd504ee2f7c20a411b81c60d3c00e80ff0d8a1b5c29c807b0e4e1c7c152811b02510a9636c80e301fe1c9c38f82a50d962032152c34f1656007429c8f4101e212641af81ef03d209ec01b8b9282372cac0698309099e046ca1a80ef084a4a1c1d38f190805038e07f8ea105520a9487280e3093103fe07f807b0e92177c33e85dd00ce17ea1bfc251109503fe06980ff05520dfc03d86c50db20c2436b853b1656459426787490cfa177c2ee838d286e0a2c047889086ff006c003837e81ff03fc24c410182022e845f0825117450d7e79581dc84ef09dc66a43578e6e1054a6542b3867619dc199422fa01e27ea116c4252869080e13182b2838f107c1d4846e835f2a7c569401f835e074c00f80eb0406041e0838d2510f247740e6822f1865041e0e281c7190e08b442a401f83a606bc03d80b10d220adc00f833d18de3ce4154810718f636ec29584a5080a1a9422089c523790ade75082a918dd080e3678da083a703ac0d781c118de0aa483f8ea08383209c41791dd047a20ea0d7c1af06720cca0d7c1db07b63a8406c80eb01de07040e9835f0fa606cc6908dc50afe166c96e84a3055a0bf40758203038a06bc1288c2c840703ac01582b7014630ac62c8c5d090a0e441ab86690ab629dc3f382030aad128e3e98c67047608f442d435f9d42036407781c101d60aa41af91ff038a09a21afcea101d6036407781c107e20aa45de86db054e01ec17290e503de17d431382b103a6076c17e900d021a0fb483c8d6f09960d7c10389c887e30aa410442e580f61d2410441d39d4201ec29c828f0e920aa498941c183b616742cc84651b8a17d414741bb9c1e06ec0e981c08527006c03d80d3011e046c60e84752472) (ReplayFast.packedGroup 6 0x17c609806700720184a5a814f165a28ec5898b0080fb01ec0018129015e01f436780999b22017a03ec07b000604a4057805f00fa1b6c27180670bee2ebc0bd8bb680fb02bc001807b00be04a46c8834f00f61d2494280af0006017c09488830d8e02fc0cf8c130bda019c42180c51ec62cac1338b5f267e133ca38809c80e740f4048405f918602dc4714041965618a2007c937127a3e8c48f400d9b5609bc6ae400381a6010400780031d42003444185750d9e1b1c075802b008731bc3378275094500ae80782a903ce087a006c0410522000c750800f01a60104367800d01de03ac015804318de0ac4154834b105e0732021c31720f2130429d801b0cf619bc72581ff04020ac415490fb02961a6430e8b0a8057003407580ef00821b3c36d86c700063a8418b800f01a614ec057808f0112043c015847d0332133c1c68499094619ec33782ad03f603840eb402b801a010436d86cf01d603bc7e8800f00063a8405782a9005619ec0e0402b83de1a0c301802b040e24da015c2c9040e04ec16e893c801b010436786c7001e000c75083170a76006c0578fdd29aa4a4c5008c1d0982132c006802b0cde30e415882a903ce1a642dd8aeb0c6e43ea015c68303de30e2006c4cb0d9e1b1c057867b0cea126400d82b10552069c0f386990b760be42cf836d06e20632001c041001e000c01588e3001e0104001807b01a6220c850801700561b6c36780eb01de3f44824808901060c7406486c7069e007429d801b015e010c56e800d03ea1a0c218806880571ce4015820d11e500ae0698883214203ac07786db0d9e3f4403d820d005500361428e631656089c26785710d2e0e3428983d908d20032021c8832092002c05992eb04ca2912015c8ed11e237cc47540238172536a001c041052200ac02086cf0db602bc00786c700e61ce401180030209008e00e8499033e06cc1a780d30036063409e81e7023202640804003815e007424c819f0366006c0c080031de2045c9d9400380b20d3c0c88f43003a12640cf815901a6006c057807b044206bc0978007004600e402f8003040219d4201810d089e06ea001c01d0b3e0d2c2968f430342196429d801b00f60b2403f810f011e07bc341811f086211bc267929b07b64a041bc838d0f9a1f443ec83cb0b421ecc3ad840f014e2a3c0e3810300861dd43bc87530f2a01f4001816713de385a021c1431e96010c12c825b162e12c20e3c8850b163cfc3b885e90bce1f7427985c304a2350a015c0af0082003c00e8499033e1b1c36d8073005606ce00d80eb1bfe15548cc94bd031900ae36786db0d8e1ce400e8499033e0d3c069801b015e00ac08c80b3035e00e40c6810103ce026604c809f0365046629d8309118250341109435099e15ac124808f24220632015c34f032202bc0158118832303141848ee6805702bc00d80d3003a12640cf813d069e03bc015413d831a00f40f38786805700ac057801d0b3e01ec4b784990342067c0c0813d0d06100c0f786490bf2255c77891df089e043209ec159003a196429d801b015e01ec33a81170402047c11081af021e023c044834b27ce133c237838d07b6168430987eb0fda1d3c7ae8f3d0f06221410a81031e960bc41748a568233007424c819f069e034c29d801b025e085c184940d0442110424b943501de079c1598117031901ce02086cf0db61b1c0078739003a12640d0819f02b20d3c1438659003602bc03d82e703da07ac0f28683031a10c408b82210232001c01193e7007200dc935859f069604f40e385a1070e11bc1ed8191036601cc30987eb0fda3d7479e9227110a313a039c2c9020a4a6c3ec879d065e01ca082c07b027604147a98970838f0d3c00d807b05920e3417c8ce70d321bac0dd81c703be1a7c49b8fa912c9077e03d82c903bd071e03d82c9038e077e4b78fa900e5071e1648c190e12203c4088fc90f3a4b1c197813a837725448b189570d3e248c792895283673054613823d1835064604a8191110a3cfc3b785e70ab6337c657858d19a506466558cb9047a32fa09ec11f0a76133c2dd811105f24a7c34c411f897a11fc1854119803a12640cf81590a76006c62f8021153e03ac86889ff069647fc6e1826907b6025450441178026002c240813d00c5013e0c681c70f190106069804101921acc0278ea1003a0c74824828303ce077208acdfb14c9013e02086b30192013c1a79469134901060278041022a01ec1648939127a24fc3768117127e24f4376807b12720b2408c834f023e115426b852f09e6180c34d82b71045047e03d8939059224c408f880f1f924a6c9638431062a24ca08fc51927b2504c34d860f23f5046648686ab1ed2362c48f8fa1103208647634115809e01ec020800f015e04544b88977123a081c1a7892f0542486c804411581a6006c03d82c9022a25bc48d82f1048e3e545f78fab0f36139c49689691f92150c221844f12c20ffc4ab411580f604547a98916822b1bb408a88051f3e3e7408c411585924f642c1869b022a3d4c48a41158dda0b2426e94db0dca1334353835b1f2d013e03d8041001e006c05782c9009e0a2c08a828927a2246c48e8df3122a137429490ab02324f6434d86e529b613341ef4119901e1d9c7e482ed19224a6c48589130862392a08ac07b059224f449f86ed1272045408bc51b126d)))) (q (q (q (ReplayFast.packedGroup 6 0x126201fc01b07bd007e1a7852909ba000c468801e804f0d3c29484dd00062344013801f8d661db437386df003e0d3c001807b03aa04a46b394b1285d009e001801d007e3af475d8665004d00fe1a7803f004f009c0bf403f84263da449f40278006234400e801b068a007400186810d120d3c29484dd11a211ec00d86df29b613140748f0d112a1c044588cd706be0f8a00fc01f02063a8400e86d301921acc069853b0036000c34080270a521f842d98808804f1b4c00e80030d021acc06990a32092032408981f503de0a146458a96803f040c36986b3003e3a8400e80c901a622fc064826b0242079c24c401f850e032412b869104c62cac117826501ce3c1c00592eb01de14ec26780d300060b2400f801d018a0e3c81b8f17024e009c71e8edb1dba273c70c4027804e387c6e58e1d02d6196c01f402782ee009c3b487711eba1f740a285571c7e196c72040c58a7603140938d2f0bb62f5437a82ed1f2e381c71a8ebb0d52161c9174127972230445eb8bcd181a303c32d81608207032435980d30a76000c03d86df08f2040c750801d02f60c7409082e5165615b48b2827701c6100c0cc812704a9066600e840300060f844a8807b075640dc5d48801235505ee18e817a8323000c40d417b80061acc36f85d320323a8400e80c901a614ec00d812102f60a140fa814f03ce023c30088ae82f7032400186b30dbe1774069812120323a8400e853b165615b406282770d09040e06490cd04c6040a0b6cd491a96196c6a24167839612640018b62829b1acc319407583564bc463d807482871d0c03d8e4c827b1a4486f413984e2078209bc0f30baa03e2097c69125d25082091c4e11ca904663f980031a51045e001847b09ba131c51c9284821b1374304407d8006359c09b807c80db000c42180f523ea13e43d2806d28e504260018da0820b03ac195410381d6000c420410184ee133a07bc73109fa1abc7328aaf0959031611684ce816f31ec27a40afa61e31ea055c0030876033a04ec6770cde4ca45754043819e000c021837b039617d43a28ce08087153c0218231019e000c04e82bb19d21a5c985889c813b02ac0678043013a08c42958003015a03dc19f87f28157033c021809d015608c4295800301f2048c2b38ae501f6403417e9169207a02f40488037083102ae02182310a9e44c4067809d0bea08c4293847b00060fdc1fc8ae50a260aec34b834d1681029e9fc8d86813b1444282850b09fe0ae46d440998df633a2021c1cb0007000c19d855900060cf45e9400d8d42536a001c00300f604a4006402f90fe16cca77402d8a6e516a006c043000602bc017801d001a00b43678291069e3d0405581dd06d63564278873902fe21740f781e90132357c6b08d4f19621604332816c8133027411d8db31b7202646b5409d9b02360c6b480998cca0582016c0af008600bc0068003032600dc016834f003a077488a87cb031602ac8f081e9014e13c202fc6a10d4628d40d182f8805b0d3c0168f412226457a006c02f253e02bc021805f069e026404e801d000601ec36386cf05220aac05580f50a5602dc27887390e6e19544008473001902de67582511b4902ae00180af064a1c9c053c73910ba05fa04ec02f069e017c017801d1ac2010c0578c3701320274110942104460aaca6d800b0ac603d4445852b27b604246ad409d8522010a04cc80d222a508202fc05f103900be017809900be029c750409982023a8202fc6cf018900be243807b00be46a43a4866f0cf63a8461c82b101e203640578099038a357c57e802f1ab90266243805f1d4230e415882a901e246a406c8ad506d60384367809880bf3a8461c82b1235217d415480f10036017c0168d070641017e29c8ea118720ac415491a901b207541b581c515fa1abc39c928f03b607bc17e8cb1012e3572021c01b008614e402f80eb013a1bec055847b016e007406c80f118723d5c0708321250902de8d4834e81570274001805f01d6010c057834f2352180c03e8c131b22220c05594bc80fb0b241b4807d05ba25fc05b89d6813b010c04e873902fd027602f8ea1003a000c07580430a72006c057807b0cb221743918655013a11ec26e80bb154a51e4151852117690276001810308a6040c001809c8207017c0218ea1003a000c07580af10ba1954151409d813a083c465409d816e01a202fc0430e72017a03ec985016e277202fc09d00be00740ee819f1b8e010c00180af00fa364440e880d174e040ca10800b10ba0c7c0f4827a8207260c05b89da813b017c00e8dc70086000c057807b0d9e220c36386db0e7204a4a6d817f0a724a7c06293611656099c13284cf0546114c43d902f0299017e0218ea101b21f7c00f80f5235214ac0ed4043800601ec02f8ea1008602740948101903a029e1548c38813b017c0218ea101b203c407591a918720ac4154802d0682341c0708099a3523a8461c82a9068200b425083db00f61d2433d8d710cde02bc04c8139038a07cc62285851891026603d8749235219ec7508c39055235c40518c368087017c75080d900f61d2405786cf008603c407591a9187219ec33782b105520d641b581c51abe2bfc57e802f9ac603840178d5a8087220c367805f00f61d24021805f0d9e3a8415480c500fb01ec001812880bf01ec00180af025201f404c88830d8e) (ReplayFast.packedGroup 6 0x393203ac5f519c216640588075061a2afa059c00306f617d467085990c5a021424984911c9a000c33d8043093a1002058c5f519c21ce403a408580060dec2fa85990c5a14ac6708e4d0cf6159c57283350e721afc03a81a50162021457540b180060364367857906f615ac3478691043a0b0459181e514620a045b4409d8386072462d408780360be2042c085146a506a042c153013901f625f811e80f719c4510846e80df267c2e8845513c901a60018d9c80ab000c7f5404180063092015c33f0155009e00181ca803f00dc086400da18e46e2001c00d00061e9c05f401d93960ee2006c02b033a00741bf800c801f0324773400d8056033c00e800d02fe0104034400d80aa003c01580cf00f6007c006802712190036037852909ba3754015801b000606840f38ae100fa536c00686d325d2031203ec47b0056033c00d8003017602e45a9807c80f714a400780030d5e511473287c880d300ac067813a804f00ac067801f0d66003c06980c908e20484a6d802703ce1b4c09740558056033c03d8939001e007401580cf00aa05fc48f893d126e146422c8069217224fa034c01b000603dc552944480ab120c00e802b019e05fc020c45900d1003e01580cf00820154007813a80ab00741bf404180aa07b4001932d0056068406784dd0d5e433c37b82230a82000c01380eb0081009e015802680ab00ac0cf8055063a021404394da810b006c07580bb060d015600d802b034214a4067801f09ba3754570801d03ca07b40f5819f08f6000c3df805518061f1417c85ad010a3ce44c492e4810b007401580cf00361dac05d860480ab00ac06780030da6080c148826d0216045a01fcee11dba197476d401d8056033c00d819f00aa00fc00e847b29b6008c94284dd01d602ec4098c5f003e1b242ee85d31fb600ac67380cf000601bc03ec1a90ead01be01580cf000601ec0948c2e803b00fc02a802b003a033c001807d29be50c403780d30206412436e8a8480df01bc01f800300fa0154132849480df00fc001807d286200ac00e80cf00f601bc042868480df02c401585dd007e000c0f780b317262c3c03780da816700ac20940b1807e000c03e943100560074067807b0d021a240f480858862021203ec03f00aa1964015801d019e000ca058681230e07b40f781e9287e50d4036c4f1030500fe02a802b003a000c0ea807d0d021a2401f806d010f5084013406d8daa1b0c21881e903da00ac067800300f61db4036828501920216229812900064ee2036c0030daa1db4361843103d207bc0ea802b019e01ec058902d2092114c3cf812900d900fe015801d000601f48c3803e80fb1b4c02ac02b034201f402a85d3010a2a5c00181050165015603e80550056007400d80030d021a240f781e90c8610c443a818b16ba00ac067845301a637f4090904901d612ec073407d80aa00ac0cf801d019e000c03e86810d1207a421888750316049c694864102dd01f602a802b03420074067801b0006177c2ee85d315c21b8c80d8c03024e10240f38167029e50d421884530166073c0bc40558056007400181ed0d021a140f585df027e0642020c1d5065500ae0158055008203ac79c80030c720caa02ac02b0082000c02a807d010e04242fa85ff15960e6468382b105fa2d8413981c50da600ac0208acb0562341c2ff85f507323d9c00182fd20ea11941e080971981021e077807d8082168a02ac003116500ae020802b1d410106043807d05be01542ff82310a560ce407a81d518f6000c45980411081021e03e82df00aa17fc118852b067203d40ea83310006006c3268dbb1081015603e82310036000c199861d18ea015403e82df0bea110497880fe80ab01f4118833305be14ac2fa80032276015468388b300e9015603e82df046214ac2fa800300aa22cc15f40858036000c3e284dd0c2101f616f8c7b00fa20c408d882280fb20c4042810701e201f2042c2df18f6000c79c94211b761a440588b65094a545c3f18849048a2cc444d407d85be31ec001810716a203ac0748839068e17f418692f080570584301800302d61b84153834f05620abc154801b010e0fc40e9853103b6042c07888b10056021414a900d05fa2f1c8b981951bfe4714299402b800605ac370834f0d660a44015807c810f021c2cd92850c3a05ac00182b1055e0aa431b816d0dbe042c25f851321f650e432482090d0e03ac9be841b172505b60b582a700060ac415782a900f612cc25a84bb1b6e43ec32486870836048418140878bea05ac1a782a905621a64157801b000618b457086df010e12d417e8a0282d70d3c15482b10d32006c0b085f50b260f5c6c3416182120d3a0a2c63d15c2470417c412780063a5c69482a91e81009e067800301de02545b082090da600740938681004e0dfc49d4127803a07740f781e9003a000c6608cdb19ba19940be40ef800631f463182391869039e00180c59d262d82059c00316c22a5c694406f80ce06140c385d9003a033c00180e901e200dc9be84991eea423c3e2806f07f61acc35787be807f033c00f4027800605b47708e7b0472386200fc01b0006234426e8529069e009c00f8223064a14ec0628295017e07940cf81a1031a3d4454f803f29b602cc11b8020818b009c00f834f064a14ec00184dd003a006c37386e121061334351830f0342)) (q (ReplayFast.packedGroup 6 0x67c027808f0402060440d40af815e0c22027d45701a614ec23780770a2603849f3804f040103861418dfe810b0c5c0ce84ed054901ee01585df0d02021403d80cf805614ac150407b8bbe1a0446e862c80c701ec031802b0bbe1a0436f80850286480414880191152033c06c820910d618b4a0d84ab0bea14a414780e0841300ac18240cf805613c419285a9019d018e01585df0d02480436f82910d0e006445481f1152e018c003800b019a061c0ce84f1064a03bc01b818d041214d422f846d1ebd018e01585df0d021b7c03d81f1283615ac9008a97115218646e682910d0e006400d93bb00c6052407a819d03ca067c2788021041214d4292845f22fd0826015907c80c700ac14885df0036063414584f70a4a27fc094820921d6133c1d4806285170a2c4ff8505059d0a2e01586190f7a0b3c145845f287204a4a51428ba8e20a2a167c02b0a6a0b1e09480f8851745fc93241f18bbe1a0430c8dcd2402006c29488d105f205141c5814b0996130c1c1818d20ee3d44208407b8bbe1a0490086df003613f428485030a221a3c2f882f9028a014c0a58383055e063200cc02b0d5e1ce403d81f10bbe1b7c3739197003208ba141c0ed046907c601581f129be0a520f8c01b00f6434c3238a7c83c303640f041158056045422787b4823f00ac1458295023d01ee01582dd00f6097414182c705aa0c2484681f0858f097439c86af1f8a0b3a141c30b05ba01ec12e82c70c6225bc16b82dd00f6138c26e87390d5e0974141892926d2422c9e882e7023e0cbc36a8797022e1ecc34f90da858f0c2c16e807b09c6137439c825d10c60c24494896f05070a0c163846f024d0a0e14190ed154e075a185c02b05ba01ec25b873904ba4984322850d0df617942178591021a0c2616b937a85bb53e4015807b09c6137439c825d232e144437d82dd060b04a410b42cf80560b3a16ec02b015e0b3e094810c815f0b5c16580af149907c6094899c815f00ac2e082d7059602bc521407b8e723dcc03d4141805624e203dc02b04ba137403d82cf09a2009c301893d005624e401593d705ba28aa05fc02b126101ee39c807b0282188405f41418056006c03d814109c60974415830480f7006c33984e3096e1ce4357825d0612187c31093110ce2186455f89790bd614340f8807a86131ce48c3430785a22732182c4dd0e720c1c18286d5120e049c9fa8e90860b00ac39c830709c613749a681271d8a3b5c2e0830506aa1a7c534430789c61ce412e8dd10dba0962182c02b14560b4453c413995f604e457043038a5203ea180c19d030d0bc6015828a85cb00ac14a42e38056238a16fc01b002200248b481f28593143c07d42c589fa144407c40af8b92093c8334003800602ba161c00307250b060018cb2827b000c09e4139800604e209bc003026d03f600180fc857f000c2da42bd800618aa15dc00306a10ae60018634856f000c2b34029800600a2159c0030b890ac600184ee855f000c21e42ad8006123a0dbc003036d0aae001843a8553000c8b642a7800629aa152c0031b8109f6001827c8547000c95142a18006281a14fc0030aed0a4e00182e283c7000c0f1428780063c82141c00307b90a060018e8a84ff000c97d427b8006375a13bc003157509d60018dce84e7000c5b4427180060f92137c0030bc109b6001861484d7000c599426980060d2212dc0031b790966001922884ab000c8e442438006090a124c0031ae5091e001829e8363000c0d8424580064f52120c003290508f600194848473000c6354235800650aa118c00319c508be0019320845b000c887422b8006328a111c0030659087e00193a6843b000c115421b80064a7210cc00315c9085e0018ff8842b000c647420f8006470a104c0031f09080e001877283ff000c3bb41f58006340a0f9c00312110786001857c83bf000c57141dd8006324a0ecc0031d35075e0018ea283ab000c6cc41d38006332a0e7c0031d4d07360018eaa8397000c75941c78006367a0e1c0031c0107060018c56837b000c6fb41bb8006355a0d9c003178106be0018c768353000c74c41a7800634ca0d1c0031cd106660018d2c832b000c564419180062c2207cc00301f103ee00180fa81e7000c0794187800607620c2c003058505f600182c082f7000c7524177800638ba0b7c003191905b60018b8882d7000c61f4167800637e20b0c0031761054e0018c1e829f000c162413f80060af209dc003173104be0018c94824f000c754412180063ab208fc0031d11046e0018bf6822f000c75a410d8006368a085c0031999033e0018e9c8087082c0bf402b8006033c726802b019e010c0138109800608ac03a8c24820f000c794410587a64c92081c0031b1103fe84389d3054903de0018d9a81eb000c1bd406b800601aa078c0d727d903be00180ef17f634aa077c0ef19fa08d46ef40ef8496462a029c38b099e014c2dd40eb800603ac6f582411bf103ae001824b1bb903a6001830081cf000c80a40db800606f42fa8433018b000c7268620817f191c34240b38d66133a055c59505990276001809d23d501d6001859906f62b942b385f50c5a02140598075120e127405582b50006241ca0d868f1e9d02ae001808500ea3934001804301560cdc8054075800602141bd85f50b3218b42b38ae5066a14ac03a40b18006) (ReplayFast.packedGroup 6 0xac4ee41c78056277a0e1c02b126506ee015890c835b00ac49f41a78056247a0cdc02b0e91064e0158a86832300ac4d641838056232a084c02b0649008e01184ff0a161414288802701ea03646d44023804e02c40c182a90cee08541fc809d07fa1ce42208109053e1b3c0118d55002245a41ae8031072e0abc15c40238162009c2cd86170036060c15487390882042414f803b0db61b3c5708677056e0864337887f00a6008c0c18441053e00ec00d84488307086401382b71ecd05e62718fbe804702a4358802306e9036e33b80da82ef00ac49e4175805613dc29d82c682e30f0c018414383ce03d2094c54d181903061e780bfa1c600c2002c19717f20a640024031806200640bc4031929a05d4015894b00621c443a48129017e0b5c0864031929600c405f80c1028605c2018c03102eb02fc1098166806300ac2e0802b00621c443a48129021900c605f85b7025200c40864129817e04a40bb81790cb205d40c18921041a2fbc4729035121d060e09488cc82f30dfc05f4177817e03040928213136504a605f8213017e05dc144871102ce04a44874177805602fc0bb8167128e05d42e084a682ef084c05f4175817e05fc0a1894b02e33d4c4874167818205fa0aacaf913ed050e3598019128e252c37682d70252233429d80c9201e200c4a2852909ba1f84a1b925b01123d6c1c685ad04e22392094c02b12960b5c37689471f26129c401869b051a251492088e4815f0c4411140ab8e86005a036c0172616098c2b8806d035a19bc013406da61615ac2b18267015a0a4400b86db0d9e1b64359874300360154091808500da008451a803700761e7c9ff80ab015e0b0c472406d8056006c003903d0bae47341b9863b149e01b409481908247005c037c67b004d01b603682cb05ae01ba08bc29f043900060bd8167000205da037c9d1149629448eb8a4280db00ac08a887b060e2772018c1bb004e05ac33b866f00d2071c2c38171006246947b540558c42009a014c029034d013e0a180e08053094408b4017816200ac027801b0052009c3108afb0c32187c037801709c62a3436f82951572015411a87e5233e03d4036828501cf079c40d406d80560c74118812923a217ca02ac691059a09941be4033813e04ba00bc06f004e187c00d8029009e005c338863d19fe234431086710c9203d40ce81ef03da048c67c8032802f013c00d8029004e188457d806f00aa187c34380e711a203d40ce819f00da048c00b846e824700ac14a811f02ea048a00bc02b002e04346098123815e02aa036c02b0e3614d4270845f024601b4137829520561e7c2d788e281cf009c30f801b00aa01bc57d8621009e2af435284dd0dce039c88e8275060204f60058f070469039e015801b24d60a540a885bb071628d4042c19f01e9015603780270c3e006c02780550c7a021455e405580560064027801b0052009c3108afb00de1b7c27084ad05ee1b8432c888d00aa098c132816511e602ac0c180af05da2f5408d406f804e187c310801b0bba172c55e806f09ba1a847a18fdb239901be01580270cf233fc00d85cb157a17743108029009e01bc3698295111a01541328165015602bc09780a3024d02ae01589d913ba27544eb89cd017e111ca12406f804e19e467f85dd0c4200a4027825902f201ba036c53509c2515c22f874a80c700ac0948248806700ac275812901cd00a6013861900362bec02780290cf200cc37384dd00c500ce01580290ce219e430f801b15f61884027806d157a0214a0d86d50a52262c019902102aa0a52042c02b203212e417b406d8052013c33c88d100362bec03384e3027a1b7a014c61f0c32006c57d804f0cb201b4042866d0c7a234403181930dbe138c00f80ab04ca03d40f7825303ea03840b8824d0051064e468813d920e17b411a40aba07e08d2031c6e1120e018a042c6870bba013c033406d8056186400d8afb009e01b434385dd0b962af423f80f5033a0a5414086d1015604f40fc819a80db00ac30f86190036013c336863d05ee2344483829500c7006c546903f0439013e2ef804f0032021414880b100c6060400d80f503de07b40ce819f00da034c3c39435006e335411a406d80561964036406380c606320a2c0d30f0d021602785df00f7062c031c1e901e9013e027801b0bbe1a04841855d00c623440a285f501e9018e02785df0c9e1a044838063032642dc10e40638aba138c72a404f8bbe1a04343829100c6013c36a801b096e470427084e301622af403d84fd0d3213ec6e680851e8203cc0c3914108dd061e0158128810b02c4180407b8056006c2ef868100c6013c27080b10c3e01ec06c8085058d01ee2ef86810d0e0a44031804f09c6137427086d5096e47040588dcd00362af4237807b01e9050e126824b1a99038671081c3049e342203dc02b05424df47a0818d0d32079c9e24063803602c457d404f8522177c34386810032006c36f920100c614ec069945700f6373430c88a9010a508497881f1283615ac02780e10a26050c047842f09960a0c78e41438d0e3734340861901c2020ca2b801b0d0e373407a81e5031a51c43c693e708dd020e041819f1e15038627d80e105be0f62070c4fb01a614ec20b84cf022203e2027c5df0dbe1a04900806328ae01ec30c8019003602149788291284222a46e68687030e))) (q (q (ReplayFast.packedGroup 6 0xd8c63e8e7f0112065ca5480a3024e09c40348e7b06d319840bf436785320a6c10f8e4706c702b43dd421f826a04cc10f8019048e0d8c1b2c29b0532391a1b1c1350266087c00c8c69048d086ea1a808f04350d865ab829916d9086e00b821a859732647038ebf234e3aea0e4cbfd0532065a093c127025904be051812e824f32840938e7903920a6413d801884374f242398801024e3ae410d82cb015a39e414c801904f6076c013421b826a04cc10f821a85971eeca1a421b84360062020c6c7008105861658160866f3b5c71d8c0b1daa0cdc70a435f867a106214fc29f09b20cb2029c03b0abe16ec02981df146a0cb21aed16b099d0c6618c801886b71fd400c4359806e52a213dc31704f50d5e0ce801885f71204283850b05f600821a8c1ed0931025e5c280971729026e01d81368127026c049416b803216bc0b0c2d102ed00fe01f841c813f2e4c07a81e7001e06240b0809f02d630dc4fe824d0d9e312a0b0c00f06a206245d5816113f90d460a18b9282c305841268bb8865712ec265832a869f0764195423f9b5a03de6ae80f7049a08fc6d586cf1b1d0d36894819a84ff0b9c14d827f003107d60fa89ff006107c616582d103e10d1e4ff80648687056400742f386861a0c0bf42c9827e00620ccc4f703310a3617a817e84b32c0c15292eb00c210a428389fe83c713ec16441a78a3a42ba0b4c46b02fd04a602d845702522b320b3c9ff099e0194184402b82fe0bd41a0401983c6248c29581a702ce0d1c4858929069a05fc00c892d125e096446480d31be6249c824903500aa05a401541e3925a0d340bf81e3003224ba0f1c1671252069c96387cf1f1610dc28b82d72826180c0f14259925e1bb40d382f302ce24a41a3890b10060b5c6988927094e1a6c146825911c1059e1a681a702ce0974497434d8426069a1a5c64902fd00ae0158066869313e428580fa868f0dfc49680191ea624ba1a2c01902fd0d06192833f854a0caa19ec47b02a50cee0ec82a500610ce60479048866f163c3e0427984f23542041c3d30105088e1488222866b130c78b42b38a0a15a208cc2b30231041629581048667145c21a4331871e11d2197c38f06dd0cb61c7837480630f1c018432b877e00c2193c36500610c96231803086430ebc018431f876200c218dc35d00610c561b08030861b0ecc018430b875200c2184c3a500610c1e1d18030860b0e8401842f58bba00c2174c36300610b761b380308573173401842a7875600c2142c3b7006109c61de803084df0eb40184265877600c2119c3b5006107fe26d803083eb0e1401841df870600c20ecc4e3006105ce35b842a82d301143cc415f8bc600c20aec17302ba2f240b48df082bb05740af41d58c06009a050c4670061026e04d8b8b012e2e6a04dc09b01423082049cccf192e024c5fc41998a0a03ea075c0eb03aa340411f819883ab03ac69141d387f24eea0dec4610061068e11981d9037a08ec0d141c5834203d2070c1db1b4100a6070804f005106ae26e80bc832f2f8c04f8c7c829f03640a7417581a603cc01b81fe82db0ba417a81f480db14e4036415389ba1e8c51a413b82a605b404b813a82a7026c050815282df065c0e9809b012605ba052c3c5006101b637d80d905f9019e0528033014a05d4013801f00ce071413780f50bea01c40f781ab03d601b20e2c54d013e05aa0bac02702ea076a0d9c09f03bd05d6052801f0cf600ca052c16d038a06ca033c3f90cf219ec033406da1ca066a034c4690061019e23482a70061018e0b08069072a0752012c06f003f007c052809f02dd007e0cb80a302d9003e007806700da05d407980370bda091400f852900c6095401286bf008105d607a806d01e6003c01b801b004e17d42ae8ae1161e091415c408d8c9610ba036c00f01e600dc03382e5048a1acc00f80638a4214140ba400f80c60b9407a806d172607ac007406d80c62e4c138806d058a03d431f8bb305ca4d84155819d148a03fa036c06d05ba0234120406d972609c40368063172603d4172807103ce1acc2d3828480db018c5c982c500ce03cc7a080f504ca07bc937806d0336291407f8da685ef1cdc142828085bf19ec0cd406380c60b765c9827183d603d20add26f0335018e07a898d00ce0bc40078063011b0aac0ce4067905a009c046852501e600dc138806705ba056c15b406787f2145403342dda14a019a138c55109be019a046c82d01ea035c54d808d05ba09c407a8b93012207bc22f928d056d0b760f58b9284e3009c2c980f5105a036431f879f01e6158c98585991536097407f8d58811b14940138007011a056e2cc859b05b90236416850b01b2144454d80d701ea14d45c981eb176602340f781e7004e17d400d8ae10e961cdc26f80ff04e2056a16ed27d026d0b3e3658118813302640cd42c78cee164c27242c38976205468e42bf87860b0c01842b9803e148215bc02725ee03d202ec05d00610abe0cd806a854b0e0401842a18046188214fc4df00610a560f780f4805700ac2d4428f8056271a145c02b057d0a26015940a850700ac7b44281805613c207fc02b01fd09d60158d8a84e300ac4cb42678056164212cc02b2481094601588a2849700ac452424980562872118c02b14e508660158934842b00ac5364209805629ea0fcc02b126d07d6015897c83e3) (ReplayFast.packedGroup 6 0x1dc1848233020a133a0b5c0f503ce048c92980928273079407a40ff85ce03fc09180d300da08b401380f501f6079c2948b3f083103fe07f81510296237c0b68139003103fe1738131024604f40e2815501fe051c180828081ff0b9c07f887f0ac905564e581f6827b166c2cb82f282731fd40bd40fd8c7e05aa065c59b02a902ce06580b281f31204a0680bd0575039ea2580fa811f089411c40898bde0f52037c52901f1015e07e8321060a0c7c13780f5026606840cf805704ee01bc0f380270b36074c95c815502d6001c0cc8089011e043c23984cf0cf604e2044c091064a1892037c27700ae03f403781d3004d01be18f82dd004e206c33d82b680af03f418d808908e609bc18f832100de03d40cf819d064e05f4099830501ce0634294813d023603ec5a987e500ad039e07e831b011211cc18f832100de03d40ce832702fa04cc18281e703ca10bc3ff850d030e056c979408981fa0c6c19382e901ea01bc1908305063e19640d0819f033a05f40998529004e046c33d802101ce17ac40d92ef011207ac07f82ca830306340f8802482fb07a40c6817d0ce2009a0bec01908e619540f882ae818f2b843c640579fa228d402b80c70196061c172824282f70bbc147406f82ea01bc00b40e781ce03d2037c06f02eb08440bf416b831a003a0aac47b22ce0d22091c277004e166c09182b6827b143c06a860c81fb03f413b89b5027a009c2cd867b037200e401d881b01e6023c0c3414380da061a09ec0fd04ee283207cc18701f103f6013859b07f206e419780fd0a9a06e4292803b198606e419784d9007604f47a141298b7e04a204dc09b01e504fe1e681d507d104d6013859b056d049e09386690cc60732097ca0b025b26fc0bf411d96ea198c5bd40798f7a01e2019c0331035046e00980b903e504166d881050a2504562678513056a1ca403a4033821e00ca082c69315f100ce089803280ef14ec03b40f1864a05fa076c1b70031038615c82f8818b1b9418384ce814f0e6c24f839e8107122c5f38bed0106029c2458be717da2b1c5628b87131a02545cb80c5021e061a053c0a709162f9a053cbe9004e029c0bf867b17d9029e5c38095172e198414a8bea8133078400c40838a9a2eba03bc535030d01d634995168013023c004406d804e000e07a81330012000c06384cb011e01b403a881b0cde19ec2164075806e52a4192895a80db000c00480f5011e04cc54d94c7033602c440d819f006e2a7a004c0f50012000c06480a900da043c0ba863f004e003c2fa818d03120a24a40406d801201dc00180c90152133426584c10976034c29d811d01da144c114806d026601d4083406d81a6047407681331536002400180c7099a132c26084bb0a7601b401b94a90f1a067c01382c703b6103433d832a80db106403784728013000c06480a9099a132c26084bb01a614ec2958009026a2a6c074810f00da2a7c01d80370132206a036c105045203c2004c003099a132c26084bb0012087c074810f00d601b403ac81b00ea020c01b82990f1a069400c4083a9f6326203accc7012a31f2036c12f0591002600184cd0996130425d80d30a76002408e857b00da00ec3c6810501e217f40418023004e166c313406d81a6002408e81250a56000c06484cd0996130425d853b01c2041407890e920ea17f433d82df066201b438f80830e6a01d405386270dca02940c087ee81c3034c004811d0af6049429580030192133426584c109762a7c01b8099804e14ec20c867b07ea0bf416f83310e3e02640528d1d0e6902b614d8a888133100419880e08013000c08780e8800750d477380ed001200cc01b804501ea009c04c83e70cf602b404781150c420a840018400822b50d40198045023600dc07a83e7015a002436781a3279204b408a80a3065207740e0823b035d04b6019943502360264022803725d60024013867b0cb2060409694a9013a0004180816a813305fca1a8033006e046c0968045295200249e480d30a7603d403883e7090202b40ec86c7099e0c2418582a503de02640ad92ad100205ac093c17b0cc2073a08dc12d024e046a096d4350066011401b94a902be4baa093c1432869046ea1a8033006e062c97540418d7e010204cc13f02fa026413d40338066058400c811b05aa0c0208dc03302c200640bb82db0601040617a8325067503860af80a4806703840ca8009279250d4069803281c300249e4943501a606cc019c53b011e00ca062c6d70d8a45940804033803e00942398033055e1c7c0f782fd093100ce00f8033004e1abc16f403380ce006c239833103b20abc93794ef0dee0c140ef81548013034ca1a8ee701da049c004800b006e031401980f5002e03840ce40338a7600cc035812d032e144c113857128bd00cea5581970066046a0cbc1c9003104be1b28c68818b049c01b800b279250d406980c501e904b600c8b2b06c1031610f853b004e02c4062862302fe01ac04781ef033a079c326801903921f2c22082211656095c17e8337088a11641098214824f086ca1a81270032087c0968363027d04b6058819c824f087c096819703de0d8c0e58089006604bc08d8127295209c403483690241065e10f8363048d04b610f8197025a394414e83631ce504b60f78ebf01122ff409694a904e201a41b48eba832f087c14c836703de)) (q (ReplayFast.packedGroup 6 0x6c01e854d0a8e08f415182450c46186c570874b172500f600d802f1536117429a8043004e03d4311861b15c200f440d8071067a01ca01ec043004e186c3118ae1005e138412e845d08d614d42958123069200f40f985a502924bbc3d1828b203e0802019c03702d500be07a801b005e00cc007803f02be03f201fc05d056100ce067802f00d214ac0c3807701ca01b40888267064607b4019819b103609c401f403387ea00cc19182de8067206c132830b018a0452017c0430a56048c0438331079e101c31180330136061c069822d00da00dc08994a9002a0e2404682df015200bc00c82d1020d00be29580430246021c19883cf080e188c04d818701a608b40368113006600dca5480150712023416f93bd0026044430d853714a616c406380ad029e00bc01b81aa8153021c05440c7856a0316574809515dd02b6069822d00da0c4c1e7852b23bd02a60bf821302ed02361e79133011a11fc4fa409b8066010c2958123010e0cc41e7840701e600dca548389008a10bc04d865505bd026e01980f3006e52a40228c2e8067027c29580430246021c19883cf080e061c069822d00da044c01982df0e421c9ca3f4033830e034c019822c810f0154021c027008619ec058407d862e037ca3b878680cb13e4283840080a719dc0134051802a00e40bd832c809b14ac30d83d0809327fca544047830e08fa00fcacd015a05ba002c123000a002400f8039020a1e7a00fc1230012001409e817900a2007c29a853904be2cb400d8049004a1b3c0cd805506ee0214638401f8246002409e81c5003e011c00d807c808f048c0e28047027a006c5704047808e00140918051027a05e40ac8166808f0024002801f10ea0144091813d02f205640e284cb099a011c2dd82e5010e211c07a81730401007e0918051027a0014029856b02a203d40ac8179009a012498d8131003d014e091813d000a05640bc8051038a04c4570805300920be40ab847f099e021440a4053899612f40b340518246002400280ff0f3d007e64480a9003d01362408c8901e900260268123027a071400d800908f611fc19680e080130014091813d009a014c03281650d962b0c0e2801b15c203d40cf8009065a536c0a984188013048c09e804d00a2006c0e28065000a0024029816505720bd418d819b01ce0552032c123027a0014026805100a6071400d8ae102f20564142920308f6019417c85cb068e05fc58886d9023901962b5805505c1014e07a81590246079c20c804900ca0a12028c04d024604f40bc800502b207148f98377037211ec15c82f500a204c457082f90d42014c0bf86d9117a047407140538262056456080c5010a0b0a028c04d024604f41bb91f3000a2b0c0b286c50d96006ca6d808506bd01360028123007200ec0828165148a0b3a004c005024604f40e28009004e03d40ce804d062a02ac312404d809a04d421f832e809b13840ac846b29d60b8436c86cb0ad60a1a004c4e10246071409e800502b2006c570825d0a6a01340dc832d01ea11aca75847b033e0b8436585ab05862a7c40a8fe300121e8c8b5404d824604f405582b7060e13840e28123027a00140ac801b15c214d415c82f908fe133c055817f050a03d4a75819f0db20b0c0ae86631c51002610081fd033e067440a8108800b048c0028009004b1a1c0964009838a048c09e809b018e3c440fd819f000a0bcc029807d0012339400c820100a2188401280ef03b21374197402580764ae4445811b009a081401240ef838a2b8400c81990f46007c01c818080a72b8403e853902aa49bc8fc8053045d01460bf812705e600641008f11027a01340f8818d0072011459f832d03360c249fe8090809b13740f8818b031a1b3c0228c70803f222c0f940058136031c672800502460a1400f801902be07c2002c0270012026c0638ce5003207ec0cf8201024604f4026832f24060cb40978621007613242d6817f05c208bc39b84570b4a001414090f0809b048c09e809b018e08040fd819f0012043c6728f11038a14a40a58051033208bc7a180fb0a1e01340488427099613242d682cd05ee03ba026c04d046d014623d8a35009a014403b8ae1099d052e1018045013d043e25b830d025e123408780f2825f0cbc196905f000e0242087c4d9030d002604d80c719ca00641008f11038a14ec00480d301e6043c097822d024604f407d8529065e0762097c22d024604f41818377065e00e4013801f06921894097818d03e104be091801f004e45941838677157a133c34a81c8818f026c09181c5025e0214073816d029611ec09e8039037207fc184801b018d05b6294847b01a6021429d812301d203d400d822d0222044c0138419146a12341fb804b022904be04d816d01cf07140a580f50266048c09e80392406222c196837705e601f411983090c4204bc29a8ae10566039c267412f85e600e409e812f15c2066c15985390e423d9a0b6c14b007214a404281c50036046c010801b024604f40b6817b95c240ea0b6c04b008e048c09e801b00de1414187416b95c20aca0a5c12301ea04e60f584188137048c08281390135041601c80ff81ea079c20c409b81fe04c4091813d111603d40f3809b03e6012420c409b81ea079c0138123027a222c042813102d6052c0a48a3500421ef417d832d2572026c05483f70126) (q (ReplayFast.packedGroup 6 0x7403382db02ed013602683450359013601580c712ee000c019820d068a256496387d90f3a10dc479802b206a2474a29811a806700ac0558033018e25c2019c0ab0066245c4b78f53028100ce055802b028240d410688ec8057000c0558187068a00ac0a08183035a070c0df8517089e4b1c88b81d10f9e06ec7c5834305c605dc37680330c1e0b6c9f5403380660d5c0778083021100ae00180ab030e00ac4a98207009a10e4225895d007700ec00c404d847e01340868075004d013605582d712dd00ae055804d00ca1f340288345030e0d0c01580550556014a032c0032536030a029cf3300a6258c040940127460b9c111891c80a7207c318805280ab000c1a280510156061c1a1802b009a08fc4da81d9051a233c46d88d90a2e4b1c3e687cf1f3e3e2c94588c7052202bc9c68f8080a3000c0558187009a08fc1a280f109ae47f43e687cf1f160d2c155805500a2233a02ac00300aa014c28b895880ab0d0c3c7805311e625dc382891d052202bc16b8faf01a21bcc3ae82eb2689014e1a1888703a24bb41ab807f01524c740fe88df123605241018df31229014628b80ab030e0d0c026823f01e247f43e78f8b0f9a3e7c26b840b068a208441288db11b2230c9458071118e0a440a380af05ae3ebc176949d0a7e09a434e84d2809b000c227845508860a340ec894f023a081c01dc34b000900ae47488c3252e23ca006c00d20e5008e0018a36803f0b6c033401d85aa019a00cc1d900550056172816280132e7491f80a48007007400c8003009a14d407a8133003e00240028039052a009c311829f15c20acc11680150612008c04282fb1c55008e004801506360064001801f0072007407a80270c460a7c099804d15c20acc81e822c802b000c00e8009003e00e400c80270c46013402894a88013007c00c801d0006013420180650582188c01b80092952004c00a84d901790056001853500290026004801d0006148c20083cf0a1e019402980a304ba043a004c01d003203d41ab805300120584093401f80a60064004801d003e00140b8845701fe21ec109818d05c5007e00e82950831000e001801f030e00ec14a8c2e803f014c00f8023007700640028003003a061c29582930801007e029803d0d5e016400180190012007402a86510caa061c29580cf06b60a4c10b8db10802142c311803b052a05e4039807d012603f413f801f1512025a039c03b00060024058921113fe01ec148835c80ab006400e8005255a1cda029c01900a9000e00c8003000a014c0748a9b00e6008c17f83508007014c00c801d08060bfc54d803d0646000c1604053803a014c05340b1960608cc29040738286033a011c727007900661058169003a081c00c8133057a092c05881b100e6115422180c104a1006606d820b0046002400e801905b60afa00cc12f003a082c01190750032011404880d3027204bc00e820b004641d400c80450122034c29d852b0f76120409d80b7055104ee1058023003a00bc03682c080330074105802320ea14ac06d816908020b041398293006e0b4c00c8186827300dc116412f803a082c011852b1f9d036e10381768147002400e834e810b0214010407d827605ba029c0d301d201f411640098012014c00e8cfe80a7036c0048053003a006c051915b008a0ac4097826a8147028c3318295194d04be03e818681b7002400e80a7a6ce007438940598a6a14e401e400980a6082c07a8059003a14ac06d8401001207bc20c4059803a14ac06d840106a6009c30180530b7a01641428457014e1ea43fc866b0c62001206dc053004e164c00d801d009a2b8428385010a1a0f4c1e7829303c6036c36b803715c2012400a82a7146a345206dc01d083204e40f7807d025e152c3a5405380a6036c6d0805481b7036c17f413d805e01b203ec11300d9015602a817e803301f400c405380a605fa09ac659073902ae055817e820304040bf41318cb211ca097c65902b504b632c834c823b0d040bf4023804605fa057c0af0031046e1808018802f005c0bf40db81b605fa08ac14d003102de14b80b68223173c0bf410f8cb20cd2084c2ad02fd041e32c82d88207040c00c41058cb2076a077cc470031039ea0e801881c70a5c14140e1852e09d206fcf730031036612a8018819b19647ac40c7a9f205fa062c241003102b632c94808153329400c40a18cb24bd204dc6592189023632c92da810f083c00c40838dfa006203bc6fb003101d633d817e80e719bc0bf40718bbe05fa021c185003100fe06c8018807b19640cd403386220062017c3170031005600a8ae113fd0076017803d0086048c00d825b003a15342a38217047a03cc3118032803b03d40138043033a00bc050803d08ba2a6c0388c2f0a92031412d801b07ea188c01f80730a22007201fc043024600bc01e80a10036096c22e8a9b00e203140ce852b080e08ac039855301ca03542888ae1007e15ac06285350ffa08d201fc02f0142117454d803d00e22c0c02180c50a6a27fc295855304b611ac32b9471099e033401f905480e7028429a8217045a0bf42a480370092272c03a4071808a4134a54403d805e11ac0bf8a9b08ba00f40ba88c305c623a4a6b825d11e501a617282f10106016ca8182e311e23d4c46f403fa5ca211c17e80e5043900f60178a9b08ba14d429580430246) (ReplayFast.packedGroup 6 0x14006800102ee000c379851f003a0b443859379101d00060008003801e09740a04001801601441ad800b0a7a001c008801300060054000815f0056071a000c561000e064c004926b03b2000472a40158a7a0024033802880070034009800b00a2180c29e8015007e001c1a981230006082489587cf00721eb4199823080070144091859b000614a40048b750081004e008803f00260c0c00b4013801a14f4008800724d6082483383550b92002412781d68023003409e853d002a004402d8046802304f429e8187001a002c003813d032214f401f801300a20a941ab92c70f9a3ccc06c82c5018a00cc00480ef05ce01a4124943d00fe0042009c00d0a7a001c96387cf0b8e02d4244806f0411002e00580df001f001c0d6400b801a14f401f800900160134007400b8a7a0024357800a801f01dc1ab83190085002e073805a800f003400d800b000e04940c19273100a05dc0b0804a800f003400d80070282145c0109117217208640c194370375002e006801b0026002c0fc800f0282011489581830f9a034c7cf90a101c1003e0068525001607e40bb800f0d3e007a005c1bf08f6006401181410a6a1364317800f00be002c1014023803203cc05c80bb037e006c02280210306086406480dd011500660dd8019001a006c07088171f1603cc05c80bb037e1eec62f827d257a05da010c00d0a2e0f34018401b804a046a00cc18302ee003428f801d04c1005e02b859b004d003e29282a3003603cc416809f001e035401b805d00410036002800c802302242ae801880170e240594001800a002c0a08035002e1b6436d86c70002006c012801108f614a494294db0176048c01181f5005e080a008c01700160024012801103f250941ad40238046009a00fc4d5003a0d540d386f301b1002e006801700021b1c36d802d0016417412281bd007a007c091803a807b27fc1ac80f2807700b4005905d037a005c36c852501b20b44031400b805a005c00086db0db214942a6802f00760cfc01a8017000200742a68027006600b4292802f00762a6c28f86c70db61b6400d803d0ac2013c58182910092002c01b808e809303e4024404f84ba018415f82d105c606b40c1811504c206ea01ec051038a006201dc0270b36015c01c402f806a00eca6d402d806a005c000825d0a4a00b494294db005e015401dc0e500a6009a017c05f02460c7c00f402d802e00b401a8525047203ec7978033004d00b654d801322d240f4048802d0a9a027413982d1023500b68b48a9b207a02442928137006e09b416880d8802f005c012c051004d005e01380f5007600bc0168025007a005c70a805903de336201ec0071d9d00b601a803b007a03d4016804f18c6329c03281ef1851013e01a802d012a013c1298cc1049a042a027c03501ea07bc77181cb049a387a017c59b024600bc012403d9dbe04841268e18807700d4013803b006600f42c985f50be201ac00d82d10132040c1318bc3009d01a604380ed04c62f0a01ac6d50d86009c02886cf0da616640178025024600d42cc80190066506c38d801b095614a405d804101ae0394159833d1725019e2cc801880cb0144091805980a200ac04a8c9b02561da47ae877f03d2319201cc59b007200bc05f400180b20002001c00301950186094800080bf0004001813480b70004001813080af000c1974055825a000201ac0350001014e0008003020d01460018105000101363058000809706d40004045a0220002020c0010006033201ec003015a000201dc0010006028201cc09b000100ce001808d000100c67578000805f00040019220805b1984000402b8422000200ec607000100660018f790001005e3348000802b1134000401388a20002008c4590001003600181c2801300f400040078002000c22881c3000b084c000c017000a2c0c0ec802b0a76000407880190072018400986b304b100060158017000a002458180330076001c030800b022e00341a4828d03b214ec06486b3099e077c18580eb0ae603d404e887b06ae07c40004007803600140158007002201140a2831d002700ac0028013002e0024006c2e50231002629d806d006e0184a5a8013009640f43f086b304f20bc417280411cce4c1c08f40058012005c026871100d2000c0198009000a005c01580d3041a239c824807f001a0ce447440098006001400b87c3000a005ca7880330a2e00140558101007601943e787ad0f9a3e7c14681d9009a10dc945800906a6015c09f803112260de400a4009800a01340198101007601943e68f9f25160a340ec8017014a0de4004801580660014080803b00ca1f343d980170056034c824807f2676126a004c0a503be002400a88de800b000c02680330056034c0e18177258e1bb43e687cf0f663e7c3d6801d03b20a34080821907de21dc3188005014a132c1bc935b00fe50d482480e1005d0076001801705c6016c01981c3089e02ac0bb81bf009a1c44015853b003a1dec0348acd03f203243598123136a11ec29484dd0fc2499c942802d27820e2420b80bb0172017c03c403b8006113c0c7401780a201340158053007640d408d801702c209cc07b811303520bb4071403b800601440298033089e1154221803b129d014e00180330056027422784550886253c152811080a3009c03a8016803b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31557 : (runProg 6 (evenMask 217) (s31557,get4 s31557 0) p31557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6305 := (m.poolC false [17, 24] [40] 0 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h26 h64 h70 h76 h78 h82 h87 h88 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31557 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5484,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z1991 u70 70),(R Z6868 u64 64),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2731,(R (R Z7460 u64 64) u82 82),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z309 8),Z4368,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1410,Z5782,Z1410,Z1410⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6993 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2888 u88 88),(R Z7732 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4960 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1601,(R Z6238 u16 16),Z1601,Z1601⟩,⟨(R u109 Z2319 109),(R Z7196 u82 82),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3153 u126 126)⟩,⟨⟨Z1023,Z5203,Z1023,Z1023⟩,⟨(R u107 Z1815 107),(R Z6713 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),(R Z7348 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4053 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1301 u90 90),(R Z5696 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2032,(R Z6893 u70 70),Z2032,Z2032⟩,⟨Z2776,(R (R Z7488 u64 64) u82 82),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z366 8),Z4560,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1489,(R Z5821 u126 126),Z1489,Z1489⟩,⟨(R u43 Z2213 43),(R (R Z7026 u64 64) u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2975 124),Z7777,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z776,(R (R Z5003 u12 12) u76 76),Z776,Z776⟩,⟨Z1617,(R Z6314 u82 82),Z1617,Z1617⟩,⟨(R u109 Z2356 109),Z7248,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3241⟩,⟨⟨(R u87 Z1072 87),Z5269,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1864,(R Z6749 u82 82),Z1864,Z1864⟩,⟨Z2575,(R Z7368 u16 16),Z2575,Z2575⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4088 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1319 26),Z5727,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2057,(R (R Z6924 u16 16) u70 70),Z2057,Z2057⟩,⟨Z2819,(R Z7565 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z531 43),(R Z4732 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1515,(R Z5972 u82 82),Z1515,Z1515⟩,⟨(R u107 Z2234 107),(R (R Z7081 u64 64) u82 82),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3080 124),(R Z7817 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z5021 u12 12) u76 76),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1672 u88 88),Z6414,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7282 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3299⟩,⟨⟨Z1105,(R Z5305 u126 126),Z1105,Z1105⟩,⟨Z1885,(R Z6784 u82 82),Z1885,Z1885⟩,⟨(R Z2649 u60 60),(R Z7401 u82 82),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3712⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4212,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1383,(R Z5759 u126 126),Z1383,Z1383⟩,⟨Z2080,(R (R Z6944 u70 70) u82 82),Z2080,Z2080⟩,⟨(R u24 Z2847 24),Z7691,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4941 u12 12) u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u78 Z1553 78),(R Z6064 u70 70),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7172 u64 64),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3100 124),(R Z7850 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z993,(R (R (R Z5040 u12 12) u76 76) u126 126),Z993,Z993⟩,⟨Z1770,Z6556,Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R (R Z7303 u16 16) u82 82),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3463⟩,⟨⟨(R (R Z1146 u70 70) u82 82),Z5382,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z1955,Z6837,Z1955,Z1955⟩,⟨Z2673,(R Z7438 u82 82),Z2673,Z2673⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1216 24),Z5653,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z1995 u70 70),Z6872,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2749,(R Z7468 u82 82),Z2749,Z2749⟩⟩,⟨⟨(R u87 Z343 87),(R Z4506 u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1414 26),Z5789,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2177,(R Z6999 u70 70),Z2177,Z2177⟩,⟨(R Z2892 u88 88),(R Z7740 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z750,(R (R Z4965 u12 12) u76 76),Z750,Z750⟩,⟨Z1605,(R Z6260 u16 16),Z1605,Z1605⟩,⟨(R u109 Z2323 109),(R (R Z7201 u64 64) u82 82),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z1036 u82 82) u88 88),Z5210,(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u107 Z1828 107),(R Z6722 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R Z7353 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4058 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1306,Z5710,Z1306,Z1306⟩,⟨Z2044,(R (R Z6900 u64 64) u70 70),Z2044,Z2044⟩,⟨Z2783,Z7525,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z434 65),Z4574,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1497,Z5831,Z1497,Z1497⟩,⟨(R u43 Z2221 43),(R (R Z7036 u64 64) u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3016 43),(R Z7786 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R Z5007 u12 12) u76 76),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨(R u24 Z1627 24),(R Z6328 u82 82),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7256 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3250⟩,⟨⟨(R u87 Z1084 87),Z5273,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1870,(R Z6763 u64 64),Z1870,Z1870⟩,⟨(R u113 Z2602 113),(R Z7384 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4102 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1323 26),Z5734,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2061,(R (R Z6929 u16 16) u70 70),Z2061,Z2061⟩,⟨(R u87 Z2823 87),Z7595,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4926 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1519,Z5994,Z1519,Z1519⟩,⟨(R u107 Z2238 107),Z7131,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3087 124),Z7833,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z5025 u12 12) u76 76),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1677 u88 88),Z6494,(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨Z2479,(R Z7289 u64 64),Z2479,Z2479⟩,(R Z3314 u126 126)⟩,⟨⟨(R u24 Z1109 24),Z5358,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1889,(R Z6790 u82 82),Z1889,Z1889⟩,⟨(R Z2654 u60 60),(R Z7409 u82 82),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4240,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1390,(R Z5766 u126 126),Z1390,Z1390⟩,⟨Z2087,(R Z6961 u70 70),Z2087,Z2087⟩,⟨(R u24 Z2859 24),Z7697,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4945 u12 12) u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1573,(R (R Z6098 u64 64) u70 70),Z1573,Z1573⟩,⟨(R u45 Z2301 45),(R Z7179 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3104 124)⟩,⟨⟨Z997,(R (R (R Z5045 u12 12) u76 76) u126 126),Z997,Z997⟩,⟨Z1774,(R Z6598 u64 64),Z1774,Z1774⟩,⟨(R u113 Z2511 113),(R Z7309 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3488⟩,⟨⟨(R u87 Z1187 87),Z5398,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1964,Z6843,Z1964,Z1964⟩,⟨(R u49 Z2686 49),(R Z7444 u82 82),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5663,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2020,(R Z6882 u64 64),Z2020,Z2020⟩,⟨Z2757,(R Z7476 u82 82),Z2757,Z2757⟩⟩,⟨⟨(R Z348 u72 72),Z4524,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u124 Z1448 124),Z5797,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2200,(R Z7005 u70 70),Z2200,Z2200⟩,⟨(R u113 Z2928 113),(R Z7758 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z756,(R (R Z4994 u12 12) u76 76),Z756,Z756⟩,⟨(R u87 Z1609 87),(R Z6296 u82 82),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2327 109),Z7221,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3211⟩,⟨⟨(R Z1040 u88 88),Z5253,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1849,(R (R Z6730 u64 64) u70 70),Z1849,Z1849⟩,⟨(R u49 Z2532 49),(R Z7357 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4074 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1311 26),(R Z5715 u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2049,(R Z6911 u70 70),Z2049,Z2049⟩,⟨Z2787,Z7534,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z449 65),Z4636,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1501,(R Z5845 u126 126),Z1501,Z1501⟩,⟨(R u43 Z2225 43),(R (R Z7053 u16 16) u82 82),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7793 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5012 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1652,(R Z6336 u82 82),Z1652,Z1652⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7263,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3260⟩,⟨⟨(R u24 Z1097 24),Z5280,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1876,(R Z6770 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2612 113),(R Z7389 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4114 u12 12) u76 76) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1327 26),(R Z5745 u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u8 Z2065 8),(R (R Z6933 u70 70) u82 82),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2831 87),(R Z7611 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4930 u12 12) u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1526 26),(R Z6034 u70 70),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨Z2242,(R Z7151 u64 64),Z2242,Z2242⟩,⟨(R u124 Z3092 124),Z7837,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z5030 u12 12) u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6520,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2483,(R (R Z7294 u16 16) u82 82),Z2483,Z2483⟩,Z3372⟩,⟨⟨Z1113,(R Z5371 u126 126),Z1113,Z1113⟩,⟨(R u109 Z1924 109),Z6800,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2664,(R Z7414 u82 82),Z2664,Z2664⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4310,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,(R Z5772 u126 126),Z1394,Z1394⟩,⟨(R Z2098 u72 72),(R Z6969 u70 70),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2869,Z7710,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z716 78),(R (R (R Z4950 u12 12) u76 76) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1579,(R Z6174 u82 82),Z1579,Z1579⟩,⟨(R u45 Z2310 45),(R (R Z7187 u16 16) u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u24 Z1002 24),(R (R Z5050 u12 12) u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1779,(R Z6652 u64 64),Z1779,Z1779⟩,⟨(R u113 Z2515 113),(R Z7323 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3496⟩,⟨⟨(R u87 Z1191 87),Z5443,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1969,Z6850,Z1969,Z1969⟩,⟨(R u113 Z2712 113),(R Z7450 u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1255 26),Z5667,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2025,(R Z6888 u70 70),Z2025,Z2025⟩,⟨Z2764,(R (R Z7482 u64 64) u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4548 u126 126),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1467,Z5807,Z1467,Z1467⟩,⟨Z2204,(R (R Z7015 u64 64) u70 70),Z2204,Z2204⟩,⟨Z2942,Z7770,Z2942,Z2942⟩⟩,⟨⟨Z772,(R (R Z4998 u12 12) u76 76),Z772,Z772⟩,⟨(R u87 Z1613 87),(R Z6306 u82 82),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2332 45),Z7242,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z1064 u23 23),Z5263,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1859,Z6739,Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R Z7363 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4080 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1315 26),Z5720,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u8 Z2053 8),(R (R Z6919 u16 16) u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2815,Z7555,Z2815,Z2815⟩⟩,⟨⟨(R u78 Z492 78),Z4690,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1509,Z5859,Z1509,Z1509⟩,⟨(R u107 Z2229 107),(R Z7071 u82 82),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),(R Z7807 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u26 Z900 26),(R (R Z5016 u12 12) u76 76),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1663,(R (R Z6348 u64 64) u82 82),Z1663,Z1663⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7271 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u124 Z3295 124)⟩,⟨⟨Z1101,Z5293,Z1101,Z1101⟩,⟨Z1880,(R Z6777 u16 16),Z1880,Z1880⟩,⟨(R u113 Z2617 113),(R Z7393 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3688⟩⟩,⟨⟨⟨Z141,Z4196,Z141,Z141⟩,⟨Z1371,Z5753,Z1371,Z1371⟩,⟨(R u8 Z2069 8),(R (R Z6939 u70 70) u82 82),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2840,(R Z7622 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z4935 u12 12) u76 76) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1534,(R (R Z6042 u70 70) u82 82),Z1534,Z1534⟩,⟨(R u107 Z2269 107),(R Z7162 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3096 124),Z7843,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z989,(R (R Z5035 u12 12) u76 76),Z989,Z989⟩,⟨Z1755,(R Z6532 u64 64),Z1755,Z1755⟩,⟨(R u49 Z2491 49),(R (R Z7299 u16 16) u82 82),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3380⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u88 88),Z5377,(R (R (R Z1142 u70 70) u82 82) u88 88),(R (R (R Z1142 u70 70) u82 82) u88 88)⟩,⟨Z1939,Z6812,Z1939,Z1939⟩,⟨(R u124 Z2669 124),(R (R Z7422 u64 64) u82 82),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3764⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4344,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1399,(R Z5777 u126 126),Z1399,Z1399⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6988 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2878,(R Z7722 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R (R Z4956 u12 12) u76 76),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1588,Z6212,Z1588,Z1588⟩,⟨(R u109 Z2314 109),(R Z7192 u82 82),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u24 Z1006 24),Z5196,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1784,(R Z6698 u64 64),Z1784,Z1784⟩,⟨(R u113 Z2519 113),(R Z7344 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3506⟩,⟨⟨(R (R u87 Z1195 87) u88 88),Z5474,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1981,Z6857,Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R Z7455 u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1212 24),Z5489,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z1992 u70 70),Z6869,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2734,(R Z7462 u82 82),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z340 87),Z4470,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1411,(R Z5784 u126 126),Z1411,Z1411⟩,⟨Z2155,(R Z6995 u70 70),Z2155,Z2155⟩,⟨(R Z2889 u88 88),Z7735,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4961 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1602,(R Z6242 u16 16),Z1602,Z1602⟩,⟨(R u109 Z2320 109),(R Z7197 u82 82),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3176⟩,⟨⟨Z1024,Z5204,Z1024,Z1024⟩,⟨(R u107 Z1818 107),(R (R Z6715 u16 16) u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),(R Z7349 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3551⟩⟩,⟨⟨⟨Z35,(R (R Z4054 u12 12) u76 76),Z35,Z35⟩,⟨(R Z1302 u90 90),Z5701,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2038,(R Z6895 u70 70),Z2038,Z2038⟩,⟨Z2779,(R Z7500 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4562,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1490,Z5822,Z1490,Z1490⟩,⟨(R u43 Z2214 43),(R Z7032 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2986 124),(R Z7781 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z5004 u12 12) u76 76),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u87 Z1618 87),(R Z6316 u82 82),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2357 109),Z7251,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3242⟩,⟨⟨Z1078,Z5270,Z1078,Z1078⟩,⟨Z1866,Z6753,Z1866,Z1866⟩,⟨(R u49 Z2576 49),(R (R Z7369 u16 16) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4092 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u26 Z1320 26),(R Z5730 u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u8 Z2058 8),(R (R Z6926 u16 16) u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u87 Z2820 87),Z7578,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4921 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1516,Z5976,Z1516,Z1516⟩,⟨(R u107 Z2235 107),Z7101,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3082 124),Z7821,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z5022 u12 12) u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1673 u88 88),Z6442,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7284,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u24 Z1106 24),Z5306,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1886,(R Z6786 u82 82),Z1886,Z1886⟩,⟨(R Z2650 u60 60),(R Z7405 u82 82),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4216,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1387,Z5761,Z1387,Z1387⟩,⟨Z2081,(R (R (R Z6945 u64 64) u70 70) u82 82),Z2081,Z2081⟩,⟨(R u24 Z2850 24),Z7693,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4942 u12 12) u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u78 Z1559 78),(R Z6066 u70 70),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7173 u16 16) u82 82),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3101 124),(R Z7852 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z5041 u12 12) u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1771,Z6562,Z1771,Z1771⟩,⟨(R u113 Z2508 113),(R (R Z7304 u16 16) u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3464⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u88 88),Z5385,(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R (R Z1147 u70 70) u82 82) u88 88)⟩,⟨Z1956,(R Z6838 u64 64),Z1956,Z1956⟩,⟨(R u124 Z2674 124),(R Z7440 u82 82),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5657,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1996,(R Z6873 u64 64),Z1996,Z1996⟩,⟨Z2750,(R (R Z7473 u64 64) u82 82),Z2750,Z2750⟩⟩,⟨⟨Z344,Z4512,Z344,Z344⟩,⟨(R u26 Z1415 26),Z5791,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2178,(R Z7001 u70 70),Z2178,Z2178⟩,⟨Z2893,Z7742,Z2893,Z2893⟩⟩,⟨⟨Z752,(R (R Z4991 u12 12) u76 76),Z752,Z752⟩,⟨(R u87 Z1606 87),(R (R Z6289 u16 16) u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2324 109),Z7205,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z1037 u82 82) u88 88),Z5247,(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨(R u107 Z1830 107),(R Z6723 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2529 49),(R Z7354 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4060 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z1308 26),Z5711,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2046,(R (R Z6902 u70 70) u82 82),Z2046,Z2046⟩,⟨(R Z2784 u126 126),Z7526,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4576,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1498,Z5838,Z1498,Z1498⟩,⟨(R u43 Z2222 43),(R Z7038 u82 82),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3018 43),Z7788,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5008 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u24 Z1630 24),(R Z6330 u82 82),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7257,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3252⟩,⟨⟨Z1093,(R Z5275 u126 126),Z1093,Z1093⟩,⟨Z1873,(R (R Z6764 u16 16) u82 82),Z1873,Z1873⟩,⟨(R u113 Z2603 113),(R Z7386 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4104 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1324 26),(R Z5736 u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u8 Z2062 8),(R (R Z6930 u16 16) u70 70),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2827,Z7599,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4927 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1520 26),Z6006,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2239 107),Z7139,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3089 124),Z7834,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u87 Z969 87),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6498,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2480,(R Z7291 u64 64),Z2480,Z2480⟩,Z3318⟩,⟨⟨(R u24 Z1110 24),(R Z5361 u126 126),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1890,(R Z6791 u82 82),Z1890,Z1890⟩,⟨(R u124 Z2659 124),(R (R Z7410 u64 64) u82 82),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4246 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1391,Z5767,Z1391,Z1391⟩,⟨Z2089,(R Z6962 u70 70),Z2089,Z2089⟩,⟨(R Z2861 u64 64),Z7701,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z4946 u12 12) u76 76),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1575,(R (R Z6100 u64 64) u70 70),Z1575,Z1575⟩,⟨(R u45 Z2307 45),(R Z7180 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3105⟩,⟨⟨Z999,(R (R Z5046 u12 12) u76 76),Z999,Z999⟩,⟨Z1775,(R Z6600 u64 64),Z1775,Z1775⟩,⟨(R u113 Z2512 113),(R Z7318 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩,⟨⟨(R u87 Z1188 87),(R Z5401 u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1965,Z6845,Z1965,Z1965⟩,⟨(R u49 Z2688 49),(R Z7447 u82 82),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5664,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2021,(R Z6883 u64 64),Z2021,Z2021⟩,⟨Z2758,(R Z7477 u82 82),Z2758,Z2758⟩⟩,⟨⟨(R u8 Z354 8),Z4530,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u124 Z1457 124),Z5798,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2201,(R Z7007 u70 70),Z2201,Z2201⟩,⟨(R u113 Z2930 113),(R Z7762 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z758,(R (R Z4995 u12 12) u76 76),Z758,Z758⟩,⟨Z1610,(R Z6298 u82 82),Z1610,Z1610⟩,⟨(R u109 Z2328 109),Z7238,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z1041 u82 82) u88 88),Z5257,(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨Z1850,(R Z6732 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2549 113),(R Z7360 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4076 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1312 26),Z5716,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2050,(R Z6913 u70 70),Z2050,Z2050⟩,⟨Z2795,(R Z7538 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z455,(R Z4642 u126 126),Z455,Z455⟩,⟨Z1503,Z5846,Z1503,Z1503⟩,⟨(R u107 Z2226 107),(R Z7059 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7795 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5013 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1654,(R Z6342 u82 82),Z1654,Z1654⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7264 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3261⟩,⟨⟨(R u24 Z1098 24),Z5281,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1877,(R Z6771 u16 16),Z1877,Z1877⟩,⟨(R u113 Z2613 113),(R Z7390 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4116 u12 12) u76 76) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1330 26),Z5746,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2066,(R (R Z6935 u70 70) u82 82),Z2066,Z2066⟩,⟨(R u87 Z2832 87),(R Z7617 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4931 u12 12) u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1528,(R Z6036 u70 70),Z1528,Z1528⟩,⟨(R u43 Z2243 43),Z7155,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3093 124),(R Z7839 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z5031 u12 12) u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1731,Z6526,Z1731,Z1731⟩,⟨Z2484,(R (R Z7296 u16 16) u82 82),Z2484,Z2484⟩,Z3373⟩,⟨⟨Z1114,Z5372,Z1114,Z1114⟩,⟨(R u109 Z1925 109),Z6801,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2665 124),(R Z7417 u82 82),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4324,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1395,Z5773,Z1395,Z1395⟩,⟨(R Z2099 u72 72),(R (R Z6970 u64 64) u70 70),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2872,(R Z7711 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R (R Z4951 u12 12) u76 76),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1582,Z6182,Z1582,Z1582⟩,⟨(R u45 Z2311 45),(R Z7188 u82 82),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3115 45)⟩,⟨⟨Z1003,(R (R (R Z5052 u12 12) u76 76) u126 126),Z1003,Z1003⟩,⟨Z1780,Z6666,Z1780,Z1780⟩,⟨(R u113 Z2516 113),(R Z7324 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3498⟩,⟨⟨(R u87 Z1192 87),Z5447,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1970,Z6851,Z1970,Z1970⟩,⟨(R u113 Z2713 113),(R Z7451 u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1292,(R Z5670 u126 126),Z1292,Z1292⟩,⟨Z2026,(R Z6890 u70 70),Z2026,Z2026⟩,⟨Z2770,(R Z7484 u82 82),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z360 8),Z4550,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1468,Z5813,Z1468,Z1468⟩,⟨Z2206,(R (R Z7021 u64 64) u70 70),Z2206,Z2206⟩,⟨Z2946,Z7774,Z2946,Z2946⟩⟩,⟨⟨Z773,(R (R (R Z5000 u12 12) u76 76) u126 126),Z773,Z773⟩,⟨Z1614,(R Z6308 u82 82),Z1614,Z1614⟩,⟨(R u45 Z2334 45),Z7244,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3237⟩,⟨⟨(R Z1065 u23 23),Z5264,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1860,Z6740,Z1860,Z1860⟩,⟨(R u113 Z2554 113),(R Z7364 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4082 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1316 26),Z5721,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2054,(R (R Z6921 u16 16) u70 70),Z2054,Z2054⟩,⟨Z2816,(R Z7556 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u78 Z503 78),Z4696,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1510,(R Z5862 u126 126),Z1510,Z1510⟩,⟨(R u107 Z2230 107),(R Z7072 u82 82),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3044 107),(R Z7811 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z906,(R (R Z5017 u12 12) u76 76),Z906,Z906⟩,⟨Z1664,Z6364,Z1664,Z1664⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7272,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u124 Z3296 124)⟩,⟨⟨Z1102,Z5294,Z1102,Z1102⟩,⟨Z1881,(R (R Z6778 u16 16) u64 64),Z1881,Z1881⟩,⟨Z2626,(R (R Z7394 u16 16) u64 64),Z2626,Z2626⟩,Z3707⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4206,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1378,Z5754,Z1378,Z1378⟩,⟨Z2076,(R (R Z6940 u70 70) u82 82),Z2076,Z2076⟩,⟨Z2841,(R Z7631 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4936 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1537 26),(R (R Z6044 u70 70) u82 82),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u107 Z2270 107),(R Z7166 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3097 124),(R Z7845 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z5036 u12 12) u76 76),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1756,Z6540,Z1756,Z1756⟩,⟨(R u49 Z2495 49),(R (R Z7300 u16 16) u82 82),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3399⟩,⟨⟨(R (R Z1143 u82 82) u88 88),Z5378,(R (R Z1143 u82 82) u88 88),(R (R Z1143 u82 82) u88 88)⟩,⟨Z1943,(R Z6817 u64 64),Z1943,Z1943⟩,⟨Z2670,(R Z7434 u82 82),Z2670,Z2670⟩,Z3765⟩⟩,⟨⟨⟨(R u8 Z263 8),Z4352,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1407,Z5778,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6990 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2880,(R Z7726 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4957 u12 12) u76 76),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1591,(R Z6232 u64 64),Z1591,Z1591⟩,⟨(R u109 Z2315 109),(R Z7193 u82 82),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u24 Z1007 24),Z5197,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u43 Z1789 43),(R Z6708 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2520 113),(R Z7345 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3517⟩,⟨⟨(R (R u87 Z1196 87) u88 88),Z5476,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1983,Z6858,Z1983,Z1983⟩,⟨(R u113 Z2720 113),(R Z7456 u82 82),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5499,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R Z1993 u70 70),Z6870,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2745,(R Z7466 u82 82),Z2745,Z2745⟩⟩,⟨⟨Z341,Z4472,Z341,Z341⟩,⟨Z1412,Z5785,Z1412,Z1412⟩,⟨Z2175,(R Z6996 u70 70),Z2175,Z2175⟩,⟨(R Z2890 u88 88),Z7737,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4962 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1603 87),(R Z6252 u16 16),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2321 109),(R Z7198 u82 82),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1025,(R Z5206 u126 126),Z1025,Z1025⟩,⟨(R u107 Z1819 107),(R Z6718 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R Z7351 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4055 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1304 u90 90),Z5708,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2041,(R Z6897 u70 70),Z2041,Z2041⟩,⟨(R Z2781 u126 126),Z7512,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4570,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1493,Z5828,Z1493,Z1493⟩,⟨(R u43 Z2216 43),(R (R Z7033 u64 64) u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7782,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z5005 u12 12) u76 76),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1621,(R Z6320 u82 82),Z1621,Z1621⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7253,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3244⟩,⟨⟨(R u87 Z1082 87),Z5271,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1867,Z6758,Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R Z7375 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4096 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1321 26),Z5731,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u8 Z2059 8),(R (R Z6927 u16 16) u70 70),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2821,Z7586,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4922 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1517,Z5990,Z1517,Z1517⟩,⟨(R u107 Z2236 107),Z7118,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3083 124),(R Z7822 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z960,(R (R Z5023 u12 12) u76 76),Z960,Z960⟩,⟨(R Z1675 u88 88),(R Z6446 u64 64),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7286 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u24 Z1107 24),Z5309,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1887,(R Z6787 u82 82),Z1887,Z1887⟩,⟨Z2651,(R Z7406 u82 82),Z2651,Z2651⟩,Z3719⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4224,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1388,Z5763,Z1388,Z1388⟩,⟨Z2083,(R (R Z6958 u64 64) u70 70),Z2083,Z2083⟩,⟨(R u24 Z2853 24),Z7695,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4943 u12 12) u76 76),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z6068 u70 70),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2299 45),(R Z7177 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u24 Z995 24),(R (R Z5042 u12 12) u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1772,(R Z6568 u64 64),Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R (R Z7305 u16 16) u82 82),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3465⟩,⟨⟨(R u87 Z1185 87),Z5392,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1959,Z6840,Z1959,Z1959⟩,⟨Z2677,(R Z7442 u82 82),Z2677,Z2677⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5658,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2017,(R Z6877 u64 64),Z2017,Z2017⟩,⟨Z2751,(R Z7474 u82 82),Z2751,Z2751⟩⟩,⟨⟨(R u87 Z345 87),Z4516,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1424 26),Z5792,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2196,(R Z7003 u70 70),Z2196,Z2196⟩,⟨(R u113 Z2921 113),Z7756,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z753,(R (R Z4992 u12 12) u76 76),Z753,Z753⟩,⟨(R u87 Z1607 87),(R (R Z6290 u16 16) u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2325 109),Z7209,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3183⟩,⟨⟨(R (R Z1038 u82 82) u88 88),Z5248,(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨Z1833,(R Z6724 u70 70),Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R Z7355 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4062 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1309 26),Z5712,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2047,(R Z6904 u70 70),Z2047,Z2047⟩,⟨(R Z2785 u126 126),Z7528,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4584 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1499,Z5839,Z1499,Z1499⟩,⟨(R u43 Z2223 43),Z7043,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7790 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5010 u12 12) u76 76) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u24 Z1636 24),(R Z6332 u82 82),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7259,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3255⟩,⟨⟨Z1095,Z5276,Z1095,Z1095⟩,⟨Z1874,(R Z6765 u16 16),Z1874,Z1874⟩,⟨(R u113 Z2604 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4106 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1325 26),(R Z5741 u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2063,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2063,Z2063⟩,⟨(R u87 Z2828 87),Z7601,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4928 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1523,Z6008,Z1523,Z1523⟩,⟨(R u107 Z2240 107),(R Z7144 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3090 124),Z7835,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z970,(R (R Z5028 u12 12) u76 76),Z970,Z970⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6504,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2481,(R Z7292 u64 64),Z2481,Z2481⟩,Z3322⟩,⟨⟨(R u24 Z1111 24),Z5363,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z1892 45),(R (R Z6792 u64 64) u82 82),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2662 124),(R Z7412 u82 82),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4248 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1392,Z5769,Z1392,Z1392⟩,⟨Z2092,(R Z6965 u70 70),Z2092,Z2092⟩,⟨Z2867,Z7703,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z4947 u12 12) u76 76),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1576,Z6158,Z1576,Z1576⟩,⟨(R u45 Z2308 45),(R Z7182 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u24 Z1000 24),(R (R Z5047 u12 12) u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1776,(R Z6626 u64 64),Z1776,Z1776⟩,⟨(R u113 Z2513 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3491⟩,⟨⟨(R u87 Z1189 87),Z5408,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1966,(R Z6847 u64 64),Z1966,Z1966⟩,⟨(R u49 Z2694 49),(R Z7448 u82 82),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R Z1223 u23 23) 24),Z5665,(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨Z2022,(R Z6884 u70 70),Z2022,Z2022⟩,⟨Z2760,(R (R Z7478 u64 64) u82 82),Z2760,Z2760⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4536,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5802,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2202,(R (R Z7008 u64 64) u70 70),Z2202,Z2202⟩,⟨(R u113 Z2934 113),Z7764,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z761,(R (R Z4996 u12 12) u76 76),Z761,Z761⟩,⟨Z1611,(R Z6300 u82 82),Z1611,Z1611⟩,⟨(R u45 Z2330 45),Z7239,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1042,Z5258,Z1042,Z1042⟩,⟨Z1853,Z6735,Z1853,Z1853⟩,⟨(R u113 Z2550 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4077 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1313 26),Z5718,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2051,(R (R Z6916 u64 64) u70 70),Z2051,Z2051⟩,⟨(R Z2809 u23 23),(R Z7545 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z459,(R Z4644 u126 126),Z459,Z459⟩,⟨Z1506,(R Z5848 u126 126),Z1506,Z1506⟩,⟨(R u107 Z2227 107),(R Z7062 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3037 107),(R Z7796 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5014 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1655,(R Z6344 u82 82),Z1655,Z1655⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7266,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3262⟩,⟨⟨(R u24 Z1099 24),Z5287,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1878,(R Z6773 u16 16),Z1878,Z1878⟩,⟨(R u113 Z2614 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4118 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1333 26),Z5749,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u8 Z2067 8),(R (R Z6936 u70 70) u82 82),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2833 87),Z7619,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4932 u12 12) u76 76),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1530 26),(R (R Z6038 u16 16) u70 70),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u43 Z2244 43),Z7159,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3094 124),(R Z7841 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z982,(R (R Z5032 u12 12) u76 76),Z982,Z982⟩,⟨Z1742,Z6528,Z1742,Z1742⟩,⟨Z2485,(R (R Z7297 u16 16) u82 82),Z2485,Z2485⟩,Z3375⟩,⟨⟨Z1115,Z5374,Z1115,Z1115⟩,⟨(R u109 Z1930 109),Z6803,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2667,(R Z7419 u82 82),Z2667,Z2667⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4336,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1397,Z5774,Z1397,Z1397⟩,⟨(R Z2100 u72 72),(R Z6982 u70 70),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2874,Z7720,Z2874,Z2874⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R (R Z4954 u12 12) u76 76),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1584,Z6190,Z1584,Z1584⟩,⟨(R u45 Z2312 45),(R Z7189 u82 82),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3121 45)⟩,⟨⟨Z1004,(R (R Z5053 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1781,(R Z6672 u64 64),Z1781,Z1781⟩,⟨(R u113 Z2517 113),(R Z7328 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3500⟩,⟨⟨(R u87 Z1193 87),Z5450,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1972,Z6854,Z1972,Z1972⟩,⟨(R u113 Z2714 113),(R (R Z7452 u64 64) u82 82),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1293,Z5671,Z1293,Z1293⟩,⟨Z2028,(R Z6891 u70 70),Z2028,Z2028⟩,⟨Z2772,(R (R Z7485 u64 64) u82 82),Z2772,Z2772⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4552,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1471,Z5818,Z1471,Z1471⟩,⟨(R u43 Z2210 43),(R Z7023 u70 70),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u26 Z2953 26),(R Z7775 u64 64),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z774,(R (R Z5001 u12 12) u76 76),Z774,Z774⟩,⟨(R u87 Z1615 87),(R Z6310 u82 82),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2335 45),Z7246,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3238⟩,⟨⟨(R u87 Z1070 87),Z5267,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1862,Z6742,Z1862,Z1862⟩,⟨(R u113 Z2556 113),(R Z7365 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4084 u12 12) u76 76),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u26 Z1317 26),(R Z5723 u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2055,(R (R Z6922 u16 16) u70 70),Z2055,Z2055⟩,⟨(R u87 Z2817 87),(R Z7560 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4716 u126 126),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1513,(R Z5864 u126 126),Z1513,Z1513⟩,⟨(R u107 Z2232 107),(R Z7076 u82 82),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),(R Z7814 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z936,(R (R (R Z5019 u12 12) u76 76) u126 126),Z936,Z936⟩,⟨Z1667,Z6384,Z1667,Z1667⟩,⟨Z2435,Z7278,Z2435,Z2435⟩,(R u124 Z3297 124)⟩,⟨⟨Z1103,Z5298,Z1103,Z1103⟩,⟨Z1882,(R Z6779 u82 82),Z1882,Z1882⟩,⟨Z2628,(R (R Z7397 u16 16) u64 64),Z2628,Z2628⟩,Z3708⟩⟩,⟨⟨⟨Z177,Z4208,Z177,Z177⟩,⟨Z1381,Z5756,Z1381,Z1381⟩,⟨Z2077,(R (R Z6941 u70 70) u82 82),Z2077,Z2077⟩,⟨(R u24 Z2844 24),Z7688,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4937 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1547,(R Z6052 u70 70),Z1547,Z1547⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7169 u64 64),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3098 124),(R Z7847 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z991,(R (R Z5037 u12 12) u76 76),Z991,Z991⟩,⟨Z1768,Z6548,Z1768,Z1768⟩,⟨(R u49 Z2505 49),(R (R Z7301 u16 16) u82 82),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u88 88),(R Z5380 u126 126),(R (R (R Z1144 u70 70) u82 82) u88 88),(R (R (R Z1144 u70 70) u82 82) u88 88)⟩,⟨Z1944,Z6830,Z1944,Z1944⟩,⟨(R u124 Z2671 124),(R Z7435 u82 82),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3767⟩⟩,⟨⟨⟨(R Z272 u14 14),Z4356,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1408,Z5779,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6991 u64 64) u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2883,Z7728,Z2883,Z2883⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R (R Z4958 u12 12) u76 76),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1599,(R (R Z6234 u16 16) u82 82),Z1599,Z1599⟩,⟨(R u109 Z2316 109),(R Z7194 u82 82),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u24 Z1008 24),Z5198,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u43 Z1792 43),(R Z6710 u64 64),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2521 113),(R Z7346 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3521⟩,⟨⟨(R (R u87 Z1197 87) u88 88),Z5481,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z1986,(R Z6862 u64 64),Z1986,Z1986⟩,⟨(R u113 Z2725 113),(R Z7457 u82 82),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5505,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R Z1994 u70 70),Z6871,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2748,(R (R Z7467 u64 64) u82 82),Z2748,Z2748⟩⟩,⟨⟨(R u87 Z342 87),Z4484,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1413,(R Z5788 u126 126),Z1413,Z1413⟩,⟨Z2176,(R Z6997 u70 70),Z2176,Z2176⟩,⟨(R Z2891 u88 88),Z7739,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4964 u12 12) u76 76) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1604,(R Z6256 u16 16),Z1604,Z1604⟩,⟨(R u109 Z2322 109),(R Z7200 u82 82),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1035,Z5207,Z1035,Z1035⟩,⟨(R u107 Z1827 107),(R Z6721 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4056 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1305 u90 90),Z5709,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2043,(R Z6899 u70 70),Z2043,Z2043⟩,⟨(R Z2782 u126 126),(R Z7521 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4572,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1494,(R Z5830 u126 126),Z1494,Z1494⟩,⟨(R u43 Z2218 43),(R (R Z7035 u64 64) u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2999,Z7784,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z5006 u12 12) u76 76),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1625,(R Z6326 u82 82),Z1625,Z1625⟩,⟨(R u109 Z2360 109),Z7255,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3246⟩,⟨⟨(R u87 Z1083 87),Z5272,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1869,Z6762,Z1869,Z1869⟩,⟨(R u49 Z2588 49),(R (R Z7376 u16 16) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4100 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1322 26),Z5733,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2060,(R (R Z6928 u16 16) u70 70),Z2060,Z2060⟩,⟨(R u87 Z2822 87),(R Z7587 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4925 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1518,Z5992,Z1518,Z1518⟩,⟨(R u107 Z2237 107),(R Z7127 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3085 124),(R Z7829 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u87 Z967 87),(R (R Z5024 u12 12) u76 76),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z1676 u88 88),(R Z6448 u64 64),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨Z2478,Z7288,Z2478,Z2478⟩,(R u124 Z3309 124)⟩,⟨⟨(R u24 Z1108 24),Z5353,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1888,(R Z6788 u82 82),Z1888,Z1888⟩,⟨(R Z2653 u60 60),(R Z7408 u82 82),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4230,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1389,Z5764,Z1389,Z1389⟩,⟨Z2086,(R Z6960 u70 70),Z2086,Z2086⟩,⟨(R u24 Z2856 24),(R Z7696 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4944 u12 12) u76 76),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1572,(R Z6094 u70 70),Z1572,Z1572⟩,⟨(R u45 Z2300 45),(R Z7178 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 Z3103 124)⟩,⟨⟨(R u24 Z996 24),(R (R Z5043 u12 12) u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1773,(R Z6597 u64 64),Z1773,Z1773⟩,⟨(R u113 Z2510 113),(R (R (R Z7306 u16 16) u64 64) u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3467⟩,⟨⟨(R u87 Z1186 87),(R Z5395 u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1962,Z6842,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R (R Z7443 u64 64) u82 82),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1219 24),Z5662,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2018,(R Z6880 u64 64),Z2018,Z2018⟩,⟨Z2754,(R Z7475 u82 82),Z2754,Z2754⟩⟩,⟨⟨(R u87 Z346 87),Z4520,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u124 Z1446 124),Z5796,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2197,(R Z7004 u70 70),Z2197,Z2197⟩,⟨(R u113 Z2924 113),Z7757,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z755,(R (R Z4993 u12 12) u76 76),Z755,Z755⟩,⟨Z1608,(R (R Z6292 u16 16) u64 64),Z1608,Z1608⟩,⟨(R u109 Z2326 109),(R Z7214 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z1039 u82 82),Z5249,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1837,(R Z6725 u70 70),Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R Z7356 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4064 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1310 26),Z5713,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2048,(R Z6910 u70 70),Z2048,Z2048⟩,⟨(R Z2786 u126 126),Z7533,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4588,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,Z5843,Z1500,Z1500⟩,⟨(R u43 Z2224 43),Z7050,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7792,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5011 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6334 u82 82),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7260,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3258⟩,⟨⟨(R u24 Z1096 24),Z5278,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1875,(R Z6769 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2605 113),(R Z7388 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4108 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1326 26),Z5743,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u8 Z2064 8),(R (R Z6932 u70 70) u82 82),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2830,(R Z7604 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z618,(R (R Z4929 u12 12) u76 76),Z618,Z618⟩,⟨(R u26 Z1524 26),(R Z6028 u64 64),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2241 107),Z7146,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3091 124),(R Z7836 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z5029 u12 12) u76 76),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6510,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2482,(R (R Z7293 u16 16) u82 82),Z2482,Z2482⟩,Z3328⟩,⟨⟨Z1112,Z5368,Z1112,Z1112⟩,⟨(R u109 Z1918 109),Z6796,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2663 124),(R Z7413 u82 82),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4252,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1393,Z5770,Z1393,Z1393⟩,⟨(R Z2097 u72 72),(R Z6967 u70 70),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2868,(R Z7704 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z713 78),(R (R Z4948 u12 12) u76 76),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1578,(R Z6166 u64 64),Z1578,Z1578⟩,⟨(R u45 Z2309 45),(R Z7186 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u24 Z1001 24),(R (R (R Z5049 u12 12) u76 76) u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1778,(R Z6628 u64 64),Z1778,Z1778⟩,⟨(R u113 Z2514 113),(R Z7321 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3495⟩,⟨⟨(R u87 Z1190 87),Z5411,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1967,Z6849,Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R Z7449 u82 82),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1254,Z5666,Z1254,Z1254⟩,⟨Z2023,(R (R Z6885 u16 16) u70 70),Z2023,Z2023⟩,⟨Z2763,(R Z7480 u82 82),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z357 8),Z4540,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1466,Z5806,Z1466,Z1466⟩,⟨Z2203,(R Z7010 u70 70),Z2203,Z2203⟩,⟨(R u113 Z2937 113),(R Z7768 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z767,(R (R Z4997 u12 12) u76 76),Z767,Z767⟩,⟨(R u87 Z1612 87),(R Z6305 u82 82),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2331 45),Z7240,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z1063 u23 23),Z5259,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1856,Z6738,Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R Z7362 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4078 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1314 26),Z5719,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2052,(R (R (R Z6917 u16 16) u70 70) u82 82),Z2052,Z2052⟩,⟨(R Z2810 u23 23),Z7552,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u26 Z479 26),Z4648,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1507,Z5849,Z1507,Z1507⟩,⟨(R u107 Z2228 107),(R (R Z7067 u16 16) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),Z7806,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z5015 u12 12) u76 76),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1661,(R (R Z6346 u64 64) u82 82),Z1661,Z1661⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7270,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3263⟩,⟨⟨Z1100,Z5288,Z1100,Z1100⟩,⟨Z1879,(R Z6774 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2616 113),(R Z7392 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3684⟩⟩,⟨⟨⟨Z139,(R (R Z4120 u12 12) u76 76),Z139,Z139⟩,⟨Z1360,(R Z5752 u126 126),Z1360,Z1360⟩,⟨(R u8 Z2068 8),(R (R Z6937 u70 70) u82 82),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2834,Z7621,Z2834,Z2834⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4933 u12 12) u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1532 26),(R (R Z6040 u16 16) u70 70),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u43 Z2247 43),Z7160,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3095 124),(R Z7842 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z986,(R (R (R Z5034 u12 12) u76 76) u126 126),Z986,Z986⟩,⟨Z1754,(R Z6530 u64 64),Z1754,Z1754⟩,⟨(R u49 Z2490 49),(R (R Z7298 u16 16) u82 82),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3378⟩,⟨⟨Z1130,Z5376,Z1130,Z1130⟩,⟨(R u109 Z1931 109),(R Z6805 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2668 124),(R Z7421 u82 82),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4340,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1398,Z5775,Z1398,Z1398⟩,⟨(R Z2101 u72 72),(R Z6983 u70 70),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2877,Z7721,Z2877,Z2877⟩⟩,⟨⟨(R u78 Z720 78),(R (R Z4955 u12 12) u76 76),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1585,Z6198,Z1585,Z1585⟩,⟨(R u109 Z2313 109),(R Z7191 u82 82),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1005,(R (R (R Z5056 u12 12) u76 76) u126 126),Z1005,Z1005⟩,⟨Z1782,(R Z6688 u64 64),Z1782,Z1782⟩,⟨(R u113 Z2518 113),(R Z7343 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3501⟩,⟨⟨(R u87 Z1194 87),Z5473,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1975,(R Z6855 u64 64),Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R Z7453 u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1296,Z5688,Z1296,Z1296⟩,⟨Z2029,(R Z6892 u70 70),Z2029,Z2029⟩,⟨Z2773,(R (R Z7487 u64 64) u82 82),Z2773,Z2773⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4558,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1477,Z5819,Z1477,Z1477⟩,⟨(R u43 Z2212 43),(R Z7025 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2965 26),Z7776,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z775,(R (R Z5002 u12 12) u76 76),Z775,Z775⟩,⟨(R u87 Z1616 87),(R Z6312 u82 82),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2337 45),(R Z7247 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3239⟩,⟨⟨(R u87 Z1071 87),Z5268,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1863,(R Z6747 u64 64),Z1863,Z1863⟩,⟨(R Z2574 u82 82),(R Z7367 u16 16),(R Z2574 u82 82),(R Z2574 u82 82)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4086 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1318 26),Z5725,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u8 Z2056 8),(R (R Z6923 u16 16) u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2818,(R Z7563 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z512,Z4720,Z512,Z512⟩,⟨Z1514,Z5865,Z1514,Z1514⟩,⟨(R u107 Z2233 107),(R Z7080 u82 82),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3079 124),(R Z7816 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z5020 u12 12) u76 76),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1670,Z6410,Z1670,Z1670⟩,⟨(R Z2457 u16 16),Z7281,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3298⟩,⟨⟨Z1104,Z5303,Z1104,Z1104⟩,⟨Z1884,(R Z6782 u82 82),Z1884,Z1884⟩,⟨Z2647,(R Z7400 u82 82),Z2647,Z2647⟩,Z3710⟩⟩,⟨⟨⟨Z183,Z4210,Z183,Z183⟩,⟨Z1382,Z5757,Z1382,Z1382⟩,⟨Z2078,(R (R Z6942 u70 70) u82 82),Z2078,Z2078⟩,⟨Z2846,Z7689,Z2846,Z2846⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4940 u12 12) u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u78 Z1548 78),(R Z6058 u70 70),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2273 107),Z7170,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3099 124),(R Z7848 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z992,(R (R Z5038 u12 12) u76 76),Z992,Z992⟩,⟨Z1769,Z6552,Z1769,Z1769⟩,⟨(R u113 Z2506 113),(R (R Z7302 u16 16) u82 82),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z5381,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1950,Z6833,Z1950,Z1950⟩,⟨(R u124 Z2672 124),(R Z7436 u82 82),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3773⟩⟩,⟨⟨⟨Z300,(R Z4364 u126 126),Z300,Z300⟩,⟨Z1409,(R Z5781 u126 126),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6992 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2887,(R Z7731 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z724,(R (R Z4959 u12 12) u76 76),Z724,Z724⟩,⟨(R u87 Z1600 87),(R (R Z6236 u16 16) u82 82),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2317 109),(R Z7195 u82 82),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z1009,Z5202,Z1009,Z1009⟩,⟨(R u43 Z1801 43),(R Z6712 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2522,(R Z7347 u16 16),Z2522,Z2522⟩,Z3525⟩,⟨⟨(R (R u87 Z1198 87) u88 88),Z5483,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1990,Z6863,Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R Z7459 u82 82),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31557 ok31557)
