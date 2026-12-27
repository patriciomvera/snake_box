import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s33141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774708756306296856) (lf 91264834273318) (lf 57349)) (node (lf 8191210140077751713934) (lf 1144030863249014800) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 105564659466284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181262891) (lf 846754804398145544) (lf 7181262891) (lf 7181262891))) (node (node (lf 79791760605869319544422404) (lf 136352529367070) (lf 1099005860212703288) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 954868684320047128) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854107422429315212) (lf 1117002670965063734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880247) (lf 7010501415318493364236) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301854223) (lf 918834390481076278) (lf 5301854223) (lf 5301854223)) (node (lf 7449436199) (lf 17046126620) (lf 7449436199) (lf 7449436199)) (node (lf 1777815) (lf 950352988990685192) (lf 1777815) (lf 1777815)) (node (lf 3359007) (lf 846770198366470164) (lf 3359007) (lf 3359007))) (node (node (lf 1237015) (lf 1143997877899690000) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 1117009266424315934) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990851) (lf 103365233762342) (lf 1990851) (lf 1990851)) (node (lf 3490139) (lf 103366039699506) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 139651064201240) (lf 1071950177184907306) (lf 1597579)) (node (lf 1400995) (lf 711652307900809240) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 1117004869317263404) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 846766899026231304) (lf 15906676909) (lf 15906676909))) (node (node (lf 7379454317793297612932) (lf 927848736896958504) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3959791659) (lf 810734797835190300) (lf 3959791659) (lf 3959791659)) (node (lf 1071978770998018190) (lf 927851479636181050) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139654823035114) (lf 747685508603494414) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 26939175854089) (lf 113260637044794) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031301390908245950482) (lf 136353669611548) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 729113) (lf 122604942131212) (lf 729113) (lf 729113)) (node (lf 3244337) (lf 1044938477575929876) (lf 3244337) (lf 3244337))) (node (node (lf 31337759285257) (lf 7822131135164449013776) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104751532957909018) (lf 7379508369780556333096) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15638241477) (lf 1062965521945559082) (lf 15638241477) (lf 15638241477)) (node (lf 3342697) (lf 7010510435711887654948) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10000343173) (lf 12885450780) (lf 12616925232) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 6715389545532692463640) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663051) (lf 954862082686664756) (lf 1663051) (lf 1663051)) (node (lf 1933544) (lf 882780298319101960) (lf 1933544) (lf 1933544))) (node (node (lf 13624500363) (lf 900827139401121836) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416805) (lf 954855485616750620) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728707) (lf 136352865189960) (lf 1728707) (lf 1728707)) (node (lf 3285391) (lf 78069084061710) (lf 3285391) (lf 3285391))) (node (node (lf 79724123619464) (lf 16644595904) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864357) (lf 7527046288075924013086) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810587) (lf 1004407180038225934) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 1071946882005975076) (lf 3547567) (lf 3547567))) (node (node (lf 972865490711117960) (lf 1116987275251908624) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 140200551833759) (lf 927847087629516840) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040911047) (lf 103366039068722) (lf 16040911047) (lf 16040911047)) (node (lf 3416479) (lf 801730897383931940) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208302727) (lf 810737553727979550) (lf 855787295239290930) (lf 11208302727)) (node (lf 1384489) (lf 1144013271599579160) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 1117005969365778484) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905641074869) (lf 1062924286098538504) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 112709673787525) (lf 107215270084660) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062952877763674276) (lf 927840484519739420) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834406036) (lf 1117005970707955784) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3457297) (lf 801728704534691860) (lf 3457297) (lf 3457297))) (node (node (lf 46731190509573) (lf 136353133649996) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098981675319574676) (lf 927828389891883038) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 23623041104) (lf 14966587472) (lf 23623041104) (lf 23623041104)) (node (lf 3391821) (lf 93469226434602) (lf 3391821) (lf 3391821))) (node (node (lf 1302559) (lf 139647640879120) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 6715425585324827770924) (lf 1663171) (lf 1663171)) (node (lf 136904835915945) (lf 122608297836606) (lf 136904835915945) (lf 136904835915945)) (node (lf 89619861815312) (lf 1098981674178215972) (lf 89619861815312) (lf 89619861815312))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878301993096364056) (lf 103365233737766) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 774702701744455704) (lf 106113677861009) (lf 106113677861009)) (node (lf 4899528711) (lf 136350985044012) (lf 4899528711) (lf 4899528711)) (node (lf 16040943819) (lf 666607515399782408) (lf 16040943819) (lf 16040943819))) (node (node (lf 92918464454791) (lf 878296496611885096) (lf 127555966140496) (lf 92918464454791)) (node (lf 57728185999369) (lf 1117002668951797784) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523139599) (lf 1144026467752575030) (lf 44535523139599) (lf 44535523139599)) (node (lf 136905775554793) (lf 846770197829599244) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 113809185431687) (lf 954863187500105782) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449403407) (lf 116561118134300) (lf 7449403407) (lf 7449403407)) (node (lf 1827015) (lf 122608164077576) (lf 1827015) (lf 1827015)) (node (lf 3490079) (lf 855765297221992468) (lf 3490079) (lf 3490079))) (node (node (lf 10268893331) (lf 810727101253779472) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 6715389554328785485864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315726437) (lf 1062972118746890278) (lf 7315726437) (lf 7315726437)) (node (lf 3408225) (lf 127554087092280) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 107213658325020) (lf 103365501976618) (lf 1089541)) (node (lf 88255274414894044227608610) (lf 1144001176971493400) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99135754527527676485861384) (lf 1117009267363840044) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114718443) (lf 747672308692598792) (lf 17114718443) (lf 17114718443))) (node (node (lf 1006739467) (lf 136352529449000) (lf 1006739467) (lf 1006739467)) (node (lf 128654404575394) (lf 900806791724777500) (lf 128654404575394) (lf 128654404575394)) (node (lf 44535523155985) (lf 954875276826345530) (lf 44535523155985) (lf 44535523155985)) (node (lf 140204578889967) (lf 87970460139534) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 44531361882121) (lf 16644333626) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089971177462849698) (lf 6641584558137745408030) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 14564368537) (lf 1004410478438940684) (lf 14564368537) (lf 14564368537)) (node (lf 3506485) (lf 8560145015501272629268) (lf 3506485) (lf 3506485))) (node (node (lf 84628054252196339615170568) (lf 864783497095872528) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115557138605) (lf 1116991674909098024) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906676901) (lf 122607492284464) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 6567806592340562624548) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 112161125400604) (lf 134148203675696) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 7600833261072361553944) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 918839889180065844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443662515) (lf 801715505831755784) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559941) (lf 927848737165393964) (lf 15944059559941) (lf 15944059559941)) (node (lf 11068532857727317475340) (lf 819749693805658140) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 64327135043605) (lf 136353133625420) (lf 64327135043605) (lf 64327135043605)) (node (lf 3350935) (lf 8781451897892126474254) (lf 3350935) (lf 3350935))) (node (node (lf 3422724115) (lf 17047249088) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995749) (lf 1144008873955655710) (lf 103915996995749) (lf 103915996995749)) (node (lf 2056403) (lf 950352989795991572) (lf 2056403) (lf 2056403)) (node (lf 3260741) (lf 91270202982438) (lf 3260741) (lf 3260741))) (node (node (lf 3959660571) (lf 7379508356586416799760) (lf 3959660571) (lf 3959660571)) (node (lf 139650796011678) (lf 7527172394363048755240) (lf 139650796011678) (lf 139650796011678)) (node (lf 9076870068535266164902) (lf 14161510456) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3383707) (lf 8707664933691781955620) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 89620801339422) (lf 855781791104483378) (lf 13355835527)) (node (lf 57727112241189) (lf 1116992773347000344) (lf 57727112241189) (lf 57727112241189)) (node (lf 12248998395249496195084) (lf 139654621200436) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1117027414004367540) (lf 846754804666581004) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 918813498284261508) (lf 927848737702264884) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288686631) (lf 100059450884124) (lf 3288686631) (lf 3288686631)) (node (lf 729159) (lf 7822347340931912024140) (lf 729159) (lf 729159)) (node (lf 3326229) (lf 1062937482922655764) (lf 3326229) (lf 3326229))) (node (node (lf 99516071190675) (lf 136353670258772) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930803) (lf 954868684722700318) (lf 34638441930803) (lf 34638441930803)) (node (lf 942187) (lf 122606552743972) (lf 942187) (lf 942187)) (node (lf 3539279) (lf 1098971778305130538) (lf 3539279) (lf 3539279))) (node (node (lf 1288063580368977934) (lf 139650862809104) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 97926681079912863791333380) (lf 7527082324569524437036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241449) (lf 127558314950736) (lf 15638241449) (lf 15638241449)) (node (lf 927848735286345744) (lf 846770199574429734) (lf 927848735286345744) (lf 927848735286345744))))) (node (node (node (node (lf 1335429) (lf 107215269855256) (lf 1098981674312433702) (lf 1335429)) (node (lf 864779649745617040) (lf 105563317043224) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15503843527) (lf 927847087897952300) (lf 15503843527) (lf 15503843527)) (node (lf 9224444023324234301610) (lf 87970057420808) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92918464454789) (lf 819747502097350696) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447385737) (lf 1144026465739309080) (lf 128104447385737) (lf 128104447385737)) (node (lf 12322785372643846045710) (lf 1117009268034928694) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 136905708437720) (lf 855760899175481356) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 927820697673220230) (lf 139650191876150) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288702993) (lf 954873077803057180) (lf 3288702993) (lf 3288702993)) (node (lf 1630359) (lf 1071979315988381704) (lf 1630359) (lf 1630359)) (node (lf 3227941) (lf 801722102901522452) (lf 3227941) (lf 3227941))) (node (node (lf 10671546515) (lf 927820693310242832) (lf 10671546515) (lf 10671546515)) (node (lf 31339638497305) (lf 7527046293573482151976) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852630117) (lf 116009885696042) (lf 7852630117) (lf 7852630117)) (node (lf 3514795) (lf 127555966599272) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 98960543219740) (lf 1044938479052324906) (lf 4630585349)) (node (lf 95119098552453) (lf 756688304174596120) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595131529) (lf 864791196093300788) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718415) (lf 8560036922513145774088) (lf 17114718415) (lf 17114718415))) (node (node (lf 9597722763) (lf 878300894926897196) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 139648580173852) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 136353266909242) (lf 5436448841) (lf 5436448841)) (node (lf 1148555360443547838) (lf 747675606690611214) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10035389090457605750792) (lf 109964049014856) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1482805) (lf 7822176178857304195102) (lf 1482805) (lf 1482805)) (node (lf 1117012018828214424) (lf 122606285078542) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3178809) (lf 765702107344224292) (lf 3178809) (lf 3178809))) (node (node (lf 88520954929289) (lf 7822176171160722800656) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564735) (lf 1116992774420742184) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 122608297689136) (lf 1892455) (lf 1892455)) (node (lf 3277173) (lf 801730896981262372) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13221798021) (lf 16644333596) (lf 127555966140464) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 6715425574329711493144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772278987) (lf 7600959377255090946100) (lf 15772278987) (lf 15772278987)) (node (lf 2007157) (lf 1098953083654176776) (lf 2007157) (lf 2007157))) (node (node (lf 42334217805837) (lf 136352529481772) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460059277) (lf 927836086473162780) (lf 103915460059277) (lf 103915460059277)) (node (lf 134705007239381) (lf 139651802726478) (lf 134705007239381) (lf 134705007239381)) (node (lf 3227913) (lf 882808890587643918) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 954873085252239432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 1116991674238009374) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056347) (lf 116009618112550) (lf 2056347) (lf 2056347)) (node (lf 3408201) (lf 1062940782262845478) (lf 3408201) (lf 3408201))) (node (node (lf 10671579275) (lf 1144013271062708240) (lf 10671579275) (lf 10671579275)) (node (lf 106115624304800) (lf 1144024267789762600) (lf 106115624304800) (lf 106115624304800)) (node (lf 13282128667113555558440) (lf 122608298721342) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 734173610343907344) (lf 90165322645540) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 1122313) (lf 900809546275553310) (lf 107764756545592) (lf 1122313)) (node (lf 31338833174537) (lf 918817891968040984) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629957) (lf 136351656132662) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023543) (lf 765699906978791436) (lf 2023543) (lf 2023543))) (node (node (lf 918828891648401540) (lf 139650057658420) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228259879) (lf 954863182198259740) (lf 4228259879) (lf 4228259879)) (node (lf 679959) (lf 139654621397068) (lf 679959) (lf 679959)) (node (lf 3490073) (lf 738671706507608084) (lf 3490073) (lf 3490073))) (node (node (lf 117108257235077) (lf 17047683235) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633258023) (lf 1117002669354450974) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990885) (lf 122606553006116) (lf 1990885) (lf 1990885)) (node (lf 3424597) (lf 104464342564912) (lf 3424597) (lf 3424597))) (node (node (lf 105014166282391) (lf 1117002668414926864) (lf 105014166282391) (lf 105014166282391)) (node (lf 125908377215173) (lf 1144013272941756460) (lf 125908377215173) (lf 125908377215173)) (node (lf 16712016073) (lf 846753704886501384) (lf 16712016073) (lf 16712016073)) (node (lf 136352529252368) (lf 855775192826642470) (lf 136352529252368) (lf 136352529252368))))) (node (node (node (node (lf 1335431) (lf 954870333587488792) (lf 93462246850602) (lf 1335431)) (node (lf 352291) (lf 6198817661073102192664) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 7600959372857044434988) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726093) (lf 1098966279136378888) (lf 15906726093) (lf 15906726093))) (node (node (lf 110512261243017) (lf 105564391890984) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 1144030863785885720) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405532684431) (lf 112163071557690) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056315) (lf 103363488907276) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 109962102112314) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 139651667558428) (lf 1466419) (lf 1466419)) (node (lf 729173) (lf 1004392886252634124) (lf 729173) (lf 729173)) (node (lf 3162407) (lf 1098959680723943444) (lf 3162407) (lf 3162407))) (node (node (lf 12282159239) (lf 6346391609265000529936) (lf 12282159239) (lf 12282159239)) (node (lf 1405154423310975000) (lf 1144008874626744360) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 7852564517) (lf 1004407181917274154) (lf 7852564517) (lf 7852564517)) (node (lf 3211625) (lf 127554087092304) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2483200005) (lf 10939219996) (lf 103366038798384) (lf 2483200005)) (node (lf 99517413499013) (lf 7822176175558769311768) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044945627757707400) (lf 105565196337204) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15973843176) (lf 765686708812726280) (lf 15973843176) (lf 15973843176))) (node (node (lf 10403045515) (lf 107213926907948) (lf 10403045515) (lf 10403045515)) (node (lf 24741897609229) (lf 92362869375004) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396576851988690042896) (lf 17047683130) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3162371) (lf 8781397854696597929998) (lf 3162371) (lf 3162371))) (node (node (lf 88520417992841) (lf 113262785462350) (lf 88520417992841) (lf 88520417992841)) (node (lf 29140480991253) (lf 6715389548831227346974) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827037) (lf 1004396184921784334) (lf 1827037) (lf 1827037)) (node (lf 3391803) (lf 103365100175396) (lf 3391803) (lf 3391803))) (node (node (lf 7969714099905612644488) (lf 864785696119160848) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228309023) (lf 136350716608552) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 127558314950704) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 90165322580004) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 756694358199435294) (lf 103366038847538) (lf 2617368583)) (node (lf 1035927981128999074) (lf 7527082313574408159256) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535388921925) (lf 7822338320538517733428) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905641320629) (lf 1062952875280138248) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 95117487743115) (lf 878301994975412276) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812884133) (lf 98959939239964) (lf 130304812884133) (lf 130304812884133)) (node (lf 134705007206549) (lf 7822338331533634011208) (lf 134705007206549) (lf 134705007206549)) (node (lf 3195149) (lf 1071960074937548814) (lf 3195149) (lf 3195149))) (node (node (lf 29139004497941) (lf 927853686511222860) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460757) (lf 1116992773749653534) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827023) (lf 14161281080) (lf 1827023) (lf 1827023)) (node (lf 3162443) (lf 801734202898137130) (lf 3162443) (lf 3162443))) (node (node (lf 156132597514260) (lf 1144014370574352400) (lf 156132597514260) (lf 156132597514260)) (node (lf 565315) (lf 1144027566324695080) (lf 565315) (lf 565315)) (node (lf 16712016103) (lf 129757338894444) (lf 16712016103) (lf 16712016103)) (node (lf 810737552788455440) (lf 103365099520036) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 40134926082057) (lf 927848736225869854) (lf 130854501072952) (lf 40134926082057)) (node (lf 26940786647049) (lf 139648177750040) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472097464516) (lf 954868686333313078) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114800375) (lf 1062937482385784844) (lf 17114800375) (lf 17114800375))) (node (node (lf 43432789811215) (lf 105565331415094) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449600049) (lf 109955995090972) (lf 7449600049) (lf 7449600049)) (node (lf 1777875) (lf 1004379691844468744) (lf 1777875) (lf 1777875)) (node (lf 3440925) (lf 9002749779680795328532) (lf 3440925) (lf 3440925))) (node (node (lf 954846693886673028) (lf 684626312090026000) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841255) (lf 1144026466141962270) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990887) (lf 1004396186532397094) (lf 1990887) (lf 1990887)) (node (lf 3473751) (lf 129753110380592) (lf 3473751) (lf 3473751))) (node (node (lf 8191075032088930599054) (lf 1144026465202438160) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670172896167502018) (lf 7600878308063751618604) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9150634525732254580904) (lf 6272532570977943535624) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 734173610880778264) (lf 846774597621006374) (lf 734173610880778264) (lf 734173610880778264)))))) (node (node (node (node (node (lf 90119) (lf 878296495538143256) (lf 1044926379994841126) (lf 90119)) (node (lf 88521357598865) (lf 139654620905488) (lf 88521357598865) (lf 88521357598865)) (node (lf 1630279) (lf 900814488306401324) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 7010402333927667777544) (lf 16040960235) (lf 16040960235))) (node (node (lf 79791760605869320014209030) (lf 139648916766750) (lf 107764756643908) (lf 79791760605869320014209030)) (node (lf 31339370061833) (lf 136352327991320) (lf 31339370061833) (lf 31339370061833)) (node (lf 1062970472097415308) (lf 1144024268729286710) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114783975) (lf 8707601870102859120652) (lf 17114783975) (lf 17114783975))) (node (node (lf 87420906365067) (lf 918841538581725238) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228210703) (lf 109964048269340) (lf 4228210703) (lf 4228210703)) (node (lf 1728711) (lf 1004396184519131144) (lf 1728711) (lf 1728711)) (node (lf 3408159) (lf 7010528441314304147476) (lf 3408159) (lf 3408159))) (node (node (lf 2080579607) (lf 711647907975233552) (lf 2080579607) (lf 2080579607)) (node (lf 1107989974220161174) (lf 1144030864188538910) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990819) (lf 116011094556710) (lf 1990819) (lf 1990819)) (node (lf 3539291) (lf 1071954578587369522) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335443) (lf 89620801110044) (lf 846774597889441834) (lf 1335443)) (node (lf 1466531) (lf 864778000074522648) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877828) (lf 7822347323339725979692) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906480301) (lf 8560027915313891016712) (lf 15906480301) (lf 15906480301))) (node (node (lf 7379454317793767399558) (lf 954855490918711336) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3959775243) (lf 819741997224149020) (lf 3959775243) (lf 3959775243)) (node (lf 8781650092016033906830) (lf 954873077803057210) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1007725) (lf 765699907113009166) (lf 1007725) (lf 1007725))) (node (node (lf 44531361898505) (lf 113262784528442) (lf 44531361898505) (lf 44531361898505)) (node (lf 133602945179827) (lf 139652204494876) (lf 133602945179827) (lf 133602945179827)) (node (lf 5973286937) (lf 122608164110348) (lf 5973286937) (lf 5973286937)) (node (lf 3309873) (lf 1071960075340202004) (lf 3309873) (lf 3309873))) (node (node (lf 10330428896601853558792) (lf 1116979578670399504) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11585104751532957843482) (lf 7527082322370501181480) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638241445) (lf 1071972721200316458) (lf 15638241445) (lf 15638241445)) (node (lf 3195245) (lf 747687703466000420) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11074084997) (lf 13087801372) (lf 104457765847088) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 774702702684110872) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302231115) (lf 136351521914932) (lf 5302231115) (lf 5302231115)) (node (lf 7852679219) (lf 74772159791112) (lf 7852679219) (lf 7852679219))) (node (node (lf 7453250302387237781643) (lf 918828892922937388) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 136350716461084) (lf 59926672416781) (lf 59926672416781)) (node (lf 1990867) (lf 139651400073288) (lf 1990867) (lf 1990867)) (node (lf 3293443) (lf 103363622862862) (lf 3293443) (lf 3293443))) (node (node (lf 87970662170764) (lf 17047224355) (lf 87970662170764) (lf 87970662170764)) (node (lf 64325255864341) (lf 7600833264370896437278) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827019) (lf 122605076611086) (lf 1827019) (lf 1827019)) (node (lf 3178821) (lf 765703206855852070) (lf 3178821) (lf 3178821))) (node (node (lf 1269787) (lf 1144008873016131600) (lf 1269787) (lf 1269787)) (node (lf 105565935550622) (lf 954868685393788968) (lf 105565935550622) (lf 105565935550622)) (node (lf 16040911015) (lf 122608164421682) (lf 16040911015) (lf 16040911015)) (node (lf 3441021) (lf 846774597486788644) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13355786375) (lf 878300893987373086) (lf 1071960077353467954) (lf 13355786375)) (node (lf 26940786663461) (lf 819738698957897752) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162573) (lf 1144027567130001460) (lf 59928820162573) (lf 59928820162573)) (node (lf 134705544077493) (lf 1071931485487497224) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 112711552868493) (lf 900818892459933748) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 954862082686615580) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9002984002601856041108) (lf 1117009269242888264) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3522833) (lf 103364831641620) (lf 3522833) (lf 3522833))) (node (node (lf 46732801187861) (lf 954876383787122766) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 954849988058759198) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 843877) (lf 1004393987374891044) (lf 843877) (lf 843877)) (node (lf 3359055) (lf 1044928582776586282) (lf 3359055) (lf 3359055))) (node (node (lf 1288046537603203086) (lf 900825488254631952) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1613893) (lf 810742494819418156) (lf 1613893) (lf 1613893)) (node (lf 128108608430249) (lf 1062972120357503038) (lf 128108608430249) (lf 128108608430249)) (node (lf 107212047859728) (lf 765703199339659302) (lf 107212047859728) (lf 107212047859728))))) (node (node (node (node (lf 1106053) (lf 89620398686232) (lf 1044938478783889446) (lf 1106053)) (node (lf 88521290481808) (lf 810731499300290584) (lf 88521290481808) (lf 88521290481808)) (node (lf 13893181639) (lf 139649519927340) (lf 13893181639) (lf 13893181639)) (node (lf 16040943787) (lf 846758102933078024) (lf 16040943787) (lf 16040943787))) (node (node (lf 110510650499207) (lf 810740302842593320) (lf 129754989428816) (lf 110510650499207)) (node (lf 92919941079177) (lf 1144024266716020760) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028331806735) (lf 7822347328837284118582) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905641238745) (lf 7010528436916257636364) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 113810124972175) (lf 954870335600754742) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449600015) (lf 16644571164) (lf 7449600015) (lf 7449600015)) (node (lf 2023647) (lf 1004407179635572744) (lf 2023647) (lf 2023647)) (node (lf 3522847) (lf 801722101290909716) (lf 3522847) (lf 3522847))) (node (node (lf 10671562903) (lf 819734300642738192) (lf 10671562903) (lf 10671562903)) (node (lf 31339772813353) (lf 774711498777133096) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852597349) (lf 116009885630506) (lf 7852597349) (lf 7852597349)) (node (lf 3440993) (lf 130852622024760) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 94568939094044) (lf 855777391849963562) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 6346436649659320827928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 1144030865128063020) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943823) (lf 846767998537875464) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885787659) (lf 139649252352040) (lf 2885787659) (lf 2885787659)) (node (lf 1053936882281627786) (lf 927828389891653660) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436465225) (lf 136353132675130) (lf 5436465225) (lf 5436465225)) (node (lf 140204578824383) (lf 103364831592462) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 44533509398541) (lf 16644595770) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929043885775664726162) (lf 6715371534432717832222) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711885001) (lf 122604942393356) (lf 16711885001) (lf 16711885001)) (node (lf 3408183) (lf 8707718968091217477652) (lf 3408183) (lf 3408183))) (node (node (lf 10330573028832560988168) (lf 7379454313390888255504) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12886450356) (lf 1144013272673321000) (lf 12886450356) (lf 12886450356)) (node (lf 16443547845) (lf 14965735472) (lf 16443547845) (lf 16443547845)) (node (lf 3482023) (lf 846770199440212004) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 113262784528412) (lf 104466221613104) (lf 13221601413)) (node (lf 1368103) (lf 7822194189957278826520) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 954868686199095348) (lf 13893214411) (lf 13893214411)) (node (lf 16577880243) (lf 103363220275208) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 954857689941966892) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460059301) (lf 94561892663324) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544308436063486623812) (lf 139651668508748) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3547567) (lf 103363622928398) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 918844288233209928) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995733) (lf 6715425577628246376478) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728667) (lf 116011094409236) (lf 1728667) (lf 1728667)) (node (lf 3293509) (lf 103365234393126) (lf 3293509) (lf 3293509))) (node (node (lf 3959676955) (lf 7600869285471334072336) (lf 3959676955) (lf 3959676955)) (node (lf 106115691421857) (lf 7600959370658021179432) (lf 106115691421857) (lf 106115691421857)) (node (lf 1908841) (lf 14966816824) (lf 1908841) (lf 1908841)) (node (lf 113262784528419) (lf 9002812838871671652388) (lf 113262784528419) (lf 113262784528419)))) (node (node (node (lf 11208417415) (lf 107212987383838) (lf 8707718984583891894322) (lf 11208417415)) (node (lf 31339370061863) (lf 1144014371111223320) (lf 31339370061863) (lf 31339370061863)) (node (lf 12249124497688531386380) (lf 105565330554934) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9150688575524852891828) (lf 846758103201513484) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7527046280383705464964) (lf 954862087988478004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259883) (lf 105565330522140) (lf 4228259883) (lf 4228259883)) (node (lf 974937) (lf 1117005970976391244) (lf 974937) (lf 974937)) (node (lf 3375385) (lf 1071944682177413140) (lf 3375385) (lf 3375385))) (node (node (lf 117108257235091) (lf 136353670520916) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796967) (lf 136352328040478) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 122606552809508) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293521) (lf 97867272699952) (lf 3293521) (lf 3293521))) (node (node (lf 10551816850382935736334) (lf 7527172381168909221904) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681115941660810297348) (lf 7600869300864496861228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835899593) (lf 130856849883216) (lf 136904835899593) (lf 136904835899593)) (node (lf 954852740864573456) (lf 801731996492890150) (lf 954852740864573456) (lf 954852740864573456))))) (node (node (node (node (lf 1597573) (lf 900827138058944536) (lf 8781505954281794551846) (lf 1597573)) (node (lf 105563922038928) (lf 954846689523630104) (lf 105563922038928) (lf 105563922038928)) (node (lf 13893165191) (lf 954868685662224428) (lf 13893165191) (lf 13893165191)) (node (lf 1941613) (lf 87970057486344) (lf 1941613) (lf 1941613))) (node (node (lf 92919001391241) (lf 878301994170105896) (lf 92919001391241) (lf 92919001391241)) (node (lf 92919873962120) (lf 1117005967486730264) (lf 92919873962120) (lf 92919873962120)) (node (lf 12322920481182758551566) (lf 1144030865799151670) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1121531563521933528) (lf 1062926485121531916) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 927828394321764490) (lf 139651064447030) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288670225) (lf 136352864206876) (lf 3288670225) (lf 3288670225)) (node (lf 2023575) (lf 639588118470705164) (lf 2023575) (lf 2023575)) (node (lf 3260709) (lf 9002812830075578630164) (lf 3260709) (lf 3260709))) (node (node (lf 12282159251) (lf 954842291477118992) (lf 12282159251) (lf 12282159251)) (node (lf 11511025036863824265240) (lf 7600833269868454576168) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 7315693637) (lf 116011094589482) (lf 7315693637) (lf 7315693637)) (node (lf 3539297) (lf 129754989854828) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409392645) (lf 107214463729692) (lf 1062952877561839658) (lf 1409392645)) (node (lf 125905692598437) (lf 864783497632743448) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107668906121) (lf 7822239241346715402292) (lf 128107668906121) (lf 128107668906121)) (node (lf 1144045712696983758) (lf 765686706665242632) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403029131) (lf 819749701120606252) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131685) (lf 774711497837576220) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388905489) (lf 139651801792570) (lf 44535388905489) (lf 44535388905489)) (node (lf 1148555359906676926) (lf 747675607227482126) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10035389090457605734408) (lf 109964250579016) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339638579237) (lf 1116985077168144414) (lf 31339638579237) (lf 31339638579237)) (node (lf 614427) (lf 1004392886386851854) (lf 614427) (lf 614427)) (node (lf 3227961) (lf 90170691289124) (lf 3227961) (lf 3227961))) (node (node (lf 88520954912905) (lf 1116985076228620304) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228341815) (lf 1144014372184965160) (lf 4228341815) (lf 4228341815)) (node (lf 7449944167) (lf 116011630624816) (lf 7449944167) (lf 7449944167)) (node (lf 3342709) (lf 90163711967268) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1105927) (lf 16644595740) (lf 129754989428784) (lf 1105927)) (node (lf 100616656707719) (lf 810731499703140376) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893197963) (lf 7822320306140008218676) (lf 13893197963) (lf 13893197963)) (node (lf 7852433461) (lf 882808890184990728) (lf 7852433461) (lf 7852433461))) (node (node (lf 80999653353768227677749252) (lf 139649520787500) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884139) (lf 954857684640038940) (lf 130304812884139) (lf 130304812884139)) (node (lf 134704738771141) (lf 136353670496340) (lf 134704738771141) (lf 134704738771141)) (node (lf 3293449) (lf 103363623125006) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 136352864952392) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 1144013272002232350) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956932425629850) (lf 122606687879206) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3424585) (lf 1071947981517602854) (lf 3424585) (lf 3424585))) (node (node (lf 86871821664394) (lf 864791193677381648) (lf 86871821664394) (lf 86871821664394)) (node (lf 12953567392) (lf 1117004869048827944) (lf 12953567392) (lf 12953567392)) (node (lf 13282128667113555558440) (lf 116011631607876) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 878288798419763216) (lf 1044925280483213348) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 22541666230281) (lf 900827138461597726) (lf 12617121848) (lf 22541666230281)) (node (lf 57728185999399) (lf 927825091356999704) (lf 57728185999399) (lf 57728185999399)) (node (lf 121509793800333) (lf 139650191015990) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986896951) (lf 87970325856268) (lf 7986896951) (lf 7986896951))) (node (node (lf 1171471) (lf 139651064430644) (lf 1171471) (lf 1171471)) (node (lf 3288653839) (lf 136351656099868) (lf 3288653839) (lf 3288653839)) (node (lf 581655) (lf 1117009269645541454) (lf 581655) (lf 581655)) (node (lf 3522841) (lf 846766899831537684) (lf 3522841) (lf 3522841))) (node (node (lf 117110136316053) (lf 17047683267) (lf 117110136316053) (lf 117110136316053)) (node (lf 93694038668630720082395158) (lf 1144024267118673950) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876163) (lf 1044957720103157796) (lf 1876163) (lf 1876163)) (node (lf 3490133) (lf 107762877497392) (lf 3490133) (lf 3490133))) (node (node (lf 105014166282383) (lf 1144024266179149840) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377247941) (lf 819749694074175532) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016041) (lf 630578719991365640) (lf 16712016041) (lf 16712016041)) (node (lf 139651064135696) (lf 91264834207782) (lf 139651064135696) (lf 139651064135696))))) (node (node (node (node (lf 1597575) (lf 136350381834264) (lf 103365501911082) (lf 1597575)) (node (lf 417827) (lf 6346391613663047041048) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 7822320301741961707564) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726061) (lf 6125057697579801018376) (lf 15906726061) (lf 15906726061))) (node (node (lf 6198790635083801870468) (lf 107215269986344) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127554691580040) (lf 139654620971032) (lf 127554691580040) (lf 127554691580040)) (node (lf 1071978770998051014) (lf 116561118134330) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1007675) (lf 1044938477039058956) (lf 1007675) (lf 1007675))) (node (node (lf 9346855575561) (lf 109964249595962) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439284441139) (lf 954876376337989660) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973385289) (lf 1004393985764278284) (lf 5973385289) (lf 5973385289)) (node (lf 3457325) (lf 855787293226024980) (lf 3457325) (lf 3457325))) (node (node (lf 6715326495144419672198) (lf 6641539514444890226704) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576115755) (lf 6715425583125804515368) (lf 34638576115755) (lf 34638576115755)) (node (lf 6778560549) (lf 950367284923760682) (lf 6778560549) (lf 6778560549)) (node (lf 3228009) (lf 747687701318516772) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630683653) (lf 13086703644) (lf 855781789896425520) (lf 4630683653)) (node (lf 125906229502117) (lf 1116985076765491224) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560262138234951729288) (lf 900818886352912436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15973843176) (lf 74770549178376) (lf 15973843176) (lf 15973843176))) (node (node (lf 11476787339) (lf 105564660326444) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 105564390883356) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 918844288031883336) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 765690005200125966) (lf 3187075) (lf 3187075))) (node (node (lf 88520417976457) (lf 116561118781524) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412517) (lf 774706001218994206) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810643) (lf 122605076348942) (lf 1810643) (lf 1810643)) (node (lf 3506491) (lf 90170691551268) (lf 3506491) (lf 3506491))) (node (node (lf 972865490711134356) (lf 7379472327789397770256) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115691372703) (lf 139649251491880) (lf 106115691372703) (lf 106115691372703)) (node (lf 16577798375) (lf 129757338239024) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 1044925280483147812) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79187223900077411688054791) (lf 878294296917508126) (lf 855781789896474674) (lf 79187223900077411688054791)) (node (lf 1035920284480454790) (lf 7600869289869380583448) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388921869) (lf 1117004869854134324) (lf 44535388921869) (lf 44535388921869)) (node (lf 134706483601589) (lf 855758701360300040) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 112709673787531) (lf 98966985719860) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739076749) (lf 105565196288028) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 1117004871196311624) (lf 134704470204565) (lf 134704470204565)) (node (lf 3244301) (lf 9002866869972572291086) (lf 3244301) (lf 3244301))) (node (node (lf 46731190542357) (lf 954875282128011340) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 1144014371513876510) (lf 134702322458773) (lf 134702322458773)) (node (lf 2089183) (lf 14966587448) (lf 2089183) (lf 2089183)) (node (lf 3244363) (lf 93469226237994) (lf 3244363) (lf 3244363))) (node (node (lf 156132597514252) (lf 105562780418064) (lf 156132597514252) (lf 156132597514252)) (node (lf 614467) (lf 1117009267095404584) (lf 614467) (lf 614467)) (node (lf 15638257865) (lf 130856850522222) (lf 15638257865) (lf 15638257865)) (node (lf 878300893047848976) (lf 1044938478649671716) (lf 878300893047848976) (lf 878300893047848976)))) (node (node (node (lf 79790579942186610048679940) (lf 954852741804097566) (lf 134153036005432) (lf 79790579942186610048679940)) (node (lf 57727649128485) (lf 900825488791502872) (lf 57727649128485) (lf 57727649128485)) (node (lf 990904631520952460) (lf 136352328237110) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130791) (lf 6272631652368769122316) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 107215270101046) (lf 5301739535) (lf 5301739535)) (node (lf 7449485327) (lf 113254932627484) (lf 7449485327) (lf 7449485327)) (node (lf 1827033) (lf 1004380791356112904) (lf 1827033) (lf 1827033)) (node (lf 3473693) (lf 6567788569145960087572) (lf 3473693) (lf 3473693))) (node (node (lf 954862087250813074) (lf 864774701002719248) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015642742935) (lf 7822347315643144585246) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892547) (lf 122606686961702) (lf 1892547) (lf 1892547)) (node (lf 3490135) (lf 130852622024752) (lf 3490135) (lf 3490135))) (node (node (lf 8191210140627843104918) (lf 7822347307946563190800) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 7822239236948668891180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 639585917098639368) (lf 1925227) (lf 1925227)) (node (lf 878288798956634136) (lf 7010564480006927826982) (lf 878288798956634136) (lf 878288798956634136)))))) (node (node (node (node (node (lf 155655) (lf 810737553325326360) (lf 1098969576328593446) (lf 155655)) (node (lf 106113677910169) (lf 711652306021744664) (lf 106113677910169) (lf 106113677910169)) (node (lf 5302198343) (lf 927836086473277484) (lf 5302198343) (lf 5302198343)) (node (lf 15906726059) (lf 639585919246123016) (lf 15906726059) (lf 15906726059))) (node (node (lf 79791760605869320014209028) (lf 139651064250398) (lf 1044942878306795588) (lf 79791760605869320014209028)) (node (lf 57728186064937) (lf 139650862874648) (lf 57728186064937) (lf 57728186064937)) (node (lf 1695823) (lf 7822338321638029361206) (lf 1695823) (lf 1695823)) (node (lf 17114783927) (lf 846767998806310924) (lf 17114783927) (lf 17114783927))) (node (node (lf 113809185431691) (lf 927841589735833654) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449436175) (lf 112163071557660) (lf 7449436175) (lf 7449436175)) (node (lf 2023635) (lf 122604673695752) (lf 2023635) (lf 2023635)) (node (lf 3440927) (lf 801722100888240148) (lf 3440927) (lf 3440927))) (node (node (lf 3691192343) (lf 756683904920027152) (lf 3691192343) (lf 3691192343)) (node (lf 1107986125593821334) (lf 139654621020190) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8929278100447367282850) (lf 122608164323366) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 12617777208) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 107212987154460) (lf 7010564482205951082538) (lf 1597587)) (node (lf 1351717) (lf 7822131139562495524888) (lf 1351717) (lf 1351717)) (node (lf 99135164195684672269221896) (lf 1117005968828907564) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1067481769849749676) (lf 6272640657369000624136) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7379454317793767399556) (lf 954870334661230632) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7181131819) (lf 86865311154204) (lf 7181131819) (lf 7181131819)) (node (lf 44535523156041) (lf 136352864206906) (lf 44535523156041) (lf 44535523156041)) (node (lf 958573) (lf 87970460073998) (lf 958573) (lf 958573))) (node (node (lf 44533509398543) (lf 116559171977274) (lf 44533509398543) (lf 44533509398543)) (node (lf 133602810945683) (lf 17047683100) (lf 133602810945683) (lf 133602810945683)) (node (lf 14564368585) (lf 950363984375562252) (lf 14564368585) (lf 14564368585)) (node (lf 3162419) (lf 1098981673104474132) (lf 3162419) (lf 3162419))) (node (node (lf 10330573011789929414664) (lf 1144001176434622480) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11585104749883086422042) (lf 7600869298665473605672) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16443613413) (lf 1071979318270083114) (lf 16443613413) (lf 16443613413)) (node (lf 3244397) (lf 8560036937906308562980) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221568645) (lf 109962102112284) (lf 5369167920) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 864785696656031768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7181295691) (lf 139650056798260) (lf 7181295691) (lf 7181295691)) (node (lf 16577896691) (lf 1044909887320358920) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 918841537910636588) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 139649251344412) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728659) (lf 927853686309896268) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 846774596010393614) (lf 3318163) (lf 3318163))) (node (node (lf 87970662170760) (lf 17047224483) (lf 87970662170760) (lf 87970662170760)) (node (lf 64324987297813) (lf 7822194193255813709854) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826971) (lf 1044957718626762766) (lf 1826971) (lf 1826971)) (node (lf 3195205) (lf 91270202916902) (lf 3195205) (lf 3195205))) (node (node (lf 2080612379) (lf 6715425569931664982032) (lf 2080612379) (lf 2080612379)) (node (lf 139650863194294) (lf 136352328122408) (lf 139650863194294) (lf 139650863194294)) (node (lf 16577781927) (lf 855781791305809970) (lf 16577781927) (lf 16577781927)) (node (lf 3506557) (lf 7010564478907416199204) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10134610055) (lf 819744752982736926) (lf 1098981675117740082) (lf 10134610055)) (node (lf 31338833174565) (lf 864791194214252568) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 1117009267900710964) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117027414004498644) (lf 1098953083654373384) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 112711552835717) (lf 900827139937992756) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674252) (lf 136351521865756) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002017000365523092) (lf 1144030867007111240) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178773) (lf 855771900063236116) (lf 3178773) (lf 3178773))) (node (node (lf 83418980840614172431630340) (lf 136353267867726) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098981675319459988) (lf 136350045519902) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 876647) (lf 950352990869733412) (lf 876647) (lf 876647)) (node (lf 3408207) (lf 1062942981286101034) (lf 3408207) (lf 3408207))) (node (node (lf 1288063580369010710) (lf 954868683783176208) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 46734412161093) (lf 864790096044785708) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712016101) (lf 1071979319612260414) (lf 16712016101) (lf 16712016101)) (node (lf 107215269789712) (lf 6567806593440074252326) (lf 107215269789712) (lf 107215269789712))))) (node (node (node (node (lf 1138821) (lf 107212584730648) (lf 1062952877293404198) (lf 1138821)) (node (lf 105563922088088) (lf 819738698689249304) (lf 105563922088088) (lf 105563922088088)) (node (lf 15503794375) (lf 900825490133680172) (lf 15503794375) (lf 15503794375)) (node (lf 16846250155) (lf 666607517010395144) (lf 16846250155) (lf 16846250155))) (node (node (lf 110511187370119) (lf 810740296400142376) (lf 134153036005456) (lf 110511187370119)) (node (lf 128104447402149) (lf 7822338305145354944536) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197556239) (lf 1117005969499996214) (lf 61028197556239) (lf 61028197556239)) (node (lf 1121531563521933528) (lf 8707628891700623392780) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 711647915559436422) (lf 136351656992822) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11142328850567259275278) (lf 17047224348) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 1826967) (lf 116007604191240) (lf 1826967) (lf 1826967)) (node (lf 3178789) (lf 846774596413046804) (lf 3178789) (lf 3178789))) (node (node (lf 10268893319) (lf 79168729743376) (lf 10268893319) (lf 10268893319)) (node (lf 31339772813337) (lf 864785697729773608) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047258181) (lf 122606955397162) (lf 7047258181) (lf 7047258181)) (node (lf 3473761) (lf 107764757299268) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409359877) (lf 107213926793244) (lf 882808892466692138) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 6641584554839210524696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595147913) (lf 139654621134892) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718439) (lf 7010510420318724866056) (lf 17114718439) (lf 17114718439))) (node (node (lf 5033271307) (lf 139651064332328) (lf 5033271307) (lf 5033271307)) (node (lf 1053936882281627786) (lf 954849988058529820) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535523123217) (lf 139651667558458) (lf 44535523123217) (lf 44535523123217)) (node (lf 140204310388927) (lf 1071944681774759950) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 44533509398537) (lf 17046986810) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089970077883973778) (lf 756691602709479454) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14564270233) (lf 1062972117002059788) (lf 14564270233) (lf 14564270233)) (node (lf 3424567) (lf 9002866873271107174420) (lf 3424567) (lf 3424567))) (node (node (lf 10330573028832560971784) (lf 7527028265980833103888) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12886450348) (lf 864791195287994408) (lf 12886450348) (lf 12886450348)) (node (lf 16443547813) (lf 14161510448) (lf 16443547813) (lf 16443547813)) (node (lf 3178869) (lf 7010528450110397169700) (lf 3178869) (lf 3178869)))) (node (node (node (lf 11074183301) (lf 116559171977244) (lf 107764756545584) (lf 11074183301)) (node (lf 3691323431) (lf 1116987275788779544) (lf 3691323431) (lf 3691323431)) (node (lf 15772262603) (lf 136352328220724) (lf 15772262603) (lf 15772262603)) (node (lf 16846315699) (lf 74772159856648) (lf 16846315699) (lf 16846315699))) (node (node (lf 42333143965709) (lf 954870334929666092) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 105564659351580) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544182333624451366932) (lf 954876383585796174) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3522823) (lf 855761998687174670) (lf 3522823) (lf 3522823))) (node (node (lf 10403094675) (lf 927851487487967304) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460787) (lf 810734798238023710) (lf 134702859460787) (lf 134702859460787)) (node (lf 2056395) (lf 122608164175892) (lf 2056395) (lf 2056395)) (node (lf 3342661) (lf 855775199403425830) (lf 3342661) (lf 3342661))) (node (node (lf 3959644179) (lf 7822230214356251344912) (lf 3959644179) (lf 3959644179)) (node (lf 106115624304800) (lf 7822320299542938452008) (lf 106115624304800) (lf 106115624304800)) (node (lf 1621353597059760200) (lf 122608297689144) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 878285499884830736) (lf 103365099323428) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 13356032135) (lf 105564056305694) (lf 8781505960878864318514) (lf 13356032135)) (node (lf 26940786663433) (lf 105563317288984) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871749) (lf 918834384642457654) (lf 130305886871749) (lf 130305886871749)) (node (lf 1103514964915290292) (lf 738678309214519308) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 918828891648401546) (lf 136351522775092) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288686607) (lf 918834384642424860) (lf 3288686607) (lf 3288686607)) (node (lf 729111) (lf 1117009269511323724) (lf 729111) (lf 729111)) (node (lf 3408153) (lf 1098966279941685268) (lf 3408153) (lf 3408153))) (node (node (lf 117110136283283) (lf 139652205142100) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508531) (lf 139650862923806) (lf 65424767508531) (lf 65424767508531)) (node (lf 1892581) (lf 122608164306980) (lf 1892581) (lf 1892581)) (node (lf 3375445) (lf 10737877040) (lf 3375445) (lf 3375445))) (node (node (lf 105014166282395) (lf 7600959357463881646096) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681115943859833552900) (lf 7822230229749414133804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136904835899561) (lf 1071986468652433516) (lf 136904835899561) (lf 136904835899561)) (node (lf 954870333050617872) (lf 91263223595046) (lf 954870333050617872) (lf 954870333050617872))))) (node (node (node (node (lf 1138823) (lf 927848735823216664) (lf 882796791798988838) (lf 1138823)) (node (lf 303139) (lf 136349642620952) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 136352328155180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315497005) (lf 87970057682952) (lf 7315497005) (lf 7315497005))) (node (node (lf 110511187435657) (lf 92369915953192) (lf 110511187435657) (lf 110511187435657)) (node (lf 127554691580068) (lf 1144027565250953240) (lf 127554691580068) (lf 127554691580068)) (node (lf 12322920481182758518798) (lf 139654621216822) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 136905708339416) (lf 103363488710668) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 927828394321764486) (lf 12886237242) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 26941055115281) (lf 139651399090204) (lf 26941055115281) (lf 26941055115281)) (node (lf 9076798002143725928598) (lf 1004380791624548364) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3309861) (lf 103364025581588) (lf 3309861) (lf 3309861))) (node (node (lf 10671546503) (lf 136349105750032) (lf 10671546503) (lf 10671546503)) (node (lf 1405154423445291048) (lf 7822194198753371848744) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 7315693605) (lf 122608164356138) (lf 7315693605) (lf 7315693605)) (node (lf 3309923) (lf 130854501482606) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2483134469) (lf 100066497314844) (lf 1071960076816597034) (lf 2483134469)) (node (lf 99517145063557) (lf 7379454317788934766616) (lf 99517145063557) (lf 99517145063557)) (node (lf 1044953874296258756) (lf 1116992775226048564) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960233) (lf 846770197561163784) (lf 16040960233) (lf 16040960233))) (node (node (lf 11476770955) (lf 878301994438541356) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131661) (lf 810740295393411100) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448785) (lf 136353669611578) (lf 5436448785) (lf 5436448785)) (node (lf 1148553160883421374) (lf 846767998940528654) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 79724190736521) (lf 112163072270412) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579221) (lf 1144006674932367390) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007643) (lf 1004393985898496014) (lf 1007643) (lf 1007643)) (node (lf 3277113) (lf 801730904363253796) (lf 3277113) (lf 3277113))) (node (node (lf 119307817394313) (lf 1144006673992843280) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576148511) (lf 105564391030824) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047274535) (lf 122608700391472) (lf 7047274535) (lf 7047274535)) (node (lf 3252619) (lf 103365099257892) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 17046986780) (lf 130854501072944) (lf 1006706695)) (node (lf 127005875314855) (lf 864790094702608408) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634004080183119200394) (lf 1117002670830846004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13724904574675183108148) (lf 103363220471816) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 81000834017446539126980612) (lf 139651064365100) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 136350984929308) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704738771093) (lf 139652205379668) (lf 134704738771093) (lf 134704738771093)) (node (lf 3326217) (lf 1044938477173276686) (lf 3326217) (lf 3326217))) (node (node (lf 46730922074131) (lf 136352865214536) (lf 46730922074131) (lf 46730922074131)) (node (lf 103915996881045) (lf 819741997492781086) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832804045) (lf 116009886548010) (lf 14832804045) (lf 14832804045)) (node (lf 3457353) (lf 1098969579281874982) (lf 3457353) (lf 3457353))) (node (node (lf 15944730714125) (lf 7822239221555506102288) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953551008) (lf 1144026466813050920) (lf 12953551008) (lf 12953551008)) (node (lf 1621353597059530792) (lf 14161510480) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 878294295977984016) (lf 1098968476816965668) (lf 878294295977984016) (lf 878294295977984016)))) (node (node (node (lf 40133852274697) (lf 918841536971112478) (lf 127555966140472) (lf 40133852274697)) (node (lf 57727112241161) (lf 954846689523875864) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 900825490804768822) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798647) (lf 103364831576076) (lf 7986798647) (lf 7986798647))) (node (node (lf 43431850270727) (lf 100066497347638) (lf 43431850270727) (lf 43431850270727)) (node (lf 7449485351) (lf 139650190983196) (lf 7449485351) (lf 7449485351)) (node (lf 974871) (lf 139654621413454) (lf 974871) (lf 974871)) (node (lf 3375389) (lf 7010501419716539875348) (lf 3375389) (lf 3375389))) (node (node (lf 117110136283269) (lf 684626310076760080) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 7822338308443889827870) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876131) (lf 1071979317867429924) (lf 1876131) (lf 1876131)) (node (lf 3539285) (lf 10738073648) (lf 3539285) (lf 3539285))) (node (node (lf 105014032031887) (lf 7822338300747308433424) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747289221) (lf 864791195556429868) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638012073) (lf 720654014831771656) (lf 15638012073) (lf 15638012073)) (node (lf 89620398440472) (lf 1044926379994775590) (lf 89620398440472) (lf 89620398440472))))) (node (node (node (node (lf 1204363) (lf 136352529317912) (lf 855777391849898026) (lf 1204363)) (node (lf 1351843) (lf 6641539518842936737816) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 1117002670293975084) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900154029) (lf 738665108900970504) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7379382255801213173892) (lf 900827139132686376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127554691563656) (lf 756691601501437980) (lf 127554691563656) (lf 127554691563656)) (node (lf 999912930287337614) (lf 16644571194) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17114816755) (lf 1062952875548573708) (lf 17114816755) (lf 17114816755))) (node (node (lf 26939175854093) (lf 112161125400634) (lf 26939175854093) (lf 26939175854093)) (node (lf 32439284424723) (lf 136353266909212) (lf 32439284424723) (lf 32439284424723)) (node (lf 5973385241) (lf 950352989259120652) (lf 5973385241) (lf 5973385241)) (node (lf 3359023) (lf 882808890990297108) (lf 3359023) (lf 3359023))) (node (node (lf 1253401) (lf 6715326490739862650896) (lf 1253401) (lf 1253401)) (node (lf 11584834533905444192282) (lf 810740295796162600) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15906709733) (lf 116009885892650) (lf 15906709733) (lf 15906709733)) (node (lf 3260777) (lf 747687701855387684) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4630814725) (lf 12885188636) (lf 1062947375842476080) (lf 4630814725)) (node (lf 125905692565637) (lf 1144006674529714200) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874296258696) (lf 918833285130829876) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1949932) (lf 103363220209672) (lf 1949932) (lf 1949932))) (node (node (lf 13624270987) (lf 107215270019116) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 900812289282998300) (lf 59926403964941) (lf 59926403964941)) (node (lf 696403) (lf 927851487286640712) (lf 696403) (lf 696403)) (node (lf 3227907) (lf 846770197963816974) (lf 3227907) (lf 3227907))) (node (node (lf 720655664502898824) (lf 116561320345684) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64324987412501) (lf 864785697058684958) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810635) (lf 116011094360078) (lf 1810635) (lf 1810635)) (node (lf 3522875) (lf 1044925284241702948) (lf 3522875) (lf 3522875))) (node (node (lf 972861642219094152) (lf 7600833256674315042832) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200686117047) (lf 900825489865244712) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638257863) (lf 130856849883184) (lf 15638257863) (lf 15638257863)) (node (lf 3375485) (lf 1062939679261065252) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9597689991) (lf 774708756708950046) (lf 97861904039986) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 7822230218754297856024) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551710733) (lf 1144026467618357300) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905641205973) (lf 882780299124572168) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 112711552835723) (lf 107214463778868) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884109) (lf 900818886352863260) (lf 130304812884109) (lf 130304812884109)) (node (lf 9003002018649834406084) (lf 1144026468960534600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293453) (lf 765699907515662356) (lf 3293453) (lf 3293453))) (node (node (lf 46730922074117) (lf 954875284275494988) (lf 46730922074117) (lf 46730922074117)) (node (lf 846776247694688404) (lf 105563719942174) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826975) (lf 14966816928) (lf 1826975) (lf 1826975)) (node (lf 3342667) (lf 103365502828586) (lf 3342667) (lf 3342667))) (node (node (lf 1279038238836817932) (lf 954842291477364752) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1614019) (lf 1144030864859627560) (lf 1614019) (lf 1614019)) (node (lf 15638257833) (lf 134154580099188) (lf 15638257833) (lf 15638257833)) (node (lf 819744752043212816) (lf 1062952877159186468) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 79791760533807327459983364) (lf 954870333990141982) (lf 1071961172301299768) (lf 79791760533807327459983364)) (node (lf 31338833158153) (lf 918839887301017624) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062962225558880396) (lf 139650863120438) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130743) (lf 738667307924226060) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301723147) (lf 900819991971561526) (lf 5301723147) (lf 5301723147)) (node (lf 4228210727) (lf 116553870163996) (lf 4228210727) (lf 4228210727)) (node (lf 1777863) (lf 1004392885984198664) (lf 1777863) (lf 1777863)) (node (lf 3490077) (lf 846767999343181844) (lf 3490077) (lf 3490077))) (node (node (lf 954862087049461892) (lf 7822104113566684741648) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322663) (lf 1117005967889383454) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990891) (lf 91265035599910) (lf 1990891) (lf 1990891)) (node (lf 3359067) (lf 134151156957232) (lf 3359067) (lf 3359067))) (node (node (lf 8191210140627843104910) (lf 1117005966949859344) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 1116992774689177644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742795) (lf 6567680476157833232392) (lf 7315742795) (lf 7315742795)) (node (lf 756694357796782104) (lf 103365233541158) (lf 756694357796782104) (lf 756694357796782104)))))) (node (node (node (node (node (lf 155659) (lf 819744752580083736) (lf 882808892198256678) (lf 155659)) (node (lf 106113677910161) (lf 756688302966538264) (lf 106113677910161) (lf 106113677910161)) (node (lf 6912811079) (lf 954857684640153644) (lf 6912811079) (lf 6912811079)) (node (lf 16846282987) (lf 666607514862911496) (lf 16846282987) (lf 16846282987))) (node (node (lf 84122371432583) (lf 774711505823563816) (lf 1062957276816310340) (lf 84122371432583)) (node (lf 57727649128457) (lf 7822320290746845429784) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028331806795) (lf 1117004869988352054) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577781943) (lf 765688905688498188) (lf 16577781943) (lf 16577781943))) (node (node (lf 87420906365063) (lf 927848737836482614) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449600039) (lf 113262583201820) (lf 7449600039) (lf 7449600039)) (node (lf 1728663) (lf 122604673761288) (lf 1728663) (lf 1728663)) (node (lf 3473695) (lf 103364025516052) (lf 3473695) (lf 3473695))) (node (node (lf 3691241495) (lf 774698303697944592) (lf 3691241495) (lf 3691241495)) (node (lf 1107989974220062870) (lf 6641602578033813061672) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1876069) (lf 1004407181648838694) (lf 1876069) (lf 1876069)) (node (lf 3375457) (lf 10738073656) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7158066364012550996100) (lf 92369915805724) (lf 8707664936990316838954) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 1116979579207270424) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754527527676485877768) (lf 1144027566593130540) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1957999) (lf 747672308155727880) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 136350717468712) (lf 1138699) (lf 1138699)) (node (lf 94569476931722) (lf 105563719712796) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465229) (lf 139651399090234) (lf 5436465229) (lf 5436465229)) (node (lf 208915397509228) (lf 801728704132038670) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 26939175837705) (lf 116561319460922) (lf 26939175837705) (lf 26939175837705)) (node (lf 819754100241744018) (lf 6346436652957855711262) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16711885013) (lf 1004407179904008204) (lf 16711885013) (lf 16711885013)) (node (lf 3195187) (lf 7231979442191768993812) (lf 3195187) (lf 3195187))) (node (node (lf 10330573028832560988180) (lf 6641584550441164013584) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 94905178124557991190806554) (lf 7822230227550390878248) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15906676933) (lf 1098994318964588586) (lf 15906676933) (lf 15906676933)) (node (lf 3309933) (lf 765702099828031524) (lf 3309933) (lf 3309933)))) (node (node (node (lf 10000375941) (lf 109964249595932) (lf 127550328602672) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 7379472332187444281368) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302214667) (lf 900825490670551092) (lf 5302214667) (lf 5302214667)) (node (lf 16846332147) (lf 1098953083654111240) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944059559947) (lf 927836092177694764) (lf 15944059559947) (lf 15944059559947)) (node (lf 11068532859376786292748) (lf 810742494416699420) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1744981) (lf 954875284074168396) (lf 1744981) (lf 1744981)) (node (lf 3326211) (lf 7010564466812788293646) (lf 3326211) (lf 3326211))) (node (node (lf 87970662154376) (lf 17047224387) (lf 87970662154376) (lf 87970662154376)) (node (lf 11363716797751741530132) (lf 1116987276191432734) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1728715) (lf 1071979316391034894) (lf 1728715) (lf 1728715)) (node (lf 3227973) (lf 801732003874881574) (lf 3227973) (lf 3227973))) (node (node (lf 1946378251) (lf 810727101656629264) (lf 1946378251) (lf 1946378251)) (node (lf 139650863194270) (lf 139650863005736) (lf 139650863194270) (lf 139650863194270)) (node (lf 15503777959) (lf 1004407182454145074) (lf 15503777959) (lf 15503777959)) (node (lf 3539325) (lf 801730898994544676) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11208351879) (lf 878301993499017246) (lf 7231979458684443410482) (lf 11208351879)) (node (lf 22542605918217) (lf 7822239225953552613400) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124497688531386436) (lf 1144030865664933940) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1117027414004498612) (lf 720654015100207116) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 774698310208405636) (lf 918833290969448500) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062952877763625100) (lf 139650056749084) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 729171) (lf 139654621364296) (lf 729171) (lf 729171)) (node (lf 3277077) (lf 87970862989332) (lf 3277077) (lf 3277077))) (node (node (lf 83418980840616371454885892) (lf 139651802751054) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1499191) (lf 139648580403230) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 1004396186398179364) (lf 942183) (lf 942183)) (node (lf 3457359) (lf 1071950180540858410) (lf 3457359) (lf 3457359))) (node (node (lf 1288063580369010702) (lf 136352327925776) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 55531042054213) (lf 7379508371979579588652) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241481) (lf 122608700489796) (lf 15638241481) (lf 15638241481)) (node (lf 900827137522073616) (lf 765703199876530214) (lf 900827137522073616) (lf 900827137522073616))))) (node (node (node (node (lf 1204357) (lf 105564056256536) (lf 1071960076548161574) (lf 1204357)) (node (lf 105563922088080) (lf 83566776254488) (lf 105563922088080) (lf 105563922088080)) (node (lf 13490512007) (lf 918839888643194924) (lf 13490512007) (lf 13490512007)) (node (lf 15772246187) (lf 765699906710355976) (lf 15772246187) (lf 15772246187))) (node (node (lf 84122371432581) (lf 878300894658461736) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402121) (lf 1117004867975086104) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322920481182758551622) (lf 1144027567264219190) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 136905708437736) (lf 103363488645132) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 7600770206283894702214) (lf 136352529563702) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288703017) (lf 927851479636181020) (lf 3288703017) (lf 3288703017)) (node (lf 2023623) (lf 1044957718224109576) (lf 2023623) (lf 2023623)) (node (lf 3195173) (lf 7010564470111323176980) (lf 3195173) (lf 3195173))) (node (node (lf 12282175639) (lf 105562780172304) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 7379472340983537303592) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258149) (lf 950357389318963242) (lf 7047258149) (lf 7047258149)) (node (lf 3490145) (lf 12617777232) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 98966985670684) (lf 103365502173226) (lf 2483101701)) (node (lf 99517413531813) (lf 6715371531134182948888) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906181) (lf 819754092120686644) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911055) (lf 747672310303211528) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 810742501865848876) (lf 5033517067) (lf 5033517067)) (node (lf 128654337392778) (lf 136350045290524) (lf 128654337392778) (lf 128654337392778)) (node (lf 5436465169) (lf 954876376337989690) (lf 5436465169) (lf 5436465169)) (node (lf 1148555360443678942) (lf 846766899428884494) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10035389073414974177288) (lf 17047248954) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1089971177395601554) (lf 7379454321087469649950) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711884953) (lf 1071979316256817164) (lf 16711884953) (lf 16711884953)) (node (lf 3506487) (lf 747687708834709540) (lf 3506487) (lf 3506487))) (node (node (lf 88520954929301) (lf 7600815242275805528080) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685050028) (lf 7822239234749645635624) (lf 12685050028) (lf 12685050028)) (node (lf 15369543845) (lf 14966816816) (lf 15369543845) (lf 15369543845)) (node (lf 3195253) (lf 8707628904894762926116) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13221666949) (lf 116561319460892) (lf 12617121840) (lf 13221666949)) (node (lf 3691307015) (lf 1144008873553002520) (lf 3691307015) (lf 3691307015)) (node (lf 13758980235) (lf 139650863104052) (lf 13758980235) (lf 13758980235)) (node (lf 9224480056519836713138) (lf 1044909887320424456) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42334217707533) (lf 136350985904172) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125925) (lf 900814488306286620) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544308436063486623764) (lf 136353267843150) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178761) (lf 1071934784022183950) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 954873083104755784) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 7822230222052832739358) (lf 99517816152213) (lf 99517816152213)) (node (lf 1663131) (lf 122606553661476) (lf 1663131) (lf 1663131)) (node (lf 3375433) (lf 882796797167697958) (lf 3375433) (lf 3375433))) (node (node (lf 10671579283) (lf 1116991673298485264) (lf 10671579283) (lf 10671579283)) (node (lf 12953567420) (lf 1117002670025539624) (lf 12953567420) (lf 12953567420)) (node (lf 1621353597059760168) (lf 127558314950712) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 107212047613968) (lf 855774093315080228) (lf 107212047613968) (lf 107212047613968)))) (node (node (node (lf 7305658333200028598407) (lf 107215269904414) (lf 9002866889763781591090) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 900803493190123544) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886871693) (lf 954863182198292534) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117027413064843444) (lf 747685508469276684) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 918828891447050372) (lf 136352529547316) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449485355) (lf 927841584031383580) (lf 7449485355) (lf 7449485355)) (node (lf 680007) (lf 1144030867275546700) (lf 680007) (lf 680007)) (node (lf 3424537) (lf 6567779561946705330196) (lf 3424537) (lf 3424537))) (node (node (lf 99516071190661) (lf 139652205404244) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638441930791) (lf 7822320294045380313118) (lf 34638441930791) (lf 34638441930791)) (node (lf 1925349) (lf 1004407181514620964) (lf 1925349) (lf 1925349)) (node (lf 3391829) (lf 12617777200) (lf 3391829) (lf 3391829))) (node (node (lf 88521357582479) (lf 7822320286348798918672) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111747322053) (lf 1116991675177533484) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108474212521) (lf 720652915320127496) (lf 128108474212521) (lf 128108474212521)) (node (lf 136350381768720) (lf 103365233475622) (lf 136350381768720) (lf 136350381768720))))) (node (node (node (node (lf 1204359) (lf 954852741401444376) (lf 801734195516145706) (lf 1204359)) (node (lf 319523) (lf 139648177504280) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 139650863038508) (lf 1646665) (lf 1646665)) (node (lf 13429720636300764741676) (lf 1062937482117349384) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 110512261177481) (lf 107213658472488) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044928033423917192) (lf 1117009266021662744) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405532717199) (lf 109964048269370) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905574121688) (lf 882808890453426188) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 927828394254614662) (lf 13087801402) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1369121227708629008) (lf 136353132675100) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1777753) (lf 122606285062156) (lf 1777753) (lf 1777753)) (node (lf 3326245) (lf 81369229623316) (lf 3326245) (lf 3326245))) (node (node (lf 12282224791) (lf 139647640633360) (lf 12282224791) (lf 12282224791)) (node (lf 11511025036863824265240) (lf 1116987276862521384) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 7852564549) (lf 950363986388828202) (lf 7852564549) (lf 7852564549)) (node (lf 3178857) (lf 1071961175657136190) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630618117) (lf 107214597963804) (lf 97860293378096) (lf 4630618117)) (node (lf 125906229469349) (lf 7527028270378879615000) (lf 125906229469349) (lf 125906229469349)) (node (lf 972888033719779464) (lf 1144014372990271540) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15973843176) (lf 7010528434717234380808) (lf 15973843176) (lf 15973843176))) (node (node (lf 13624254603) (lf 94568939208748) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416811) (lf 819747494782369820) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436416017) (lf 139652204494906) (lf 5436416017) (lf 5436416017)) (node (lf 9408965512754617893054) (lf 7010510423617259749390) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88520417992845) (lf 112163273834572) (lf 88520417992845) (lf 88520417992845)) (node (lf 64325255864371) (lf 6641602572536254922782) (lf 64325255864371) (lf 64325255864371)) (node (lf 1558312546783019034) (lf 950352989393338382) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 3359035) (lf 90170691354660) (lf 3359035) (lf 3359035))) (node (node (lf 720660063086346376) (lf 6715389541134645952528) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228341791) (lf 954855485616898088) (lf 4228341791) (lf 4228341791)) (node (lf 7986798631) (lf 14965932080) (lf 7986798631) (lf 7986798631)) (node (lf 3449251) (lf 855774093315014692) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 17047248924) (lf 134153036005424) (lf 2617319431)) (node (lf 819747502366670982) (lf 7379508360984463310872) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1679437) (lf 1144024268595068980) (lf 1679437) (lf 1679437)) (node (lf 136905641320661) (lf 1044938476770623496) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 81000834017453136196747268) (lf 819754099167117364) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915460010125) (lf 139649519812636) (lf 103915460010125) (lf 103915460010125)) (node (lf 134705007206597) (lf 17047683264) (lf 134705007206597) (lf 134705007206597)) (node (lf 3178765) (lf 1062952875682791438) (lf 3178765) (lf 3178765))) (node (node (lf 46731190509587) (lf 139651400097864) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702859460773) (lf 7822239229252087496734) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832795852) (lf 14966587440) (lf 14832795852) (lf 14832795852)) (node (lf 3539273) (lf 93469226172458) (lf 3539273) (lf 3539273))) (node (node (lf 1279038238836817932) (lf 1116992772810129424) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 1117005968560472104) (lf 1597507) (lf 1597507)) (node (lf 1621353596925313064) (lf 127558315638888) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 774708755769425936) (lf 882808892064038948) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 40134926016521) (lf 927831144039825438) (lf 129754989428792) (lf 40134926016521)) (node (lf 31339370061861) (lf 136349642866712) (lf 31339370061861) (lf 31339370061861)) (node (lf 130306960629901) (lf 918839889314283574) (lf 130306960629901) (lf 130306960629901)) (node (lf 16712130803) (lf 87970326118412) (lf 16712130803) (lf 16712130803))) (node (node (lf 2080514063) (lf 107214597996598) (lf 2080514063) (lf 2080514063)) (node (lf 4228259855) (lf 12885377052) (lf 4228259855) (lf 4228259855)) (node (lf 12618104419557378146326) (lf 139654621462612) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3391773) (lf 738671708118220820) (lf 3391773) (lf 3391773))) (node (node (lf 810731505810817156) (lf 6641512492847125954576) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407757334) (lf 1117004868377739294) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925351) (lf 950352991003951142) (lf 1925351) (lf 1925351)) (node (lf 3359063) (lf 127554087092272) (lf 3359063) (lf 3359063))) (node (node (lf 105014031999119) (lf 1117004867438215184) (lf 105014031999119) (lf 105014031999119)) (node (lf 125908377182341) (lf 7379517379178834346028) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835670185) (lf 6124958618387998687240) (lf 136904835670185) (lf 136904835670185)) (node (lf 107212584484888) (lf 801731996895559718) (lf 107212584484888) (lf 107212584484888))))) (node (node (node (node (lf 1335435) (lf 139648916717592) (lf 1062942977795948586) (lf 1335435)) (node (lf 1368227) (lf 6715326495137909162008) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 1144024268058198060) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676941) (lf 738665109437841416) (lf 15906676941) (lf 15906676941))) (node (node (lf 7379454313395251101828) (lf 918841537642201128) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 774706000279355420) (lf 1400875) (lf 1400875)) (node (lf 1071978770998050958) (lf 17047224378) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17114816747) (lf 846758103335731214) (lf 17114816747) (lf 17114816747))) (node (node (lf 44531361898509) (lf 112163272884282) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031319406406334308386) (lf 139651801792540) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 729161) (lf 1004396184787566604) (lf 729161) (lf 729161)) (node (lf 3211569) (lf 103364025778196) (lf 3211569) (lf 3211569))) (node (node (lf 31337759301641) (lf 711647909854298128) (lf 31337759301641) (lf 31337759301641)) (node (lf 11585104751532957909034) (lf 864790095776350248) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16443580645) (lf 1044951123436044330) (lf 16443580645) (lf 16443580645)) (node (lf 3309929) (lf 846768000416923684) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9463472261) (lf 12886237212) (lf 1098976173398310960) (lf 9463472261)) (node (lf 125906229436549) (lf 6641602569237720039448) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044953874296242312) (lf 927840484519788596) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1949928) (lf 855758700152225800) (lf 1949928) (lf 1949928))) (node (node (lf 11476885643) (lf 900814494413422636) (lf 11476885643) (lf 11476885643)) (node (lf 26941055082509) (lf 918826688060915740) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745107) (lf 954873085050912840) (lf 1745107) (lf 1745107)) (node (lf 3252619) (lf 7010528438015769264142) (lf 3252619) (lf 3252619))) (node (node (lf 720655664502898824) (lf 16644571299) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638464533) (lf 7379472335485979164702) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056413) (lf 122608164126734) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 1062939682751217700) (lf 3350935) (lf 3350935))) (node (node (lf 972865490711134344) (lf 7822194185559232315408) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 140200686117023) (lf 918839888374759464) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638257831) (lf 134155384815664) (lf 15638257831) (lf 15638257831)) (node (lf 3391869) (lf 1098968476816900132) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10134560903) (lf 878296495940796446) (lf 1098976173398360114) (lf 10134560903)) (node (lf 1035927981061849222) (lf 1116991673835356184) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162629) (lf 7822347327737772490804) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905641205941) (lf 1044909887320621064) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 95117487743109) (lf 105565197197364) (lf 95117487743109) (lf 95117487743109)) (node (lf 846771849111306380) (lf 918833285130780700) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8117540287063797563540) (lf 7822347338732888768584) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3375377) (lf 87970862727188) (lf 3375377) (lf 3375377))) (node (node (lf 46732801155093) (lf 136353133387852) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319574692) (lf 918821190502924318) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 729169) (lf 122608298491966) (lf 729169) (lf 729169)) (node (lf 3375437) (lf 882798996190953514) (lf 3375437) (lf 3375437))) (node (node (lf 156132597465100) (lf 136349105995792) (lf 156132597465100) (lf 156132597465100)) (node (lf 1630403) (lf 139654621102120) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 134155385405556) (lf 136904835915977) (lf 136904835915977)) (node (lf 878301992559493136) (lf 1071960076413943844) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 79791760605864921497911300) (lf 136350381883422) (lf 127550328799288) (lf 79791760605864921497911300)) (node (lf 57728185999397) (lf 927847086555775000) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062970472097464460) (lf 7822320307239519846454) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114783987) (lf 846766899294666764) (lf 17114783987) (lf 17114783987))) (node (node (lf 5301723143) (lf 900827140072210486) (lf 5301723143) (lf 5301723143)) (node (lf 2886000655) (lf 16643473436) (lf 2886000655) (lf 2886000655)) (node (lf 2023641) (lf 1004393985495842824) (lf 2023641) (lf 2023641)) (node (lf 3522845) (lf 6567806583544469602324) (lf 3522845) (lf 3522845))) (node (node (lf 954862087250813060) (lf 1116976280135467024) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 855784546461073558) (lf 1144027565653606430) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925315) (lf 122606687027238) (lf 1925315) (lf 1925315)) (node (lf 3391835) (lf 97867272749106) (lf 3391835) (lf 3391835))) (node (node (lf 8191210140627843072142) (lf 1117009265484791824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 1144014372453400620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742763) (lf 639585917635510280) (lf 7315742763) (lf 7315742763)) (node (lf 878294296514854936) (lf 855775192826708006) (lf 878294296514854936) (lf 878294296514854936)))))))
set_option maxRecDepth 524288 in
private def p33141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xab235fc6bf0e1d42de2df90e29ccb02fc2a947b3869a1a3a078c2230f6503b6076800d01e1398e29781bc8907170c305848304bd396e1118e5a9cc316ac3334e5f821a019428a4e5b829e0d4c85f4e4983e60f0a721c67d0a5617dc3494e3784460de419790b70af2005412f4e0d87b211941f6474b8f0a1d2a6f9c0ef08ef11bc23b8552881f103c0134db587b213241f547b3802a007412f8579065d1eb6054811d01a51c9629285148d93013c26d817c8d77186c2c2423d80da097206bc0d721d608f234bc6c90f65035e72a80d71cc238e472182eb1be6396a06bce370ace158c11e8db5051a397c7308e390432098406b834906aa0d5c7248e0d1cca0524731836706421c9435d87970f5a433c2ea468f8d1e13fc34b4e379cc238e47218e3705d6396a71bce551b6a434c7248e6306ce37cc7308e390432035c1aa83571c1a39940a486431c6e43926f9cdf301ae43645f250e5847a36d41468e5f0b16098406b87970f5a174c867c655082e433a869c37921a51e6e3da879a9cc736d47308e391c86087417782ed1cc638142e190e380ce097a6dace611b691b663dd86d88d731ae400450d987963852730d0d91c86087473080bb1c0a0bec731860b0551398686c90e49cbb085c1b5831e9c9b07dc0864df39c8639342d48e61056e38e42b782b1043a0b0c6f980b50559393672a82b11c86435c7068e4d006600ec6f98e5d21c6398415b90e6a1c711d48714e4d8562390c7268e6105860adc6f990e79c7202d4872c21d054d43863da87a49c9b0ac486b8e0d01ae08747268df3009209241ab83491cca392487090e308ae11d472e85970f624372871c04901de02d40588e391c0a0bb472150e1898e132472e840187ba11d420050dd87b2165c26483eca1af08740268355049139361588e43056a393471c50c988e211b42a94e4d8c0a08741544e378d761c94190423d9c86087411e82b11c6e09140248df3056a435c71c4e37847a0ac485e8e5d07b2035c72185870b5216b47308e6505860adc6f98e391caa012486f80b506aa0d247068e4901de132401d84570f620fb2379c7b90e491b2e36586f29a1b153423f423d847a39525f4c3dd08011b760368514847b1b747328e43043a34345f483551c1a393411e804905ae091485e85a31cba397c2648285172a43245cb423d97d20d2472483551c1a1b7473280d71be600cc71b90bd1cba0f642cb84c90f620fb422b823d08ca39842d486050c491ec632186c18e921b043d8865497d3035c86a8e5d21ba16a473090df1be611f42328e3717d1437e10e804905ae090286ec21d048638de165823c8dbb08742d6823d1caa0d5c16582428d8b019c12d46bf8f761c7a2e0c25704b200542bb82ae847b38e47218db505da08f40338e04847b38e4721821d1b6a0bbc12d85c31cc5035e2e086dd056208f473290e301ad08f619885c1043a08f4123804d1c1a003c36e833d1c92395419382cb21b908f636e90e10dba0ac42e085a921ce39842d68e650d8a08f42c3856d0662435472e83d9043a00dc23286170f4a1afc3a383ed1b6a131c264825b1c1a005c0be46dd8b820cc4721821d048609042d480491cc2439436e45c1866208748758e4d0b82392471b8e650686437a716c21d1c5943ae86c8e5505b236d4874c28d0c811c663dc8718a1bf3834026814f21bd439e86c86dca1cb0b0c6f950e385b23952870cdf305ae395286ac21d00a216bc12346dd81ae3994198821d0482013486a8e0c8d8b3984198821d0bf617fc71c90d90482003415540d79cc20cc410e85ad0486091c014804900a201346f98e5d1c1a035c2ff90e081af39842c9846507b2185c3d287a70d7e1b143a386dd07da058c06b80ab21c3436471c45c18662087419a83371c1a399402685ad049101a61ef80690932170420a50df849215c419650dd9c72390c6da82eb06f2396a86dc199070d43661658e54a1af01246f9800d1c86087416190cb1cc143561a18e4c9c6f087471b50d3843a0d2471650d187ba01442d783fca19f131c2648e5d219b0f7402885af07fd432e30282aca193149c27147278f761c9a21fc21b04e60dac21f80050641120e00a82aa88fb120c29e847ca18f113c23f50c58f0a1b72861c6db21831ed43a350bf8c920cb285ec21d00a216bc12250bb8f4a1c463da87109c6f16b4324832d001e0922719c60b055538b61938329001e15c412441158f921c02089c113002a0452712c9cf14be01d462a4e039c06389471982f11c6d380e7018e2d05d6389a701c2fd05d238fa6fcd0bb1bf238dc1768e029bf30bdc1758df8a17738fc6fd83031c6542e605d8605055d42862e186030c651d563d587549b6b38bc72182e91c7110be2ac90a0885710bc21585149b6736d46d985149a4b34946938514a16f0cbc2be82aea16b425410090b383a2009a21fc5b504a110e621f84fd0871182630486070aa542c629681bca15f14b40df50ad8f12175e3e0876e8bab175c2b185d4a157075c854c561214f1bdc3e08788a14b110c2344299843a087c14c50a382e606f2850c40b0941427e326832ca13b389c71d82731c89426e30582aea13306ac375c7010f921baa84bc52f037d07060e483a0836f070428081b6a12b06440e78200868f0c6c1a3509391de23b42c25091830e079205bc0b3016e154a847c2150455) (ReplayFast.packedGroup 6 0x474e225847ea1a7060c86951d18be21a32886c6832219473e1a183451f99473629388bb117a305c8e5c6790d221a548e4c657164d471e39c8702a38b06ec0df816b22a544b62ae912ca38710b428a51c1832e0e0a8ddc38f030a446a8dcc6790d2946c660a8c13236246ea870c6170e8f43843a351b18a56146445d88bd182e19e48da91b123722f928ddcc13182a1bdc60691bb09f213fc2978a4500f2056c28d88bb117a305c60081c9235644541c8838f0ca21a3c5f28bf50bb2179459391470646193a8ddd1bb182546fe32991868f8b1dcc3e2511d8ca21a3a852c405214a109488e8760a37730348dd8c14a37b063c0de51bb917622f460b8679236246d45f2851b2373461c8dbc1c9180146d633c91b38d221a5432c8b26a363194434851af8ede108a8d6c103020e009a8d5d111034546a60b99158a34f060c0f251a582b6445a84cc4ab23152e4610e8b908f6f01e484c47538f6e1d4a37fc7410dfd468e0d1910b222d46862e5863ea33f0e445f2519d8df21bbc0d1519b8cfa1a528bcd179137139de0668e76a333156c31886af0d661a141e15197862646561268f44a1cf15741e090e6a3271574318810b0d5e143c25051918ec61d3a266c4bd0999463e06681daa31b056c88d518b880a109a8c4c52f0d21461e0b18b88a30b19e4348518382c60762361c0090f0a1b0a8c0c59d0b0945fe0c181a6a2fb02540a2517b82a607628bccc0f01da033425a8e76972f12bc25a8c11172e303a8bbc095036d45d61dc9090a297102c8a551738a5a02540a38145016203bc0258047086e45c628881b88ee71e443b946e38e821b8a3b1c7c90ec5432e01f80e6835b088486541a3835a13b40d1516f80f2380a8b6c68d22922c9a8b5c53503b1308e4df84af1845137625f84dca1db12fc87651698a02144c34851678cf61764346512f8a3a44ba8b2d00d08c63a128b0c18b0aba080c0fc81bf0376040c8b0509d9fea0a2484e5163849a0c4c7f8516182d2454a1bbc24d06ed457e0ad81d889c312fc270515d82b22e540bad10b034d05b60b683610cb6198c2c2416d82ea05b4013438183922e521bfc37f0a260e028adc183223545660c791578a5206ea8aac095215d454e0478087004d454629681ba8e570e8439587398f821ce28a7c4bd07ca132a3bbc7c90eee13da8a2c67f0d0616123b3c7ab0ecd44be0ad81a6972f18c4205844b09351bde37b8b96a1df0c6c0e044e182e613825ccc67d0d212e560ac81d8972701d40d24b918b46090a5c7c55d07762e3c02e81fe971f15741dd912f21de073c01346f78dee2e625c5c51f096e1582385c7410e151cb63db872c9567069c515c78b0ddf1edc37747098cf619dc2c246f795661c2433c86910a5e28ac5ca8b9109fa14ac5c78b93171643c43c487c10dee07248a281d89727156c2558b93229b112c8a5c631093544ce2ad83bf03f615443584b95972a2aca898c1cb0ac21e1c3e48183076e44c2380d1330e01434e29081cb014a07925cac6790e122e548698b8ea28f1a7c34e8584972b19e43848691228a145c2938b95097a0f9426685d7228d4526261869d0c9d451e33c87090f121a4428b852b171e12c42b051458cf21c24348852f0a4e28ac0ad8b94a2870c1482a5141897e1554270513d897e138226ec3ef09b944ee25f84dc8f1f1e443c75125829e0c9a88bc1c903b144460ec910ba2021bb25c6c1c503062e1e87d81e4814b1bac0d340a38146002c0524b278bca442a444c3c10705221e32c865f0b091c265c68b990cf2156c44386b5077e1c24593488797322e2c89d86790ab6194444388890e122c9c1df820515661ac451581c90c8e148488a8b950cba44e2384cab31716072c88b8b87172a19843844b8797322e2c0e586510a322e240b1815b170e28ac32c865f2221445e32885170a5e149c5158b95222b056c5c4c4bd22291c265cc8b8b0d3619e42ad9117110e22245c387090d6214fc323913d1712449434a859f0cd944f61b383b522791c260e583b1077a2e24848831b0e1207043c8873aa27f196432f9138a27b0cc4194831b20c144ee5c6911707a944e631491378c5a161289ac52f037544ce3e48786a2631c040f2512f8aba0eec0cb81faa21314bc884512d83a2040c0fc511b8a3a12f488d512b8cfa44a629585f10d29449e2f88640a22f445c5ca8661075d449633e86570a4e0ef434a86b10d6a16e42a89106a247072c34d818706360ed41d087390f821c0c0f25121881610f23dfc7c10f7d447e1ac83ae8edf1dbc88ec7c10ea1443e297910e8ee31edc3b85117a22e2e6288dc4cf034e44663b787c10dd9445e5598b8b039212f432883af0cb2197c8888a2b0a3a056c88ac4cf22271dc43db86f903b1444633c8887111214bc8858694a21f08140c581baa21b16e4357510b8cf2156c2ec85850d3e18a43575109831e06ea883c4bf0cba18242c251058f221c22881d0a703b144063e086f6a1ff063c87ec685070543ee0ec90f98e021f2437a50f78cf243d633090f38a4e1a42878c5210ac143be0e881fa845700f411550ed8aaa0fbc26f4e33816a38ca875c5c70b8a1452873c6850d6108f610f85c70479433e11090cea1cb167431250e3808e03ba378c7910de143662d584db0cdd10ae2d0842b0bf10ab611080b505a20ab2869c52b0d21433e30280b505aa)) (q (ReplayFast.packedGroup 6 0x60c0e281e2880f30542368407148a441c3e08071012e303425584b11822303c2258f3b159a14843dd80f302162cf40c181c5034a1bac0f147c188da101c2f98a45028e051406280f30f9230445f2810b181a2cf42588183181e2b343e081c503ae43e40f151078f923044203846d0be62f9460684b1181e112c106810b0f753cee56687c182b6304c2aa87c097cb025c29591208f93101c23684ab181a025c29585f7220d1eae1f291af09991dde0c88026880f29142038acd21e21e2488087c8880f11b43bb8a45238a06840a98e15012e303404887ab182614841308c150a4e15843c58753159a1f040ac855517ca198427183e321a20ff421284291e76161c20382291ac31c5c3bc85ce8f5730543d58d60a3c719447ccc6130d4d35868f18a450a421ddc2368e150ac2025c3c4878b181a175c3a986ef099e069432884f31ac11eae60a91e3148a14843bb846d00e215843c485d7099a0f8c3d58c0d083e17cc7cc466f8896126a334c405092915c633785710cd1478e522815b1599475684786bf8d7e0c5a8e2c7771f0d46de0c88150a3631c44847519fa27218fa2b5c6c30ad5466634286b0a2f317d421c514da232069286dc25321b51dde3bb8c14a26301442d78248a0ff110c2474c01a0fe44ea3bbc46d0be62b343bb8a4521e21e24880852718022f9433086930cf2305a883c43d216b143c34a507f809e0ff2600c38118012fd6330868e8f83149c0a981590f8244f23bbc777159a2914609815b0a3a11b487887890f16175c3a986ef099e069432884f3030a2fd47218c0d1ac3478c21348bd8a5617dc21d850f0d251f2688b8c008eef2b345228c1302b614743bb80c5236e42aa3bbcacd148a056c28e90f10f12175c266846d00e20f8c3d58c0d083e10643bb819f0be641fa3bbca450a3a43c43c38763041a12f43bb8671028203cc08581f31822125431386b5182d1eae2fb84388f53094436d446d959a30548d8852708da26e43d487ab096e45e42578c0d07de30442f887b9881610d23d5c7b90f53084c236c6f7148a1ea46068079159a46c460a852708da12ac2588c11181e155422587c908f61eac26f80c50dda054c45dd10103bd1f2656691b10f52303423684ab182212c46078559117622f41f98c17229a1e14208914688db11b43dccacd23621bdc52287a9181a01e425f8c150a4e358470a8e0d17ea19f43dc80a1008201143e48ee69c1b0e3c8ea4b8f8f1643c2236c7a9181a11b410684ab09623044607810b08961eee24f8631182d11b652287a9181a148c37b8079159a46c460a87bb027243c43c587530dde11b42e584270852100c20283e318221eac29e849c88db303429180790c8218fc301846d0f56155431285a50d1d1eae293913b0f56137a236cc0d07c601142d3842507fa100c202846d093a30423e4c15909c61f063308be48f7701e41d68e548f7306643dac0630a291ec61f9913a8f5f2b348d891cd18291eae0a98661233e068a3d4cacd2362305429388bb117a17c431f86410c061ea431283ef09ba10d432b840d0b091ea62d285a70d1a143c21a47a38326009a3d0c657220d1e5629491c48f2314bc8da4785a32646623c1c197171d1e0619b87b08eff157485a477d8a4244c2115c59b0455170611085c08e83164c70644838442120a190c21b06410c7e10d831e87d30f641f443eb87b20faa1f6c3d907d908a610a8228899f12f426744cb897a132a116c2150459089e10a822680b71d0402d473d8e821cf23aec7910eb91b363c886cc8dfb1e4437e42518f6a0942368c7b50da11cce3da87328ef71eec3d747458f761d12387c7bb0e1d1d863dd87a28e371eac38d46e18f561b823acc7c10eb11d6e3e087608e7f1f243ad47378f921cda38ec7c90e391af639f86bc8ef31cfc3d0474d8e7e1d323b5c7850ed51b4e3c286d28e6b1ea439a46e78f521b9a224c7b908911ae63dc86b88ad71e542b545378f0614da3aec7810a6d1d6e3be85368eb31dfc29b44f78ef213da366c77b09ed11263ac84488d8f1d6c22446bd8eba112202dc6cd00b50026363800884a31af40044217842e094226ec5250aaa13728f4c18b03f544362ad910ca3cf14bc8cd51258446449286ec03b21b942de10f90b68d8b087c3624e33844238ca85cc221217142fe11190bea13f088c84f509b8442426a124c21d0491091e10e824687f30f741fc43ff87ba0ffa327c4c30c9d05462628150848708741214245843a0912120c21d0481097610f825c84bf087c12f42a784420a9a12dc21f04b5096610f825884af087c12b44e5897e139226fc4bf09bd138e25f84e288ab0f8422a43fb87ba0fea1fec3dd07f912762ac849c882b0f7c20a42af84420aba154c22105510aae11082aa893f156424f449b8ab2126a250c5590941128e2ac84a28d6f156c35b46af8ab61aba359c55b0d650cb6111832c865f088c197432b84460caa193c223064d0ca61118328a12f063c84b41ff8aba07fa0fcc55d03f107ee2ae81fa83fb15740fe46b18ab61ac235ac55b0d69452633f9148a12b157484a51e5831206e28f1c5cb0d1d478634f869d0c5a477e59388870d1d381e2648e068403157410051dd8762469a5cbc55b172d476e32c91388c6f184c31b51d983c6475e2998490a3ab0614515c521035628ac878514d896212ac607914d1821) (ReplayFast.packedGroup 6 0x148454b4edb8b520b6c1244e6785d23d1a6fac55d0ab60f22611c3e50999306e07b8eda8ee71dcc39446f18de2069a4dfc1c903b522f67338df5024e3a92334c4070cd222f44df4ad18be244a4347850f0cbe10f4568843494970e348ae49bfa33e2d141038c2318520eec4df8a4b0cfa44a460d8b8b0f12440461588cb119a2314603838117d9308e6148c2b17f648ec46588cd0cf20efc60386b50d3618c41d98c230ac21e1c39b90ef118a2fb28cfca4b233e2fec61488cb119a30ac1de88c5247b0ebc1e7519fa33e30a28d9c1592479467e0e288cb119a30ac33c8c070d36304c1da8703171a1ce40a9815907422fb418c88c523660f2c1b0865f0cb21a2c8cf51e18c6219ba8efc7032202076a88dd1110349068e37e873a82ff01cc0d1417b82fe003c0bd4bf380e20a725a0c52b0be210d2566c1850ca6446a45ed23b0cd2101c45e8a4f149a200c40084bd0cf2290c0e4869b237e28fc8da912909fa291c46283bf14362b341de925714812b3638181150eb21e1c22085610956496c52448c58cf21ac48f086b4917b48ec3348407117a23140ad8c2d119e234425e8685077a1ac435a853f0d32153434e86311812309489c81c9222e1bd437c873f0ee2110c2668c2107c6187c23c48c5a47619f4894815b118a307c93486f922021bbc3b88789099a15845c5841d1386069410381831691231633e83bd0d621ad429f86990a9a154434f869d0c5a2314105819704020e0c1c386c50be60f3c347834d075d2316316815b097a081c1e783af23be072488b8b890dea1be488086510e7e1dc43c4868f099a158431a83e308b211e45a088c3118a2b3245ec6692476101c45e815b185a2ff40c28bf324d62d1c10383bf13821ad427f850f1812445c37c91010dde1dc43c481a5099a2e2c03883e3086e3072935c15b24dd2fce616815b0c4e18c461289b7168e081c4e084af01f615843c387890ec64404249853303b126de0ad83b9171922f62038669247626dc105815b117a22cc45a8bff0cf20efc5f986b103921a745c48b27223922f60ad818524d6270c9348c0b0df244040e486ef0ee21e245c4912f034a13345c58651071e01c41f18c1f117a1bda935c679077e1ad4358862d0c521a741e7818502b60ebc8ef81c9222e2e2437c86510dde1a3c89785f324d5477e45c88b723bd49de593868ea4eb16fc12f49b782b6046410389b724ea2d2433c8b3b222e1be488086ef0ee21e240d284cd0ac244a420e8b3ea4eb056c93b88b3116a2ffc5669274a4ef056c93a86510d1e488c2f986f90dee1bbc1c7912ea4eb071488a51dda3ba0f3a566c6790ca21a3c5c685d90bca2b32939c00d013949c63289184a4df499c6045255a4aa1bd2936c04901cd49ae1c786f6a4d3445c6055267876a2e328f7d1ef0929446e1c6911aa47b0e340d35239a2721aba568c04517d12b3e1f085528cd348ec2038a090cd22b5c56a83bd0d0a1ad43188ad1105a20ac358869d22722b4c92e8b27159e1a3c255865f24721582334cad3141248ec56a8ad7159219e4933923d153e0efc35a86270c622b4425780fb0ac244a43c38acf0ec619a2933cacb0d3619e425e882d1056072c6098703022a175c3ac878723f211042b08ac7225246d456784fd0956496c56852658b5a1992931c10103c549861d883cea4bf12ac3be525d8cf244a292dc6310935496608a87871715495e6098a42a4ab045460952538cfa46141de86950d621ad432f92518b72451a927c6b10d6a461434a869f0d3a16e42cf8584a49b0ee407b81e8a497451c35752498396491e1db81e68bdf012412445e38bc617bc2c252458b4a180c2c24b9781f22e5c24952438bee1a52920c0f903c548fe1de91470d6148f64c38207153d26de0c28183136e081c59c523b8a32148452552398f122b1c2eb91f8a46f01cc70652358e9a1c5a919c5a707f91da635786b10c4e0ec43b48494a46307140f2522f882a1452916c69b0e7d1da63b4870b03cd473637a81150ec647340f1522b8c8e199a914c18d013d489e05880e6a44b102c24d5223838a0762910c6310d5d305e221873e982b144c0dd47af8a9e11fa203c407182a305c33c921f0f5d41fe202907ea43f14bc90ec5f30d29486e1ff85a708fd4866033825e8f93106c2e5841f0f91485e3808560a42b024c0db52138cf21aba908c093037d1af627e85110379002635e80088bdb17b42c2520f8bea10e414e804f241b16bc5f4520b813242c2904c513037d481e3b3878ca40b062c0df5201a402133a901c4cd2403175c3c48560a39b13cc2484c13876a072c8484b978a66078a566d14707621ac2522c0610529101e60a8407239a304a236c3c103f5101e5668a4502b6148420390f10f12175c23684ce9373012c1fe4407880e2e5c4dc446d88da194460a91ff8be61a3a8a6d14d099d47f60af914d23f147ee3a98424a3f3057c32984ce9113065c3428888a3ef031424051f580ba02728f9c6610d2147c635886af0762189c0f4849323df1d9c38351ed808a00fc23e51eba232068a8e2c6810646193a27bc4f70eaa109a8d7c585220f1144315849a9e7700740bb476f8af21992214c4290ede132a608d1450d5d303e1f1847c981b182424b845497cb102c24e4b97896e30345cb8c16967b101424847c981ae0a723e0c04507f51e8e0cc87a28f77))) (q (q (ReplayFast.packedGroup 6 0x353e6d78d4f1a4535be09a931e8453163c2d992a70451353e2ac855d05de0bd417d8d2d9af234e4695c0670162045a694c2f505f6346c6e78d149a2f156c2ae83c69793151414a489f825e227c68b8bc89a330f1c6b74d179ad2345c6b3855b0aba0f1c1758d6e9a2f0ea46b38d6905c218d41778d74979304bc44f8d671a3215642ae8bc91a56345c0898d289a2f143427d8209037e35a409a8d169a57359c2ae8d4f041e04dc694cd691a2f0bb46994bc99a9e15745e4820b179704ec14e4bc99ae61564284855d09f6353c10580e3027635c421e8cfd08422f2c2538bc8913f04bc68c82d11ad915162ac855b0c16170c31945398ab2156c30585b90c6504be09782cb059a348a11cc0bb213504be0978d23264604bc68b822f047608e410e85450a8614342ae853909f60ea416c834906ae0d54106820f1a5a054489e8095010e04e41ff80c31a5611fc694802708be227a991cd170a1a157427d932307520d5498d5323825e348a98dc1bd041904be16b812f1b5d428e3c3932a825f345c991812f045e15642ad8bd9136a038c09b8bd5094e350a097d32326360b5c1179327025e4ca26e1c6950d221764443412f839615642ad850d09f62f6425790a317664cb43c38793022a1b8c0f381e3025e0e6c0c180711b8628f41a781bca65b156c9958bdd0ac214845ef8a3d25af198496b50a38ab615645ec84af0a1a13ec6098707022a1b843c3812f00e24cac5ee932d0a42428c51e532d8ab615645ec84af0ac14cae28c8560a65308bc2ad8bbaa64f08bc9935325a64a4c9e2ae855b16694c962ac855b01f22f62991c2ed26354c865e084a7177d4c7e02e810ea63b129c4d6531b85ae365268bcd1705ae357298cc5c30d894c5e01a82269b9f15642ae80bb00ce045a27ac4f51b9e36ac13d8d6aa4f714bc34a4db9867e3f8227ac4f51b7209fc6b444f584ee0a146b9437582c649ea1b9c37509ea0dca98ac52b0a5e0282989c0bb05554c46017908ea61f01b4033849ca177165498590bb0c2d4c362d9858f254e4c2e01a908e8acb43441fe80450539158e2b185650c2d4b3603f8fc78e9a1b5278bc69b076a0714848870322021ce43df81db07460af43534ef78a261abc35885c306f6097a0fbcef71e2e3f4419c905c83df07dc0f783d29e2300fc09a92cc9def3bdc788833f1f8d3bde19983351ded4c26317841109354c1e2aa844b0c3e4c161f98478a60710c42d0804507fd4b5e297817322824b5c2715301829a02e401352ff89d213cc2b0870103c94bf60cb83bb040e07fa0dcc529011e05c40dc52fb9d1e3ed41629052a5f30aa415780b505cd39763218e5ca5af19f40c78693037a409602285a108620ff280bc49b022e05027f2c2cd009203ba7e5cfcb07160e3451d4fcb94be0e3c5d44e239f963f4c7d282711c453f2e7e5826504fa38c27e5ce4f04ce400a713c221043e088c7e590251fca0bc480b4e1d8022007c0734e1b9c3a09ec13782871c35387670e828104d2389a70ed2d71c394bde8188fdb0566414297ac14f065d4bce005801702f14bc6134826f1f694bbe2d48244a5db242c4938c1310f9480628c9200a5cf4b9c45752eb840a07ea974c519242d4b9e459831b116d4b962d68242a5c72fbc18d8c08a5c32bfc06589de855b182c15652df823a04ac90b81e2a5bb40dc821839b20314b6e85381daa07b0a8481e52d98c160aa296bc2751f354a661c591ad849a3d2281ec30f1f4d409e5728aff06362bca7f5cb5125322d627e4c18502eb14840ba4fa99f523fac81e82b31f913fae15b82bb1f613ea6813901705823ea27e5cfcb05d60bf47f54fcba0760ba47fd40b7816e46b40734eefa5ae4b647e583431ddd4b661a0833f1e254b5e82f8f0b068a3f0296ac5a904854b4e023817ca433170c90c52d186223d5a967c6b30d6a1a0c8a350b3877e42ca966c0b101d14b2e02684e4a593013402884dea58f15d4008858302ee199c89e52c5895643c2960d13b258244f2326c3290c9a192c35852c3a27a44ec0a792c1809e05da84ac62305c91dfe84a819504021dfc2a78413093906562888195093a4afe2298026a57b128424f85110a9e0802876c52521d94aee292843ca5730bcc7a951ad808e012c26f50b3a53646b494d81ff03fa065485952b7a28a1ad295ac0910112009a76dc0491db54ace32092b18c7e188489c52af81620442956c631089618fc24d85dd0bd24aae287924a945712dc51552a98c6218fa953c5d1254b1de438b52a38bea18fa950c5010a2210ea94fc413021212728bcc09722f14a768e383a0a537073c0c881faa5330c6c5b25297a46a0fa28dbc027039e46da94ac5190e06045488085d70f0e075c26684610ac14a4e369879ea3630c5c2ca91b10e4105d60ac817507014a4601f80e8a51f06140c18b4aa51b057c50a4777832a1dda945c653186902960ad851d038a0292944c18503062a8a943c4ff0a0244ca942c3bf0d614a0e27f86b089ef101427b5281838a469a566c15f159949fe22a8552a4fb04048f7d1ef03d549ee3298f2c814b061c05290908db71c4436d47738ee60d1a935d26b24fa49ec80d527d85660afc744527b85723a3a935cfb524d63eaa93cc2b3058240ca937c2bb20a549ae15a8e7ea4d3013492bc5ad049148ee1dc83b316cd28ae03a8a2a8b7716f42dd8514a33f) (ReplayFast.packedGroup 6 0x16a42d680f09a5f1e249954d2d8016003408b4d2b8156156c2ae8b490156156c1db8c0a9a53018404d4d27856635b2692cdd91b5e0b046b64d2380924bba690c0b5054d347e2d180490489346e2df82589a33348c6b682bf1b5d34561ac86909a23072c8d34d0f8aba083c049820c9a13168c6844d0b8a1a157427d931a9a130a44683c04304890f1e14783c69a0b1c54369807a9a071b4c38a40a5871e029267ec0f91a611afe2ad855d0d7e33ee68d8b6c8d7f156c63e454582920c821e3c5bf00c20972055c0ab0ab615742a283a9078e33ec285850d09ea1afc1a4838299f7156c2ae8b6d076e327a668c5c304b115162a280aa97b3019c12b4bc982720f5235fc2611b6237341358283050a1afc6c347339ada36bc1318d8485d716fc17544f589ea2f645e487331b552f6627a82611ad235ac13582831ac60c8c67e4bc984c2098c13b82791afe0c8c683473384ca09f413084f51af60c8c682470f80c2096a35fc25904ae16fc0308d0e8b63018412b45459b9636bc2a2826b1b0915161308daf1b960a0c1428d091bae0c8e030812f8b7e096a078cddf0d4a3762055c0ab0a8a03c435f8d3e81e303c405583d5015615142d8870f027202ac2a2812f0b620ac46d78d09062e1c84191873317910c8e2a283229793372c198850b09f61a441cc835b03423532387c55b136916c62ac855d02324c946b8412f815604bc06282e705be42e4097854505620cc42d886bf8ab2156c2ae8b3502022f622d8cd331a764c5c387871f1a060c5a2a2c0ab025e03141588331045e0b9c16f8bc90a8a16c498b87170e1e1de438f86bf1a8e34ec67d8d4505ea33441478d349a0704ac6a14cfb8b1e33e62d985ce99a334ec6858cfa8d7f16c498b870f0e3e1afc4c2c11d062d227e02a807e8d7f16c498b87150da600d4062855d1b7a0c246bd835f1a0a046c02a807b033a355c0a0820a8b6335a46ba82fb1a6515166e780bb254e0a4a1afc28f0c7d0c8e2ad8bde863f20a48a9898481e30c7c1af85b1015604bc06285590aba0b9c16f83230a8a08340788bc90126006c01080250526045c71b86be8647355c2ad855d078e42e46af82f71a6103c630282230aba1514106809305260a742ce85bf0b0a0c8c07882ae8d7f227c35f4bc98c6a2f2244fc89f05f2345244fc89f1b611afe6a38de505ee36f21afc31f0ab6156466880ab025e03142d886bf0a8a0b7c11082e70c0a335c4a4835d06be054c3288661110e33542f09201053a12ac04b8cc28d7f02ac6ae45458aba083a175c25b00361612055c3a90b6202ac1d4855b0aba34640558d6905d60be41788d671aea15146b145b1845e0c7e2ad8bc6815716c405582b1025e08941d480c505c60c7c67c8d02863f01c419893170e1a1bcc286855d09f6363435f831f2636355a2d8c0ab06620ac409793170e1a1c641d48d110b61346e1da8c9e8b6315642ad855d078e36c491d8d151b7a182c31985450b6233fc6bd4d1586160c1c69d8dcf1af534460558331056204bc98b870f0e3e342e0938316913f0bec17a8d411b9e361a055c12f044a0ea406280ab0c26227c1718d0b1a2a029c054855b0aba0f1c953909b1a820be46a34d0b9a36345c68582f92136344268dc55b0aba02ec67d83c705ee342a68ac12f018a08940558613075200d419882b1262e1c5486282e3113e156c2ae8d1501760f1c68d84631a3e0bdc6f04d1f8176350a68dc55d01aa046408e820f1a61345619893170e2a431401a85590aba345406a8119023a083c98f8d309a2b115c23184651bce40940228de91a2a105c1fe856f055d3456986909b1bd5227e09783a9006a0cc415893170e2a43140558d05113e34542318db69a2b157468d80d4913f029c05492a71a751426062829f05c502ae44f8dbb025e227c68a80ab06620ac498b8715218a00d41d485090a1614342ae84fb1a0a347c06a84571aae0834107808f012a36dc23092331b650c7e1988359069636ac6df8da907360da4321831e9a3f157468dc119041e355a68acdbb05a6363244fc12f044a0ea40628cf91a060b8c44f8ded0ab615741e385451bc60bc46c4489f8ab6157417c889e9a07156c2ae82d31a06369417c83c71b31340e2ac855b0aba0f1c8508d9905e235e267cc12f19f20bac0628225053e0b8c17785590ab6379417490a11b0d33e61d48d16913f0f1c6f146bf9a2e36c2097c6bf1a421afc09783a90ab215741688d8d1a2e36c418182fd1a7634ac6bd46bf825e0ea435f889f0ab2156c2ae83c719f20bac17b82f11a5933e62ac855d1b320bb41748d411a56361a44fc5090a16156c286855d09f6347c17583c71a491afe16886bf1a5234ba35fc55b0aba15141e38d1b05e2349a097cdaf025e15642ae8cf9056236bc0978331113e00bc35f822699ff015c10b4cf9823235ca097cd4f1b5e04bc2ac855d19f20b8416f8d390162345408b8d0300ce0ba467f4d398ab2156c6a990a11ade34e41748d349adf0bb41798d789aa736941768d469a2b15642ae80b11add33e66a78daf1bb60b546978cf90ab2156c2ae90a11a360bcc68a80bb1aa5376e6a78daf025e0b9c05a8ddaa6470a3c31c52a78ab215746a94ddb8ab215746ed8d090a8a36141798d3f1aa7017408b4d4f9b5e348c6a782f505f634fc2ac855d022604dc6e78d529ae704846b8c1131a7d)) (q (ReplayFast.packedGroup 6 0x43424e51d78ec6045407c81e903ce13cc8eb53a98bce4ea29d5c31302614ea62ed8584a68b08bc04c9344a74f185423553a588a6009a567c4c1159d4996318939c86bb49941ae4ded844637b29d1c2910c814e863738748a73f4784645539d8896127a1fac3f509bd11be237849aa7371d143cc539981f22e5a9cbd0c107d52e5e5cb84f30929491e0e59246a72b01dc21353938d5e1ac431383b1242e079c2998561240e124a9c8c685077a1ad2923c0f7248d4e3e2258d78a2b7057c8ad538d882214529c5c3b9038a42429c4d1492271482627f9208a70f00440118176a70b35bc3585383805e165411653819bc604f21cfc04f073d4dfe1628f78a6fb16bc1ff537b8956342a9bcc25b07094dde111821f07111d563aa878ca6eb054c88b53738c460b9a212c405094a10921bbc18707720dda9b8c5a70b4a44ea9b7c04702f14db61e186b0a6d701c40a35369923212ac4905367877a0f4a9b2c093028d33163188cc4a6c712c465f5361a38e0e8a9afc05d004d486e90d847aa6bb03440ed535b810e378c0a153598cc64d5e1f984e4a6ab196c32753538eba1cea9a8c0cb03b54d3e07980c5028541fe252907ea69b038c23e534981c6051a8fdd1fb0f1548ae2b8854d0a7e48ac1f99348a697153429f84dd07de48ac9a4c5a508f1398626f8e6122794d1e0c181e2a39b03e422191cd03b54d162fa829c9b9f169c1fc440b8816373a9a1c18f241511563078454a683420c2328e988f471414357440f87be103a36fc6df0261094e34286ae8213110c6df4089804e1e8c1298089021201be209806e8e530a7c16f46f18de21ca299fc631093d4cf62ba85830ccd4cee2b78621055e0b8a99cc6210b5a0b8a99bc04922e14cd67e6905906723c52999c5730b02199a998c293216e0a72997c00b01d54cb6058932980ba0432993c095028d4c9651c807712f94c7e028920ca63718141574dfb87f60fe486880450b420a721d3c3131bf5086e02682468433086410d83a6a61b02c408652ef829e0cb2975c25704b201ac87552e981820aba95fc21d04420b7a954c31907494a9e11782e6a54316a4123526f89fe14041c152698c8e1a82926c56f0afa199a91dc05d013548b61de9198a41f15bc2be866483270dfc1c381930659480e2d5804b17d147f634286b4a3f316942d384e4a3e7181415451e5812e483a8d9c5a9049145c62d68246a297194418c8360982318c460851158ab2102c39250bb861e3db2608cd792552153422885e718213f969778640948b291414e4ef9876e344277bc6810b0615e491f4e5d877a0f3a71bc9bb045e2916522809c9c47018404f4e1b8b5a199a6f6c21d06b937ae15083a29bd3002c006810c9bcf17742f491469bcb0f7c2608514961f12c42538b0e9bc7036406f80269bc314a40b591e4982b13fc60a4ddf8446087c1c24ddb8a0a130c19683849ac7063c6b181be9bb3413482b84c91e0d375e826904f08be414a6e8c4fd22e1357e04a8d5f1a89373e21e84370b422fa26e6c05d007e027a6dfc4bd0eb10216426884f004d020e41b8835004d00060418001010936f60e5922c9b77063c9084db986ca0d74324832e9b6f219443380268117022c21c4db38a9e07e2175c21f05d508a613d82289b630b1485d4dab8a3a47f26d4c1852365303629e8c0c8f57146c3d54da587520f3a6ccc3371cb936561a18db89b1b0acc9374449830e49321edc3db08911b1e1ed86c69ad3156c6b4439f8b560e7a6c4c18b25d5361e0358ef69aff02d47f2446d832e11b26bdc51d23f135e62ad914a845708541154741806e1d026bac519240535ce1ad92689ae3128424f8413257d35be341867f228e44e43594725897e1c92247c4ab080a123a6b6c553181b02f46064d6b8406062c0df912d22a535a626083df0a5e19e428a4d67a0ee3a5423290709ac713fc1c24d5f8af615cc69a85f89abb0ea41ea4d578cf249ea6a9c3dd0b0215cc29484df227605cc3334d4f9dde3c641998ef89a9b14c428a4d479c36388a6a2c3dd07be14b421d4d43a54242ba6a0c5f3053534fe97c82e09a77057c78c4d398ab613041ef8d198d0a34624acd04d1da20bb4816494b9296129c258894c92972564255894a9a6b0f741ef80950a5a10da699c3e107be496a5a0c3dd07be2d02698d2db265534ae0e489869a4f149c26f4d258a5e13041ef867d1a33063c28a4d17a1e2429c1c04d0f82be05644274d0ba5d2079260cc197070d26f61de90fe937708bc14e49998a56490a29ac52f2309136e1c5824d1fed114e082845309390e7e26d83fe873b0e7c29a839c8bdb17842f649878a3a4452303c5b90c0e1612286c0bb09eb182c15540f18aba143408c80f107aa082c05584f51a1e342c37b450d8156343c2868d1707aa03c2286c0ab1a1e03c42ad850d09f6261c0df82091385261e05584f51a1e1bdc2ac855d0132024c60c89bb137a266428f8987038a15843c381151a5604040f34c198ab2346425784b7183134662ac89bd095626ea685c50b243e342a68bc50b09f619a48f98d0a9a1f346469290cf1b5e349c6ca4d0b8ab630b2200c04b0b4e1002078cdaf01e235b4055840701e234641598d25219e365235fcccf094e3322078c0f11aba1afc6878d0a8d7f0d3c68b850b0a1a0e0c35f8dd081e302ac0788245009a010c6858d5c81e3) (q (ReplayFast.packedGroup 6 0x28067e6833b20b127fe1de868527a643fa4fdc55b077a1a1428a85490d6127d6315922493df49ec2cf853493cb00b42c5841f09920fac9cd85d293bb19f41c149d58ada16fc336869293630e2c1bb4729839226fc1d180c50e5126864df83a3018a0a7c1724993880a49f24bec3b71df2471c6f547ed877e08140c58d89282e07fa3f5ca0113ca1fac4d889fe8fd728044c987ed0fd625f48da89fe92fb13fc4be912913fd25f627e897d1402264c4ee89e50fda1fac4f78531118a0efc4d0877d095651124e6d41903fd264e4ea89ff0cfa27944ee945d1342065c1dd8993070e516c4be89cd225627bc3f687eb1a2e12c425589f513f6112c987930904b64ab4500545d93fe275433e89cd13ba0edca2e897d031e14bc8c4927b243e17642f2866d0c920e1412d800b002e01840be81bca8bb4fac4c9545b8cfa063c8c4927b243e0e1c1c185d904b6005c85f49d593fe27544f289b1140127564ea897d139a27744c98175830a0e340ba4deb839237aaa2cc69b1bd5515e34d81c0a40f481c2b0545580da096aa29cb270d3a484aa22c4b113f647844fa49b18a5e1fb43f58d570a6a167c4d889d524a648fc2bc866c93630d9c6ab85350b3e277429787ed0fd619e42ad879127aa2c9c2ec89cd27ce26c4a22864927f1514630f8584a3f7147c20284ab23f61582a27c59d0d1d513633c86b4a64b233c46892cf18593aa68fc84e5227a11d429289b8979b0ba417782ed1e923e2c98c8ea8950f2a1c5e6807900e627ba543d325150d512e2d083fea893117c20e83e88d8313243608db4a88f188c23e5445847a09740358514a573093475044318862103a756d4431ef64ae47565443a8860bec1848f44a8873a9417a8ea08167039c05981f8a8830054006809ea87f0b3c6844fe19ede098c7a5433da87e3bcc7f0833d1f8550fea1f8f0d06763c92a1fc34506724192a1ec015001a026aa1dd04d1fae098c8035439a87200e401e8f1ca8733bcc01d8fd6a86f190c19054358b320d1401c822c9a0700c4681807ea867163c1164cff86d633faa18c26504591ade0cb86b7285f154410041e98202061c0f4542d8c624514925517384122fa48b9440f8b4217e2046c52d081e009c0468436a85712d487854298eda308a9f4c5d702a64f2a9d0c0f3267d454e0859152a64f01749575229839e07e28f5c15f23d635ea8f2c1bb245206da8bec2d71a3d37860b293a107d9358e00b801d0221357e10483d297d32fa410480952692358c8f281b697d32fa41048d5f1bc206240c68de3264d3786104915497d3358c1048095269215d40088be9012a14b48578511086d358e10480951bc2088c10f932722fa031407993e91ac6243443f8851038a061c8ef81e2a84f087410f82929bc334d46f05421907620dc1da88249a07340c1154de1841202546f094211bc606348aa5425991a32c48918c60a84702ec157542184124c9a8bbc20922ed507e14e82951f13018412f4f379f123cda67fc7190de633fc2b383209f8f163420f80011f8e0fa2a0ed2a105ca0902a0dc205031619e48995417a26613fca0b54198a5e505e0df81bb00ba010498054158086504e2d18246a82308141e9540f81760a9aa06c24d061e3fb2a05c4c5097e05f2a04c2052809501e3248328a80b0eec1e95153831644b40fc8145039e454a0f5c1cb030e0ed40f55403819a42a44df421b86b6086aa00c0550056046c03f53b780ba02740068110a5f74bec9db53ff89da13cc21344e18a5213829fed0651fc20ccc83d53fb86360e2c7fb53f98716093418d8ff6a49f0ef43428527249d4fde27f850f0cee19ec33c93f70be21ee434783dd220e16ac4698584a7ef19e460f53f58cda349c33353f385960a9a9f8c27b26153f4e05480d49e7b3ecc7e9826f1f393cde7998f37050a3cf2778cef1067a3f5297dd3f125f60afc74e53f1858a0b0474753b79fba4edc97d4f89a7e209ec13b8f88a7e33ddc13f8f6ca7df43ac91753ed8c1a0aa29f5c15917194fa60c58205215d4f9e25f84c30cd91ade34286b6a7cb1a14157860d0d5d4f8e28881f8a7c3112c31892ad261218fc31e859d0bf14e663c39398a7bf107c1f453dd86f248629edc2cf23654f661938329002e15e412f53d78392461a8b0d161039e35aa9eac679243d183e30782aa86bb0d741b053d3a13e1ac29e8c19907054f3e0ad8b8ca79b23e42f5c18f0cfa377a2efc5eb0bbe451a9ccc1e923af13b42b047678ec604549cc4707802a0aba274c707242e1d9c2748494972f03e408a876323ae0ec435a8627172d1ec632e85270f6130362a78c0ca797146426753c98a32132a611c51b1845373609a8dcca5d3183c974431f904e0c7a05bc4bf016d4b1e01192c695a314ac568419583220652525c185149510a628d8428a47f1a1491f514d8a3a4532852c4a5214944fe89f863e889b113430853c78bee10ea9e2c3512727192433650b589fa42d2851c4af2782428a8f7c6b1076203e4257939309da13a48f8853323dd4f0e2f28692a78312bc8eb53bf82be48029dec61f0c81476625780f90a3e2e2c2028787242e1d8c8ec53bb85ca4a8416f53b9813a0a6a9dbc2c31cfd2f364d8807517994d5e92b935704914ed61f083dd09010cae26284c306554ebe03993aea767149c8a053b180f238329d7c38f03554eb600d802107be) (ReplayFast.packedGroup 6 0xcc12182b708e638441588d091eed11ce9068243056e3cca019c0330836090c15b8f748067159c12182bd056e483415880331e6639cc02490df24ae0cc41aa8f7d08e63b7a21fc18f22a100ce121920d006600c415e82b71e66384414585cd05fe3d12019c243056e483401985b51e663d141458f6d087e3842019c2610ace164c12182bd056e483415880331e6639cc2e680491c22495c7be89e50ba63b7c3cc83550da900ce2c9824305fe16cc3cc879f0e8a1b4c1f4845704c2090c15b920d1e663d14019828b0232227c70845b384c216ca2e6c2b11e6639cc7528043249916ce2c985d08acf090c15b8f6e88e700ec2c986e90d821d2c2b3879f0b9910fe2c980310512527430a83e884873d6c21f8f5f0b2611cc20b920d1e62184c15886550b663da47ae86970482090c02680430b463b747078d431ec60d0c14481a1145916ce15889eb0b5a1a5c12280490b6519567ae920d1e6210fc7af859308e6105c34b82610c260ac4a4b94950092495c7b485ef0b463d8c2ea87990e8a1ba476e86551c1e025c04c949909ba05ea374c03b1b691a5e34b835500763b7221fc473082e483479882b10b5e014485e824904c20cc47ad86e91c1e34241458f631e8616242da85d11eba1e5c92b83490e321bcc7b48f590c8610fa374cf5b241a3cc402882b10b5e42f41308473082e184c3748f43051a525c7b194951eba175486b879f1dba1b4c01681a11ce11ba69068f3100a20ac42d78249066242f41308473082e015c3748edd005a068404086cf0e9a3d641a48f5c8e9b052467f46e9a41a3cc415885af21ae3d7236ac7450ca91a5e1aa83571dba3da46da83571ed213241a48f590f023d6a239cf611c1e483479886130562525c7ab949500923d74239917d217a09047b18f5f06aa107c1438edd1eb606dc0d08a3488e70ac49068f310c26525ca4a80491eba495c7b485911ec2383c130847321ae0d542d185af1ec63d7c20f949d0cab00c420f83eb27be131c22b817d003a438a239c2b1241a3cc43099497292a01247ae92571ed216447b08e0f1dba00b436a8f5f21a24df423984c726ae0cc41a48f591eb6052432181a102ca1ba434b86548dab00b413082b1241a3cc43099497292a01247ae92571ed21644264949b0e9a1b547ad81a10f0239c47ac841f06923d8c2d185eea9370ac49068f310c26525ca4a80491eba495c7b4861521b93d869068f310c260ac40218d091ec61624a4b8f57292a3d747b0828b1e860bcc751924d826a489a7b0c2b10086495c7b48d091ec642f41208f5f06620d241aa8f591dba190c01d86c108363d82906c2c105763d5a73ac01501cd39c6040800100aa04649138ea293d70ac42d685ef292e52522d9c5b31ce91d0626487810e811dee02292328e9300ac23093de8dcf118409489ea8b17162c06580cf162d16ce7c982bd1eb9162ea5089f682cf059c73882b31cd9059e15f82b51e6100cea4d949905623d5c73982b91ede3ccc2d490d71dbe00cc31286031ef649347be816721a242f4028920d082e17d413091b3098e3ddc19883490b1616cc7b585d10c861e643bd865482cf0ac47b782b91e6616a486b8edf006618949268f7d0aee3dcc264949f0fd6032c06790dd0e921b9c0b38c5906863db20b3c3310692059c0a48f6aa93f3df47b9859705723ccc7b782b10b52435c76f84c90066138c2928527293e46cc1a48f6b1eda1e0486e80cf294303444ca549f8b2e16a486b8edf0992010c70883af069208d47b58f6d0bf21e047bb841f1b6949362be835725ca495c926866d04c2014402185f3098e3dcc7088f770b1a107c1f5949da7361752a4dc2b101d95266158949701da525292bc35724ad525ea4b82c3057a3d5aa4bcf65056a3de2a4ace731cf20adc7385493a17a138aa48c15b1e29490e295867d248548d62cd83eb246a08aaa47cf451e66099c7085485a90a308a965c05125955236236855121cd1dde3bb8514a9171a141c344ad880a12b424a54898a92484a8b6c67922d940561f2901482670c44099548782b61332a42c76d0ec641faa41c661227946760ac919d03bd520633093b2879b0ea41e6547f802a03a20ebc15b03ad51f62fb9472a8f7045491851cd8a5e45826b5c52f1ad512a60e280cd09524732a3cd24721f226faa3bc2a11eb951d692384b5242d04ce0658132a38f471ca2c51dd838a4772a39c52b08793f3e7e78fff04c6410a10dc5ad043551c6111821f06fd4f7e2c693de800f001c001836b0642159c10b546f8aaa0fbc23c43f7869a0d241a584e507e216841fb8a44a8db12c499553938cfa14bc8f386910b3e4e4a857c099215d51ae0c48169226951a693582df080d519e6b48948a8cb519442f885d16922d1c33c8b3b236a23140e4852707622d140ad8987222e194437a868f0e6e514c59394570d560c643275465880e2cdc91e852116920ef459d8b390392292aa31c11b03495186766902b05fe3ffaa2fc019003e0442a2ecb5128b7194c5c054459ce6046c708407d8e9a1b5403e4d198ab63462a0cc3e519811ed60c687b4a82f505c7994fa7857a3e9aa0bcf57057239ca9e9ccd30ca6313297ec67d243d49f633e90f4a4f34fb496c86ae9b1b49f493c8d8d203549f67da8fdd056e3eaa912c10b25f9473e0518e129f873c548e7907a9403280419b83411f85))))) (q (q (q (ReplayFast.packedGroup 6 0x507a1fbc68521ce065c1c191fd075e14fc34e83f722711b9637b86e517fa1a148738197070e47f42a8931904011b961c786e4892b0ef446241ef880e19e41b281ef0d1e1a5432885270cd24a1c1e983b1077a12543748a43148220044019123227e28fa374c6e9180e4f3c56546e98d36344438187bf0d4e184c32044959436519454f41ef880e19e41b286e90d16125445b882b03de217c00c821f0022088442e91290be60efc45f80a122de1bda42fc59f0d162fb41df8b3b167217cc8da8b270dee2cdc324849283df19e42ad801b0042004c42f8de5054e44a42f983bf03de230405086f700f237e245bc59f0d16101c33c83bd28e21ac45f683d30a7e009400983dd0cd222ce26f866102ed20ae1b286e903c21a2c33c855b1056198432b83290be61bdc4168b27116e22cc24988ae905b006c012819b1bc920ae1b286e9092a101c33483d3076220aa24ac59f0d1619442038679100620045938bed28a644a42f991b50cae192477b83b1077e189c66886310dee4b9424a8a1a8dd3101c33c836521e64614334852b250e0f4c1d883bd105a200c4008a4314361ba452394530396189c3188a49118712ac4c9482d880e0d9433c90f30cd20f4c1de9185250e0ec42f98d1b0dee20ac4168b38905717cc68d86f710562fec416c38f235920ae9e785f30dee20b44158ac928a60e3c96c8f6d179a3d6a3b9c65302be35ec1c6877291630ef41c346e18a4e1a522efc6790a56177c34a455f8a4e1386593869489b7400c13d8fec89270d9c126838b0636227c7fb4365880e0d1446888cf0fda2d1c1b28bef092627046af83bd17fa448c6044493868a0d945f788cf080e23443f68b4718120edc34d81cb248e448c3818bfd0e720ef41d0831921fd0d961a288cf080e23443f68b4709b60d942498703022a440439c87871812157c20383b70d36072c25489c104120e8456a8319222e054c90a81b706c6023c6848fe4895351d42578b8b0dc1124e46788d10fda2d1c4588c0886cb136c2038345119e23443f68b4706ca30a425e932b0f0e04542498c25020249246044493822a30241db81cb1b7a079c22093a086cb101c29484e102e645042718ad50a7a14fc6108493184a18c46bc92210d66434460a83cb06c9124e0e284070202110c2548627092613a43b1864783c61e1c8eb44a98d5e305410484a91381136e2038345119e23443f68b470c8e198c0b9865b22724c9460483b1077a1a6c0e58bfd21221c0c08a878709b61584273851f0eb2307422090ed1af230842218c2489b705cc45c8c251186308425a84b109b5230e22591e126124aaa45cc4ab094e30748768c208c8f0d1446788d11852302420387ed168e0edc0e586471a164cac0c3878717fa04541de91fd03ce18c40808c248c8f101c3f68b470c8e1c0c458d247182627045fe87d784124d9a323c1cb0d36146425e920f0ca244042eb8759099e4f240a983e308b230843eb85a5228a191a3ebc47d018a26fc56a4647a41e19942bc8647285a1abc6128627095647bc26dcc1d22ee27021a2c4070cf24624a0d8651068a2cfc45b885d27aa44a41db81cb0dee22fc28f88b109b61984465882b1a162e2425584b70962054c46387d7118622d631882090cde144489a44db8046087c11189ff115e4b9c26d88b2916306040c38ddf11650d16203867928364624297801b0af634e46b4885f11720edc12f88b503024f5489481cb0dee230412683450cc2233468584ab1a6623221a2c8b5117222c41d78344967f19e48c48651080e27bca0d852f1aae2fb41de83b127aa1e445699129164e1bdc44f92e50c4e18c432b8649092a2ce459d8b43166e2cfc2558cfe892b2f8c5f08bf917ee2fec0808405095612540fb93e90ec92f8e5f38c0517c6300c126838b095640025f3cd4322462fac2558be69a87072c0c38cff17d6264c5f34cff86360e2c82e4bed8cf2513492886b095a719e4a29927a946b0ee49f549eb9fde3b0c17f901a93cb0f94852489f8ab63344a4492ea868b0c6c7fc8329224a38b43248efd1f3e0d14808478d849a1e322e6c04f07f5159e2e68567158d1e7e2908da88e5f1484395c185275d0dce395837286ef1bdc8a385f90d5e30443388c2506ee0404397910503d51e668828c128f2f07fc0fe85130aa24a123c6c3b31ff51d16010802503a62b3a393c1c5237d1ba6520818714351b960c29237145612d425786e1983a30849c78c248dab01cc8d545cd82b2173234bc159234519560e2915c835344640d445d3840e11b2098c52100e60c4c25780fb02621b843c685608b9b056c5f645b3838a060c8ae45918cae44e22b3c15f02b22b4a190c055083e01fc94985d484870cdca1b402da41a090c15b802d1e65059624e8632806716844dc402d8066090c15b8f730ace090c15b82b10b5e014485e90d70492495c130833106923db47be8edf1ed605247ba83211eee0a441468e111e8a0684016874d00ae1b3c372808102ca105c263937c86430524321859104c216cc708828b1e8a16d41b585cf06421c9c3cc45b3884206842ea879d08e71cd41cc403384860adc90680331e6501f602a80310b261074a24812300f900ce0198243056e3ddc239856704860af415b8613292a0ac42d190d70062164c02485ef24ae0cc41a48f6d1dbe3df47b581a10992052430a8de088e7) (ReplayFast.packedGroup 6 0xd144b189670ab6349440a824f876e4f3a0f2c5f710f2248c48383b510960d144b193cf102a07943f482091aba23242fb887912460ed4425834512c64f3c40a852f1e2e49c44b341e58bee21e44918907076a212c1a289630d36061c0e484bd0f960f5c012857b00360794381811522021ce43ac8787222e463c4df83a3015e054c0b081570196180446486c7075209446dc822f17ee093c12e812b1fdd17de425892303920d144b180130b0200942b98c050fd22fe4483832f181220540bc815b030a261c88b86510df21a3c1b083630dde0ea41228a410bee2532604d41b12cd2fe660287e90aba248c1a28963109619f46928bf9102a14ac0ad894d1716301e3c49101222d301642e83bf12cd300e103940497ff01e470443458a4e0d14330918512cd0d16491834512cd2ff633e8bf8868b00942c0832d11d20d1472e890706362ff443c83bf076641825fed123120d0d162938bfb120e19f45fc834510f12fee49188e917f6259ca0d912310f12fee42588e9102a0e347e4892297f315740cb8de4868b0f7449183b703960d1440a91a70efa1c0c39c8b4128b225344a588c9096e188c9a687e8868b248c4b3855b0b02009429a852f27aa349432888a1120e0cbc24988e907520d1478b884a97ef4cac4b14bf38a3e42625f8c1c507a60ec48ef91a697d72fac15f82b920392fae74882b31d152f9e302931297c70ea40f14be1a592504a35dc6210d752f362d693c497270f3c1ea8139170f07cc9944b49a2021ca25a3c17321d911ae221873f08d506a628d81a918452d0e08e8dee892302c499792ae884b10141f28443084a46442484b3f9c2e1a9470c4b3b82e6455a59cc68f23c618e259bc20707a9232e1c588ca95af188c31e4ad59c4209b47cf4acb852649d414e4ac98be6190254fc265208d293e1de86850bbe1ac2526c61323ed29260b984e2948f05cca4047a98f52034a235c75f08d512ce2598e76948719f490e4a418a462e4a3e0c3c123f917362e687c1036d286e10f821d0529270e0f981129383361c4d8c6dd27dd23560669478919f07144c348cb9f82098c81b48c7838a2e1a191c28f064523061e483d2916f3e7419c8ff69057063c72d83849007063c38781be8f0703e492c93c127311cb633d85d90d29176e1ab92e483df07bc822900104c63f420f7c1ef1f7209ac7d141ef84ca09dc7f941e383de235446981e3185a47fc2f985db243e13ae33d867708071904922863e83c707bc3c18b49080e176c616852f0dee13ac89591e71732172c32881e3105608241ea911f2211078e8958c1f0a3e15843c3878b022a1d4c201820915ae270c0e2807727fe03dc0f144038a3e19f40c7852f2212425c0a980712402462c2138c2b184e100c25f85590a2913ae37b81ef17fe200c56b81ef0f062d240e284eb02a61cb4381910124451cb60f79175169113ae0f78783169207140c38c2d077245d438281150e5a1e1c45b84a91a1613ac61589b10cc22fc245bc1ef11a623542038c2d0bb622dc61388c1138620ac5c593f7225123061049135036e14440c4818d011e4e9245bc1ef080e30b42ed84af0956270c60f8209182a44a2401c1ef0bb630b48c4850f0cee1a3c2f288d311aa14bc8b385850be2307c463851f17fe1e0c5a485610f0e04546098c0a8f0707bc46988d5080e176c616852f031608146059135037e01043c18bff10061bdc2d8824d116e462433b92f527f62fc48e689c306263d1245bc1531816194472d93fb17e205cc56b8c2b039214645c44803a43e47fc2f9867b1ae6507a2edc1ef185a23045278bf1116e19f48958c1f11961bdc03c90f518562b5c290840702b6233c32885db1006060c9118993a2160692467cc1f2402453441584ab0306309c9128b48919719f48ff90f50ca22b5c6158d2b181522de2038bff030a2b5c45b838f0dee47fc2f986510cc219a461583d502b60d5c5f9914c916f2b5c5ff8185116e1bdc8ff86510cc2463461548b797fe232c33488b69197234c46a85270cc21a3c87991670bca17c42878677183e16149d888c78956441c61348b797fe09341308d5b116e35647a4807925d614ac60f48c183de293c61688c10dee231c1c8912b183e01e456b86971815231e1c88bff15ae3f2460548c18be6293c2908ad71182072460548c1a37e292c6158bff0a4e466a45fce3b1c52098c70f45db880e19f41dd90f30bb522e61dd83ce916f384c2d88f4890bf0cb41c1485d840e0f4a415c9c3096e307a401d4651435200610483d48dd30f4c6af86688bb719a41e945a7871a3dfa254c1c5242e45d21fbd1a5221644ba1bbc03127bd0d961049210846f024c10741ef83de30240f7836511a2233c5268237168e1df41bb8c1d095612c461293e118410dde1b281ef11a2233c1fb89c1149a08dc5a3877d09521bdc2038c11184a129c61085e70dca2ff42d3838f0c7e176c1bb46e5877a47f4316923e8bcf179c9de45a78dee0edc5268bfd19a20e3c12690d31e92054c45c8668895312a460e85f5012e45e495186410c52169c31283ef08ea19a40a344a9895612c461292ad18410fde1b281ef149a23444678237168e148407b8c0924921df408a8787095108de20383bf07a60f3c334820713821b941fb86e90d0635bc2f4941f046e0eba374c3bf079e4a1435a83af0d3a379c3169139046e)) (q (ReplayFast.packedGroup 6 0x1ac494283bd1059111e2558b41108d0f9e009805b004a0cc40bb81e501e20e0468b86f90956129c37787710f3e0f9c6bd836c87cf19e41ee852709be14fc2aa86b1077a240a1b6cb4112a10d3e33c83dd002600943e687cf0a4207241a792850a7e0db43ed8177237e349c3f5436d8392148487b87eb02b62e2488b8651220246143c4852b21e212ac3f3434f8f9a1f4c33c852122521f9c77c84ab242d09461288eef066e0cec77840f180b620440f28843069e0f74255836d21e2345c293878911c2440433080f086e31e1c425436d927a056c60390f0821f12ac0ad9103265503c69ba84e280b7016c1b6810f28361fcc1b6810f040a506c012858101e20d9c197805b03ca15fc010857b00360abc12f81110c6603ec1b88ea306023a821b8cec91d9e0dac75c410f81e2043c1b8836d06ce0f5e1e483ce821f016c1b888e900360084087836d01e214bc0f28d570cf235a40c093d50be20f3c1ea83b1035e0f5c3e9885b01f60c4c76143d798260f5c1f387e70a3e10a625584a887cf0f7425780f923b2342c97f8769085225421ebc7cf24b2211a1b8c05b00260dc41eb8d5707ce111c1d783590a5e4f542f891e4888f004c1b883e724ae016c01080e707ae35a41b68d570036043c07883cb0362513431a857f00420aac012858106ce0cbc00d8acb076613da1f3c3d71ad219e41b683710a5e0f742c08573075219b41f383cb035e1ac4214c53f09bd0f9e1b6801b00b6008408780f103ca0ea4012858106ce0cbc1f387d310c60c6c07d8ea687cf006c2bd836704be304c89187db095e03e4a2184e887af0dc41b680f106ce016c0f288c10b0215fc350869b07ae008401281d311d20d9c197857307960f9c1d4866d11e60c6c6e383a11b8a2b3c39d875d0aaa44142218c1310e90f9e009857f00420aac073925703c62fac7db8fad056a3a021b8c36d22d21a3c02d83e707960dc21f3c36d0a6a1a6c07883d711d200942c08367065e0f9c1d488f306360e8482d906f0e760d0c37e910503b2304c41243e78a6a0084012868f01e20f5c00d805b021e16041b3832f03ca004c2bf857b0556039c2f9825d0c66122c1f38429088e0bbc815448ba0da3b1c245906889ef0d9c2bd801b04ba004c2b9824528c2078c7d48447802615cc12283670af6006c12e836b03c62fac7d044299fe20dac96e43e7a0260dac83e43d7876a22121b8c52f0026006c2f985f1013e06fa1b6c1e501e2016c3f2836d0ebe21ba1b6c4af076a1e0c1a7cb41126503c602d852f03ca008400d80f10fca23ec6928bfd10de043c1078cfc81e303c497e93d5122503c602d852f00261604012801b01e20db41a7818f0cfa44ac5cc8383013e0cb41a981bc869f15ec00d889304ba0d3a1b6c021003608140c5811103fd0d3e3ef81e500260094010801b021e36dc1db80f9095e3b3475b93c104e209ac36f40f180b6079400980250042006c1d880f10fbe12bc1a78513031644a46db878311fd0d3e02d80f10fbe0ec40f2801300360d3c5a0809e869f12bc2978013004a008400d81bf040a36dc3c188ff0be23512078c52f002615ec00d818f0cfa44ac5cc809f04b620ac0de40858b0200942bd801b031e349433e910904b60e14196834b069e03c202dc1e51192016c4838d5f076208240098025004215ec00d8d35100623fc041851f095602140c0818b1b6e086690b9230810b35a4489405b83ca232410483d303ca232410483dd00260094010801b00b634d448382191aba1b1c466896f010a14d4a0d86511e2e21f210cc0130ae6091c10c88f310662394a0d851f095612a4431421986ce15ec00d825d004a1604197831b043222b446593fa84330c6c1d880250b020d9c197852f283635a40c0821906da124c414436d918e3cd419f8f7e843300942c08367065e124c42d405b83ca232402d81c911d2506c42b405b8762079446482090a5e016c90281bf036e06040a9821910ae231c4424219898e004c0128209036e05f429a835907a9016e0f288c906ce0824010857b0036024c04a825d00b622744ab941b10e6045c08092b880b7131c10c820907aa01c42e583b1002600945f9805b0e9e060439b8d69226a215c0be83a903c60c7634d8dea84330824009802524f61a3c1ea8c1506b205f202dc4ab080a0d9c2bd801b012609740388519097a0f5c5f984f70e9e1d443ab86710bae462432893cb085200ec1f3869b0e6e19d4339873f04320e8c1d08445088e0c741b683710ad63fb4176805a900714bc33e9109100620ac5cc49078a5e487c289836491d3072c0e48824919334d4499851f0956210c3af886f1192485c2b08c130f1223ec880937522112326101856110de1e1c08a8c1311f6063ca33475f8316519a233c4a5097a0f9428d8dbd0ebe1db423386a5099522ce0c58d6891430c6c786487987ba004c01285270aaa22cc89d484b894e158240ac1c5222245fa3f4c5270cc2138a0f2c1e512711b1e3308338868b0ea495343398a5229220f2c1e512c909467778d4f066a0ce47ea41e583ca0d14009802502fa0d140f285730b0219b412889070cfa1b1c8c488148f970a44a0a46c79096094448381e50ae616041a2866d11d2258c329815f1e320e444508e43129a35ec2eb8789119e3bb45c58879040e1fa22fbc66d22d109465fd81e59096248c2fb887903ca) (ReplayFast.packedGroup 6 0x6343ca44e3876a4faa234c2590f190cbe999817709c907a61ee8013004a05dc99984e283ab41fc3b2875b08860f94a428dbf03aa11a20f3c1c503cd02160168f7880b715cc042805b125e13dc48b41e5812a42c2042c05b10d6079402d832f010a2d044a5857b122e2d04497944d2722246c1d888f70a3e485c0f4457b9682016c0f286270af517de0ac92228af7247c48d83718a3e41fc3b183708ae70214197805b03ca15cc2bd886b095e247c4978679172e1e1ca158b8b101a246c2f8927a8af70cbc042857b00b6245a2bdc1e50ae612bc02d891f107617dc102880d21e21e24880857b124e0da449745f780b617dc497457b819a056c0ef457380b61f8a042c085065d13a62f9911c810b021402d81e51682246c41d87e317161e2c3a987890f7e440428f8405095e0f741f084e9101a15cc328857b02a64804493855522d6077c52686a68af72e2c3c587530a3e12bc2bd918b0b96355c497457b8a5e01c403b81bd112e144c90f45738d1e47fc2e59395112d13a65c5878b0ea6147c257819d00ea21e48c589270b96056c88e9200810b016c0f28013004a021440684e91682246c41d8879095643c40bc89270f12056c8808ee72446081c43544e980b6021440681e50026009441d887902f2249c0ad83dd16820e9c48d83ad09563c7a042c05b122e14bc10484e91b760212274c1e500b634d448d84ab07ba004c2bd857300360e9c483824504ba07bc44b44878f12056c45d44478aaa349a21ac183038a498a197c05b125503e60e284af01f213a43b3864680b7016c42981c9088e079421a8487103a0cbc3f8897309ee220437489610dbe03140ed86f5022a3be2374c4a70ef90cbe1ee83e10a4212bc0d390f1280623443c489610c4644042aa832f0901121e21a805b10a6072434d844703ca004c010801b06da25844b984870fe203a4088918f019a03ec6898c170de9121e3748d3509ee2554440851f090d10d602d885303921a6c22381e512d614644b984350dd2121c4408205077e357c2fb46e9895e12ac3f88d3512a9121e2b08787022a304c48787d70d0a2e5c3f8443592e625ac25e88530026009440e817902b6457c4c386f522021a9408a873f0f1243c425784ab0912121c3f88955086a4d1c440443587ba0f7c10392871dd23bac31a84348dbf0f741f0855508f51ade1d490948ceb0efc6d24673877e0f4a2fbc021003617da338c3bf1b1117de1df81110f2d1606126830f1fc515fe101818b22a915ae2968d18888f016c4a043a781c6511a1b6c5551aa50d3e311946e865f03144df410f87821ada078c3c121ce065ca17405b83ca004c2bf80210036016c0788119021e19e4257832f10220d3c15781110efa21bc1b683a724860f0404e8df8874f15ec00d825f074d0db603a836d0a5624ca1d3c5f30232004c00d912927710db61ee83df00e201d49e38932869f20440f284af21e21e4c371889b00e603ec9d5432f83ca03c408c805b0026008400d834f013a0cbc409836d0ffe01dc08880fb074d0db61b680f10232016c009801b069e0274223810e865f016c078810f069e0db419781190026006c04e84478af6111c12f8d40888f19e42c08025077a0e0c19683cf069a47fa197c6790232004c00d809d03ca00842b581110af6006c12d8581004a22c419780fb1bfe37dc6fe836b0262224a1b6c0f10232016c009801b069e027408781e5095e19e42bf80210af6140434a836d088e0abc088825b0ad638bc71c82ff1c0915ae03a80731139111e08786790a0248721b6c1e5095e17cc40981190026006c04e857b0ffe01dc12d80d703dd0d3e92e810e834f072487880cb25b5043e0f280f100b6208425781a710ad03c602d81e501e2208442b810f034f43c468b878911e6440488b83dd02a6056c3f4896e821f12ac5a0895681e303c402d81e500260094010801b069e0da408787f7088e213c0d38083030a13dc47488252842342a0d3c0f1021e016c3fb81e5069e111c601877d1049043e02d80f106d2160401281a7021e0cb42b5410f81e2079402d834f06d2069c1de8c030392004c01281790042006c08b8b41079e0ea437485f706da0edc43e810f10e50db62bf8021055e0db443e815b05423c0a1b6d3cf24be0db22fbc57f00420abc3fd83e7876e04041508ebe86d3004c012848b21ee05da0d3c1c903ca016c078834f034e206427b88090cf2156c41687fb0a56061c1da937b1025069e02d80f103ca0d3c0d3815b09ee19e42ad882d25da14ac08a89510f0e4b120d3c05b01e207941a783e7002600940bc85210b020cbc0e481a71dc2081c0ec86f5022a17dc33892ec834f016c07881e5069e004c01281790a4219cc88b890b030a1bd437c81150dde4bb40d383bf040e0da4772467380b603c40f2834f07ce004c01281790a4219cc46c83b3030a231c43183bf040e3b92339c0250b020cbc0e48671802615cc5c4865106c61a3c1b083a90be609122fbc8d924ce218a27bc3bf10b90f9e02d80f107ce0cc40128581065a004c0bb848b0ad615fc010857b0036202440c87f70636058c157825f1e0a3bfc1748efa87cf03c419880250b020cb402d801302ee122c2b58d0f07ce13da2b5c6790b0215cc1de85f7070513de012858106620cb400980210036020c26fc38d06363c2a245c6790ab60f7429384df0a7e))) (q (q (ReplayFast.packedGroup 6 0xb040a4803f12c604ec0138a451a6e159c053841701ba03d490183eb1b3503d60ad815513122f9457080f510621ae20a4c91f02910e5e25f828f174e056c55a43538102340402c8d49007200a40038d77097e362c13b835326060f1c6cd83670b3608b43898735072d0d4e02c8d8b04ee352401c80291b3e50cc239871285e301646a480391b1609dc0148d9f28661c340038d7701023404030821f044a08542a384c1097e13144468ba706a6247c6d082c10dee0b8c6f1803f12c6269c013809f1a6e2ad40538be502ae0bc45d243538a0a13e43498ba885e303d435c408180b2352401480071aee087c26184c1097e141c27c807104fa06840de8a2d14ba02046d3943509921c546cd86d305e216fc2d08d8b009616141a98d1d024e0afc0008a3f082e18746fd43539b1608946d082c105c628fa025c4bf0096512c20b832b9b3a04b400042f18a0a13e43498a5e810300a402c8d49034209f401c80071aee247c6d093830e2a1d2c36982f11a3a0cac69b8055010201ea195cda1043e130426280670162009c0258d9b113a3672178c91f1b42089406282c502930b8c0f14059805212fc0bd819d098a05f40208d0104fa013c6cd859b0486347401a822d0e2a1b4c6c58127033e0002014c331067e0d041998d491b4e363c0148d9f04fe090c68e84c50d9201646cd81491a01090e023940a8293247c6d080291b3e107c16288e48053167c9f340078496001c19887e90655001e13284bf00521c5436980070b3616542cc858f1b3636846d38d9f08024c0c68e8d01006a015c1fd807f00f6105c0d0839f1a9102060908d8a800f001c68e80290102366c01e87150da60bc4132824b044a052468080571a02366c1218d8b052634046cd850309f2367421b841d025a26aa121c11900fe067e20e8d9c8293362c1798d37105a07cc6aa4007805202046cd803d0e2a1c34379871905e2099410a8007033d016625f84c500820d4c0be40079b2635541ec874b079607346a480070486085c6d340078496141428383851b1e001c0a486c300b2392469b4243898613141a6832c842f43742308d9c839b12fc262804112a9067e01480811b3600f438a86d30e1a1bcc38c82f10762099425d84bf1a02015c1fd894b00f601fc6a4819d0a46067c20c8d9302f60d641a58da71b1e0dac1218d99042e07342db86cd0e761a6c1d143fb824e362a040c0811a3a00d41328d9d07f601140278d011a92015c094894a87f7367468e87170ef21c543698547097e14ec3a88d9f0b6a174420b921b07f51d4625f93032896340420b805711b1020638b87790e2a1b4c13284bf0096255c6cf93032896340420b802f00ae02043a8819d129a35224abc5b50b9d00a60148265097e166c2ca8d9b1b42100468e9317057e362a014d431005200bc01c8d011a92255c6aa432b86620ccc1958d8e85e3365c1788d8a92c700fc26084c501624d7a4abc4bf098a25560d98178929b12fc262936e9297099c017833f03423414a1849398aaa11fa499d0531d1e0af480d492392460afc16182b51f5d248e4918e8305663a32491c2b7058239ea48fc5a527cd246e00d80210219242e28d914e8e031c0492349038a1e1ab424d46e7883a1b9a47fcfc31b2a3bcc1a08f2491ef194c59048e994024ff2472c4650dd12366094807e82cf059ca0b48d1883e0faa466c2072165232e0188fc6919312d4a0146e9807a1ba23cbc3bf0f2d230601e9234917f063ca4548bb8a3a521a458c68524f122762c9944890eb19e44f74847857e4fc23f4c4c50fd10fb62cd83ec905b04d4996482b88a227d23f2c3e10fc9204e2a38c0c88ab0b6c69140c181821152307c0c10c1d1ec62aa87b0901334cc02d47fb8622101a3f4c5071bb51f9e07193728fcb4eb402d46dd86aa01340bb43ed807a0fb2035cdf504be01ac36e47e3851e1c3a3efc67b0b7e49ea370c56d0af219ec2f086e10cd90b4615392d905520054168857704bd1f6e0e592470f9f0edc8e347cd838a4d423c6c03f244d1e0e150830f1ead1d9e530815b15cd1d5e97d82e703c51d460d080808bb7176ca4946e98b364a5c115460d8096100423a92bb246517ee16082c31cd915bea4785fb0ade3cba2fdc26d04d622fa259cab51742269c2598ba287eb15541fa456f84ee3d2226dc4db0ade427414282831c6115be26d8e291fda0a1c80144db89b615bc136826f1c9d15be26d8e3b04ea411a26dc26b04e609c472244d789b6135c79e826b04e63eea26dc56f09b609dc13f8ff48adf3e747cd82851f49135e1318269153d0c1e2ca931085f3107c2c693970e410b4616883071ea63d3417c8f44860f0c1c17882f51f2d0c1e7b883071ef50b4675683bf07761d443af940f01760abc2be82d106620ca426b82cb07a9135e26b82f51e5e3d1c1998f4889af3d047c183331f150b462ae83bf07763ab40fa87510ebe02ec157860d0bf615f42b7940f25d242e437483a905a24fcc19484d705ea3e2c3ab8f8289af35447a48f511cde3cbc2a982771b6211947a786a51eaa135c336475f8ebe3d4c1778f428ebf0bd41748f668ea33ab47a28f7b06023d5ca078d5d1e8a3dec1808f571d5a02ec157857d06523dac3a88f6d0eaf0dac61b47519ede4fcc7b6874f86663cca374cf4b1ede0bd47ca46478a1e51ca2bdc52f040a48122b9c17d004e) (ReplayFast.packedGroup 6 0x152429f92c12276005c0a583f1245d152e32085a108f1148e28786b48a0f003c04f45038412063c8aa44c1a1d601aa25dc2af05bd120623985f30ff911ce34e8b26887b167c34a443ba26e4ada21bc4c702f63c940b1928c8833445c0d1945688031a7429f913923f219021a1c551032e0804342834287f7063c1fcd2ef07050fae2948e6087b3194c64843c78392460c1c08a66873f009400983dd02ee349a1cbd0d50b5a4fd21c9c52f06a72c9c8dc434387124c648fe42df85be49ac0f1432d8e7a1e4a195c2e11b1a078a178c5a90b4a23fa13ac19721f909a6184830104873b14a119022845b1e6439d42299c7a09d482842278a5e2e6210bc31b20b1085634d81c926a60e8a0e6c00d2675067e282850707050526122800d035903d611084c3098218148c040d38b86030e12d80a7802a426a040c37900a9016617281e280ab170c12f404f89861304922404b85161c3a01cc1f3041900a61e58e48800f15243d14001897e00046b28d93000e00a468487cb26060b5c16c835706aa0d246cd8d1d1b42369c6c88d491b1e165c3a04029800235946c9804f1b4e00a46cd80391a3a367c2c68d9100aa012c1aa83491a92363c2648781042d01560008d651b26013c6cf8d911b160a1427c85050d2600e468e80291b36151c29d85a91b421204161846517a608cc610404b800235946c98007009e369c6c884f90a0a1a4c01c8d1d0052366c02185470a76092416c8da10902012c2328d8f066e316a027c4c3097e141427c85ad06ae1a543354039807200046b280070086364c16b92571b4e00a46cd84bf0a0a13e41218d491b221a4c264834318c900e60008d65000e010c6c982d724ae369c6cf80291b3616341988355069235246c7803b0c86034c36040298002359400380431b26362c10e84bf0a0a141c27c90cd0b5e367401c82d712c617bc12292571a6e0d2414580970d2604940144039897e00046b290cd000e36742d7931f0086364c6c585470a0a141c29d84f91a3a11fc09582d92262091492b83490516025c34980299b22363c1c28d7706d6275a003cd911a02364c0008d650a0e13e40278d49037a06840148d9f00b200e468e804905ae001c02a925714ae0d0c6d34039805200046b284f9097e140c01c8d8b1a02049c02c80291b3e00046b28d93009e35240d084f90a0e06f414185031b3610ec465841f08ca295c6d08343123e369a02cc0291a0200046b28d93009e35240d084f90a0e06f425f85030a0a0d5c6d38693152e13246cd8039887a4332014cd01000235946c9804f1a92068427c8507037a362c141821d0a8e130c26084bf0a76168c0148d1d00720a342df8a390b0a01641ab8da70992366c98f90bd0c3a11fa02ccd1d1b2600046b285470a762e4486a82d91b3612046d08465146d013e25f84c5009a0d540be40399aee015c0158d8b024e0a0c0d0807b0d9e00e40258d8f066a1d32025c4c3098a0cb201ccd8b0506364c0008d6506620d243a68d8e805300046b285a31a02362c1418d9300920b5c8be824921ae0a3419883491a9235dc6c781a10e9a0dac3988392800f140c27c843c800b163c13485b50ba100066c88d931aaa362c13b8029000e35dc25f8001000a01840e6803f0276352401c804b05620b040768da108ae10046ce8d9b0b3608b438a874b07d2105c20d809f051e367a025c1cd1a9200e40038d7704ee00a425f82270e2e1de4025804f1b3e0a3c98186f71b360b743748da108be3672027c2770ba9012e0e68d49007200a413b82270e261cd40038d7700c200fc09d8417013a06741cc40058002362c13b8029044a340402780051b3e0a74025805588423672025c02f005209dc11387150da6001c6bb82290096368c98c8d36809f00bc25f82b1058236842008d9b1b3a166c20e822d0e2a1d2c36983e90096115c69b813701d90016680802f04ee00a40038d77043e130426282270e2a1b4c002804b1a6e019c0588027008e35240d0832a80970154090807e800b340425f841700963524023944b0009012e680802f005209dc11387150da606840258005833e366a000cd8b04ee016401480071aee12fc68e8035057e089c38687150de643143698081014e34040938001082e067c6cd85a128960fe402784571a9203540d0800300f500060939401000201fc69b81a1000a35241ac834b1b4e363ca1b8367216d029e2df8d8b1a3a0afc10f82250986130414786f70d760b8a040cd1d006a00a46c58277057e089c38987350732367c6c5827700b2089425f84c50a06141427c819d0102340414e81a11a920d640bc8693009e366c21d841f179d020668e80071aee087c2a58547098212fc2628061014e03d46cd8045004e030c09c80810fd503d668e8277057e2304069c41b1b39029e0e68d490b1e00d40148277057e089c38b87790e2a431402c80071aee056c3d68d370272029c0228d9b0992369c1a680d319f2368a069c5050a0e48641c181f31bd1029e01a802904ee0afc1138715218a001c6bb8061043e13042628027014e034c040c12b1b39016601480071aee12fc28284f900b235240408d0106a6362c13b839701ea1a4c632815b15c903d602c8d4900720d4c6aa8d8b04ee00a411280071aee020468083971b3e50cc38a874b0e1a163c178819d00c2087c10a8547098212fc262891f1b42)) (q (ReplayFast.packedGroup 6 0x1a141de86e504ea0e0c1e790db07a6052c1d7820b02ee1b746f181cc8b43138405281af125624a429081590d3a1e7c0c2838d0dda19548808b6503be0efc42e92e12566078a2afc52117720e442d98b65077e09d4638879f030a217437789df0f1650ac5158cab26963292270c435035e029434e86790a4e157c0ce815906d213840ce8527270e1a540088019033a17cc2f88895014219ac48c455f8a7e19e429381fb0d3a1a7c2d0855f0ba2355c90f82eb17c2202459382230bd6225447a824d0716061c1dc88b7118d174633c85270d3a202c40684e08b431a741df941b101a513440591388abf1a7443588690726288223cc55114ee19c45b24435814a06bc23c84350abe32d221ac1af014a11e40ac855f0b422d8c0c19223118e1bd41d88115289a10d43188cae8b43249449380a5035e0efc35c8347289a1fac63786310f3e32bc2cbc6ef095e2e3a2afc1590a9a1a6429f86531af62b349df88cf0eea1dc437f87c303be1a9c062861308c611fc5af834718d911e634c854d0a7e11e432981630a32133c90091bf0eea1dc40e286ff0f86077c35380c50c26118c23f8b5f1956506c53844798d3a32d44938925072629d2052cc430cf2236c34e88dd164e49ec52981af08f231040ad80a5169a0efc35c944d138e18c461f8131095e2e742749200814b19e446d869d11ba2c9c93d8a530abe02945ce91ff0dc2100a2afc1c502b6237446d869d227218c461f8435252a4ef461e40a5a89a4e441d880a5185d11e633c88db0d3a23742af41fb8b42197434641af83f606bc507883b10721a741c98afe835f165c34e85510ba206bc19485d30ce21b3436486790a5e11e441a921f0926209a366c83722462092364caf322462aba2f1c7bd167106be2cb83bd035e0f4a2e8cae503f6282c419882f08f106be34e85d3035e20bc419839315ca06be2f185d30b2e448c0d78af3077a1a142e98597031e0e0c84f801d002e178c89181af0a7e1a741fd83eb0ae208242a88671132a23dc08685d08c0f379c12d41af8d3a14fc29a8d570b3e19b40d786c90c0e17ac41a46c98a7e165c29a869d1aae167c33681af077a1aac41a8ad28bc715442cb85d30ce21a74411882507262aba2e9c1fb0ba628140fd8a0b142a178c506831b0d3a0ca42cb83bf289a1fd43fb8b27227218b41d9905b20c20e2c1d78a070c8708cca0f45e3868e165a2e9c59703f6282c50a86790fea1fdc34e9123141a0ef49c881930b862c9c201868e8b2f2c2c0fd8a11108620fc23cc69d072511ce33c869d0ab60ca49c9859715a50d0e1d5869f0aa2083410983c1032e0d0c100909f026e508c007941d28d107ee2e981fb0bc60eac421883f0cf2067434e854d0a7e177c58184730d2a1a3c293865102f62c2433693bf05e216ac2588479160911ce2e981fb108620fc2394217871a085a30eca9d22462ada2e9c61d03f6178c3218ae9159a2bf429385d28d8312ac9d845d3907620e42e946438c3a20ec41c81fb0bc619e434e854d077a4e44527924f03262be457e85c30ca6451c9df843d095613f492d8afa8c3b07ec2f186790d3a18741de93910326170c3218347077a51c49c886790d3a156c4128b27225618c42cb868f15522aac556865109564efa321c1cb077a51c433c819d0d320edc77c87030e72175c1d08d7b06321b244ee8643228d18762f181fb0d3a0ca4360861d06360e341df83b320b51b261b4884e8c3b07ec1df944d0d3a0ca42f18835106e187435c86310ca6057c4c58aef095e4802360c6c11af61db408a87731df22a8a360c6c90cf2067434e86c106d2157a30ecaf1106e149c30e46c99046448c41a46c1955a448c57845e395b207ec34e86c115420edc2f146c183f62b6c41788330bbe19e40ce869d0aa20efca2691390c621ae41a3864315c22624100813124324edc6a08ab48d731a741a38329077e513489c869f0aa2081c46681fd250e0f44a11916d075e037c99c45e3839620cc41791a70e061ce4593945925662b1a2e9c6790d3a138221bc15f161107ee58581fb15c909d61de827483f71a74429885103f60e341c88af315861a141de819304aa0f3c6f386c3075d0d1e9c88631077a1a142a885d3032e470421b820083f707ec1de86850aa20d1c2e9819704024e4431891c1086f358c84f434783f62bfc21b869d0a7e2abc1a381531cc2149458993910c62497c58e4347876e434a0fdcaff086e148434e85510a7e2bcc0c29123155e0efc2f186510d7207ec28083468d73448c55781850a42081c4ca8a2b162614941a3ce6102a61bc41a345e38a42067429f85e3040e26545158b130a4a13747308b1702a62acca1545e38aa214fc0fd929b0a024b0221bc69d0ae210dc1948ae515e6409c47b838d20bd10de57283bd0d0a15c40ce817b0d3a1a7c360885310a22c8447b86b9072210dc0c98ac3075e09542f186c38d761902360c3bd0d0a15c40ce817b0d3a064c0ce8531077a1a142a4855b15fe2c8447b815f1e5a0edc9c88aaf0c62065c4d846b9964223dc69d466b87222ffa21ec43d1731190e280843d22d1187689c865d22d9181e34e944d1aae21d430345d1876e306a121d06320720bbc17d82428b6f4dc431c85a18b42167c89d45998c4218e2116c3b5045a43ba2cbc5510a7e149c87986950b721e820d7c3dd1ad206bc69343f18ada) (q (ReplayFast.packedGroup 6 0xca42b88251068607242718c9107b2261a1a1ca69152e0c6c0b186531e2509462b8945b144e05647f58f12849f0944476424383f60ef4a3881fb272218b440483bd0d0a1a741218199049e07ec9c8869d22720ef41e78de7075e1884320424f84b6064a121c1fb077a1a1434e83f90d3a1a140fd939110120d0c89c82430c5a10042a4853f0ab6379c215859f09c9090e0fd93910c5a18c440483430486093c1ba8389029e14c21bac1fb077a1a140a781af014a1a7429f839b02f615c41ba8393876e4faa1baca97076e0dd2127c34303f60ef4342814f014a06bc34e853f0726093c1cdc52507f23982127ca5f049e31921c9c34303f64e44318814f072602921c4c3bd0d0a15242ad89fb136210541c48017213d0e4e52f8c6124be3152121c24316a10d0e0fd93910d3a44e431683bd0d0a2774593909f03261a3c00b85a51592096a13ac15907221b52121c0a5035e07ec1de93910c6248f40a78a2716fa07242a68d1708f212ac2538b8116e20d3c5bb414f83f6090c34283bd031e4ddc404814e848706bc05281c90d3209d40fd839306361a7419483430736154433883b307421cdc3de873b0dfa0fac34f83ed0d5618e41218613075e1a9c16c865122f609421f6c1af014a072434c827503f60e4c18d869d06520d0c1cd85510ce20ecc1d0873d07d621fc440869f20c237141d78537056211b489c86310b0e18845be906b088a110c352861720de1e942b88e1b0b5643042638fc507da419a236c599256d0fae43f88810636072434c8de716660e2c1b9c3b3049a0dca1cdc5510ce21a7433c8d570a5e487c4048b27072f124c42c439386861544338869d10ca219c1c98b588687072434e86990a7e08b423c8809068632441f5815324461bd408a854d249203cc080933f28490d0e34c822d0d3a0ca429f86790a6a355c90f9129072e2c9c47e83670fba08241108679243e14bc44f83430d561d7c7b6874f1ed50d9e3808b8a868751346af86270c621f7407c890484eb07ec2a88671014a06bc13a802510c627fc1a14275835e02940fd85510ce209d4476814f16a20d0e13a81c90d3a153434c853f186a0ed460981870e06231c880873902a626fc1f580c518ca12f4685875908b6316c23f862328b22fba0a7c1fb0a92156c34283bd031e4e444ff86e507a622fc87f862d0c62005c0a7860704b60f3c9a183af136208cc0da829c84eb1544338869d0a9a14fc33c85351aae44a44048651164e17ac43088e311ae0edc28f81871e2e086445784b709621f64473862301c611fa134c1c921f6491a0fdc34304ea07ec33c81af014a072434e869f0a7e09a49e6839b11f611e463c81cd0b0a14bc3964269868609d40fd852f0cf20eac052869d0d3e15242ad836706360ca4236818b08e61aac83184c104d23fe2239c18b0d3a0d9c194831b0aa25134830820124323fe41b7905888db02941a181fb04ea448c34e867910da21bc236439784360e5a1cdc55b1a4a0e6a1a1c275068607ea236cb2724f50e6e2398ad30d5643fa1a1c69d11be23841c941fb88da0e6c61888df11c2295413a83ab035e02940e4869d0d3e14840fd817b1896056c4c3915f1dc6194437c91010686390c3b887890bda311c266932b08363c820fdc39b11be238413a86790d3a1a7c29f81fa873709d40d780a503921a7434f839b1022203c23c848d150213842c2448d873609d433c81af014a072429f8479039a2a0223cc519237d0e6e23682750cf20eac0d780a5039214fc0ac8b9507361be43b88d7b039a05ec63c8ee306860bc4564439b835e02940e48b950df21dc46bd83ab08da05641cd869d0d3e14fc13a84790b0a1234270c5270e5912360bd8c791dc644e43e0820c88f30e7c29091bf12790e6e111822111f24e1c7808ee31e1a0e6c10683c11e3511b6052846d06361a741b38329075606bc7c0820d063637040e4854d0d3205d41d990ef20c21cec35581f30eba418c99f8ec5091a29fa236c69d04ea19e40d780a503921a7c29f8a5511c2237c0c2846d189607ee29381fb0e5a1612236c52111be23840ad915f0df2440437787710f120694266932b083a177c623443582c6056454043fb801a3cea13ac1af014a0fec21a852509fa09d42a68c4d1506330468b84ab24b6333a21ac275035e02941fd81c90d3a154429f855b1cc24b1c0f4815303b21bd437c81150dde3134541879f18f61a1477c8b6b08da1f041a191390c5a18c46f3840307e109d60d780a507f61a7429f83eb0a524bbc13a43fba7a63134669851927ad09d60d780a5075624fc29f869d189a1a6421a82750cce14fc34e83eb0d0a0fec35585b684eb34e40c786850d3a152429f855b227609d487588e90b5e451a21ac329086a4f4c2b89065189a0c6c63d443583920fac0a981d90dea1cdc6268c7b076643ba13ac18f07d64bbc1c240a5814a327405289170d3a24545938679035e30e41d585df24f61a543478c9714da149c328866d02b2326c0bd85ab1e423c7420d93be839b149c0fd40a5835e10d427080a50d3a14fc23c8a77038a0fac0a9816b244627fc37a8c71022a45d2052c4e1086a02940d78929125609d46f381cc84eb148434e8bb90abe0e4419485b3068e2d920e6c4e1086a24ac49485a1039a31c42009390839b06bc052843509c21a74977855f125624a40ce85a118e2) (ReplayFast.packedGroup 6 0x44a42f88646846b002c11a8aca8683514c59c433b92463ef480f82b91d250cde4d8838486670cec19b903f06663efa19bc341066e3ec219dd0491f660cec81b433f8a5619e48e8432f8a0a182438442fda3fe13ac34a42bd8b2600dc1f4425186de0dac81d411181760442127c58f0502423a10bc5270a2907ee2aa91d280cb019472641cd8a32467a0d7c54d0a7e4c120ccc3910b65053e1d983b71695029634e868503264e442e1825b002e066442f40598d7618f2022c05903f601141df814f035e029434e83470652073410b824f103a29a4121831b0766418420c905b075e3f2c19f82331f89093e10b81cd03f601141a38059077e06bc05281c9172a1be43b88d7b02ea148468b8c91121e13dc12189d7119212bc64393071919085e0e681fb008a0d1c02c83bf029e02940d7885d042e093c0a9817b222e44043c48a5f139e148487888c9095e316c9838c60849f072461a8a5f139e14841d988c918b6187c1278c6502b6261c3528f2a849f1a7434f85510a7e398498390ed09fe140471286b50402508c90c93b71c05085e02c81fb008a0efc10b42438d3a1a7c21d42178d3a1a7c84988ef0c5a4ada0e6c69d03f601141a3832900b2053c2ba821d270e199c127405983f601141df814f035e02940e4869d0d3251341a38631065201640e69387042e2e5437a86f922021cdc3b887891af6090c48489050a42345c42584ab120243b447e424382b2088410f831b21de3bec17e8efe842f201c18d8e26839b14fc33c81fb008a0efca26869d0c62016c89c81cd0d722c9c02c862d068e053c0d780a503921a641218217172a1be43b88d7b0fd609d40ba8bae848747fc2d6941e842f072423c8a67073628e202cc1fb008a0efca26863100b6189c33c814f035e02940e4869d0a7e01644028a5b22721ae40e6897714ba12bc07d8d312656032c3c38a3f0ec6188489384ad14ad01660fd8045077e0f3c0a7853f0cf207ec02283bf289a1a74318805b00b244e40e686b9164e0d1c31681af014a07241d7864319a244a434780a30ca2136c4c38ba680b307ec02283bf289a18b41a380a5043e087446b80591116052e2f9941e80b30ecc1c78fce808b053c0d780a50d3a090c022814b101209442938217065e4a3c02c886106a501660e486990a7e0edc9188b8d0e06054c88087390f7e44f40ed83a30ca2031414f86a70c260af402c432f90121a744028352842f052c12885271012090c0a781af014a07241f5814b04a2011434e8243065206bc0528393042e149c404869d10ca0d4a128c0450d3a090c194814f035e02940e4817b04a20cbc0ac8f0d06360e4c1fc432f865e289450f816311410cbe0e4912314ce0f1c8df83b70dea13b4a3d425182960114121814f014a06bc12888090d3a20145938a1d076e297433c81c90d320cbc381811522021ce43c381db07465164062829f147e0b941ec86230d1a2964295946d14ad09460a58809008a06bc05281c90d3a1a6412883b7279e2e348d388eb0e062c9c880873903b60e8ca2c80c5053e159c95882e484a320240e4869d10c20dd45a7414b8486053c05281af029605ec128432f943a304c528414b808a090c0fd814f035e02940e4869d02960cbc1c48397172a1bd408a91dc872f2d641c48329042d0cbe5a88c3503920ed460987030e72515ca2c92e28297053c1cb8a5f072e2d440fd8045029e090c29f832f072e0f3c1d881af014a072434e8699171a469c1f681530e06199c0a584e522021ce41f885250e52188c9659232872f07ec0228243029e02940d78389073e49849f540458486053c05281af072e01141c48393073f05d45ac4389944e448c53440458a7e053c1c48397065e011452f432f804a004c1ee832e808b0e5c121838903f60ebc0d780a50d3a153429f839f09fa13fc2928b5107da199c1db8b8d07e2054c75482d90c4613941fe800b001a004402291390d6a0f2c56582570ade405c25943f183921a7434c853f171a34440a9870309ca440439c81db0746031414f82e3043a435489c8de70c7d0fb61f68621076e072434c853f171a34440a9870309ca440439c85af03b614241d143ed8ada1a7470d859f283e096426b8ba8873f053c1cb8389075e02940d7869d0d3e1a6429f855b1cc20fec157814b0b6e1aa431883f10ca2386c1f68b50829714fc34e8e61029e4b1c2a4855b0cce44e48a392c1029616ec31f439787120ebc34e82430652053c05281af0d3214fc1cf8527072e0d4c011821d04422014960865110c20fb60e483b71a221c0c88087bf03b61a9c062861305c50e5e0e4839707260faa1cbc6790d3a1a5459385f3072e21921f5c3eb23710e261d7869d04860ca40a781af014a072434c817b04a220241c483ed0802289450f83eb02c60c6c1d990ef1e1e1cdc35585e2880307240ac84df07f32d5c329898687db0e4c0e483eb076e0ac434e868f0cda161c31085ab0b5a18e4355912314ce058c1348f091e523c9c77a827b007a47521f5c69d0d322c9c240880707370e2c18d83728713202434e838907362014593868f07b3201434e866d0ada100a1cdc3b710121a740e486991a224f3c38188eb22021ce459381db0746031414f868f267219b21c4c80903921a744308b4f143a0dd6593868f0ca2261a128c25116a2297c61a8c6506870ed49e742518d3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c2098aca8c1f0ac46c6860f1c66127a21bc6410be606e41038cd6867b088c10e833c886b2b6c52a8c49188e312c0ad848c83ff41047fe81fd85e63b2a0eec435086e28420dcc10b0d6a042c04181b90a2212742a78197063e18c433581fc8373042c2ed81dd063e18c404181f90a9e127428781ff1bbe19aa09fc0830216176c101818b063e07e40ff854f093a04fc0ee83d50a9e127428786311bbe0f1209fc08f037204fc9698dd08d6b051401f8142832b2eb41c68a3280df042c0a080df1bc60654037423d99a208f425046a9a53e112c077408381060eaa26fc4df1d820bfc7f644df85d20bb475940838216176c1038145028600fc0ee831f0c62020a18fc10b093e12842a793e283bb042c01381951b664a7a041c10b040e050c0628145007e489408c84df0316024c0fc81ff0386153c1d8849d09fa06ec0a9808303ba1bd439b8911125a23c418d94568107087c00c8327105e020c18f93f91071137e08582070286051401f8177244a0c9c42a88f1103e24b40ac84df122119ae1ea83c484cf099c71e42b385663f62333c209242904f65ec85b1027903be005801501dd195609d83d48c9f2464258891c8c973abc7da82ed1f55191e81a82fb1d790c8601883208bb70f842ed464385ea3fa2159d02f0566413a30ecf391eba181e1598f6e8bf70f7c1f0849b00b50ade15b81e28b4f0c6c2d345ed98be129c62c42ad8c7a143415681428bc72d5c5a7817516c5177e31e85b90c81176e1ef849d00b5175e008802302f237b22e9ca970efa2e022e8c4b1043116ee2588444866b41047838335207116de0a082390c790ade49982b70b6e0ad474e45b7a0660ade16182b71d1116be00e800f01dd16ae1798fe88b430044011817c8b3f0df41bc864f05d516662978dbb100516460168f648b0f348415fc5870bf63cfc15f8e788b0f3ccc9bf8e728acf042c24f40b3807e1e3405942bb92460aea2afc2a7281e02fc0fc4517896e345a19dc2a119710b165be84ab16e10aee19d82bb058a3e9a15dce7d05763a1a284c5bb0bf1141687585bb09ad13b69ae90a71095138e0d9804102ed13860c789dc8983072c9b08c12896745a44ee44ad80860902246c3e5096235d2245c56d0edd0f361e6842a89030ef445f44458306148410c440198261c0c39c910107620ea488b94570802054c8a5437f86fe170c222447384361f2c347446d8b0619b2222c25904b61a149e840a5814a4662215c679008a1ac21fcc209011e06da1cbc205031627348f4438987120e5a1f8c3b328b10fae39e8774872f2cb454e8b2b034b069450c8b330a5e2cd40e4885b10b2355c1cb9185165211e48e48b30872f216c42c8790834b07240ba818516522ccc59a85210cf243d4598815b22be261c37c91010ca21bbc3b887890d22069426685610a561074597438987122ee41f583b503961a6c0c381e107120fc45ed84bd072e2b0c6098d0b0e06440439c8759178a076c1d1845b018a0a7c5e994590d6e1bda1f8c3b50d36061c0f0839718261c0c08a87bf0f0e2b0c5ef8bc507e219447cc844487e3231c0a981cb0d360fc410c83f917a613748a08bcf09fa12ac8f08bd687f3229c454884b09622f5c6088bce87e3145c273851f227a45043ac8bcf0a7a2f4c6bc844317ad0fae5d8838987122adc4498891038a2ecc33c83eb1736011423c92130d622ebc1d893eb07e228ba1f5cbb31122224c87b88c50f222ebc1d893cf145d0e260f0838907d6225c44a8bbb07f243dc5db88c50f220ec49e78a3087f307145dd8679112a225c5ce804508f2484c3588bb707624fac51883f18a6a21d42c843eb83c20e241f583f107f210ac34d822d175511161da869b038a304c78b87030dee440439c83a9134110ae29783b50d3607140c38c13118e1c0c3858153115a22ac88087390bae26fca2b80c506321cb42158bdd097a342c29b845b17aa10ec328888727921864607443b8d1e45a41b083630bca398c1d48d0688571b1c33094810d1e45a48128e6287f30ed434d81c5030e14d43288c13045a3c5c38186f722021ce43df89bf07461a9c062829f0c260fe41d482e487f319e4447804507f244a49108ba717424dec5d244018d3607141da83a3053e304c38191010f7e26fc35380c50c260b921f8c3f107da1bdc1da869b038a061c609822d118e1c0c0a991010e72175c3df89bf28ae031418c8401145a0ea487b83611472194468586a72792184c23183e308fa28da200d45706321a6c9e78401174e229445183a90e520d841a0823b23b5100624583f98a4e19e48c290f70d2a195c4458b2687e30ed434d8187182608b446387031756054c51e8739279e515c5ee83190a4e19841b083630752176a1f6c3b5038a471c60943899572072c1da83f907d62ae41f683b507e2281c8918d11156a045456290f70f0e19e41ea8ac12252082c55e838928da2afa1f8c827105218741f88ab487db0ed40e583ed07520fe637b83f9140e0fee8e38d1087f30fb4413882907e31e4456243eda2462ad21f5cbad07d62aec5da8187076a231c0a9889b11322f1c33c936d0f2214fc51993cf1786149ca4143eb973e2eb48918bb487b3355c8e48534878f43e4918439796662ea45dc912317610e2631183a701c61f9c17290cd25d224e21bac63d0c8218b4218436f8652501c3259188868f) (ReplayFast.packedGroup 6 0x319c0be911725361bd41d886b78e6e43ba2a5ccf70a9644ac31b82090fd62e0c35ac36719c918de8f385f30a5e1cb4401454b87921a6c6498b83045a304c63387031b4a1ce416881e28a8f32446098b80886f07249a843ed84160f520cacda50855039607281ff032a022a1c0c3c10486439a0cac19519a619f40ca8cd5070244a449e8cbf07da11443f5836716d2065c1e08ddf11890fb61d683ed0bae08341e088c487db0eb40f188b128ed0e06540817b008a312c8738159041a0eac771419587da06541c08685077a47f44b486b10c6218b429f854d0d3a016c91f85470a950e0667b8195832a0ef48fe842b28e218c402d88c4832b44ac672838118ce10dc5c183bb10ba36943f5819503c510de0e48ef9076e0d9c38187eb0e7210dca2c81e287030e0468b86f5096e04543f58ef918062e0a1f6ca971032205c54c833f877a020a18ec04507d903960ff808b01ca334c63c8cd50cf22a040ba8c4b127a0c743f5869b0c6e0b4419f84068c6f1cec3c78b8b225232fa19fc62312760ecca2b8319067e13a68a49276867f24ec32f8659164e44e431c431d82ea312c49e845103c6148418e873b0e6e1e3c88287bd0ac2304c49d8b690d3613a419f8cbf09563334085926489d3194432f86590d4e2c9c89c8636863b0ecc18e44518c460e9c07191270c82433498183f18b6e0b8a168c3b31bd503960ff808b01ca0fc41688cf719222a5c0c287eb03920ecc34d845103c637ac0d1935088a30ea422884a1877e0f3a228c1cd0fd607245c0820b28f24b7c7b743f199222a5c0ba8c6481cb022c0ff82d10fd6072425080e50cf244a422881e30196076c37a91010e6e1e245c583f118fd11466d28d5d068b0efc10540e599261fac0e480e503c6032c0ed86f50e6e0fc2072ca990c460ea489380e5150e028c2288e4a81cb188c89385f3068a039471b43fb82ea319a19ecc1303920fc45a242d185a2072454b8cf7067a13a40f184f71702138c1fd44e98c460e9c071834507520b941ba85b6867b33dc54b84f706790fb69428b4e85a312841688809086e078c27b867922520fb44848a6718fe2d5c8da877d09fa12ac9cf43ed8cf244a40e483ed144a2dbc43d91b50766516427e873b23c21e3c9628b7a886f0ea421b42d199260ecc34d86b5040e357461582d1054237ac0168f570e6e0c3c3de8bdd09d21a9a35ac69b19260ecc1e48b8307a6369426082a10cd1128635a8a5d1866319c1d98679008a1a6c94292210bc6317c3be84c109560a8462984a103c51ad635a8a6719260e4c33c8045250a178a35ac1751532448c33c8045250a28920ffc1ff15f919ae32891888c5f011490941ff83fe326c21eccb5087a2d8ca0d8cb6887b10f464d4619877a14bc929842a887b186465a8927124a14bc33e872d087a48fc65b4619996a31bc1dc8187038a249c492852f0e5a32dc6ab88750cf22b4c2f891472442189c65188c3195d151e30c945089d721ec43e87908947128c02d44e387723242250c623224d12562f89129082713ac34741ff993607fc65a8927124a104c24a8cb6882707c465b41ff8116326c20981ff124a32dc4938cb5093f0efc4624451871e2f7221bc3a70c461f9c89390cc882732dc65a81f1847a07c219ecc6519222c8451a8b8085e31c2428a42998e1244a211ec3bf085507fe65a81ff196e19e4637892515fa2d8c53a8927225246d429084a9194613f425591e1195d07fe0dc8cb503e310ac1d88afd16c629d49f58c4083732a646498b83164628d46334195896e069a09fc4af034d037e06580de8117022c67740df862a3a3a045cca901162dd46638ced01be2a346ab895d12b621d45f683bd190a448c3c88c5881bf022c5ba8cc719da19e434d895d12b6037c62c9123190a0ef49c886b10d3a064c2e19147087a49bc18c810f83960edc94e8ef881bf022c5ba8ced0cf225744ad91b5225213f466c877d095633a431892210a9a126a045cced198e0efc4ae895b01072314215406f8be60bf2023c10b0bb6020c09f81b900de022c02381f1021e065495a80df0c6a0a7206fc10b0282176c9ce849f1ae2114406f82f10c490656110833d032a0a642f9933c821f042c2ed806f0116043c0f8c21d1db64ad40a0410f8116042c2ed81f1043e4ad414e85f3021e31a20f8c295052617cc47692b4808f05dc27180470281065609d82de8117020c09f81b900de081c085855d086e101c310808b257a127c21784a10c7e07c42a3854d09fa143c20984110a12464c348819502160f1495e4195a17e4de2045c4070c42188c08585db0c6218bc31a8195178e19ac10f825b0e1e002c94f8413028205dc123877f0a7a18341bc808b19ae2a14693843507224cd20cac6350c6208f4627866b032a07fa335c4d709b6010c9504437810604fc0dc806f040e042c2ed82b125aa19ac318862f054e49ac09d86a9086d19ae085939d093e18fc22890e48c1f010c9dd443785624b540d694690c6a096c6a38bab113228cc55d8bb5004e056415080471e0101be0dc80830c8201bc31e8437021605042f7862b1a7e183c0f145ef8092504a21bc13b0f961d5a037c6410372081c041806f02761f2c97d82e7080d01be041806f043a08840878d8d05c2234a037c10b028219042f485db086e0a3403785ee821f042c0874437821610dc087c6310942)) (q (ReplayFast.packedGroup 6 0x35b2173c44302021da427991f0847f08bc17191e306c50696310814d8bd21902072c02519a5022e18182c68107098c7ec4025804a020c57e808b08a2009404584ad0105022e0128b2080b3025420540278be608bca0f4025804a10f404140258392020c0d2820501ca022c11f82e7067a443c2bd8153008200943f580cd096a42ac28f8c9319ca0f5435c85f106b21a3a012c083221e15ec020852f0e5a03942ab8205031615748aa8087004e05f418e940b004600940a69153082a104c28a85e50cee0cbc02c4027840a443c2bd8041010e062c896946b004d0cf604181a5047e33da19bc16f07f10b9e04181a5047e15741dd947119ee0ae66928396847f506c33883bf0aa21acc318805b12d21fb20d2c1a5124e249404180e5011632d465b867915a644a4313863119460dc465741a581ca022c11f87eb057203344df86f5022a2e0c67b82e703490ae611f87eb01ca022c0668083137e44043c48b8b05722e045b785f11aad0ae607288d5011508fe0418209047e1a6c5c18cf70c6e324c11682b918cd08fe04188090fae08fc43d8b57170214bc9ea8791113e0e245a7836f27f108fe34d8083041220243eb80e5011608fc29793d50cf221d41e9872d071244a41d88337067a061c11682b90432147c629433da7aa14bc4848c7f15a61e44313863106de0dc43694337894e12c44a78cdf228e488211fc0830fae0394045896922e63244671863b0a3e12a211ec2091ab907c620686328373002ca3f41a59706304c649417f872205fa041c0e50116020c57e8a13109a213c11f8b23067e2bc419b8aad22461df457184b115a22c42041c23f010629d42908927124a03940458cb7067e19e40f88c6f093e44a45b181b91945020e11f81a51032205c54c833f0106299c1d9869b144a130489182a1080229720d2c23f034a0cf41a0823d07f6324a19ec52101ca022c2dd833d21e21e24880854703c6124c6ae433d867a022a2ddc0e5011619d40f1854722021e2487884b110122b444a7849e8927081c46487ea837312c425441a5847e03940d283410bc606e433c842b008a0ec49f58445244217b21a0c0e50116174c633912b1a2e12c467241a581ca022c24981a519262e0c1da8445067b12c45688ce4834b124c072808b0cf244a419e81e3075206542eb83b1101216ec33c91290d360d045b784b121e24ec43c38789034a1cdc1178b4886831a6c33c91291826111438184b1094e1efc66f8631068116ee5ab85bb18fd0cf615885470dea440408a87370f120cf487884b118fd124e072808b09262e0c8958ce5096243c42228789076244046d2854703c5124e33e80e501160ef424994710d62078c34c854722021bfc3c487c721e212c430a86a70ca246142958951067d1ad60d18dea8ba70114916454783924d7211fc1cd01ca022c65a896919ee2a5c59088c903921fac31d90f10f0e1e2408a910103b64d7406281e3047e345c632423f92d633dc4b48cb50ba6151c1df88cd0486003411f933a8c7725ac25884a719c6304467945d3a72213dc31885d3094e33ca30cc631063d104e209927a81cb115c072454b8be618fa275c4fd1b85138e15084c08487090c9c241ffa7da484a072c08b03fe03840724493877a0652072cb090926039459084ad88762c8a249cb2101ca11465918af1109a213c29a8d5727aa1e44a038d1b15824fe457140e5909a213c0728b23067e2c82072caf101ca2c8419bc84d109e2c8c041c3bf01050396509884d109e2ab48918c1316462b8c08a8b21236a1e1c27e852b21e2478458884ab1635038622880e501c2335419b8cd288a307fc070845101c90d4e311818b074e038c101835288a331e40e48cd519a64f5449e893b17861e4434d839b18950cde342818f0ab614bc2f58d2523ce2b4c8c29129236a179431893e727260cda1bac00d055d0d4e8aa8353028e050c98182390c75038607281ff01c2022a1a9d0cd05c5009e4b7896d004d0c7610483af07a90b9e89586b48483188c1d393030c8103862a5831d01c2062c102913312d2143c8f0805b0fd9038618e854b01c22e0412083bd0fae36943f581e3019651e2120cb810392151c38191010e7209043f5843703c6188c1d484e30d362682120c2091aba078c91181db02a6031433383f90286503ca4b81670c3e0912070c54b008a48b418e854b170201140e485470e06440491181db02a6031407087eb086e078c311835309fe144c2878c15037a478417383cb04821aca173c3cf05ce1ab43e5863886a7488435782418c4e03e4a1240e18cce08241a980e301c234840f183af048218721a9c143028e0d4c0f1940f095a059a1a9c62306ea0e9a18ec54b28360c7421d835309d510ee29785eb1a7218621a9c5350cb219e489483530fd610ec1b38c7e8877304c3819101086e10060f184011b490d4e29a86510a5e2024228835303c63c5c484431d8a96506c33c93d510ea14d42978045085619b49099221077a1924313838908761fac36980f9063a124c5ab46d39916124c62f443b900211441d742b998261c0c39c9101076a07241ea8d5d03c6130491181db074210dc15c82b502a60c643f58f330cce0d5c21d454b8a9633da367c1e30abe164615085908a97152c102910f0af618dc0a980410d36324c35c81c91aba078c0ec86cd83460b4235cc69b02a6) (ReplayFast.packedGroup 6 0x233610e88090c5a17948a38b270c520adc44b85ef1a3e4e248e2832519a20f0c6f181070b5522be44880c188fa155c06047fd8cae43ca19fcb0d0c7a18a419f40c181821ff242dc8bd0c7a2334314833f043a18f4318805b115e22dc45e83cf07aa397466883bf04160e246ab879121aa17bc3e5847d10c6216a466c99706262b12457c8bd115d0d169ea83449187479c10548bd959222de45e88b7161622b431e8b250c5213dc1e783d51cba1ab41048cd111820adc11c82af002a00740cd8641101218a42ad821d10de4ea40a084330986470a460c891117f04dc2d548bd916e2b0c1898994916f2c2c456863d116e0adc45e8b2505cb18ec119c8090c5a18c42ad860b043a13dc1e783d51cba1ab43558209055e4ba496c8015003a02fc11782330336105419385672712130c2b882e50aa5218e43d8862917b18f445688b7056e08e432082910242265245bcb0b115a18f444888bd07aa04dc45b48bd915a2c2c592863d0c6222441e783d5138622de320828d0b5522be55d8313131d22b631e88a98656182c19f48a785360f3c5c383d484f709ec131826f1fb509ee7cf827b20152296804845f200d228e81782e920112286370868e8ff71fec4f443e599860f9466a489d9da20bcc8034897843a221c99b47778aba1dda449c887081922461668e328f6b161426187b4911f1cd48f3879c911b0c444f347f7826e1fda241c8b10905222e318805b0c5a18a42ad8567228a451c26189c091033e441378f4a8097170c02545ab8b563af41748eb48b570bb42d5487d9c020bb471a487b825a049c74c486f8b72168c2fc41658472182c97481648fd720a472a81251c011e7614a85c3283d1cd63f5829c8733279c1898bc4872b1e7439a826106620d441cc8395207206841b58e3d05163fba34fc0431a511726231904e84ab1a7c8a392b704aa0f0a04dc4fd09fe1724925405f80be026c0d883d48dab3a1436a900c90cf0bec80782f31db1216e42d82831ffa359c13689ac90c737c409580d6824304846f8811d1c010b962688514856f0b9415b41218242049c734485f813e028c29787b4850f0a1c136900a909f213c42dce2b10ab09ac725484f84da21361418ffc908f37746e984c91a95210e71a82e91c5520ee41d8e57050641d241dc287050a392a323c64705de0bb476c4837a0a209fc820483584d63f3213ccad504f2098c715483182763dba002c59b007a0fa49cd800485f70bd417d8eb480ff422c7ee812d005e01fc20b841d0066421a416c45f209920a609681211da5209e09b8f4a904b04dc1ea42c19f3e3fbc160900c903b1a9482b4819a0aa0c2c82547478e8e0fa240bc03b07d116be2d787668dd3117c374481380624b343a7480d85422822402c0a700a9200e08089908ffb399415747f7805a3e4a3fac41d19811fae01f8a448fd3056c77147e785620eba385c1710e151f1e87d87ba8f87038c0fd47b992361bc432047ad81c6050a3d5c9e900e62f1a228c15302b64ecc0124231801608c422847a38d3632e23ccc50f22290ae61dd94710aba0ae23c6c421209d1e1638781408f0308cc2f142378a5208dc8ac477f9c7a413c20e904c8ef3016c08585da8ea338f408d8ec283a3074410040ed8ea202c49368292816f03b42aa80b68d27031414f86928edf4d6c0a243f18c46090407183f08ed301d403b8a3c8ecf17ec6b8476381b6431a2c6c58d11a11d761a59124849f00bc12742bd88ca0af23a8c1350f191d3e018889c8e9b163c4234741804a2c220b8c52902e11cf62a188128acf18b4314863100b6161218fc6310ace153418f82070f091ce62bc89d4894b02ec5c941d5894a075235ec8bd288a04845a14681a1da0d6426e450f8a1e1a048d74305860a1af2398c0fb16f91ca65c58ca48e2f1cec3c78b8a8e17113ca3746c78ca23c5a343c5590d0e4e32227c44f21da0fbc0b5808c8d7b110c35e44a39eba0ba47a5423b8c4208ea1efc3df07c2128a32ec6790cba198432b8679008a48e2349c2e506ae0b8a308c3ef0f7114f6297866102e6291c36381b7182a1a4a226c611089a14f4600913c8cbb149c32e93c28d7b129459e4095812a17c435e870a87eb198438b417182e20fd238bd1690e2d08ee11d82e28e33221c8ff47178cc21c5a349d0250d251c5e52381730d8e398c812868e808f114c02347158962320a303c4b12761146e7ae8f390c0e078a0d1cdeb0346151a212c51b094a1092389d229008d1c360e281c916c908de11b91bc8e170254a394701812646f237bc7091b851bc633d86770d751bb625b8d308dbb12dc65346d588ca401a369c01504bd1ae63588384831b063404381be8d63145487594548d33058c3b34675a226308a338cc1118a918ee2fa8640885f18c421745ed8ea618c48d084228bd712d40668d308bc715b42f4941e8baf080c90a45bb880a12943d544ad856a076a24fc2ab001a0912088c05d02210f0634283c118310b4e16991f289273b0c8a1901a88a30244565407d9c9641dc838907300fa3b2a21ec1f50639104e17085ef05c9062600b8189245d1036170933705c9102e10791e48803156c2f58d250f210fee1e1824287f310a452b43978c462b221b8c17904471a3c2ec85e5164e451c8e2417984460044011821d02f20d8a1a0c0a10add0cfe97c832a867b4bac7ff431d8aae))) (q (q (ReplayFast.packedGroup 6 0x29c01d805f03fa1f2c2d18043201a046411e82b71d0a18f4804860b08c600dc2f8816901520f5410488d082d311f41ee88eb082502a665d85ad0956331201bce85201a402423185df056e342415885a302d210c42fc84a5200e105c75a8037057a02a40da423d82763d2a0fec7571f3e04ec7f040a780be02367f7884d1c55017e138803b11ee017c137826b20ea3f3468487cb008609cc15b81fd0be2023411e80a1014e18f2046c7cb1a1241dc04686a520f5023645b86590cc24c0c1208d67011907f615b81fd02d109ce16681350b55017e47b811920a63ed4820827320a2168c68487cb0562017c1ea823d027204ec76182b71d1e177c31e904f0152182c23182770be2234213bc4310bf2413420b8037057a06d686180d480bf414c45b805f103a1f2c68486590cc209044188e8f0b9202366658937164d017e4188168807709dc04683511c56010c6c28d831fde40347fe8285201600ec2f8885f0d120daa01dc277011a0d447158ffd1fde0a14805803b079e360c6c285a30086017c1ea81b50c7a10cc21685150d5a0c4c50141b5814606d4284403ba01a00ec77e821b06d71a94808403b9a120ac42d1900d02d20b347f485df0bfe10c42fc9007114a105c2c9803a86a302344268fee811b09dc046835104e20dac137826b00860f546e48dcb20ea1f2c2f880a310be0fd40d98689004a4c0c78a907b099241c21b5cdad1b5e09c402183d5208209cc82887cb0be2028c42f83f503661a2401293031bb10d46046827704e20fa41a8826b056e07f625281fc86a33a3c46990530b4634243e582b10662177c82784310bf2118c82684170b260af43a1874b0de61e9c30b85690d4a415c10d83511e0e410481c836b0a890fa6046827104ee0fa4137826b20ea347c16682e9205100ee01d87470c2d0fa646990531a3e0b3480d85ff0562168c02183d50bbe413c21885f9209a105c2c9845f0c2e1e9486082ff07d23b0c01d923b03663c1a046c277116e02341388817103209bc135907500861f2c2f880a3013e14bc00d805d1d2a46d4765811d13d1206615b8271116e234c6d68daf0086168c2f8809f10be006c02e867d0cf21c24761860b078a206240bc08d04ee09c440b826f04d641d468f85f1059a37342d5481791a6347c2f882cd1b9a27aa046c271011a05a62ef864108620cfc23e8cc8811b09dc13885df0c7a1904218886f1a3e105c15882cd011a09ac839902920ee41c42ff859308be3e1430b821303661e9478a90c1102d02363208d1f059a0ac420b85ef008622dc829904f209a406c2c9845f0bfe185c3d290c105fe0fa4761803b016248ec7838169011a20244a448359c7a413c747812913cd09c6138826d10a909c671e8271208109de41a8fef1f3e09dc7fe483591ee20d47da48f784ca098c820426784f2099c7da48eb8a4e14ac86647af8a7e34322a0c5410f5d23a62ad804324ba217a0f8c52b28e644840f846d38b8a1b4c15348e78d2a14ac05148e58eee397a2dad0b528f90a0614085b491c7279c470c4b7095e32f2178c5e50a5e0bc246bc281210a16d62108e528503106c20e8e5684ff39a475a8ed511be3aba127c5b5049d09f613e8fdb1c420a247e6427d850209f413f8e56850341d41408e4a867f0cfc84588d71d39237e2da858f0b9e4a9498548dda7da1aba46dd3ed0d652366396825e849f163c1408d61049d085e25f821691af118484345ad99ae332c2f285f107fa0cfe9a0846308be3a5a172ca03096e336a060d0091c56401c452841d19b9012e32080c1067e18f445688db158a0b94828904104e60a247f7804b1c790b9646d88ad11ae0b9419f90530c7a16e42f888d9079e16b41ea48d9a09e414c74782b708c6182c58c8633105b07ec23e45ad8b72215c0248d1f105a18ac46c80e30b5a2c6246dcac905c923664cb89c31d8603ec58f48d7961a0304320488f841a3dba060c2e50c7a18b431488b70c62016c33c833f1b5a414c6d785e50be22c9c8a388a9111e0adc3fe90cd0181223e316863100b617cc314882d912e20723a8c88f24861e722d6c5e50be2413c1fe882c864f1d4474742e5915a0b94585833f20a622dc31e8b250c62016c56183270dca33442d648d3a0a209cc82045ad9fde093457942e58c7a2c944568b0b067e22dc4698e8f056e0b9411c8ec311ae1902193c5ad103902fe318805b0c5a18a48a386e5055e4ba496c801d017e08bc1938553271215542b848d78c62016c31485e91bce45148279285023e200e401898291a718c4448864100b617a4146824307aa27ac09b89c2919b048c761440d9d3e0bcc77e4375a2e20dd420648bd942e01d458a41b1836a06c428a48b7843a0884195485b9f263e3422f8f8e909f17bc46645b78b6e0ada209c21d0ded0cfe320885b0826202431e862d067e22dc33c8629115a087440088bd0bca17c4372914719a24a141c488d1056e17bc68f884f02763572468c891055e16dc36ac015001a0282209c64110b60cfc45e8ac5061e078c36a82b70826357409d813710fa0a0c81482ed1d951b5645b85f10c7a16e445e8ac5115a182c44880c30c661b540fdd0d103f6433236ac47d1632359c13586d4919b1f2c0a0433f917a216c45b863d161a0cfc32088af843a202431686310cf218a42ad85e50be22c9c1219147098623343fe90cd115d) (ReplayFast.packedGroup 6 0xdc14983d501ba04dc31e8eb505da22447f440dd80fe0f3c1ea804900663fbc06e8fe905da3ad405880e903e600cc7f788b7006e40243f2812d14064ab44e1407f806e01fc07693a30ead03b6320807f007e00cc8068fef006e098414885e90bea3e7c160859503c603b408c80e323aa0ff401e900681db00cc01b807f05220cac05a85f5007e22dc074894119ae4ab4471900880ff00dc14d80331c5640347f7803704c201fc3ab8e85024e0b0c01585f51ffa078c18b822f0e421c7c36886d9017e035435280031992404403d847d21b2068477e40bf88ae1194868900680ff00dc0198e2b1fde0a4c03f9009025a209c4f3407f80663fbc75a82ed1fd202d416682a6806701fc3ab8037274601fc2db803700fe1d5c9d180371a8200cc320405782420c9a019c03300fe1d5c01b83cf07aa17d402b89c3105a01fc3ab80370bea0a4486880bf10c60cfc4fb40bf8bea1d5c86882911c7a3a3c82686e7209d015e01b803300fe1d5c2d18291056e22dc02b80ed0242280c2ad886705e634f405f40ed916e1d5c2d18291056e36bc6d68e3d1d1e3b0c08d8a03017e0c2482a4057806e17d403f8757052209848688057024203b418b872121820bcc76b8e011da21d3c76940ed85e63b5c1618e6880af38f47478ec300ae046c076407f806e08a49d1803700fe17cc14a4229806e350403fc07f0367190401b8291115901fe01b829b045200cc1ea807f01c6036c09b863d09ea07f2076d053209e41343bf881280ff06cc03f80dd816a0b34936407f806600dc0d983cf07aa012411485e90bba17d422b80ed01ba090413983dd289618f403f84bf116e36bc829901b05fe3b0c03481f31386082c31585290b0a2394322881c84e70ac401983cf07aa18f4135807f83fa270c3188a03025a01fa135d053209e413480d85930e9e17fc87040ed806e03b40fe4229806606cc6bf83d5045204dc0fe423d8a3e1742114c1b31afe012407480b103f9035e6f386ae80ff0ba4817403380661d5c01b93a300fe00cc2db407f8c8200dc0198757052217cc031c83510c6279a019c641006e08a431d823d01c600cc86882cd05620464130829100c604dc7b783170e421c7c860876100fe3e4c174902d0e9e40ba03fce591c6a394c06b85ff0b26117c30b4063847a09ac019c641045208f407182b1006e18ec08c826100660a1409a8273062e1c8438890c10da2018c02b807f060e3f643a78fd6850b08a411e80e3006e18ec01985f305620a1409d885b19910a1631d80330232098413983170e421c44368806300ae01fc183827785e63aba031c0631c4109ce8298fb51c7a413c826841d0dd108f611e81e304521fdc0fe423d9c6618f2114c641116e00dc2f985f50452012411e82cd04e602c4074894119ae4ab4471902f05d2413a139c037009208f4135c2cd03f909061208e3c847b03b407380b503f908a601b85f50be622dc19580b503664a444a08cd7255a238c827932705e63b4a0fbc8cd209d06ce149803682d3144c93d4065883e52741bb40638456394a01bc64102d2019401b88b70bb2179431e81b300c619e440486e5228e4a141c4406380ca05a401b863d036617642f881f7100208a402180a100ba018c0b281fc845319543ab41f780ca05a401b863d036617942ec85f1116e028ca20852f07aa08143f2932903ee1f2c37b860b03fb16ac4f541f7814614bc45b8757065600fc3058539013e1c243da41b38bca17c445b889b04d62ef44d480a3096e2f1c8458dd51f1e1a9433c85670f2223a40d9908d0c9207dc5cf40c181820f420b4c169006e2f1406083ce83f7010c8b84169806e2f7a032c0650c8103061de827280cb08f401b863d00ca40247158fef025a07f42f8828504d6168c45b83d5040e08a401b823d0c7a01948048e2b201a3fbc09681fd0be20a1413583d51ffa20042d185b9147a0af40d082b71dfa182c0268633282607ec0b480c0847b00dc0328e2b1fde18f4804812d03fa2f144d983d5118216da0fecfef201a0b040fe8f9e8453202413b4065806e08f431e806504d60f5445482290b6e0af668f8137059a16aa114c06504d6179445b90531c7a22a4400904107aa081c11487ff147a09de3728388845306841148f0684d717c45de8bc70c622f04255904f115e22a2032c8b704d622a413b85e5079e019443187d5136a1b94139c3bf0711019613583cf07aa22dc45482771a3e17bc16680ab00ca20241df8791041501962f889b50fd60ba4058806903e6270c032800104e509de2f88e3d209e0a147b78277079d0a164d589b5095618c44d74277a09e36b46d785f10252048c7478ec3016201a40f989c300ca09ce883820b0fca0bc2135c5e50be222dc44d89a9177a12dc7c78bc7209e39541078bed03e620a211ec26b0b6e09ac11e88ad006e347c1668bc5117e0f52135c23d115a00dc139826b047a22b401b8d1f059a0ba44d9812d205d09ae11e88ad006e09ac139c863136509ae68f82cd04830ba471a423d847a22b42db80371a3e0b345e283d5026e27aa11ece3d20a622b401b863d209e2f141e783d5047a3a3c09489b2847b21bc68f82cd13d602c40f98065041642c4114c21b103907f601791b0836b402c1428ffc815309bc135907480bf1a24345805e814f23dc7da405fa386217a01dc22904de09b472b40378c82)) (q (ReplayFast.packedGroup 6 0x108484140bb8006008405d8125859e07f205dc003004216a410e801d0bb6180c66b870903fa0aac24f800d243e46cc8ff90f51ae633545868a8502b602ea010c003003a18d414a80208177103478340b58a4e195c34640a1824a39a2041c13b0c39008600e80030c6a07dc5e3401d8452000c85c80030452181400e82a9059e08841ef80b5000608a4302801d00420884154862107be4b3c157800d002a4514357869d077e0b3c8679391010607dc1c4408387be514c9d480830282050c10480a08107027c0e3805713650086114800300420b3c2d4801d0c0a088485c81ad07be003412280830c7d00861148003217200840018229003a088430283df016b0a54041c59d01ad00860018021003a08a485c83df04420b5431181b3178a07dc0e382bd204a020ca1d8461199100860018229003a181411081ad004202d405d8149036206cc5e241b18042001c2ad81f7038e16748a281430d5e1a748a393a90b7a06c436a414987be078c0018229003a088486781490367514c31f4149978a279c18a82bd023f3b0c08f904e823b047404741259d1e049474c411b824a3aaa07ac01524e5023e0fb8fef1f6a237c828401d803a18fa019c021023650f200ec229003a000ca1f82cf0c0a433c0948033059a280a019c2cf0b3a17cc0a4401d803a0a4c114800300660ac416a8623204a023c13085f30bea129404380f50232219c01acfb505223b0c826803504561b6c7e940f59406029c06fc12b023a3b4a053c29105ca413a047c01d011e20041148221000618142fd859d0526007404780df0bb21614384822907aa0f3c3fe8207076200940538a3d056e2b1206fc22917be029e25281b305f6029a047c293000600cc311902504520b5400e84a5010e023c4da8ac5019a2f52047c08328761184053812b13f1021e7478e8505e639a2019c00323e608a200eccd70526000c11486050442176407a82c30e66020c019801d05aa188c8128ccb2876118415e401d80061ccc30282210b3a17ec38485d901ea17c42f990cf01be023c04381ad003a02ec3b38143082a06c206fc6d5035900ce2f88cc30b3a17ec38485f310be00fc01986230962332a019c5fb03c62c3406f8032857b3a3c74282631cfd07760ee84348527071c14980030b3a08a430282210be617642fd87090b0a0b0c16082d5025226d44008147040e02345628a3d0ffa00940bd82bc858308a414981c70006181416090cf059b4c4c0a042c18452000c2f982c113690b0e2f98bc685270a4c1664129858604a4827887b1ca904a6094812b1c790b360e38bde85873a3c43d8df08583181486782ab0176015a04ed27b13320272138c26120a2410478383950ba908a61388228857b056c77e8f2305ea3c1a046cd41079e0ec404690f5147a2b1401282b7a79e2cd2142c0430b52087412293150de21a5201dc03b050a3fba148d04d08c2413a144c29b08a90a1601d8284850f0ad471a404980920b6c9134285850e38aa138c271201e0ba481a427185de190a046c27101190a0e0658b24836b2f7c054c283015206d2141c8d31fdd09e6431827884f7035c31f42799c7a3a3c094904e84e7126c4818411249509ae31f80030a3617ec30d893f01ad099e788829681af451406b41b983e606e498642418b4a513a053c0a71fdd08a67f7901b06024152041d04f010640220fbc27b1fde4bc482841c784ce09e47f741b3a01e3f7c132907880fb04dc03e412d8da6237206ccbcb07a9030e06993910b8102fe323849280fb019c0f9930c809720ec8289041051238f2018c8371f69000e001863d00620adc3ab90e901a500c631e8003006243a44544031800602fc31e803111524c642ed85c30096087c1ea83cf0c8204ec104820719a20df41bd83790b46347c2f7812f1cba224415880d901c602ac00b806d015a074c09680c305d618cc987854d0b3e4d5410d8893004a4c7c5ef81b30506524403e41b39bae09aa061c57d0c12030c93e8556825b34f46d682ed0001030e437872525e60d72018c0c30c8100ae018802b1d2d049e76180f71709030e45680030c7a170c14680c3056e22b4001828d1a3e17bc055863d017e0f541e78cd106460ef41dd837d06f60de410581271cc6086c8c4412790de2f7c501852d062636b435c40bf817e1902076cfb51c7a41340768d02824338f4761904d0642414208dc70924f503b6826841f20a102fe001863d017e0a3445440bf8c7a000c05f80d3056d02fe001863d2632170c10f80bf0c5220240978d1b0e1e034c005806d01e20caca0985a3228e159c8e284c3112e21bc2b5820d111e05141cc40bf8c7a02fc05a909a817f02fc001863d26320cac68f85ef1a3603b40718cd70be249f44dc8ccb07ca2562076c0030c7a170c387931919ae2f1c4f485f10fd6330c03b8e3c81bb1fac0fb8e3c817f179466b40ad90fa38f203fd1e711cd01ee8f387df04bd00de0058e748067279ca2989e88007190400185f3006d000e019900d1fde00dc130807f01ba0adc3ab8e850586000c805858900f6129475a89850e421c7c3cd87610baa173c20b80bf0ac501ee019803701ba0a6c001d00d1fde3a1416187571b02012c13082911c563ff409383170e421c7c36886d90006459480440038056035400181c7015a1a8c03d853703421bfc0ec40dd836600cc715807f1fde) (q (ReplayFast.packedGroup 6 0x1400e800d0c6226bc00192d90c464c740da4033800600740068005101218c410e85a9048600cc11c80699386046a02ec21d101216a41218631022607d41df85670986180c8a2862d228e18d42ad862313ce02d418e4033800616a400e8603025607f4167849e801b000c05d809d003a003403480a9000600cc05d8005003a202431a800d00ba0a1409c8043823a2f12006c0a9017600cc0028003003a18d402182df03ee03040d68015001a2f1498a91b88183000c00e80a9008618d40fb8033000a18c431193210369010e05d8033000616a40218125048902a605d8bc9000600740a18033000a18d405480e6817700cc002801d0c62000c31a803b0176115486781b9026e0304043851b0c464c82060c0bb037204dc002801d000600cc31a803b018106e600180eb0175039e1038e5d071102ee001801d0c6a00ec0198005101218b431886030282051c034821d0b5245148a3824303e634b412380bb178a221c111936c817748fc1c4409d826a03aa019c003003a00cc86780e7026a07f2019c01d017600cc034c23905bd00ce05d8033000a000c00e88090c5a180c10e85a9228a451c2b384c30256025c0498091027201a40dc850d23661c6404e8103256a1ddc19293550a6106e6001801d0b5218d431182cf0aca071c6648087036206e414841c7803a000c31a85a90c46001410e856709862024121862d228e180c8a2855b237247fc05a8501179a0e1421e936c837311847c6412b80060074073c635053502ee001801d0c6a0a5400e80030c06039c0928002806700740018635017604ac14b813b026a00ca095c655051102ee001801d0c6a02ec001801d0c6a0a54001801d0282025c31a8603000a18b4095823303f906d68278ed305e64022095c8091a8247fc14a8a1b0176024444393db03f9047e09a932682373d2c7b782e91eb9037e1088f8f02363dba04ec4a3111d021e451904e807f08340a14035806a3a3a017c2950d2a49ec021852b23e900868448e55083e420a002c01d000618d40028021005e00fc1ea829514360f3c347822f0dc2021c05d82070bb61bc435d82fd0c9214041c283c8810f000c31a82951a82010c1e78a1b07aa021c02e81f30f720272043c003024a0a5201fc02f0006001400e8635007e021c05dc3d502720a6a053cfdb04564212050ce7f04563a5a043c003003a0084002802f007e021c3118a0301420b3c1ea83cf014e0a4409588a2814f07cc50181291d1e082c04c877b014d0286001801d017600ba043c6230c6a0b6c133403f805e098400180210c460ac401f808f1406021c0a080970ef6049401a8317113a1c84388822b04ee3e7a047c0a101be047a01fc02f0006008400e863505b60a52019ceab1ede0bcc7a5402f800600843108005003a18d401980f3005e023c01f8801036a28f40e38d5d028e08e40dc41c7840e2b1459a87bb038a1c0c88081d902b2056c5d58bf5004906d601d81b50272357201fc08f00060074010802f257e188c019873d0c42001431a8603007e06d44da8129094a06e630782de836b07dc01d8043048d04764408f6e811f000c00e8635036900be019800300420ac400e863508aa0b540fb808f023204d408e884303720ba47cf802f201506e67d59031005f163c01791d4823b3fbc7da9051049e38f2047c0030042188c019800507aa06e41e7403f9b4a0f5434789c303e6196498487e50b0900ce0018021024a000c01082b1003a18d40fb81c704fe00cc043808f062e1c8417987111f3e1d34805403383ee09fc08e80a080430014001801d0c06078c01083d5007e00cc09c82a9021908a6828904f04e2106c826410d810e27ac15a8fe905e63af2019c003003a180c01985a9007e00140108043048a46cc1e783d5043a078c114805d03e604344e187e5017a4c2438c8a0306220a0c74742298006007430180e7855207f2067ca030622049a01fc0050006007401985a90042010c12286350caa071c05888a68067000c00e8635052a000c00e81e3007e49ac28685db044218d40fb8021000a180c5ef803310022b14067861f0e120aac89486d4819f07dc0f18bd501a2021a019c01d000618d40fb8bdf03c600fc935850d0442008430189b5019e187c01981ac819f07dc0f18bd5019e021a01fc03f0006007405dc635052900fe001801d0c0618d401081f70176187c0f18bdf007e04ec867861c807f00fc70e803301cd02ee31282950b4a1a3c5ef40218006007431a829b0041023681882b51d350086001801d0c0600842d48635000a0a2413c821d00764b541228bdf136a0f3c19b80130e1205040a381f301190086001801d0c6a00ec0f18297004249ac094850d028226d2010c01d000618d414b803b03c6008423a84390176071e00180eba19e07f205dc50d25ee0acc1408bd08043000c00e86030c4a18d414b803b04822f7a002c003003a18d405d80050c42188c66b89491996071c02e8021043a0b6c16782850de244a434a85650a4e06c41f2900705d240b2002c0bb0006007431a86030a1a08a4002821d0b52010c8d9824519ae25248ff86f71ae61984297852b19aa47d409c8b0d0fd22a12002c1e305be4bdc15980b1026a00fc07587fb08ae11d47f78fb5209a106c00242919d0a0ba47444229800600740e3c63500760a6c5e341b185223a3a0a4ce53210a) (ReplayFast.packedGroup 6 0xbe0bd802f066a00c422b862303c6023401ac035056a37c40328e96806b38d4032902c8063180c312831d0562070c18b91870e42285c860815f1c1639ac7908f1f0e923c7200dc3cf094a0f5403e82de802b1a3c29386612336228412f400d83620192003c015001a001400d870f0b62170c2e38031006a335c05f800727ca50f42b59440806b001400a801b0e1e1714030812f0b62003403f4031800a005400d870f0b86018409785b1001a000c9c8803517be280c05f8313007e00c201ac70f0b8a0184097807b11cd006e00a8005051e18fc00a800505160a3c00680030f3a006c01b89e719ae023c31880f1219e037c04c88e1006a413a01bc01b0006001400a828f05161e740068e5d07aa22e450180cf024e023c0f190cf0c46082c04c8035096a0b9201ad02f05da3b4a00dc003000a0054147828b0c0600343ce91e724861d4407a84ba802b0374001800d003600dc01a8015000a00ec4f34035806a280a01dc0c3017d00de00d8005043e0f7c001800d002a06cc06e89b5017e181401f827d0e0e04ba00dc015001a001410f80030b86334412d801b006e18d401e80dd1366279c13e85a90dc900de00280150b86096c0368cd1001a000c31a91e701ba51cc01b806913c6034c07880ad007610841088f8e806f397402140158006005486780bf00060054006800500a600f406e89e70c6a397414e805505b600da029c0050b86000c3018015001a087c31a85db0e323b6c3a84015801a0014001805700a602044f38a03272202fc00a812d059e0a72040c053000617cc05f829d059e47ca029c057001a001410f80030c06170c02989e70c6a176c38c8069012e078c241926b0b5244c431284570101025e02b800d00a6279c03486790006176c31a80050b86180c10f86bb016a0a74001800d0c46176c4f38005043e0b3c98f804b007625643e489e280d3000c2ed8635000a170c301800d03e2330c03487fb1c7a1e3482840699986001410f80030c461bc435d8ccb016a0f946e7814880a7015c0068005043e000c0298a030c62016c03481e3090649ac2d482430dca0ec4043c3bf0107275c4d189df0d36138a040c0ad00760984032895880d318c402d86350b86180c02b8261043e0ac431086bb1376090c8a286e5098601ac40293d9007602b49c48571098e134c090895900560be418b4053800a000c02b8261001a087c1208635053a42d42ed85b505fa23ac09080531cba18c4402803b015a256420f832100ca27b42538ed280a7180c850849d0896189415882cf062e1c843cd803b015a256420f85d4807700ec82840158b7e0a3412f82df002a4c6a01ac03500ad012e12082988087012c4da403d81ba280a00ec9f1096227da006c00d007a00d4001400d8bb6000c006803d08aa001410f85c30c6a3344387825b04fa00745ef8bc50dca188430f80ee803b000c31a800d000a170c387814519a2479c00e80f11cba083200ec003007a003400285c30e1e18d412d806d0c1a014c22a827d219e0464850801d05621aa201ec03d001a0014021863e80bb0a1c6f840438b7e1e1201fc605059e16a424f403d801a00142e1878480675064664400d800600cc0068035a19e02fa019c00d000a0d7c0a0402f95ce2984467898703922d3200ec64b12b200f402180ec801b000c31a8261000a003401a80330f3a0a7404b8093003a00fc0f18483010600ba01fc0f1000600142ed8119043e0ac431086230486222c3bd83790a6200fc9c484d5219e50e43258959111e010e2cd91d4803b000c31a8033053a024c04b800d0f3a03c400280350b86180c2ed821f0e3247fc20186570086078c241801c8087000c311803f027605ec0ee8ee28067000c002800d006a156c31a85c30c06176c1308119043e16a414580330ace090c8a38141028a08bc2618e330c4a115c23a847712b204840f6887d041a0674465803b9daa0bb481840358ab618d42e1821f09ee0f3c72e86ab283e097c2d4828b0066002c00a80170ace050411781d3098637ca006c0030c6a00142e186030bb6087c850803519ae1c648ff82410e1242d434a927b0066100c3248657093a114c280829d0a9e003495a4035800618d400285c304c2046401d90cf25b20b3c0a082b10c46025c3bd8035062e059439090b50e220284053874d1fb23f5c20d846119b500ee1ea83cf0762082410380050006428431a85c30c06176c10f8613007608942d4828b006605041178719018a078c31286a9164a036c040816d004a2a6c9e7815b03be1bec38d82c905422d9201dc0d905bd00ce1458edb028100be935828b02810076106861c801b05ec0a84005800600740028631001a00bc019803b0c42187c248403b800a0074318802f0066000c006945f219e202403482428067000c075802f801a001400e8631006600bc16f81110006007401782df0c6a07dc0478295013900be019800d000a000c00e88090c6218d4301821d0b52159c8a28243098600ec08989c3077e00bc4748042805f001410e8003003a20242d48243007600343188113077e270c3019145006618d4017805d03c622347b7405d800600740028631001a087440485a9048600ec0198603228a18d40178113077e08e4311805d199212d4043403b8006007409281e325b20432019c003003a18d4094803b00660a5c16f8239013b))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee366843680cf0a84187903d203209947f1405da4aa1f32006c3a903c601ec0068aaf09ee26541888aff05420ea41df805d10a62144121901d07662bcc44483c101e21f041a480670c624abc15d8e870c3e162a03dc00d00f6285203ec3b728b101ee0068aff0057072c3e78ef8801b0ea400681e2803b0f6c36b400d801a007401584f7144d00ae53b83a900561a6c15083b709824d9c534402b8796017453b88090d36206c12182a1076e40740d1830f151e28ec30f814c801b00741d48521101200ac494807b07a60ec41de83bf18e22d942548bf1279e2e3406280d1004a054c0a18cab281e1554006807d02ce12ac1ab92cb048a4ab4658407f861e465203dc92910120ea41e5820700ba090c5b2807f004a01ec6558615011101fe0ad93cf009e0c2c080830305ee40843188cb0805720240e4869b00560f4c1d883bf0102009403f887f1bd6068c39d8b770f1e1bf434090f103b22dc40a984ab00fa2df4225863104e502060e486b522bd00ae34d81c9003a202429083cb040e00ac012897d10fe090c03d8b7709da068c5be83b30c624e445ac402b839212f48af86f50df2440439f87710f1222ec878845912fa2ddc040802b0589022606881c526ba1bd437d81150e364a043dd82f70115021e8f982ac80ff1a6c4be407b8aaa187c1f98663035e4a0c89d401d8752078c03d80d1003a29dc4bf88c903921a6c25a861509ce147c9ae846b15121bd403f8a92803b01ec22b80870fde1fc44ef85210392151c276910113fa1e248788c110039021e06884b528561e24880875b231e14cc9d3407b8752078c03d897f00f6032c5478a7703924d44880878917162a24340938f01c22a4c2578d3080f701ec4fb89df01120ec41de8086811307243f887ef0a42020412189fd0bce27c425585610f12440488b915f02a6009403ec55526b101ee1d4807d011201ec047808d1949023e0d384af096e20246708953089618c4932808104e6503c30f859080f7032c340938f01c2056c0ef86f90df644043b8871b0f124f2c87884af19621a9403d40898796020402d802b0112023625b8b8b00ea1e4c37181328113338409f8ca4810318c429191e080571a042f3802b048501fe02484411af101f6655896112be069c25784b719d6304466d407b85420c44163406da2463202034c9df2246275a032c8cf279e0ee4945406386fe4e4202ed2d911b5015e57f87db1329014e16986408087285c5668dab00862bd2028c6b70ed9013e0e287c680931a6c0e4873e8087285c45e807324862b1201fc44308cd00f61d683a7219a0fc201dc255013500c60e28183006100e61c087c101e20f040d29318806f14740ad899303bd00d663b838f177d00c628e915f02b6264a017c38f18f500ae2ba85830cca05e2010c51d02b6264c88b401b99f631f200ad1231911003665290ed1969001e3e2890a800b1da45e84003800a001c0338003263204bc31f4003800a001c10f8003002a0034145801b21720b7c08f8cd712824ab4788400d802a00140038067043e000c006802b004242e416f930d255e335c4a086310f82097c2b692cf00fa3d747b782ef1f290086015800d000a001c0338021005e4c32010c00d000e0084001402b801a00540038005000600c485c82df016204dc66b802b0c7e1674135402b80ce00ac90c4031a172209416f402f91724cc2006c015000a001c001828d001a0b6c058926d0162019c09b863f07aa486466b802ba91a18c408b400d802a0034031800d000a001c146801507aa0f3c4e1863f0c6204a4501400d800a0a3431f80150056335c002821f000616a44a082430ab604640038037051a0984033860324324f7431885670d564e240a38381022e130c05e80b90aa600bc0f186250062115c864800d007202340ce88cb1d2e0ad4816402f845e15c426884d90e0200e2015c003000a001c14685a9002a019c079821f04960f541e78209040e0ec431f86270c06170c90c93dd077a0df41bd8b25214215640828499092e00ac312802f07ba0f8c0288471226205b4044921b004a073420b803b006a35cc138403b83c600d43288d73099605443b6877503861c7437f84ad061900d61b081530e1a444c266402fa2f211ec29d85551a9900ae2ac84850b520ac4117862300560f7498f87990ac900ae08c826122f2003418b802b098e05ec2b88531108e1452015c2610e421e6c0159085005e420a015c7230ed61c84860803b0056163474d908911ae00d201dce571be239543e4803588c212e200ac005000e019c2f98015051601ec01d852b006a04d439a40358006001400380150516008685c82de802b17cc31f80150be60a7400380030092008200ac5f3053a47fc0018241002a001410f80351db618fc32c85c30ace2524201403b94862362010c0350be60a7400a8007000a486409485b51486278c47588d7004100d62f980350c7d00de1678be6806b17cc14e8005000e019c03d91ff002a48640a38a430a4e2f3401c926e802b17cc002800700ce0f5403d83cf03e60054105403180ba38f2017c8d70ba9003671e9051001a413200ac00707aa00141e7807d03e647fc32885f3053a019c03d80030482098410f8119002a009431f85b5219a2f3428c86030b86486402783bd233642e493484fb005e08bc1ad822903c6189404684570069) (ReplayFast.packedGroup 6 0x2a440490f7004a19e48948519075200bc00380af03c602c44058a0f1442298c5188a6f118a46d4254824d061e0f2c27e84ab096212dc7a2808514e629c44bc8cd108de04f2058c80921ee00941c480b1118a0ec41e580bd279e02ec57440bd96aa02ee1c790ba816321a447a89b7107102be010800d01520ea400381e3015e00341d483890d3602c44068a0d140a02e61da84c08163202487b83a9005e02c446283cb0f0502c63fc81790d8e201a057c00d101243dc01283a9005e0e2405788c507620f2c01d802b15460e3c1508f5a807734ac0ad803a815f05e43288d2b0056208a054c3a9005e43dc33c9285077e13dc2a8944d0c62016c462821d28be38743cb82010cd2140415d86352371022e0f78894806b1a1411191691bbd00860108685000e022c64e912924fa00d457b8a6d176a2d7464d80a9192d022e0108007075a022c5418811101e28cc05c91b500720d5c345820d1e6d022e0108685000e022c894927d006a202405c86510cb2197c057883f154e2c0c8da85670efa12ac25884fd160e19bc58240af815e34ac05890f0817349f41b840b1a6c60382057c7870f12045488091a51df22da2045c3ad161602bc66984bd234a1bd437c910100921dc43c488bb21e20f8c22c8cc9074e022c4f340af928224fc1d680af16d61df40588cc10d0233242538c11199d02c625584b1199e33243188ad6815f250449f83ad00720082054c079006100d601a83c080fb12fc29386b0806b1f0498c80f0805f4b640ff4021804219e4003802f14ca43dc8948a8114f600d45118a11038a061c28c83ad14da0ac434d8c13076a130438188c7043244046df8161095612c425b81db015e180400ec01d01a900d65408519097a29ec5088a6d0d3607241d9803514fa23244bd831f14fe07542218109042a1d94182403594f628cc01e8213014625ec25b80771c2900be0108679000e43dc8948035005e2bac55d928916060e3c3038a2b160a00f44c740358a420eb4158802f160620f44208aeb15761d0403c8185071e28ac4c7831f160e00f458284250352279407f80fd02ba05543d4402f875a00bc64b8c6b176a4ec430384b7193200f44ed402f839201f40178c7918ea056c8af80790cea1be488091ab006a1dc43c488bb17160f8c1d389d2805f06141c783f7005e038203ec1c91786226c5d688990766056c4c3803b8832194418c84e8805f181c65f4021800e156c04b8a8318f62f142038185005e2c2c64e83f701ca12fc01d802100fa330429292eb09ae0b64320407d830a181c9d88a2b095633244f38ccf0c461f0a01dca83161632740178c7b030a14845b5820d18261c0c38291010dde26fc39781ab018a4dac4f34021812e101c5418007178a00bc63d8c9d1616346c1d9824d1afa3d247ff81f304263acc18f84df199e08547f38489059607ba003c0070042003401d83bd0d0a1a3c34a834d24dd00ee01d802080a7072c03e40218152014c05891ff143646e432c865f1012159c01040b180a602a400387b3111102b68d280e080a702a40038097127e2a0c4a084070a4208bc5858c9d03921a6c01c829d16d601c40c183b72502043c88d87030632054c02986410f7e0b7411f40a98be6001c04b893f1506250464e84071bce17d401c825319822dac318877d0956333a01dc5f30019008601d9212800f001c00685f323fe286c32c865f0ace18fa003c007004243dc64d8a6d18d606142f991ff0ca20d5c57b829d02b601c48a64007875a08bc01090f70cf202a4540869b0be647fc894879d0c72194453d86130c461a9c0038a7c815343dc33c91ff0ca2196432f80a9107e1d0434d85670be644a431c8b030c26188c3538007160902a60e489871276159c2a54021812e24fc541894118f6101c5858185045e327401080e5015206941fd40a9812e101c4a0893f0152196c33185670c7a186c13d40218042469403886f922020a743b887890bea22ec3fa932a8153025c5858407193a072434d822f18f6061429083b30bc602a43ce829d052a507c31c80710b8a188c88d86af02a614fc89e84e50a4a1dea054c1c9128224fc2fa8cc101521cec3c790f1171612ac4f3831f199d02a61d083a306320a7c8a493890bba379c2fa80d70d761abc27f844c814f08e417140a1831e12fc29481730d621ae40f2834d06920ce4282840f09ad027684d82e28137080c0c58b3a813344bc885915e811743c45c584af0115025e15880570759023e25784b70117333c9c78cc080af0ea402b81e281070824333809306aa4cc40a24057801a0ea4041885110a62bfc3f68aaf0396015c19b82090fae357c57983b128b21cec88281eb01e604040458b1c81070034041892912561fb45b2808f13be08243eb8d5f18e20ec40c388c702a648540db8bb90b6201fa047c92912561fb45b2870d26a21bd488081150f122e2c652808f18e2061c9208c111961023e296855b137a1a14240818f245a0d2c2a4920b0d61020e00683a9010613dc10487d71abe0ec40468b590d360b4439d86fd137e03149b28389027a01fa046c1c928b21cec37e9105137e4d3c0f340838d360724040808d0106268c5ac86cd26a1020e3ed89d7076a020a046c3bd272222c43188113011a268c39882a106223aea046c7db07ce27f2045c63124ca16bc0a140898f3a18fa040c3bf2821)) (q (ReplayFast.packedGroup 6 0x14640138c7d0036061c60988c704321c0c0a991011b7e025401e89bf08b6332a013c18f005d00360038033006a2c342978949128a45844f4800918fa0eb41d983c50e5a009c12c9163178d00260e48943128e19f496b8cd5097a14642f5927b0b9617cc2f88bc719862e2c25b80770f0e1e243c58d31009244043df8753018e03240ec800d17e6109c0ab85fd0812002201ac0070066335c01a800700662a142908b0d007e27a44648ccb0c46084c02c91ff0f562cfc051912b00ad00fe019800719ae001c0198a85006a00fc02bc007161a015c02cc6510cc234ac66a4057800e31f41d983c5030a2c3405591ff178e0e3c12683f719aa12fc293833c807f001c586927d2256335401e8cc302b6123466540358002078a019c00117c50016048823480030ac41d68007000a00041028209006a000400282b10a5e00a43968033029614bc396820507120ac412c806723e64b6431e403386ae0d5434791691a12398a000c005000e00cc000803f00a62e145928a0300ba3252029c2b1005600b42f985f11a12510486582b102ce06b415f403f800a062c158855f0002001c150803f25a2280a01fc00503160ac42af80010af6443c059835502cd0006019800707a600041e4403987a6001c1e44001800a00cc15880070316157c04180010f062f7a000c2a100021de42ae852f221e4734975835500ce22aa019c005000e18dca028033006b2e143ed8a02806750140028637000e0f4c1d88b25011a2e12016d27b0d1e0d6460a402b8a5e482468a81b6800b0ac400283ac802712ac5f9875521e10016002800700661a6c01681c90056004c01a80390dea445c9ae845112fa2de201cc73712fa0b445ad402b80562e1201ac02d0392004c93e802522be1bd439b869b054251641d283b1063212ca019c007000a285c54d8a291042207c34d82a1076e014c0d184c10e762a4453591050cfa49240798101152a112c9ce849d0c5613aa016c02b1561001615883ad00661a6c0038039005a00145928a0300f63252002c2a10562001c01f83cb000a0d641a6801315ea265c1d983111e12410c80e8251071e06848f992d91fe22b149918e3e800b0ac48ff868f22d217c468d80350146380c02b80730009015e4ec8581136900fe15082b1000e00fc1ab8013132e0c441588f5723e6161a01fd1ff0d1e45a468d855f0d9e18d43af8f56805b1a6c0038207005a2c9464a83b305a2068c39d8cf10f1e1bf487880ad137e1a040628ce7028612ac0858cf4805b001c10382b10d360f4c1d8803f00ae016432883570d4e184c2c3802c80b30ac48ff9169158a157c3c1405785621a6c0038deb0026068c39d91ff22d21bf42af91170f0611445ea403f8562001c3de87371bd6021c3c18ac523fe17cc1ab808880730ac434d800714d6285c54d82d10e761bf421b89bf1302031410380870f06059c51e835723fd00d6a0781d1054d00ce15883ad032e1a6c00383bb28e200cc290885d006a1cec01c803f164a25cc19d81c9034e23241d284af096e33c418c8cf519ce067c93783830d0e179c287403f8776065c33e89dd070e0c641a691ff0d1e1764362820103860a841d24039932e280c0e482a12552277201ac0070f1e1bf401a843717162c948958b14806b001c4cb8a0303924d7493e80ac8067001c1dd8a1703922a6c42e912b24fa2604545802501961bb2017c22723ce19f41ac834d1cc60e143ef87e280530f2c113834d09c100861d48c9e802719443308d2b0049001e0098057000e0fd4012853506ae0d6421d941b0cf20ea428c912910121e440108869107223d448c84a9096e193c9b488b50fc100860178d57087619e490f8d1b2836078c03383888027001c0098401193a2c2c0148b6b0042279c107836704d233040a9843e8043001c0098401193a00a45b583b7012e101c585802102de05cc1aa803500660fc429680590d7d00860038013080232740148b6b076e063c342855b03ca00cc11b8021178900ce660851f1616334c01e8033199200fc11e946d0962333c27985ed0f1500a600380130802025c2038941031e1a146ef80388027001c014852f27aa19e48c483f522520d640428013081620243c888f910da20fc1dc8187126208f401e8934802700440098790810b19e489493d50a5e062c45981bb037a1e4410180190022027a014c097127e250463d8c9d1616101c34d81c900522dac60983b50e061304880829f03b603141e1823b048500a664e8097080e31ec003818b0766023c042809b13ce02845e2824d062600a42d88259037a14a424540a183921a6c9058cc10a3e2e2c46487870f12332439b91010c460e8c34981da8137175c04d408f83921a6c0b98cd30142279c2f58035011e3322050c17319a612f40a982030c3215fc1a98ccf1982332460b9428810b31ec1d9818b010a026c4f38bc5062631ec12680290b62096412b81bd216215b4005852919820ffc66980771c82381c723402998f60ecc7a28ff100523ac407d8ccf085e49946608cc90a3e232204dcc7b178a093410186190afe026c0db8ccf1982334c1a985b1095633242e69014810b062c11785d724160d8c4f38cc10632018e5c5832d28ad00d60a98173222e334c8808d2e804346a4050820e801b1a6c33586a6800f001c010800d1012021401a83bd069a018a042c021001a) (ReplayFast.packedGroup 6 0x14202dc637044e082432893d713350136026803b88560ec40168809039211e450e8861007501360e4802d08f22d4a023c21b03f606da019c02d16a20e7c5134027968e009a016c00b00f5009e296855507de1374016847b24560d3c05b400b80b60814339805b040a002c03f8cb90a5e15ec3968f89004e3114639892f253200cc5dd4027840a023a005c05b040a023c03f818b008e0f4c1d88027192a002c5018077063642bc0439456804f016c102804707a60ec4047807f0a5e443c2bd836f0e5a054c7c491170dea440439b8789004e01345c5809706360e747338f6a812f15ec887820512262444641806f0be211cc79b8bb2804f011c02d910f02a6445c37a8737040a000c01b83d30762023c03f8779004e1a6c8778910808f016c102808f00fe31a447880570a5e15ec0f1872d1f1223cc61b802713a201bc8cb8baa804f443c2bd80410a5e1cb4102818b0aba44b4023857f0f2a35ac013802a811f357404440878e2e339a03bc1c918d232545ef87a3073501361b7857b0a5e1cb47c489d113b21fcc01989b527f22782019c5f3143601ba005c05b197201fc64a807718d208140238779031644b42bf83d5006e021c5ef8093242a509c1b2934902a6002c3ca84f915960094026817d039e00cc12f829b0b9633d467385bb19e1021e0e4869b0735009e2d0817d06a61bc40e785570c8218f42f2802680df14bc03740338aba15b42bb857904921a841a9855724fd002e0058017006501fea04805b80f6017404383bf0856011403f805b245a4a1435986830cfe023c04885210c62025c6388cb10b2e36a204bcd1702ea12bc646409193be05d44eb408f808a48b44e786310c52318484980570262078c3c08ba88113078c02bc0570005021e03f852100b6017403a8003006e021c0468089011e02440128527012a05d4496892f00de2eea04ac913122201bc5d94091959a194c9eb8c72811f05641c8807302fe47ac8ce86970dde009406280cd195a31cc3c585550c4638345c5912723a612bc650408d8a4232e40e48d17119211e413a84b7095e33c40128bdf19ce33d42fa85250c210226290807d2256009432993bf27ae1b72043c05b00fe017403a8a0313c207240ba847913b201f401240758a4231a462289d11192317400180370c46449c62b807517161e248809117137e02b40a980c50aaa111c8e983e323f6318a03fc05d00fe0efc2158a7700fe0174022928509fe0efc2158087000600dc04481e9250a1a0c1df922d0c9a206c5348243063600bc3c08a3a811300940e6865327ad01fe53c8087011a0224535869b011e01fc3c3408f80b626045c58a8b011e1bd403fc73700fe43ba047c1c9222e463c0a990ed152102360448a9b00fb065c1dd855d0a4e19f4521807d070d022653c8087004a072423c408780ba29841df842b14bd016e03d84f700b601ee01a800280b70174601805b010e1484103804700f636a40ba86ef19661e2c878884b000612ac6568037194e188c8938cb880f731cc64781c91a2e000c23c84ab094e00dc0128c8300f63222043ca9b00b6300c02e8a79000600dc00181c90d3629ac1cd8a3d0be60164042d41f01070b64564405b80ba29846348c03040e011c02d8c63000600dc4788c45186e020c01285270e5a00fc62b86c100de2eaa041c18507ee34ac1c7865123fe2eaa023c0830a2206440234083821644b4389401ba5d6096425f801a80ff0ecc53c403f8be200fc361407b87de0e9a03bc001166d019e6688d1b0c710176000800280b31784450402d87c200b202bc0010fcd014e0008e5c807f19dc05a403d85161a7a01cc6770ff900de00083ae806b00041d540338ae605da017c26108d100b60b8844e805713140c4402984121662013c50b065d00861de80a4803719ec39c400d800222e2004c4a705cd001e10486370792357a002c62301c61502000c0070002008464f80070002302c65c8007000200145b38b01038a24b4497800907ea32dc00689e1019634c425784b71966329c415804b224d0036004800d000a082401c400d805218da004c001000e29e400380011972001c002800116ce327c2908007160207140048c73001a009433091ff0d1e2eec2f8838f194e205430384511959002693e912b196e329c46780310ca201e40044005800e000400d8a79000a008464f8c0b040a014c65c401b8002001c00289e10002001c0108c9f181632e458080cb003631cc0c28027004a19848ff868f177617c41c78a2b194d009e065803700e201d41a38ca6803744ac93e8ca7196e121c5c54005800e0004496892f000a29e48e68cb8800b001c0008cb9000e327c010820718161574a028c73000a009425f85270cc247fc5dd92eb00fd00160038c9f040e50146398b0102b600340e1800503f2140428991690d2a19442f991bb177500160818004801b06144c380990ca20e3c004d1ff177500160038c9f040e50140108c0b125a24bc083800923fe00141ac834d236d00266398bbb17b20e3ca064001800e00cc66b800d006a14bc0198001000e101c5b681cb161a009c4f4820f001214f463e801b19aa061c2f588c7199600ac01681530c4647b42f985f10815009e0198007161a00345b68035004e4b5c0b98a4718fa006c04a8ccb030e08f46614027801a001c0198b6d161a072c01a869b19aa))) (q (q (ReplayFast.packedGroup 6 0x28a400389a51192147c24a805a800f00b45a98b5b02ea001c51440298036149c016912b0e5a2dcc28f84b11192345c4d28029145100ee47988f1186e078c1da8187007e08f462b402794d6448c5304015802a3172002c02d00361554031855b00ba01143a280510076009c0028089245a188c4948c4318e228d42248a77022a1c2c3c3872880c7014401d8cb880a300ec013805d000a006c0168063008a484c31380f90aaa156c02287450cf20144910892107b1018e00d85270076009c0e2805d000a04642aa8089188a188c8938003194e2e2c3c491010bee076c53c80c502e2474c01c8cb300ae47640c38c728077009c02e800500361a6c01d80890c46018c1b68069008a48b4038822d121a1c2c1b38c8080e323b43858367003901a600d836d12e21c2c1b38ce680c70174013803b0d36001400d8063008a48b4034822d00db0e4c5344069805a297c0a78b8d06ce054c876801c80c701740028c69011a2a6a01dc02700ba001408c801b097e00b429380030112188c893806302e21cb401c80570076156c21586790a6a4f541e5806b10be011c2b7838880771a6c01d822d06ce320a031c05d000a009c0448623224e006c016805100c60196016811904160f4c1d893eb06ce2a2a031c05d000a0464026c07514c1009e016802716ca00b4013886b10d2017400d8b6707b20142013c05d000a046400d802d009a02240328b8510fe156c022922d004e3fac5ac8b710766018a032c01b0a5215540168623224e016c5c584b70f121e2c8808753137e445c0628153276a474c22383e300ca2dfc43b83d880cb147c20291fb084601c42e581690379016e439887107b22dca026c05d000a00b40448623009a00ce5c285d30065013600d802d00a2449c5b98a290a2e2d4a002c04d00ba001400d8555005a016c2ad8045245a1d1403283d9139e01a44d14065805a1f643e887dd22461f8202dc05d0112188c026801b000a05c4294802d140627444d289e1224e448c01c800313b2015e0c7867d1732290c31b83cb09c2064c72d8e230379013602e8089000a0824018c0e30c460e9c56b87ad26ca43540534005800a0174018804d139e25fc50185d301210136002805d0062006c0168051009a2782028c879008a19e49169221004501364e88393130100c604486230036155407183a715ae1d8c3d791d308fe0fbc3138441006207140268c43197229dc916804f8a42292c638404d809a48b4a12801d0a3e12ac903848e809b2a6c67a8c6919ce12ac68b40319592435404e400580361554016800513461f443e989a50f6243dc0184005803615540168003000200dc0718623074e001456b86df0f5e177c8e9847f07de150c026804f00662d92027cac900460e245148b5b16e61b045bf404da45a2e1444185270f422e62011c62f0c5a19e43d8855b0aaa00c400c8023270e066c8768415042d00c631785270cba4b0c9c4401d80da315200bc0170a0d006e012801b003a00b43868478803b009400d81630662007428c802d0ca61c9c9eb920116ce12bc022867924422d8200dc05d006200740128519009a0114916801b009e310c6178d57095217c425b8c3a809f0074018805d009a006c0168045101248b4012814f2146013c476942506ce19c2027c0451aae19e42f8922106ce314200dc045245a156c0168b51169614bc21593d500060f2c594801b232d013602e8089003a009428c802d188a2d4c63488c918ba188c893803b86ce315a018c03b003a009428c804d00a243c40ad80310246013a026c04d007600945308a5300f6297a028c78b0dde1e248808787022a07140ad81830f76518c0eb403b803a0464012802d009a28745a68b51007601d2026c01d000200b408c83ec803b009400e804d00ba01440e2847918850146028805d004a007402681c500ae11e44e34057808a19e4910842b101248b40128057005614d443a846c80af071402d405180ba009400e804d038a009423c8c44809b00b4434899f10d62d9c02e8b4d008a058c329922d27962d543ba86cb0f3e28845b2802b808a156c33c862f0a5e14d46ab93d5225248843168635005601da00ec05100ba0134012807f008a48b40e48519097a1a6c23c800300ca273c02b83b7186a00dc52f8c13030e02e425482a505462fa43818115118e315488087590f0e0584a3684ab003a076a03fc1c908f231a2028c05d009a0094016945d00a20114916802d16a22d647f581630766515c1f593ca80a300b45c2404d804a1464026805d00a214bc396807f0ab619e4317853510ea355c9ea843b101244a431886350ca200ac9eb808f08da01da047c9c5139210a44e54087a8da42b4485407f80a201740e4802508f200b400389d080a30174026802500a201ee2158045245a18bc31886790392016e23c83b10a324f3c5288a5b22520fe2028c05d009a009402d8051039211e45308343186d016e0e4847913a101468958025009a01740e4851908f2000c34c8a6118ae00dc5c4848d009e194462e80f323fe1a3c42783f0809b009428c802d00ba0134297872d00b601442ad86790c5e14d443a8d5727aa202444f91290c6218d4015836f0cda0e242c1807713364fe44ce40778a5e2004104818d006e011c6f180a70edd0146026802d0a32016c28c802d0d3626945a98b5b02c6194c6af84cf0762) (ReplayFast.packedGroup 6 0x409c572838d20b500460228015000e202400893d50be619e48ff80590416286ca0f92210cba501c1ea82cb05ae044c012803300761af401e801701ee3a9475182e91d41005e5518aa10b4e2812008caaf15e62bfc8918ae4801711240274007808e002c01680070416005c008802d002a2f7a023c011005a00545624039a1e60092016c011000e00b40058011071100b65628ac30712009c2504029804a00e4194401780ba000c1e5801680371a3c26d81fb09ad004600280110036001c4cb800300020f2c5738029002e44ac1058a17014601f40398391004a05ec0af8e08805300fc1028ae7142e0e444cb802d0626410a008c00700360044013c001079610aa008c007002212841054011803614d46ab801110122c9ca2987910afa18d400ec3751a7d006e5928007002a000c00083cb004d005e297818f09c2089c895801680132abc1028a14800f001c00483d3077a00145624009800a006c003800907aa00044cb8b25142e2b9c03983912256473a00dd367000d005602985d2800f001400a80071589005600386730711001e0038015000a2bd200ac007001200144cb8a17071e0132003c007079a0efc00d8009000a28344c58aa300e6005200dc007079a00146ae801c800f00a43398009000a001c5794009801218dc00d8009000a01061c4941b1589006e0048637000a006a01fc049160100be29780470d1e1a443e592088037006c004852f07aa00044cb8ae706de1cb41e98259079237d40c5910f0af60c4c020940b08e6135c02f8332803700242979185283619e444f83d500020114023802f244207bc01f801b095e2bba004c00907a60ef40144009800a00245928081155d00260f08389000a26540048af2809f491c574404d86263db2025c6c915fd007e576877315bd004600f8011043a088495f80e90c460b82024cab115ce448c57a403f9316262489189828077283c5748acd15b100ce4c6897513161dcc4c4402f931a465c574402d80322bd2014c0051649009e59280450c9a1acc3168af315fe409c017401d84c219e431783bf008a4884668801ba32a044c126831310063a82003c995142a001c557401987662c0200ac31301ee3844752943d2651002607b919706262f6475240078a421124375872a800b017400a869b039200240038005005a2ddc5a88019170a01149168b591fd60ecc1cd81c108322ccc39d81530dfa199c8c789a28033017400a8009000e00b40194015805a00240038b648013001c002805d0012006400d80272246005446a89d6802b002400c8007004e448c02e8c95076e001400d80150d3607148b9801d0a3e12c411e856109e21e1c6de8c17022a1104a1293a12491009e002800700ba002400c801b002a071461a83b51826061c381823d220200748c79173139d006e62d9123190d0066004805d000e005400285d319e2006446a8a028033006c104850322b2339c0a9851f096242a488b40158012001c00a8019224601b200cc00900ba001c00a800518d223b461a8c5b11de297c1da8187088a08f4253801d1822509200ac00900ba001c2e98a9b072631a2004c05d038a001c0028009197232ac2e98c710772061c9c5823d0e0632948809173231e277a004c05d038a001c65c8c4314ee174c02740078036001c87b8045245a00b400481c90d36006400a880907b24f5443088650736216200cc007003643dc02285270cf210ac0048695221a02241d892130ab60054404922107b244a431a8019043a088420a82e3042e03140c083c7137d005600d84bf000e43dc022922d0cf210ac29380030d2a44340359185079600b41b491290cba17cc00c8011043a0d041c440098036001c2938005005a0024434886b2395002600d90f708560ec4022922d242619e429384bf038a2024910862d00d6005400483d927aa44a410e9369011500569f58445187a129c61f400994e200245394007800e00b45b38005000e00540138029038a0224656892f125a31cc0c3803b13c2463c88084950f122e2c653403b925a24bc00d85270e5a00fc6af8ca7076208f2014c02d188a2d9c53c8a3518e5009e0008015005a0f5a00ac01b0a4e009c00a818f2256290c31b8b990412005c27083cb0005005e72d90bf002e06f200ac027000e005400d8527148629e462280291775009e93e801a802b00b45b34007839200140018001000e012400a8027231e232437a851f022a304c4898911092a320a013c0070092000c000804b004e006c293872d006e001400a82b1005a00ec89189d912262444104818d1abe241c01f83b10712097464184b1047a060489a81bf08e607ba025c04b00921484003801b0a4e448c2d983910129012e0018037009200040038005002a0134893861b168223c4025404d8306013489187151a2d013661b8c57076a08f2024c0030002006c2938b990072012408c804d225618dc02b83cb001e42fc270404d809204640038003000244ac032804c8093006c293867d0d2a172c5cc8651000e0014028912b0c6e08244fc804913e5014600d85270cfa1a542e58b990ca2000c000912b148601440248c57151600a45e840498d36147c25885610f0e1e243c591010f7e1d4c4df86a708ca117421184ef0091014662e8a9117aa00a62908198800f000c0008005003600b45bc888511062d4c0148b5b02ea)) (q (ReplayFast.packedGroup 4 0x285c290818316022c543db8ef8801700fc003c001001a13dc01083890c5e334400d85cb0cf244a43188005002e001c5058add15c201e400940078002003431784f700420e24668801b0c6a18a40028679002e002c011800f280e001c00e80270031008e1c8838b1419006633c9129000218bc318800509ee202400794070032456c0128f870046197458788488033283c9fc8a0c802f000400682090a5e00bc39680050c6e0964020836f003600242f88001041200c40028809005607bc42484b11089004603382dd02790036002800c801f4014824826304da09bc7ea8e510f964202006cb25000213dc010838915fe0034557902715e61a6c0e58372801b2bcc1c58ae480171944329803880132bd458093f915cd001e55193f915490006002800700120004117800b0be60f544dd829500c2152c02a800d118500260038011001617cc8ff8009032e0eec89582b900fa277485f8bcd001e2912004c00b000e47fca0385f31436002442b8ae715ea2c04037831b142e000c1c685a70796006482d4011800e002c2f980090022290c8f38527004a265c5588ae7142e060c0214011801200fa005cb250013001c00a8009000235746d284a104160d144ca9345155e2c4c92c800a8013005400881e1077e06541e9800915e62bfc1df864d0766) (q (ReplayFast.packedGroup 3 0x2b948ff8ac9092a19743118add004a12c400f400b800a001c00591ff0ca20034007912b1486149c0128b15010e0e5c58c400f801a001c000800b0be60164002803f040e02141ea400d800e002c2f980150c5e1e740418002801700145928001000a13dc00a804a8013000400280070412024c904921f164a001c00082090126482490f94272692199c2ad88090fae01141ea86af0f0208c43ae940b271215c426c84d502d606349c093011ad9001e002800715ce001c5628001001a002c10383d510ba0eec0088007002e285c5808af500121dcc014400b800e2b9c0038017142e2b141c8800d001644ac00380171562) (ReplayFast.packedGroup 1 0x18035006e0174002800b15ce002c0048a0b105e20cc003800109ee00545508ad90efa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33141 : (runProg 6 (evenMask 217) (s33141,get4 s33141 0) p33141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [40] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [18, 27] [40] 0 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h48 h62 h64 h78 h87 h88 h92 h93 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u48 (R u45 Z2332 45) 48) 62)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u48 Z3267 48) 62) 64)
  have u60 := (R u64 (R u62 (R u48 Z3276 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 Z3280 48) 62) 64)
  have good : Claims4 f s33141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4062,(R (R Z7525 u92 92) u104 104),(R u1 Z3 1)⟩,⟨Z776,(R Z4893 u63 63),Z776,Z776⟩,⟨Z1782,(R (R Z5454 u32 32) u93 93),Z1782,Z1782⟩,⟨(R u49 Z2700 49),(R Z6739 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z165,(R Z4244 u60 60),(R Z7761 u92 92),Z165⟩,⟨Z1005,(R Z5015 u32 32),Z1005,Z1005⟩,⟨Z1994,(R Z5677 u60 60),Z1994,Z1994⟩,⟨(R u107 Z3041 107),Z6938,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u23 Z320 23),Z4482,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1161 23),(R (R (R Z5147 u63 63) u78 78) u93 93),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2230 107),Z5978,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3460,(R Z7218 u30 30),Z3460,Z3460⟩⟩,⟨⟨Z512,(R Z4750 u63 63),Z512,Z512⟩,⟨(R Z1408 u92 92),(R Z5300 u60 60),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2518 113),(R Z6365 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3739,(R (R Z7344 u16 16) u30 30),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4120 u63 63),(R Z7575 u88 88),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4926 u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1856,(R Z5485 u60 60),Z1856,Z1856⟩,⟨(R u120 Z2773 120),(R Z6784 u30 30),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z191,Z4288,Z191,Z191⟩,⟨(R u23 Z1044 23),(R Z5060 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R Z2047 u104 104),(R Z5718 u93 93),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7054 u16 16),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z359,(R Z4526 u93 93),Z359,Z359⟩,⟨Z1278,(R (R Z5180 u60 60) u78 78),Z1278,Z1278⟩,⟨(R u48 (R u43 Z2249 43) 48),(R Z6056 u88 88),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨Z3547,(R Z7260 u30 30),Z3547,Z3547⟩⟩,⟨⟨Z579,Z4778,Z579,Z579⟩,⟨(R Z1489 u30 30),Z5343,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2551 113),Z6434,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3800,Z7403,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4151 u32 32) u78 78),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u65 Z63 65)⟩,⟨Z930,Z4954,Z930,Z930⟩,⟨Z1890,(R Z5602 u93 93),Z1890,Z1890⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R Z6822 u88 88),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z4336,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1108,(R Z5082 u78 78),Z1108,Z1108⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5758 u32 32) u60 60),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3324,(R (R Z7108 u88 88) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4580 u32 32) u60 60),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1322,Z5214,Z1322,Z1322⟩,⟨(R u109 Z2317 109),Z6140,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3620,(R Z7304 u16 16),Z3620,Z3620⟩⟩,⟨⟨(R Z617 u92 92),(R Z4810 u60 60),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1617,(R Z5375 u32 32),Z1617,Z1617⟩,⟨(R u113 Z2613 113),(R Z6497 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3875,(R Z7434 u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4202,(R Z7697 u30 30),(R u65 Z117 65)⟩,⟨Z989,(R Z4990 u63 63),Z989,Z989⟩,⟨Z1956,(R Z5635 u60 60),Z1956,Z1956⟩,⟨Z2988,(R Z6870 u104 104),Z2988,Z2988⟩⟩,⟨⟨Z286,(R Z4432 u32 32),Z286,Z286⟩,⟨(R Z1143 u88 88),(R Z5120 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2204,(R Z5799 u60 60),Z2204,Z2204⟩,⟨Z3395,(R Z7177 u16 16),Z3395,Z3395⟩⟩,⟨⟨Z477,(R Z4640 u60 60),Z477,Z477⟩,⟨(R Z1356 u92 92),(R Z5261 u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u48 (R (R (R Z2457 u16 16) u46 46) u47 47) 48),(R (R Z6272 u16 16) u104 104),(R u48 (R (R (R Z2457 u16 16) u46 46) u47 47) 48),(R u48 (R (R (R Z2457 u16 16) u46 46) u47 47) 48)⟩,⟨Z3672,(R (R Z7326 u16 16) u104 104),Z3672,Z3672⟩⟩,⟨⟨Z724,(R (R Z4858 u63 63) u93 93),Z724,Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5431,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2663,(R Z6608 u104 104),Z2663,Z2663⟩,⟨(R Z4006 u93 93),(R Z7459 u30 30),(R Z4006 u93 93),(R Z4006 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4076,(R (R Z7533 u30 30) u104 104),(R u1 Z18 1)⟩,⟨Z820,(R Z4906 u78 78),Z820,Z820⟩,⟨(R u43 Z1793 43),(R (R Z5461 u60 60) u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2719 113),(R Z6754 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z173,Z4256,(R (R Z7782 u30 30) u104 104),Z173⟩,⟨Z1009,(R Z5026 u60 60),Z1009,Z1009⟩,⟨Z2000,(R Z5686 u63 63),Z2000,Z2000⟩,⟨Z3080,(R Z6962 u30 30),Z3080,Z3080⟩⟩,⟨⟨Z333,Z4490,Z333,Z333⟩,⟨(R u23 Z1167 23),(R (R Z5151 u32 32) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2235 107),(R Z5996 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3465,(R Z7230 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u107 Z542 107),(R Z4755 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1412,Z5315,Z1412,Z1412⟩,⟨(R u49 Z2523 49),Z6388,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3759,(R (R Z7357 u16 16) u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R Z4128 u78 78),(R (R Z7588 u30 30) u92 92),Z35⟩,⟨Z905,(R Z4936 u63 63),Z905,Z905⟩,⟨Z1863,(R Z5496 u60 60),Z1863,Z1863⟩,⟨(R u120 Z2815 120),(R Z6796 u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4304 u60 60),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5064 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2053,(R Z5726 u93 93),Z2053,Z2053⟩,⟨Z3248,(R (R Z7058 u16 16) u92 92),Z3248,Z3248⟩⟩,⟨⟨Z366,(R (R Z4542 u60 60) u93 93),Z366,Z366⟩,⟨(R Z1302 u93 93),Z5195,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2272 107),Z6076,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3569,Z7267,Z3569,Z3569⟩⟩,⟨⟨Z589,(R Z4789 u32 32),Z589,Z589⟩,⟨Z1556,(R Z5349 u60 60),Z1556,Z1556⟩,⟨(R u113 Z2555 113),(R Z6452 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3823,Z7412,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4158 u78 78),(R (R Z7650 u88 88) u92 92),(R u65 Z67 65)⟩,⟨Z934,Z4959,Z934,Z934⟩,⟨Z1913,(R Z5609 u32 32),Z1913,Z1913⟩,⟨(R u113 Z2928 113),(R Z6833 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z258,Z4344,Z258,Z258⟩,⟨(R Z1120 u30 30),(R Z5090 u78 78),(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z2175,(R (R Z5765 u32 32) u60 60),Z2175,Z2175⟩,⟨Z3328,Z7125,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4588 u32 32) u63 63),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1338,(R Z5221 u63 63),Z1338,Z1338⟩,⟨(R u109 Z2323 109),Z6182,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3637,(R (R Z7310 u16 16) u92 92),Z3637,Z3637⟩⟩,⟨⟨(R u45 Z628 45),Z4829,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5382,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2626,(R (R Z6534 u30 30) u92 92),Z2626,Z2626⟩,⟨Z3881,Z7440,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4210 u93 93),(R Z7706 u104 104),(R u65 Z127 65)⟩,⟨Z993,(R Z4999 u60 60),Z993,Z993⟩,⟨(R Z1965 u46 46),(R (R Z5651 u60 60) u63 63),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R Z2995 u126 126),(R Z6892 u30 30),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4444,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1149 23),(R (R Z5127 u78 78) u93 93),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u43 Z2212 43),Z5817,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3420,(R Z7184 u16 16),Z3420,Z3420⟩⟩,⟨⟨Z488,(R Z4682 u60 60),Z488,Z488⟩,⟨Z1361,(R Z5271 u32 32),Z1361,Z1361⟩,⟨(R u49 Z2499 49),(R Z6304 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3688,(R Z7330 u16 16),Z3688,Z3688⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z4867 u32 32) u63 63),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1754,Z5435,Z1754,Z1754⟩,⟨(R u120 Z2667 120),(R Z6656 u104 104),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z4024,(R Z7492 u30 30),Z4024,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4084 u32 32),(R Z7537 u30 30),(R u65 Z22 65)⟩,⟨(R Z828 u112 112),(R (R Z4911 u32 32) u78 78),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u107 Z1827 107),(R Z5466 u32 32),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2731,(R (R Z6767 u16 16) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z179,Z4266,Z179,Z179⟩,⟨Z1031,(R Z5035 u63 63),Z1031,Z1031⟩,⟨(R Z2018 u47 47),(R Z5695 u60 60),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6974 u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4510 u63 63),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1204 23),(R Z5159 u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u107 Z2239 107),Z6020,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3491,(R Z7242 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u107 Z551 107),(R Z4761 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1427,Z5319,Z1427,Z1427⟩,⟨(R u49 Z2527 49),(R Z6410 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3763,(R (R Z7365 u16 16) u30 30),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4139 u78 78),(R Z7600 u30 30),(R u1 Z39 1)⟩,⟨Z921,(R Z4941 u93 93),Z921,Z921⟩,⟨Z1879,(R Z5588 u32 32),Z1879,Z1879⟩,⟨(R u120 Z2821 120),Z6801,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4320,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,(R (R Z5072 u63 63) u78 78),Z1095,Z1095⟩,⟨(R u48 Z2060 48),(R (R Z5735 u60 60) u93 93),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨(R Z3260 u128 128),(R Z7083 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4554 u32 32),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1307,Z5202,Z1307,Z1307⟩,⟨(R Z2294 u112 112),(R Z6108 u16 16),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3581,(R Z7294 u16 16),Z3581,Z3581⟩⟩,⟨⟨Z596,Z4793,Z596,Z596⟩,⟨Z1572,(R Z5360 u60 60),Z1572,Z1572⟩,⟨Z2575,(R Z6464 u88 88),Z2575,Z2575⟩,⟨Z3847,(R Z7423 u88 88),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4178 u60 60) u78 78),(R (R Z7655 u30 30) u88 88),(R u65 Z71 65)⟩,⟨Z960,Z4979,Z960,Z960⟩,⟨(R u109 Z1930 109),Z5618,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2946,(R Z6846 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z267,(R Z4360 u60 60),Z267,Z267⟩,⟨Z1129,(R Z5095 u78 78),Z1129,Z1129⟩,⟨Z2193,(R (R Z5773 u32 32) u63 63),Z2193,Z2193⟩,⟨Z3353,(R Z7138 u30 30),Z3353,Z3353⟩⟩,⟨⟨Z455,Z4600,Z455,Z455⟩,⟨Z1342,(R Z5244 u60 60),Z1342,Z1342⟩,⟨(R u109 Z2327 109),(R Z6238 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3653,(R Z7316 u16 16),Z3653,Z3653⟩⟩,⟨⟨(R u109 Z659 109),(R Z4837 u63 63),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z5389 u63 63),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R Z2651 u56 56),(R Z6572 u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3982,(R (R Z7447 u92 92) u104 104),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z141,Z4218,(R (R Z7734 u30 30) u92 92),Z141⟩,⟨Z997,(R Z5004 u93 93),Z997,Z997⟩,⟨Z1986,(R (R Z5660 u60 60) u93 93),Z1986,Z1986⟩,⟨Z2999,(R Z6919 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z299 u78 78),(R Z4466 u63 63),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1153 23),(R Z5132 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u43 Z2218 43),(R (R Z5836 u60 60) u63 63),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3437,(R Z7192 u92 92),Z3437,Z3437⟩⟩,⟨⟨Z500,(R (R Z4726 u60 60) u63 63),Z500,Z500⟩,⟨Z1375,(R Z5282 u60 60),Z1375,Z1375⟩,⟨(R u113 Z2508 113),(R Z6328 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3710,(R (R Z7335 u16 16) u88 88),Z3710,Z3710⟩⟩,⟨⟨Z756,(R Z4873 u60 60),Z756,Z756⟩,⟨Z1771,(R Z5442 u63 63),Z1771,Z1771⟩,⟨(R u120 Z2671 120),(R Z6722 u30 30),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨(R Z4040 u60 60),(R Z7504 u88 88),(R Z4040 u60 60),(R Z4040 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R (R Z7568 u88 88) u92 92),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4921,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1841,Z5474,Z1841,Z1841⟩,⟨(R u120 Z2763 120),(R Z6777 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z187,(R Z4274 u32 32),Z187,Z187⟩,⟨(R Z1039 u92 92),(R Z5046 u63 63),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2041,(R (R Z5709 u32 32) u93 93),Z2041,Z2041⟩,⟨Z3105,(R (R Z7003 u30 30) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z353,(R Z4518 u93 93),Z353,Z353⟩,⟨Z1254,(R (R Z5171 u63 63) u78 78),Z1254,Z1254⟩,⟨(R u48 (R u43 Z2243 43) 48),Z6044,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z3498,(R Z7255 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u107 Z558 107),Z4769,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1439 u32 32) u60 60),(R Z5326 u63 63),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u49 Z2531 49),Z6420,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3794,(R (R Z7383 u16 16) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4146 u78 78) u93 93),(R (R Z7634 u30 30) u88 88),(R u1 Z43 1)⟩,⟨Z926,Z4946,Z926,Z926⟩,⟨(R Z1886 u104 104),(R (R Z5598 u32 32) u93 93),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6812 u104 104),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4328 u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1101,(R (R Z5077 u78 78) u93 93),Z1101,Z1101⟩,⟨(R Z2072 u56 56),(R (R (R Z5751 u60 60) u63 63) u93 93),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z3317,Z7092,Z3317,Z3317⟩⟩,⟨⟨Z384,(R Z4564 u32 32),Z384,Z384⟩,⟨Z1315,Z5210,Z1315,Z1315⟩,⟨(R u109 Z2313 109),Z6120,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3591,(R (R Z7298 u16 16) u30 30),Z3591,Z3591⟩⟩,⟨⟨Z613,(R Z4803 u32 32),Z613,Z613⟩,⟨(R u23 Z1589 23),(R (R Z5370 u60 60) u93 93),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2602 113),(R Z6476 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3866,(R (R Z7428 u88 88) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4190,(R (R Z7688 u30 30) u92 92),(R u1 Z100 1)⟩,⟨(R Z984 u87 87),Z4983,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1944,Z5626,Z1944,Z1944⟩,⟨Z2976,(R Z6852 u30 30),Z2976,Z2976⟩⟩,⟨⟨Z276,Z4424,Z276,Z276⟩,⟨Z1139,(R (R Z5116 u78 78) u93 93),Z1139,Z1139⟩,⟨Z2200,Z5790,Z2200,Z2200⟩,⟨Z3373,(R Z7142 u30 30),Z3373,Z3373⟩⟩,⟨⟨Z471,Z4624,Z471,Z471⟩,⟨Z1352,(R Z5255 u60 60),Z1352,Z1352⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6254 u16 16) u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3661,(R Z7321 u16 16),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R Z4848 u63 63),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5402 u63 63),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u120 Z2659 120),(R Z6588 u30 30),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3998,(R (R Z7455 u30 30) u104 104),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z161,Z4228,(R (R Z7738 u30 30) u92 92),Z161⟩,⟨Z1001,(R (R Z5011 u63 63) u93 93),Z1001,Z1001⟩,⟨(R Z1990 u104 104),(R Z5666 u32 32),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u107 Z3031 107),(R Z6928 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z309,(R Z4474 u32 32),Z309,Z309⟩,⟨(R u23 Z1157 23),(R (R Z5139 u78 78) u93 93),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u107 Z2226 107),Z5956,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3454,Z7200,Z3454,Z3454⟩⟩,⟨⟨(R Z507 u78 78),(R Z4740 u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1397,(R Z5291 u63 63),Z1397,Z1397⟩,⟨(R u113 Z2512 113),Z6352,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3721,(R (R Z7339 u16 16) u88 88),Z3721,Z3721⟩⟩,⟨⟨Z772,(R Z4882 u63 63),Z772,Z772⟩,⟨Z1778,Z5447,Z1778,Z1778⟩,⟨Z2678,Z6735,Z2678,Z2678⟩,⟨Z4054,(R Z7513 u30 30),Z4054,Z4054⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4064,(R Z7526 u92 92),(R u1 Z8 1)⟩,⟨Z808,(R (R Z4902 u60 60) u63 63),Z808,Z808⟩,⟨Z1784,(R Z5455 u93 93),Z1784,Z1784⟩,⟨(R u113 Z2708 113),Z6740,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z166,(R Z4250 u63 63),(R (R Z7776 u30 30) u104 104),Z166⟩,⟨Z1006,(R (R Z5018 u32 32) u60 60),Z1006,Z1006⟩,⟨(R Z1995 u104 104),(R Z5679 u63 63),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u107 Z3042 107),Z6942,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z328,Z4484,Z328,Z328⟩,⟨(R u23 Z1162 23),(R (R Z5148 u32 32) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2232 107),Z5980,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3462,Z7219,Z3462,Z3462⟩⟩,⟨⟨(R u43 Z519 43),(R Z4751 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1409 u92 92),(R Z5302 u63 63),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2519 113),(R Z6366 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3741,(R Z7350 u16 16),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4122 u78 78),(R Z7579 u30 30),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4927 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1858,Z5488,Z1858,Z1858⟩,⟨(R u120 Z2776 120),Z6788,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z192,Z4290,Z192,Z192⟩,⟨(R u23 Z1056 23),(R Z5061 u78 78),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z2048,(R Z5719 u93 93),Z2048,Z2048⟩,⟨(R u64 (R u62 Z3160 62) 64),(R Z7055 u16 16),(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨Z360,(R Z4528 u93 93),Z360,Z360⟩,⟨Z1284,(R (R Z5182 u63 63) u78 78),Z1284,Z1284⟩,⟨(R u43 Z2251 43),(R Z6068 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3550,(R Z7262 u30 30),Z3550,Z3550⟩⟩,⟨⟨(R Z586 u16 16),(R Z4781 u60 60),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1490 u30 30),Z5344,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2552 113),Z6438,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3811,(R Z7405 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4152 u32 32) u78 78),(R (R Z7644 u88 88) u92 92),(R u65 Z64 65)⟩,⟨Z931,(R Z4955 u93 93),Z931,Z931⟩,⟨(R u45 Z1892 45),(R (R Z5605 u60 60) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2902 49),(R (R Z6823 u88 88) u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z244,Z4338,Z244,Z244⟩,⟨Z1111,(R (R Z5085 u60 60) u78 78),Z1111,Z1111⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5760 u32 32) u63 63),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3325,(R (R Z7109 u30 30) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4585 u32 32) u63 63),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1323,Z5215,Z1323,Z1323⟩,⟨(R u109 Z2319 109),(R Z6148 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3632,(R Z7307 u16 16),Z3632,Z3632⟩⟩,⟨⟨Z618,(R Z4812 u63 63),Z618,Z618⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5376 u32 32),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2614 113),(R Z6500 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3876,(R Z7435 u30 30),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4204,(R Z7702 u30 30),(R u65 Z118 65)⟩,⟨Z990,(R Z4991 u93 93),Z990,Z990⟩,⟨Z1959,(R Z5637 u63 63),Z1959,Z1959⟩,⟨Z2992,(R Z6871 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z289,Z4434,Z289,Z289⟩,⟨(R Z1144 u88 88),(R Z5121 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2205,(R Z5804 u60 60),Z2205,Z2205⟩,⟨Z3399,(R (R Z7179 u16 16) u30 30),Z3399,Z3399⟩⟩,⟨⟨Z478,Z4652,Z478,Z478⟩,⟨(R Z1357 u92 92),(R Z5262 u93 93),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u49 Z2490 49),Z6296,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3680,(R Z7327 u16 16),Z3680,Z3680⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4859 u32 32),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1731,(R Z5432 u93 93),Z1731,Z1731⟩,⟨Z2664,Z6616,Z2664,Z2664⟩,⟨(R Z4008 u93 93),(R Z7489 u88 88),(R Z4008 u93 93),(R Z4008 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4078 u93 93),(R Z7534 u30 30),(R u65 Z19 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R Z4908 u78 78),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u107 Z1815 107),(R (R Z5463 u63 63) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2720 113),(R Z6755 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z174,Z4262,(R (R Z7783 u30 30) u104 104),Z174⟩,⟨Z1018,(R Z5028 u63 63),Z1018,Z1018⟩,⟨Z2006,Z5687,Z2006,Z2006⟩,⟨Z3092,Z6963,Z3092,Z3092⟩⟩,⟨⟨Z335,Z4492,Z335,Z335⟩,⟨(R u23 Z1168 23),(R (R (R Z5154 u32 32) u60 60) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2236 107),Z6000,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3467,(R Z7238 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u107 Z545 107),(R Z4756 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1415,(R Z5316 u93 93),Z1415,Z1415⟩,⟨(R u49 Z2524 49),(R Z6402 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3760,(R (R Z7359 u16 16) u92 92),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4130 u78 78),(R Z7589 u92 92),(R u1 Z36 1)⟩,⟨Z906,Z4937,Z906,Z906⟩,⟨Z1866,(R Z5498 u63 63),Z1866,Z1866⟩,⟨(R u120 Z2816 120),(R Z6797 u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4310 u63 63),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1091 u87 87),(R Z5066 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u48 Z2054 48),(R (R Z5729 u60 60) u93 93),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z3252,(R (R Z7059 u16 16) u30 30),Z3252,Z3252⟩⟩,⟨⟨Z369,(R (R Z4544 u60 60) u93 93),Z369,Z369⟩,⟨Z1304,Z5196,Z1304,Z1304⟩,⟨(R u107 Z2276 107),(R Z6080 u104 104),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3574,Z7268,Z3574,Z3574⟩⟩,⟨⟨(R Z590 u16 16),Z4790,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R Z5351 u63 63),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2556 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3830,(R Z7414 u30 30),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4164 u78 78),(R (R Z7652 u30 30) u88 88),(R u65 Z68 65)⟩,⟨Z936,Z4960,Z936,Z936⟩,⟨(R u109 Z1918 109),(R Z5611 u32 32),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2934 113),(R (R Z6839 u30 30) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z261,Z4346,Z261,Z261⟩,⟨Z1126,(R (R Z5091 u78 78) u93 93),Z1126,Z1126⟩,⟨(R Z2176 u46 46),(R (R Z5767 u32 32) u63 63),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z3339,(R (R Z7128 u30 30) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z434 65),Z4592,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1339,Z5235,Z1339,Z1339⟩,⟨(R u109 Z2324 109),(R Z6198 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3639,(R (R Z7311 u16 16) u30 30),Z3639,Z3639⟩⟩,⟨⟨(R u45 Z634 45),Z4831,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1654,Z5383,Z1654,Z1654⟩,⟨Z2628,(R (R Z6536 u30 30) u92 92),Z2628,Z2628⟩,⟨Z3946,Z7442,Z3946,Z3946⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4212 u93 93),Z7708,(R u65 Z128 65)⟩,⟨Z994,(R Z5001 u63 63),Z994,Z994⟩,⟨(R Z1967 u46 46),(R (R Z5653 u32 32) u93 93),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2996,(R Z6908 u30 30),Z2996,Z2996⟩⟩,⟨⟨Z296,Z4446,Z296,Z296⟩,⟨(R u23 Z1150 23),(R (R Z5128 u32 32) u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u43 Z2213 43),(R Z5820 u60 60),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3432,(R Z7185 u16 16),Z3432,Z3432⟩⟩,⟨⟨Z489,(R Z4684 u60 60),Z489,Z489⟩,⟨Z1362,(R (R Z5274 u32 32) u60 60),Z1362,Z1362⟩,⟨(R u49 Z2505 49),(R Z6312 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3694,(R (R Z7332 u16 16) u88 88),Z3694,Z3694⟩⟩,⟨⟨(R Z750 u47 47),Z4868,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1755,Z5436,Z1755,Z1755⟩,⟨Z2668,(R Z6664 u104 104),Z2668,Z2668⟩,⟨Z4026,(R Z7501 u88 88),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,Z7543,(R u65 Z23 65)⟩,⟨(R (R Z829 u78 78) u112 112),(R Z4915 u78 78),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R u107 Z1828 107),(R Z5467 u32 32),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2734,(R (R Z6769 u16 16) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z184,Z4268,Z184,Z184⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5039 u60 60),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z2020 u47 47),(R Z5697 u63 63),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z3102 u92 92),(R Z6978 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4512 u63 63),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1207 23),(R (R Z5162 u60 60) u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u107 Z2240 107),Z6029,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3493,Z7246,Z3493,Z3493⟩⟩,⟨⟨(R u107 Z554 107),(R Z4762 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1434 u32 32),Z5320,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u49 Z2528 49),(R Z6414 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3764,(R (R Z7366 u16 16) u30 30),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4140 u78 78),(R Z7601 u30 30),(R u1 Z40 1)⟩,⟨Z922,(R Z4942 u32 32),Z922,Z922⟩,⟨Z1883,Z5592,Z1883,Z1883⟩,⟨(R Z2839 u87 87),(R Z6806 u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z225 65),Z4322,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1096,(R Z5073 u78 78),Z1096,Z1096⟩,⟨Z2062,(R (R Z5737 u63 63) u93 93),Z2062,Z2062⟩,⟨(R Z3261 u128 128),(R Z7085 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4556 u32 32),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1309,(R Z5205 u60 60),Z1309,Z1309⟩,⟨(R u45 Z2310 45),Z6112,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3583,(R (R Z7295 u16 16) u88 88),Z3583,Z3583⟩⟩,⟨⟨Z602,(R Z4796 u60 60),Z602,Z602⟩,⟨(R u23 Z1583 23),(R Z5362 u63 63),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2576 49),(R Z6466 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3849,(R (R Z7424 u88 88) u92 92),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4180 u60 60) u78 78),(R (R Z7656 u30 30) u88 88),Z88⟩,⟨Z970,(R Z4980 u93 93),Z970,Z970⟩,⟨(R u109 Z1931 109),Z5619,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u62 Z2965 62),(R Z6849 u30 30),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z268,(R Z4366 u63 63),Z268,Z268⟩,⟨Z1130,(R Z5096 u78 78),Z1130,Z1130⟩,⟨Z2195,(R (R Z5776 u32 32) u60 60),Z2195,Z2195⟩,⟨Z3357,(R (R Z7139 u30 30) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z459,(R Z4610 u60 60),Z459,Z459⟩,⟨Z1343,(R Z5246 u63 63),Z1343,Z1343⟩,⟨(R u109 Z2328 109),(R Z6240 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3654,(R Z7317 u16 16),Z3654,Z3654⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4839 u32 32),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z5394 u60 60),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R Z2652 u60 60),(R Z6574 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3984,(R Z7448 u92 92),Z3984,Z3984⟩⟩⟩,⟨⟨⟨Z158,Z4220,(R (R (R Z7735 u30 30) u92 92) u104 104),Z158⟩,⟨Z998,(R Z5005 u93 93),Z998,Z998⟩,⟨Z1987,(R (R Z5662 u63 63) u93 93),Z1987,Z1987⟩,⟨(R u43 Z3015 43),(R (R Z6920 u16 16) u88 88),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z300,(R Z4468 u63 63),Z300,Z300⟩,⟨(R u23 Z1154 23),(R (R Z5135 u60 60) u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u43 Z2223 43),(R Z5840 u60 60),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3439,(R Z7193 u30 30),Z3439,Z3439⟩⟩,⟨⟨Z501,(R (R Z4728 u60 60) u63 63),Z501,Z501⟩,⟨Z1381,(R Z5284 u63 63),Z1381,Z1381⟩,⟨(R u113 Z2509 113),Z6332,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3713,(R (R Z7336 u16 16) u88 88),Z3713,Z3713⟩⟩,⟨⟨Z758,(R Z4875 u63 63),Z758,Z758⟩,⟨Z1774,(R Z5443 u93 93),Z1774,Z1774⟩,⟨(R u120 Z2672 120),(R Z6725 u104 104),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨(R Z4048 u63 63),(R (R Z7506 u88 88) u104 104),(R Z4048 u63 63),(R Z4048 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4110 u60 60),(R (R Z7569 u30 30) u88 88),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4922,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1849,Z5475,Z1849,Z1849⟩,⟨(R u120 Z2764 120),Z6779,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z188,(R Z4276 u32 32),Z188,Z188⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5055 u60 60) u63 63),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z2043 u104 104),(R (R Z5711 u32 32) u93 93),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7004 u30 30),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z354,(R Z4520 u93 93),Z354,Z354⟩,⟨Z1255,(R Z5172 u78 78),Z1255,Z1255⟩,⟨(R u43 Z2244 43),Z6048,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3531,(R Z7257 u30 30),Z3531,Z3531⟩⟩,⟨⟨Z559,Z4771,Z559,Z559⟩,⟨Z1477,Z5340,Z1477,Z1477⟩,⟨(R u49 Z2532 49),Z6422,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3795,(R Z7399 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4148 u78 78) u93 93),(R Z7635 u88 88),(R u1 Z44 1)⟩,⟨Z927,(R Z4949 u60 60),Z927,Z927⟩,⟨Z1887,(R Z5599 u93 93),Z1887,Z1887⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R Z6819 u88 88) u92 92),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4330 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1102,(R (R Z5078 u32 32) u78 78),Z1102,Z1102⟩,⟨Z2102,(R Z5753 u32 32),Z2102,Z2102⟩,⟨Z3318,(R Z7095 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z390,(R Z4566 u32 32),Z390,Z390⟩,⟨Z1316,(R Z5211 u93 93),Z1316,Z1316⟩,⟨(R u109 Z2314 109),(R Z6124 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3595,(R (R Z7301 u16 16) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R Z614 u92 92),Z4804,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1604,(R (R Z5372 u63 63) u93 93),Z1604,Z1604⟩,⟨(R u113 Z2603 113),(R Z6480 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3868,(R Z7429 u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z113,Z4192,(R Z7689 u92 92),Z113⟩,⟨(R Z985 u87 87),Z4984,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1947,(R Z5629 u60 60),Z1947,Z1947⟩,⟨Z2982,(R Z6857 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z277,(R Z4426 u93 93),Z277,Z277⟩,⟨Z1140,(R (R Z5117 u32 32) u78 78),Z1140,Z1140⟩,⟨Z2201,(R Z5793 u60 60),Z2201,Z2201⟩,⟨Z3375,Z7150,Z3375,Z3375⟩⟩,⟨⟨Z472,Z4626,Z472,Z472⟩,⟨Z1353,(R Z5257 u63 63),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6256 u16 16) u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3665,(R (R Z7322 u16 16) u92 92),Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R (R Z4849 u32 32) u93 93),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5405 u60 60),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u120 Z2660 120),(R Z6592 u30 30),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z4000,(R Z7456 u30 30),Z4000,Z4000⟩⟩⟩,⟨⟨⟨Z162,Z4230,(R (R Z7739 u30 30) u92 92),Z162⟩,⟨Z1002,(R Z5012 u32 32),Z1002,Z1002⟩,⟨(R Z1991 u104 104),(R (R Z5669 u32 32) u60 60),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u107 Z3033 107),Z6933,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4476 u32 32),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1158 23),(R (R Z5141 u78 78) u93 93),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z2227 107),Z5960,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3455,Z7204,Z3455,Z3455⟩⟩,⟨⟨(R Z508 u78 78),(R Z4741 u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1403,Z5292,Z1403,Z1403⟩,⟨(R u113 Z2513 113),(R Z6356 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3722,(R (R Z7340 u16 16) u88 88),Z3722,Z3722⟩⟩,⟨⟨Z773,Z4883,Z773,Z773⟩,⟨Z1779,Z5448,Z1779,Z1779⟩,⟨Z2681,(R Z6736 u88 88),Z2681,Z2681⟩,⟨Z4056,Z7514,Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4070,(R Z7529 u92 92),(R u1 Z9 1)⟩,⟨Z809,(R Z4904 u78 78),Z809,Z809⟩,⟨(R u43 Z1789 43),(R Z5457 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2714 113),(R Z6742 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z167,(R Z4252 u63 63),(R Z7777 u30 30),Z167⟩,⟨Z1007,(R (R Z5020 u32 32) u63 63),Z1007,Z1007⟩,⟨Z1996,Z5681,Z1996,Z1996⟩,⟨(R u107 Z3044 107),(R Z6950 u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z330,Z4486,Z330,Z330⟩,⟨(R u23 Z1164 23),(R (R Z5149 u32 32) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2233 107),(R Z5984 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3463,(R Z7227 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u43 Z522 43),(R Z4752 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1410 u92 92),(R (R Z5311 u60 60) u63 63),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2521 113),(R Z6368 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3756,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4124 u78 78),Z7580,(R u65 Z32 65)⟩,⟨Z883,Z4931,Z883,Z883⟩,⟨Z1859,(R Z5491 u60 60),Z1859,Z1859⟩,⟨(R Z2785 u126 126),Z6793,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z193,Z4292,Z193,Z193⟩,⟨(R u23 Z1057 23),(R (R Z5062 u78 78) u93 93),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z2050,(R (R Z5722 u60 60) u93 93),Z2050,Z2050⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R Z7056 u16 16) u88 88),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z363,(R Z4530 u93 93),Z363,Z363⟩,⟨Z1290,(R (R (R Z5191 u60 60) u63 63) u78 78),Z1290,Z1290⟩,⟨(R u107 Z2270 107),Z6070,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3553,(R Z7263 u30 30),Z3553,Z3553⟩⟩,⟨⟨(R Z587 u16 16),(R Z4783 u63 63),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1491 u30 30),Z5345,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2553 113),Z6440,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3813,Z7406,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4154 u78 78),(R (R (R Z7646 u88 88) u92 92) u104 104),(R u65 Z65 65)⟩,⟨Z932,(R Z4956 u32 32),Z932,Z932⟩,⟨(R u45 Z1904 45),(R (R Z5607 u63 63) u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2921 113),(R Z6824 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z247,Z4340,Z247,Z247⟩,⟨Z1114,(R (R Z5087 u63 63) u78 78),Z1114,Z1114⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5761 u32 32),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3326,(R Z7119 u30 30),Z3326,Z3326⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4586 u32 32) u63 63),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1327,Z5216,Z1327,Z1327⟩,⟨(R u109 Z2321 109),Z6152,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3633,(R (R Z7308 u16 16) u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u45 Z622 45),Z4826,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5379 u32 32) u60 60),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2616 113),Z6501,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3878,Z7436,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4206,(R Z7703 u30 30),(R u65 Z125 65)⟩,⟨Z991,(R Z4992 u32 32),Z991,Z991⟩,⟨Z1962,(R Z5640 u60 60),Z1962,Z1962⟩,⟨(R Z2993 u126 126),(R Z6872 u104 104),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z292,Z4436,Z292,Z292⟩,⟨(R Z1145 u88 88),(R (R Z5124 u60 60) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2206,(R Z5806 u63 63),Z2206,Z2206⟩,⟨Z3412,(R Z7180 u16 16),Z3412,Z3412⟩⟩,⟨⟨Z483,(R Z4664 u60 60),Z483,Z483⟩,⟨(R Z1359 u92 92),(R (R Z5265 u60 60) u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 Z2495 49),Z6298,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3682,(R Z7328 u16 16),Z3682,Z3682⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4862 u32 32),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1742,(R Z5433 u32 32),Z1742,Z1742⟩,⟨(R u120 Z2665 120),Z6620,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨(R Z4012 u32 32),Z7490,(R Z4012 u32 32),(R Z4012 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4080 u93 93),(R Z7535 u30 30),(R u65 Z20 65)⟩,⟨(R (R Z826 u78 78) u112 112),(R Z4909 u78 78),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R u107 Z1818 107),(R Z5464 u32 32),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2725 113),(R Z6758 u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z176,Z4263,(R (R Z7785 u30 30) u104 104),Z176⟩,⟨Z1019,Z5030,Z1019,Z1019⟩,⟨Z2012,(R Z5690 u60 60),Z2012,Z2012⟩,⟨(R Z3099 u128 128),Z6967,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4502 u60 60),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1174 23),(R (R (R Z5156 u32 32) u63 63) u78 78),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨(R u107 Z2237 107),(R Z6006 u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3488,(R Z7239 u30 30),Z3488,Z3488⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4757 u78 78) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1416,(R Z5317 u32 32),Z1416,Z1416⟩,⟨(R u49 Z2525 49),(R Z6404 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3761,(R (R Z7363 u16 16) u30 30),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4132 u78 78),(R Z7598 u30 30),(R u1 Z37 1)⟩,⟨Z907,Z4939,Z907,Z907⟩,⟨Z1873,(R (R Z5507 u60 60) u63 63),Z1873,Z1873⟩,⟨(R u120 Z2818 120),Z6798,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4312 u63 63),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1093 u93 93),(R Z5067 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2056,(R (R Z5731 u63 63) u93 93),Z2056,Z2056⟩,⟨Z3255,(R Z7065 u16 16),Z3255,Z3255⟩⟩,⟨⟨Z372,(R (R Z4550 u63 63) u93 93),Z372,Z372⟩,⟨(R Z1305 u93 93),(R Z5197 u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2277 107),Z6088,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3575,Z7270,Z3575,Z3575⟩⟩,⟨⟨(R Z591 u16 16),Z4791,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R Z5353 u32 32),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2557 113),(R (R Z6458 u30 30) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3842,Z7415,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4166 u78 78),(R (R Z7653 u30 30) u88 88),(R u65 Z69 65)⟩,⟨(R u23 Z941 23),(R Z4963 u60 60),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u109 Z1924 109),(R (R Z5614 u32 32) u60 60),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2937 113),(R (R Z6842 u92 92) u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z262,Z4348,Z262,Z262⟩,⟨Z1127,(R (R Z5092 u32 32) u78 78),Z1127,Z1127⟩,⟨(R Z2177 u46 46),(R Z5768 u32 32),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z3349,(R Z7129 u92 92),Z3349,Z3349⟩⟩,⟨⟨(R u65 Z437 65),Z4596,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1340,(R Z5236 u93 93),Z1340,Z1340⟩,⟨(R u109 Z2325 109),(R Z6200 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3641,(R Z7312 u16 16),Z3641,Z3641⟩⟩,⟨⟨(R u45 Z637 45),Z4832,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R Z1672 u88 88) u92 92),Z5384,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6540 u92 92),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3976,(R (R Z7444 u30 30) u92 92),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4214 u32 32),Z7709,(R u65 Z130 65)⟩,⟨Z995,(R (R Z5002 u32 32) u93 93),Z995,Z995⟩,⟨Z1975,(R Z5655 u93 93),Z1975,Z1975⟩,⟨(R Z2997 u126 126),(R Z6917 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4458 u60 60),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1151 23),(R Z5130 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u43 Z2214 43),(R Z5825 u60 60),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3433,(R Z7186 u16 16),Z3433,Z3433⟩⟩,⟨⟨Z495,(R Z4690 u63 63),Z495,Z495⟩,⟨Z1364,(R (R Z5276 u32 32) u63 63),Z1364,Z1364⟩,⟨(R u113 Z2506 113),(R Z6316 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3707,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3707,Z3707⟩⟩,⟨⟨Z753,Z4869,Z753,Z753⟩,⟨Z1756,Z5437,Z1756,Z1756⟩,⟨Z2669,Z6692,Z2669,Z2669⟩,⟨Z4028,(R (R Z7502 u88 88) u92 92),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4096,(R Z7546 u104 104),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4918 u60 60) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R (R Z5470 u32 32) u60 60),Z1833,Z1833⟩,⟨(R u62 Z2754 62),(R (R Z6773 u16 16) u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z185,(R Z4270 u93 93),Z185,Z185⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5041 u63 63),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z2021 u47 47),(R (R Z5706 u60 60) u63 63),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z6992 u30 30) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4514 u32 32) u93 93),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1213,(R (R Z5164 u63 63) u78 78),Z1213,Z1213⟩,⟨(R u107 Z2241 107),Z6032,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3495,(R (R Z7248 u30 30) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4765 u60 60) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1435 u32 32) u60 60),Z5321,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u49 Z2529 49),(R Z6416 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3773,(R (R Z7367 u16 16) u30 30),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4142 u78 78),(R Z7602 u30 30),(R u1 Z41 1)⟩,⟨Z923,Z4943,Z923,Z923⟩,⟨(R Z1884 u104 104),(R Z5595 u60 60),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u120 Z2867 120),(R Z6809 u30 30),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4324,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1098,(R Z5075 u78 78),Z1098,Z1098⟩,⟨(R u48 Z2064 48),(R (R Z5740 u60 60) u93 93),(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨(R Z3262 u128 128),(R Z7086 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z380,(R Z4558 u32 32),Z380,Z380⟩,⟨Z1310,(R Z5207 u63 63),Z1310,Z1310⟩,⟨(R u45 Z2311 45),Z6116,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3585,(R Z7296 u16 16),Z3585,Z3585⟩⟩,⟨⟨Z609,(R Z4798 u63 63),Z609,Z609⟩,⟨Z1584,(R (R Z5363 u32 32) u93 93),Z1584,Z1584⟩,⟨(R u49 Z2579 49),(R Z6468 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3854,(R (R Z7425 u30 30) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4186 u63 63) u78 78),(R (R Z7657 u30 30) u88 88),(R u1 Z89 1)⟩,⟨Z971,(R Z4981 u32 32),Z971,Z971⟩,⟨Z1939,(R Z5622 u60 60),Z1939,Z1939⟩,⟨(R Z2970 u60 60),(R (R Z6850 u30 30) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z270,(R Z4368 u63 63),Z270,Z270⟩,⟨Z1131,(R (R Z5099 u60 60) u78 78),Z1131,Z1131⟩,⟨Z2197,(R (R Z5778 u32 32) u63 63),Z2197,Z2197⟩,⟨Z3359,(R Z7140 u30 30),Z3359,Z3359⟩⟩,⟨⟨Z463,(R Z4612 u60 60),Z463,Z463⟩,⟨Z1350,(R Z5247 u93 93),Z1350,Z1350⟩,⟨(R u109 Z2360 109),(R Z6242 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3656,(R Z7318 u16 16),Z3656,Z3656⟩⟩,⟨⟨Z676,Z4843,Z676,Z676⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z5396 u63 63),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6578 u30 30) u104 104),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3988,(R Z7451 u92 92),Z3988,Z3988⟩⟩⟩,⟨⟨⟨Z159,Z4224,(R (R Z7736 u30 30) u92 92),Z159⟩,⟨Z999,(R Z5006 u93 93),Z999,Z999⟩,⟨Z1988,(R Z5663 u32 32),Z1988,Z1988⟩,⟨(R u43 Z3019 43),(R (R Z6923 u16 16) u30 30),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z307,(R Z4470 u93 93),Z307,Z307⟩,⟨(R u23 Z1155 23),(R (R Z5137 u63 63) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u43 Z2224 43),(R (R Z5851 u60 60) u63 63),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3451,Z7194,Z3451,Z3451⟩⟩,⟨⟨Z505,(R Z4733 u78 78),Z505,Z505⟩,⟨Z1382,Z5286,Z1382,Z1382⟩,⟨(R u113 Z2510 113),Z6340,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3715,(R (R (R Z7337 u16 16) u88 88) u104 104),Z3715,Z3715⟩⟩,⟨⟨Z764,Z4877,Z764,Z764⟩,⟨Z1775,(R Z5444 u32 32),Z1775,Z1775⟩,⟨(R u120 Z2673 120),(R Z6732 u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨(R Z4050 u78 78),(R Z7507 u88 88),(R Z4050 u78 78),(R Z4050 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4112 u60 60),(R Z7570 u88 88),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4924,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1850,(R Z5478 u60 60),Z1850,Z1850⟩,⟨Z2770,(R Z6781 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z189,Z4280,Z189,Z189⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5057 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z2044 u104 104),(R (R (R Z5714 u32 32) u60 60) u93 93),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u109 Z3143 109),(R Z7005 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z356,(R Z4522 u93 93),Z356,Z356⟩,⟨Z1266,(R (R Z5175 u60 60) u78 78),Z1266,Z1266⟩,⟨(R u43 Z2246 43),Z6050,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3536,(R Z7258 u30 30),Z3536,Z3536⟩⟩,⟨⟨Z565,Z4772,Z565,Z565⟩,⟨(R Z1487 u30 30),(R Z5341 u93 93),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2549 113),(R Z6426 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3797,(R Z7401 u92 92),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4149 u32 32) u78 78),(R Z7639 u88 88),(R u1 Z45 1)⟩,⟨Z928,(R Z4951 u63 63),Z928,Z928⟩,⟨(R Z1888 u104 104),(R Z5600 u93 93),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R Z6820 u30 30) u88 88),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4332 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1105,(R Z5079 u78 78),Z1105,Z1105⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5754 u32 32),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3321,(R Z7098 u30 30),Z3321,Z3321⟩⟩,⟨⟨(R Z400 u88 88),(R Z4568 u32 32),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1317,(R Z5212 u32 32),Z1317,Z1317⟩,⟨(R u109 Z2315 109),(R Z6134 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3596,(R Z7302 u16 16),Z3596,Z3596⟩⟩,⟨⟨(R Z615 u92 92),Z4806,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1605,(R Z5373 u32 32),Z1605,Z1605⟩,⟨(R u113 Z2604 113),(R Z6484 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3873,(R Z7430 u88 88),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4194,(R (R Z7691 u92 92) u104 104),(R u65 Z115 65)⟩,⟨Z986,Z4985,Z986,Z986⟩,⟨Z1953,(R Z5631 u63 63),Z1953,Z1953⟩,⟨Z2986,(R Z6863 u104 104),Z2986,Z2986⟩⟩,⟨⟨Z283,(R Z4428 u93 93),Z283,Z283⟩,⟨Z1141,(R Z5118 u78 78),Z1141,Z1141⟩,⟨Z2202,(R Z5795 u63 63),Z2202,Z2202⟩,⟨Z3378,(R Z7175 u16 16),Z3378,Z3378⟩⟩,⟨⟨Z474,Z4628,Z474,Z474⟩,⟨(R Z1354 u92 92),(R (R Z5258 u32 32) u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6260 u16 16) u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3670,(R (R Z7323 u16 16) u30 30),Z3670,Z3670⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z4853 u93 93),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5407 u63 63),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u120 Z2661 120),(R Z6594 u30 30),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z4002,(R Z7457 u30 30),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z163,Z4232,(R Z7745 u92 92),Z163⟩,⟨Z1003,(R Z5013 u32 32),Z1003,Z1003⟩,⟨(R Z1992 u104 104),(R (R Z5671 u32 32) u63 63),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u107 Z3035 107),(R Z6934 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u23 Z316 23),Z4478,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨(R u23 Z1159 23),(R (R Z5142 u78 78) u93 93),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z2228 107),Z5972,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3456,(R Z7206 u30 30),Z3456,Z3456⟩⟩,⟨⟨(R Z510 u78 78),Z4745,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1404,(R Z5295 u60 60),Z1404,Z1404⟩,⟨(R u113 Z2515 113),(R Z6361 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3733,(R (R Z7341 u16 16) u88 88),Z3733,Z3733⟩⟩,⟨⟨Z774,(R Z4886 u60 60),Z774,Z774⟩,⟨Z1780,(R Z5451 u60 60),Z1780,Z1780⟩,⟨(R u49 Z2687 49),Z6737,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z4058,(R (R Z7522 u30 30) u92 92),Z4058,Z4058⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4074,(R Z7532 u30 30),(R u1 Z12 1)⟩,⟨Z811,(R Z4905 u78 78),Z811,Z811⟩,⟨(R u43 Z1792 43),(R Z5458 u93 93),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2718 113),(R Z6752 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z172,Z4254,(R Z7778 u30 30),Z172⟩,⟨Z1008,Z5023,Z1008,Z1008⟩,⟨Z1999,(R Z5684 u60 60),Z1999,Z1999⟩,⟨(R u107 Z3045 107),(R Z6959 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z331,Z4488,Z331,Z331⟩,⟨(R u23 Z1166 23),(R (R Z5150 u32 32) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u107 Z2234 107),(R Z5992 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3464,(R (R Z7229 u30 30) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u43 Z531 43),(R Z4753 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1411 u92 92),Z5314,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2522,Z6372,Z2522,Z2522⟩,⟨Z3758,(R (R (R Z7356 u16 16) u92 92) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4126 u78 78),Z7584,(R u65 Z34 65)⟩,⟨Z904,(R Z4934 u60 60),Z904,Z904⟩,⟨Z1862,(R Z5493 u63 63),Z1862,Z1862⟩,⟨Z2787,(R Z6794 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z194,(R Z4302 u60 60),Z194,Z194⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5063 u32 32) u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u48 Z2051 48),(R (R Z5724 u63 63) u93 93),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨(R u62 (R (R Z3183 u30 30) u46 46) 62),(R Z7057 u16 16),(R u62 (R (R Z3183 u30 30) u46 46) 62),(R u62 (R (R Z3183 u30 30) u46 46) 62)⟩⟩,⟨⟨Z365,(R Z4532 u93 93),Z365,Z365⟩,⟨(R Z1301 u93 93),Z5193,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2271 107),Z6072,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3555,Z7265,Z3555,Z3555⟩⟩,⟨⟨(R Z588 u16 16),Z4786,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1492,Z5346,Z1492,Z1492⟩,⟨(R u113 Z2554 113),Z6442,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3816,(R Z7411 u88 88),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4156 u78 78),(R (R Z7647 u88 88) u92 92),(R u65 Z66 65)⟩,⟨Z933,Z4957,Z933,Z933⟩,⟨(R u45 Z1905 45),(R Z5608 u32 32),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2924 113),(R Z6827 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z249,Z4342,Z249,Z249⟩,⟨(R Z1119 u30 30),(R Z5089 u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2155,(R Z5762 u32 32),Z2155,Z2155⟩,⟨Z3327,Z7120,Z3327,Z3327⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4587 u32 32) u63 63),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1330 u30 30),(R Z5219 u60 60),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2322 109),Z6160,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3635,(R Z7309 u16 16),Z3635,Z3635⟩⟩,⟨⟨(R u45 Z627 45),(R Z4827 u93 93),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5381 u32 32) u63 63),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2617 113),Z6504,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3879,(R Z7438 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4208,Z7705,(R u65 Z126 65)⟩,⟨Z992,Z4996,Z992,Z992⟩,⟨(R Z1964 u46 46),(R Z5642 u63 63),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R Z2994 u126 126),(R Z6885 u16 16),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R Z294 u78 78),Z4438,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1147 u88 88),(R (R Z5126 u63 63) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u43 Z2210 43),(R (R Z5815 u60 60) u63 63),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3417,(R (R Z7182 u16 16) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z484,(R Z4672 u63 63),Z484,Z484⟩,⟨Z1360,(R (R Z5267 u63 63) u93 93),Z1360,Z1360⟩,⟨(R u49 Z2496 49),Z6300,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3684,(R Z7329 u16 16),Z3684,Z3684⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4865 u32 32) u60 60),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1745,Z5434,Z1745,Z1745⟩,⟨(R u120 Z2666 120),(R Z6632 u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z4016,(R Z7491 u92 92),Z4016,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4082 u32 32),(R Z7536 u30 30),(R u65 Z21 65)⟩,⟨(R (R Z827 u78 78) u112 112),(R (R Z4910 u78 78) u93 93),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R u107 Z1819 107),(R Z5465 u32 32),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2726 113),(R Z6766 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z178,Z4264,Z178,Z178⟩,⟨Z1025,(R Z5033 u60 60),Z1025,Z1025⟩,⟨(R Z2017 u47 47),(R Z5692 u63 63),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z6973 u30 30) u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z348,(R Z4504 u60 60),Z348,Z348⟩,⟨(R u23 Z1202 23),(R Z5158 u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u107 Z2238 107),Z6012,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3489,Z7240,Z3489,Z3489⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4758 u32 32) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1421,Z5318,Z1421,Z1421⟩,⟨(R u49 Z2526 49),Z6406,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3762,(R (R (R Z7364 u16 16) u30 30) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4138 u78 78),(R (R Z7599 u30 30) u104 104),(R u1 Z38 1)⟩,⟨Z920,Z4940,Z920,Z920⟩,⟨Z1877,(R Z5587 u93 93),Z1877,Z1877⟩,⟨(R u120 Z2819 120),(R Z6800 u104 104),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u1 Z213 1),Z4318,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5070 u60 60) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u48 Z2058 48),(R Z5732 u93 93),(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨(R Z3258 u128 128),(R Z7073 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4552 u63 63) u93 93),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1306 u93 93),Z5199,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2278 107),Z6092,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3578,(R Z7293 u16 16),Z3578,Z3578⟩⟩,⟨⟨Z592,Z4792,Z592,Z592⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),Z5357,(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2558 113),(R (R Z6460 u30 30) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3843,Z7419,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4168 u78 78),(R (R (R Z7654 u30 30) u88 88) u104 104),(R u65 Z70 65)⟩,⟨(R u23 Z953 23),(R Z4965 u63 63),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u109 Z1925 109),(R (R Z5616 u32 32) u63 63),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2942,(R Z6843 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z263,(R Z4358 u60 60),Z263,Z263⟩,⟨Z1128,(R Z5093 u78 78),Z1128,Z1128⟩,⟨(R Z2178 u46 46),(R (R Z5771 u32 32) u60 60),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z3351,(R Z7134 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z440 65),Z4598,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z5241,Z1341,Z1341⟩,⟨(R u109 Z2326 109),(R Z6236 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3652,(R Z7313 u16 16),Z3652,Z3652⟩⟩,⟨⟨(R u109 Z657 109),(R Z4835 u60 60),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z5387 u60 60),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6552 u92 92),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨(R Z3980 u78 78),(R Z7445 u92 92),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨Z139,(R Z4216 u32 32),Z7710,Z139⟩,⟨Z996,(R Z5003 u93 93),Z996,Z996⟩,⟨Z1979,(R Z5657 u93 93),Z1979,Z1979⟩,⟨(R Z2998 u126 126),(R Z6918 u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4460 u60 60),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1152 23),(R Z5131 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u43 Z2216 43),(R Z5827 u63 63),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3434,Z7191,Z3434,Z3434⟩⟩,⟨⟨Z499,(R Z4692 u63 63),Z499,Z499⟩,⟨Z1365,Z5279,Z1365,Z1365⟩,⟨(R u113 Z2507 113),Z6320,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3708,(R (R (R Z7334 u16 16) u30 30) u88 88),Z3708,Z3708⟩⟩,⟨⟨Z755,Z4870,Z755,Z755⟩,⟨Z1768,(R Z5440 u60 60),Z1768,Z1768⟩,⟨Z2670,(R Z6715 u16 16),Z2670,Z2670⟩,⟨(R Z4038 u60 60),(R (R Z7503 u30 30) u88 88),(R Z4038 u60 60),(R Z4038 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R Z7567 u88 88),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4920 u63 63) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,(R (R Z5472 u32 32) u63 63),Z1837,Z1837⟩,⟨(R Z2757 u56 56),(R Z6775 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z186,(R Z4272 u93 93),Z186,Z186⟩,⟨(R Z1038 u88 88),(R Z5044 u60 60),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2038,(R (R Z5708 u32 32) u93 93),Z2038,Z2038⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7002 u30 30),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4516 u32 32) u93 93),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1227 u32 32) u56 56),(R (R Z5169 u60 60) u78 78),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2242,(R Z6040 u16 16),Z2242,Z2242⟩,⟨Z3496,(R (R Z7251 u92 92) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4767 u63 63) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1437 u60 60),(R Z5324 u60 60),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u49 Z2530 49),Z6418,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3793,(R Z7374 u16 16),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4144 u78 78),(R (R Z7633 u88 88) u92 92),(R u1 Z42 1)⟩,⟨Z924,Z4944,Z924,Z924⟩,⟨(R Z1885 u104 104),(R Z5597 u63 63),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),Z6810,(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4326 u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1099,(R Z5076 u78 78),Z1099,Z1099⟩,⟨(R u48 Z2067 48),(R (R Z5742 u63 63) u93 93),(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨Z3263,Z7087,Z3263,Z3263⟩⟩,⟨⟨Z381,(R Z4560 u32 32),Z381,Z381⟩,⟨Z1311,Z5209,Z1311,Z1311⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z6118,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3589,(R (R Z7297 u16 16) u92 92),Z3589,Z3589⟩⟩,⟨⟨(R Z612 u92 92),Z4801,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u23 Z1586 23),(R Z5367 u93 93),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2590 49),(R (R Z6472 u88 88) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3861,(R Z7426 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4188 u63 63) u78 78),(R (R Z7658 u30 30) u88 88),(R u1 Z91 1)⟩,⟨(R Z983 u87 87),Z4982,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1943,(R Z5624 u63 63),Z1943,Z1943⟩,⟨Z2975,(R Z6851 u30 30),Z2975,Z2975⟩⟩,⟨⟨Z272,Z4422,Z272,Z272⟩,⟨Z1138,(R (R Z5101 u63 63) u78 78),Z1138,Z1138⟩,⟨Z2198,(R (R (R Z5787 u32 32) u60 60) u63 63),Z2198,Z2198⟩,⟨Z3372,(R Z7141 u30 30),Z3372,Z3372⟩⟩,⟨⟨Z466,(R Z4620 u63 63),Z466,Z466⟩,⟨Z1351,Z5252,Z1351,Z1351⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R Z6248 u16 16) u88 88),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3660,(R (R Z7320 u16 16) u88 88),Z3660,Z3660⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z4846 u60 60),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1678,(R Z5400 u60 60),Z1678,Z1678⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6584 u30 30),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3990,(R Z7454 u30 30),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z160,Z4226,(R (R Z7737 u30 30) u92 92),Z160⟩,⟨Z1000,(R (R Z5009 u60 60) u93 93),Z1000,Z1000⟩,⟨Z1989,(R Z5664 u32 32),Z1989,Z1989⟩,⟨(R u107 Z3028 107),(R (R Z6926 u16 16) u104 104),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4472 u93 93),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1156 23),(R (R (R Z5138 u32 32) u78 78) u93 93),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z5861 u60 60) u63 63),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3452,(R Z7196 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R Z506 u78 78),Z4738,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1385,(R Z5289 u60 60),Z1385,Z1385⟩,⟨(R u113 Z2511 113),Z6350,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3716,(R (R Z7338 u16 16) u88 88),Z3716,Z3716⟩⟩,⟨⟨Z767,(R Z4880 u60 60),Z767,Z767⟩,⟨Z1777,Z5445,Z1777,Z1777⟩,⟨Z2674,Z6734,Z2674,Z2674⟩,⟨(R Z4052 u78 78),(R Z7512 u92 92),(R Z4052 u78 78),(R Z4052 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4118 u63 63),(R Z7574 u88 88),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4925,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1853,(R Z5480 u63 63),Z1853,Z1853⟩,⟨(R u120 Z2772 120),(R Z6783 u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z190,Z4284,Z190,Z190⟩,⟨Z1042,(R Z5058 u78 78),Z1042,Z1042⟩,⟨(R Z2046 u104 104),(R (R (R Z5716 u32 32) u63 63) u93 93),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u109 Z3145 109),(R Z7044 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z357,(R Z4524 u93 93),Z357,Z357⟩,⟨Z1276,(R (R Z5177 u63 63) u78 78),Z1276,Z1276⟩,⟨(R u48 (R u43 Z2247 43) 48),Z6052,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨Z3546,(R (R Z7259 u30 30) u104 104),Z3546,Z3546⟩⟩,⟨⟨Z573,(R Z4773 u93 93),Z573,Z573⟩,⟨(R Z1488 u30 30),(R Z5342 u32 32),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2550 113),Z6430,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3799,(R Z7402 u30 30),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4150 u32 32) u78 78),(R Z7641 u88 88),(R u65 Z62 65)⟩,⟨Z929,Z4953,Z929,Z929⟩,⟨(R Z1889 u104 104),(R Z5601 u93 93),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R Z6821 u88 88),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z237 65),Z4334,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1107,(R Z5080 u78 78),Z1107,Z1107⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5755 u32 32),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3322,Z7099,Z3322,Z3322⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4578 u32 32) u60 60),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1321,Z5213,Z1321,Z1321⟩,⟨(R u109 Z2316 109),(R Z6136 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3613,(R Z7303 u16 16),Z3613,Z3613⟩⟩,⟨⟨(R Z616 u92 92),Z4807,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1608,(R Z5374 u32 32),Z1608,Z1608⟩,⟨(R u113 Z2605 113),(R Z6488 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3874,(R Z7432 u88 88),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4196,(R Z7695 u92 92),(R u65 Z116 65)⟩,⟨(R Z988 u87 87),(R Z4988 u60 60),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1955,Z5632,Z1955,Z1955⟩,⟨Z2987,(R Z6869 u104 104),Z2987,Z2987⟩⟩,⟨⟨Z285,(R Z4430 u32 32),Z285,Z285⟩,⟨(R Z1142 u88 88),(R Z5119 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2203,Z5796,Z2203,Z2203⟩,⟨Z3392,(R (R Z7176 u16 16) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z475,(R Z4638 u60 60),Z475,Z475⟩,⟨(R Z1355 u92 92),(R Z5260 u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u64 (R u48 Z2452 48) 64),(R Z6264 u16 16),(R u64 (R u48 Z2452 48) 64),(R u64 (R u48 Z2452 48) 64)⟩,⟨Z3671,(R Z7325 u16 16),Z3671,Z3671⟩⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R (R Z4856 u60 60) u93 93),(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5416 u60 60) u63 63),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2662,(R Z6596 u30 30),Z2662,Z2662⟩,⟨Z4004,(R Z7458 u30 30),Z4004,Z4004⟩⟩⟩,⟨⟨⟨Z164,(R Z4242 u60 60),(R (R Z7754 u92 92) u104 104),Z164⟩,⟨Z1004,(R Z5014 u32 32),Z1004,Z1004⟩,⟨(R Z1993 u104 104),Z5674,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u107 Z3037 107),(R Z6937 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u23 Z319 23),Z4480,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R u23 Z1160 23),(R (R (R Z5145 u60 60) u78 78) u93 93),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2229 107),Z5976,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3458,Z7216,Z3458,Z3458⟩⟩,⟨⟨(R Z511 u78 78),(R Z4748 u60 60),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1407 u92 92),(R Z5297 u63 63),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2516 113),(R Z6364 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3735,(R (R Z7343 u16 16) u92 92),Z3735,Z3735⟩⟩,⟨⟨Z775,(R Z4891 u60 60),Z775,Z775⟩,⟨Z1781,(R Z5453 u63 63),Z1781,Z1781⟩,⟨(R u49 Z2688 49),(R Z6738 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z4060,(R Z7523 u92 92),Z4060,Z4060⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33141 ok33141)
