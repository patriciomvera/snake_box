import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s27595 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214866432035) (lf 57349) (lf 57349)) (node (lf 16040419471) (lf 8855364983772758523934) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644899552838074382) (lf 1099000916571226162) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718443) (lf 7010609514903689986084) (lf 17114718443) (lf 17114718443))) (node (node (lf 1216014782356905994) (lf 878307492667850806) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 3825655849) (lf 9371873825534146887724) (lf 3825655849) (lf 3825655849)) (node (lf 974919) (lf 8781587002582412951560) (lf 974919) (lf 974919)) (node (lf 17248985321) (lf 936849882931986480) (lf 17248985321) (lf 17248985321))) (node (node (lf 8191210140627843104918) (lf 1144037463741677664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216672799) (lf 9371954898024021098554) (lf 69823216672799) (lf 69823216672799)) (node (lf 1153045214564942032) (lf 1044938474622779404) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326221) (lf 1153025970828460092) (lf 3326221) (lf 3326221))) (node (node (lf 31339370061833) (lf 927853683088670796) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503794375) (lf 122606552645644) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040712) (lf 1098979474886524984) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3539279))) (node (node (node (lf 4630618117) (lf 123158389719136) (lf 4630618117) (lf 4630618117)) (node (lf 1369155863667154988) (lf 8855211866882985787432) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 62127843434569) (lf 1062965524495695952) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510992432) (lf 1153051257985663012) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 114908697059465) (lf 918836589504331834) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638576115755) (lf 7527136373262611120182) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 129753110380556) (lf 6510288969) (lf 6510288969)) (node (lf 16846315707) (lf 1071964470836232240) (lf 16846315707) (lf 16846315707))) (node (node (lf 12953329809) (lf 837761899331797032) (lf 12953329809) (lf 12953329809)) (node (lf 140200551866527) (lf 9371873836529263165504) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990887) (lf 765690005200125966) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 1153051259730493502) (lf 3162407) (lf 3162407))) (node (node (lf 10994520700901422022666) (lf 6862945487022662680606) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128106595147973) (lf 90165523906596) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 1098992669026058320) (lf 132506789159081) (lf 132506789159081)) (lf 3375457))) (node (node (node (lf 1122313) (lf 1008895937332641822) (lf 1122313) (lf 1122313)) (node (lf 7852154917) (lf 9371864816135868874792) (lf 7852154917) (lf 7852154917)) (node (lf 123709085573265) (lf 140748226887688) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919587536) (lf 1153024869840420902) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12282224791) (lf 107215269298240) (lf 12282224791) (lf 12282224791)) (node (lf 7010609527555859234970) (lf 927841584434233398) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728715) (lf 140748494503948) (lf 1728715) (lf 1728715)) (node (lf 141304358985919) (lf 7674692309255023198258) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 88255274378863047984037892) (lf 1080958478233501740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187618913452080) (lf 1080973869248577608) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693637) (lf 1044925284241702948) (lf 7315693637) (lf 7315693637)) (lf 3391797)) (node (node (lf 59926672416811) (lf 819741999237611550) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893214411) (lf 140751649669156) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 765702099828031524) (lf 15772246187) (lf 15772246187)) (lf 3342697))) (node (node (node (lf 2885804043) (lf 878301994438541356) (lf 2885804043) (lf 2885804043)) (node (lf 101717107957911) (lf 7527136367765052981292) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855446076609906933904) (lf 1044909887320358920) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023543) (lf 9002839863767970807850) (lf 2023543) (lf 2023543))) (node (node (lf 1532059) (lf 112161125466188) (lf 1532059) (lf 1532059)) (node (lf 499757) (lf 900822185693216826) (lf 499757) (lf 499757)) (node (lf 1810637) (lf 127550328537100) (lf 1810637) (lf 1810637)) (node (lf 1157564758318907584) (lf 8707709980683172020280) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1384489) (lf 1008908580776837178) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 8855446074954330406990) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 130852622024752) (lf 7449944167) (lf 7449944167)) (lf 3547567)) (node (node (lf 59927477723149) (lf 8265006123018195828766) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306155323589) (lf 122607492284464) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218401956012) (lf 1071946878650023972) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 107213927612460) (lf 548875) (lf 548875)) (node (lf 16040583311) (lf 1144001175227105310) (lf 16040583311) (lf 16040583311)) (node (lf 114912858267791) (lf 1004417078461595704) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762366017742) (lf 1153024869706203172) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 87420906365063) (lf 100066497560630) (lf 87420906365063) (lf 87420906365063)) (node (lf 106115288719529) (lf 8855446056262632734764) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728711) (lf 1153052355618258952) (lf 1728711) (lf 1728711)) (node (lf 140753999134952) (lf 140749836845104) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1319071) (lf 774706006990356510) (lf 1319071) (lf 1319071)) (node (lf 140200686117051) (lf 900825484228100160) (lf 140200686117051) (lf 140200686117051)) (node (lf 843877) (lf 140750642249740) (lf 843877) (lf 843877)) (node (lf 3293455) (lf 1153035866433257532) (lf 3293455) (lf 3293455))) (node (node (lf 92919941079177) (lf 1144026465202847820) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 122607894986764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960348811304) (lf 1062952876890751036) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3391829))) (node (node (node (lf 2617319431) (lf 756694358199435294) (lf 2617319431) (lf 2617319431)) (node (lf 7717969971) (lf 8264961092519480180776) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192781) (lf 882780298318807048) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 828753594659766310) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 936836693155233928) (lf 1008908582051905594) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 94905178124558541550665754) (lf 8855301946572114755638) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007699) (lf 765702099425329164) (lf 1007699) (lf 1007699)) (node (lf 1711434936395595868) (lf 140751447654448) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 15100813457) (lf 927833891879370792) (lf 15100813457) (lf 15100813457)) (node (lf 17114325151) (lf 8855446067257749012544) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 1062927584633159694) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 1153051260133146692) (lf 3326247) (lf 3326247))) (node (node (lf 12550774955) (lf 6715389548831227346974) (lf 12550774955) (lf 12550774955)) (node (lf 128107132035269) (lf 1004400584444756004) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 140753058922600) (lf 7449976939) (lf 7449976939)) (lf 3490145))) (node (node (node (lf 1188989886728839172) (lf 1144003926154002462) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 7852236837) (lf 1144006672785244200) (lf 7852236837) (lf 7852236837)) (node (lf 114912724066449) (lf 7674584199774221926408) (lf 114912724066449) (lf 114912724066449)) (node (lf 1990771) (lf 801734195516145706) (lf 1990771) (lf 1990771))) (node (node (lf 1515671) (lf 1080971125838446656) (lf 1515671) (lf 1515671)) (node (lf 9224218816401005428890) (lf 1144014369366638646) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1663131) (lf 93461709930508) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106334) (lf 8707718984583891894322) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1026915284316102818) (lf 900819990696493110) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 141300197728417) (lf 9372026963314640552008) (lf 141300197728417) (lf 141300197728417)) (node (lf 15906709733) (lf 855775199403425830) (lf 15906709733) (lf 15906709733)) (lf 3424567)) (node (node (lf 33538124898317) (lf 7084387480700872769566) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893197963) (lf 93464058789930) (lf 13893197963) (lf 13893197963)) (node (lf 7584194605) (lf 7010528450110397169700) (lf 7584194605) (lf 7584194605)) (lf 3342701))) (node (node (node (lf 11476885643) (lf 918828892922937388) (lf 11476885643) (lf 11476885643)) (node (lf 101717107859607) (lf 7527172396562072010796) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990867) (lf 7674647250169005228040) (lf 1990867) (lf 1990867)) (node (lf 2023655) (lf 1153029268155433002) (lf 2023655) (lf 2023655))) (node (node (lf 1548443) (lf 1080976073842098252) (lf 1548443) (lf 1548443)) (node (lf 12953559213) (lf 7600977394952135344186) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 17180262412) (lf 778271) (lf 778271)) (node (lf 3252619) (lf 8707718987882426777656) (lf 3252619) (lf 3252619))) (node (node (lf 57727112241189) (lf 918839886764146752) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 1144037459110920276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 846774597218435122) (lf 7449927719) (lf 7449927719)) (lf 3408201)) (node (node (lf 130304812884139) (lf 7600959365160463040542) (lf 130304812884139) (lf 130304812884139)) (node (lf 990906280989769924) (lf 122608163455024) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856929871) (lf 6936777502612443775012) (lf 62129856929871) (lf 62129856929871)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 107214867136570) (lf 1597575) (lf 1597575)) (node (lf 130854635782286) (lf 6715389554328785485864) (lf 130854635782286) (lf 130854635782286)) (node (lf 8781650092566125297806) (lf 1098994319904112696) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946225) (lf 8560226089090658467876) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113810124972175) (lf 1080963977066709046) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515703) (lf 7379535399074901999670) (lf 1515703) (lf 1515703)) (node (lf 2023647) (lf 1062927584632881164) (lf 2023647) (lf 2023647)) (node (lf 140753864818872) (lf 1044938474622779440) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 10805829777) (lf 900806796556959774) (lf 10805829777) (lf 10805829777)) (node (lf 12953575583) (lf 7600977398250670227520) (lf 12953575583) (lf 12953575583)) (node (lf 843811) (lf 1071986461069115404) (lf 843811) (lf 843811)) (node (lf 3473695) (lf 9003074060844199149628) (lf 3473695) (lf 3473695))) (node (node (lf 101716168319113) (lf 1144027564714475598) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 17181597708) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257833) (lf 936853186835775550) (lf 15638257833) (lf 15638257833)) (lf 3539285))) (node (node (node (lf 9597689991) (lf 878301993499017246) (lf 9597689991) (lf 9597689991)) (node (lf 1089973376620322978) (lf 837761895305265192) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858317001) (lf 639585917098639368) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192074449) (lf 140748628820006) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114359947894920) (lf 1144021520219095098) (lf 114359947894920) (lf 114359947894920)) (node (lf 138001528627387) (lf 8265042165009354391606) (lf 138001528627387) (lf 138001528627387)) (node (lf 104576584825608356753915930) (lf 846766893925957644) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1711431637323710524) (lf 6936804531906789441586) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 352291) (lf 1144006673993547816) (lf 352291) (lf 352291)) (node (lf 35738356260913) (lf 8265060189303468556360) (lf 35738356260913) (lf 35738356260913)) (node (lf 1597603) (lf 8707800029585975410702) (lf 1597603) (lf 1597603)) (node (lf 3309867) (lf 1153051260938453072) (lf 3309867) (lf 3309867))) (node (node (lf 12550758539) (lf 774706002963824670) (lf 12550758539) (lf 12550758539)) (node (lf 1044949476249747652) (lf 1004406082002976804) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8255266859) (lf 140753461575790) (lf 8255266859) (lf 8255266859)) (lf 3195235))) (node (node (node (lf 11342585993) (lf 864783498371137576) (lf 11342585993) (lf 11342585993)) (node (lf 1499191) (lf 8264961094718503436332) (lf 1499191) (lf 1499191)) (node (lf 132506252353737) (lf 7674593206973476683784) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577880243) (lf 882798990016774186) (lf 16577880243) (lf 16577880243))) (node (node (lf 1515657) (lf 927851485340483656) (lf 1515657) (lf 1515657)) (node (lf 35738222026797) (lf 7379562422871689527354) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321749) (lf 855777391849848844) (lf 6510321749) (lf 6510321749)) (node (lf 9408965512754617893054) (lf 8781587025672157134898) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10847144912192706764834) (lf 1008906381753581622) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 9445602264933595545760) (lf 9371873843126332932172) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443613413) (lf 1062942981286101034) (lf 16443613413) (lf 16443613413)) (lf 3506491)) (node (node (lf 26941055082509) (lf 837756397747126302) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 950362886877184042) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873069) (lf 1153014974101405732) (lf 132507057873069) (lf 132507057873069)) (lf 3375473))) (node (node (node (lf 1207006482449645572) (lf 107213927120940) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7010591510958326464662) (lf 9371846803936382615596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262509879364) (lf 7010609499510527197192) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114783975) (lf 1153052357899960362) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302559) (lf 1144027568137027662) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 9371864826031473524794) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826975) (lf 1098976173398310924) (lf 1826975) (lf 1826975)) (node (lf 3211529) (lf 9002947957855609290808) (lf 3211529) (lf 3211529))) (node (node (lf 57728185999399) (lf 1080969473349779520) (lf 57728185999399) (lf 57728185999399)) (node (lf 112163609419970) (lf 950352988990685192) (lf 112163609419970) (lf 112163609419970)) (node (lf 15638257831) (lf 1098976176351641650) (lf 15638257831) (lf 15638257831)) (lf 3195211)) (node (node (lf 129754989961386) (lf 9371846796239801221150) (lf 129754989961386) (lf 129754989961386)) (node (lf 1062970472298815684) (lf 17181597744) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13503521126143666995278) (lf 1153019372147982372) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3539325)))) (node (node (node (node (lf 872488965) (lf 112163273441356) (lf 872488965) (lf 872488965)) (node (lf 62126769446957) (lf 7527046293573482151976) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523156041) (lf 140751649865788) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695729) (lf 1153035864822644772) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671480967) (lf 864793393975787578) (lf 10671480967) (lf 10671480967)) (node (lf 1515689) (lf 8264979114614571089974) (lf 1515689) (lf 1515689)) (node (lf 2023575) (lf 97867272699916) (lf 2023575) (lf 2023575)) (node (lf 8523833403) (lf 1044939574134423600) (lf 8523833403) (lf 8523833403))) (node (node (lf 123705863954577) (lf 1008893187614048286) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015911309471) (lf 9371864829330008408128) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990885) (lf 140753863868428) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 8781587032269226901566) (lf 3195173) (lf 3195173))) (node (node (lf 1044928033423917192) (lf 1080987065535823968) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485877828) (lf 116011228725310) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241449) (lf 1098982773421408318) (lf 15638241449) (lf 15638241449)) (lf 3359067))) (node (node (node (lf 11208351879) (lf 900827138461597726) (lf 11208351879) (lf 11208351879)) (node (lf 3825623077) (lf 900812290088566824) (lf 3825623077) (lf 3825623077)) (node (lf 123709085573321) (lf 855771899257929736) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419347153) (lf 8560118003799113007142) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1302679) (lf 918841539252813888) (lf 1302679) (lf 1302679)) (node (lf 105015911276715) (lf 918834385179476022) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 1044925280483049484) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 8781478939281100046386) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1400995) (lf 918828891647868972) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 8265069196502723313736) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 828752502127525924) (lf 7852597349) (lf 7852597349)) (node (lf 3211569) (lf 1153055660864077932) (lf 3211569) (lf 3211569))) (node (node (lf 1417261) (lf 6863008537417445982238) (lf 1417261) (lf 1417261)) (node (lf 1044949476249731208) (lf 1062965521542905892) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726059) (lf 7674593222366639472676) (lf 15906726059) (lf 15906726059)) (lf 3178857))) (node (node (node (lf 900812294115631238) (lf 1008913530189774888) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 34638307680295) (lf 837764094328520748) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609906966728) (lf 1153014972222357512) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7852679253) (lf 8707664936990316838954) (lf 7852679253) (lf 7852679253))) (node (node (lf 2080595979) (lf 1080973874818842696) (lf 2080595979) (lf 2080595979)) (node (lf 4094124077) (lf 8265006138411358617658) (lf 4094124077) (lf 4094124077)) (node (lf 761941) (lf 101158828245004) (lf 761941) (lf 761941)) (node (lf 141304358904001) (lf 1153055656971763762) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15503532199) (lf 900822189719748666) (lf 15503532199) (lf 15503532199)) (node (lf 1597507) (lf 8855446073854818779212) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 103364830920752) (lf 16443547813) (lf 16443547813)) (lf 3408193)) (node (node (lf 59926672416781) (lf 7379562407478526738462) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 1071972721200316458) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 855774093315014692) (lf 130307497500845) (lf 130307497500845)) (lf 3482023))) (node (node (node (lf 1207006484530044932) (lf 1144021519279570988) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 9076653869361651826838) (lf 8855355984270085161004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680007) (lf 7674701293364533772296) (lf 680007) (lf 680007)) (node (lf 16577896633) (lf 1098976173398310960) (lf 16577896633) (lf 16577896633))) (node (node (lf 10551960982613777399822) (lf 139651063988308) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956063) (lf 1008908577555513402) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 1062950674377408524) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178765) (lf 7674701321951836094524) (lf 3178765) (lf 3178765))) (node (node (lf 57727649128485) (lf 109960827142216) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 950373879711924232) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 882806692772347960) (lf 16577781927) (lf 16577781927)) (lf 3359055)) (node (node (lf 11476983951) (lf 8855355976573503766558) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465414) (lf 1004407182454145074) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735759) (lf 8560118002699601379364) (lf 140203907735759) (lf 140203907735759)) (lf 3441023))))) (node (node (node (node (node (lf 90117) (lf 89620802043934) (lf 90117) (lf 90117)) (node (lf 12819161231) (lf 9371873817837565493278) (lf 12819161231) (lf 12819161231)) (node (lf 114912858300615) (lf 140751649783858) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773452495) (lf 8560136017098110894116) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 87420906365067) (lf 900827140072210486) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737953558569) (lf 1008900880974118956) (lf 35737953558569) (lf 35737953558569)) (node (lf 581655) (lf 9002947931467330224136) (lf 581655) (lf 581655)) (node (lf 17248985273) (lf 1044936275599491120) (lf 17248985273) (lf 17248985273))) (node (node (lf 8191210140627843104910) (lf 1144046257687216240) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691405495) (lf 9372026955618059157562) (lf 106115691405495) (lf 106115691405495)) (node (lf 1013431976714698912) (lf 1062952873400696844) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162383) (lf 8707746011679214305340) (lf 3162383) (lf 3162383))) (node (node (lf 57728186064937) (lf 112159850397772) (lf 57728186064937) (lf 57728186064937)) (node (lf 13490512007) (lf 116009885581324) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960349040680) (lf 140749837697080) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3211601))) (node (node (node (lf 4630814725) (lf 131954482741360) (lf 4630814725) (lf 4630814725)) (node (lf 1369155863667154984) (lf 9371720700947792756776) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62128917192783) (lf 1099008066416705644) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 1153052357497307172) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 114909770817679) (lf 918841538850160698) (lf 114909770817679) (lf 114909770817679)) (node (lf 34638576050203) (lf 7600923349557583544374) (lf 34638576050203) (lf 34638576050203)) (node (lf 761931) (lf 134151156957196) (lf 761931) (lf 761931)) (node (lf 16846250171) (lf 1044949469739221040) (lf 16846250171) (lf 16846250171))) (node (node (lf 15100813457) (lf 864783497096069160) (lf 15100813457) (lf 15100813457)) (node (lf 12819292319) (lf 1008911876090396736) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 846754799298150414) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 1153052359242137662) (lf 3211559) (lf 3211559))) (node (node (lf 10994736881380184383522) (lf 7084306415907579953182) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107132035271) (lf 116009482977316) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638012073) (lf 140751448309840) (lf 15638012073) (lf 15638012073)) (lf 3408225))) (node (node (node (lf 1188972292462395396) (lf 1008913529518686238) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4094107685) (lf 927833887852838952) (lf 4094107685) (lf 4094107685)) (node (lf 132505178595473) (lf 6125057697579801018376) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731837136) (lf 1153025969352065062) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12282159239) (lf 1008911880586788928) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 8265069186607118663734) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056403) (lf 91262686642188) (lf 2056403) (lf 2056403)) (node (lf 141304358953151) (lf 8707709977384637136946) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 125905692598437) (lf 1144008873016803372) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744829) (lf 1144024264971288648) (lf 141300197744829) (lf 141300197744829)) (node (lf 7315693605) (lf 1062939682751217700) (lf 7315693605) (lf 7315693605)) (lf 3424565)) (node (node (lf 33538124898341) (lf 8264961087021922041886) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772262603) (lf 140752454975524) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 6567806592340562624548) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178861))) (node (node (node (lf 10403045515) (lf 878304193461829676) (lf 10403045515) (lf 10403045515)) (node (lf 135802102669491) (lf 864785692092792876) (lf 135802102669491) (lf 135802102669491)) (node (lf 8855446076609772716176) (lf 1062924286098276360) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8523800631) (lf 8707709972986590625834) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550660251) (lf 112163272949836) (lf 12550660251) (lf 12550660251)) (node (lf 106115557187757) (lf 8265042167208377647162) (lf 106115557187757) (lf 106115557187757)) (node (lf 794719) (lf 129749620228108) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 9002857885863061717048) (lf 3187075) (lf 3187075))) (node (node (lf 26940786663461) (lf 1080966174814896186) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 9371954909019137376334) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 134151156957232) (lf 7047274535) (lf 7047274535)) (lf 3195205)) (node (node (lf 90673421238059478307651620) (lf 8855301933377975222302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960662733) (lf 116010825220144) (lf 130306960662733) (lf 130306960662733)) (node (lf 1067481769849749676) (lf 1098968476816900132) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100066498052150) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 104465014505614) (lf 8855446048566051340318) (lf 104465014505614) (lf 104465014505614)) (node (lf 131405666967695) (lf 1044957721445335096) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 1153025969217847332) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 107214598209590) (lf 9731956871) (lf 9731956871)) (node (lf 12953526455) (lf 9371954890327439704108) (lf 12953526455) (lf 12953526455)) (node (lf 2023635) (lf 738668406630367244) (lf 2023635) (lf 2023635)) (node (lf 140753999134904) (lf 855787287454646320) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 10805829777) (lf 819742003264143390) (lf 10805829777) (lf 10805829777)) (node (lf 12953575607) (lf 8265042170506912530496) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 1062963868517138444) (lf 876645) (lf 876645)) (node (lf 3326223) (lf 8707908141265799938108) (lf 3326223) (lf 3326223))) (node (node (lf 128104447402149) (lf 113259362025550) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 116011093688332) (lf 1646665) (lf 1646665)) (node (lf 13282160193960214593576) (lf 1071960076145508412) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3424597))) (node (node (node (lf 1543626759) (lf 878294296917508126) (lf 1543626759) (lf 1543626759)) (node (lf 7718002739) (lf 8855256902879259574312) (lf 7718002739) (lf 7718002739)) (node (lf 62128917192777) (lf 936823494652559368) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363565) (lf 936839987327270950) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 114358941237384) (lf 1008913531397734458) (lf 114358941237384) (lf 114358941237384)) (node (lf 94905178124558541550600218) (lf 9371810780636921724982) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007691) (lf 90163174998028) (lf 1007691) (lf 1007691)) (node (lf 1711434936395595836) (lf 1071986461069115440) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 15101075617) (lf 92368641097768) (lf 15101075617) (lf 15101075617)) (node (lf 9371810785588751548574) (lf 9371954901322555981888) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925283) (lf 8707709957593427836942) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 8707908152260916215888) (lf 3162411) (lf 3162411))) (node (node (lf 11611234443) (lf 7379472335485979164702) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 950360687451242532) (lf 114912455598217) (lf 114912455598217)) (node (lf 8255283307) (lf 1071986464424575084) (lf 8255283307) (lf 8255283307)) (lf 3514795))) (node (node (node (lf 9731907719) (lf 1144021518340046878) (lf 9731907719) (lf 9731907719)) (node (lf 11363716799950966112292) (lf 8855446054063609479208) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 132506252353741) (lf 8560027915313891016712) (lf 132506252353741) (lf 132506252353741)) (node (lf 7852679219) (lf 828755793683021866) (lf 7852679219) (lf 7852679219))) (node (node (lf 12416376969) (lf 1144019869408149568) (lf 12416376969) (lf 12416376969)) (node (lf 9224227823600260169882) (lf 8855446061760190873654) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056347) (lf 801734195516096524) (lf 2056347) (lf 2056347)) (node (lf 9445881521099733975230) (lf 9002866889763781591090) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125355601207458) (lf 918834389206007862) (lf 125355601207458) (lf 125355601207458)) (node (lf 141300197695649) (lf 927853679062138956) (lf 141300197695649) (lf 141300197695649)) (node (lf 16443580645) (lf 140748629737510) (lf 16443580645) (lf 16443580645)) (lf 3178809)) (node (node (lf 59927477723179) (lf 7379535385880762466334) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772246155) (lf 116009885630506) (lf 15772246155) (lf 15772246155)) (node (lf 62129722466349) (lf 7674611236765148987428) (lf 62129722466349) (lf 62129722466349)) (lf 3162479))) (node (node (node (lf 13624500363) (lf 918841537910636588) (lf 13624500363) (lf 13624500363)) (node (lf 105015642841255) (lf 7600959372857044434988) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 7010591485112017682440) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023607) (lf 1153035865225297962) (lf 2023607) (lf 2023607))) (node (node (lf 1548449) (lf 1144026468625399884) (lf 1548449) (lf 1548449)) (node (lf 105565801365676) (lf 918836584202731578) (lf 105565801365676) (lf 105565801365676)) (node (lf 1843423) (lf 828760191729549324) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 1153025970560024632) (lf 3350935) (lf 3350935))) (node (node (lf 31339370061863) (lf 927847086018904128) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115941660810297348) (lf 1144046255204073556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 855781796473192498) (lf 16040927463) (lf 16040927463)) (lf 3424585)) (node (node (lf 130304812884133) (lf 900806792530427934) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697860) (lf 116011227922480) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856897103) (lf 7674647265562168016932) (lf 62129856897103) (lf 62129856897103)) (lf 3441021)))) (node (node (node (node (lf 1335435) (lf 105564056191040) (lf 1335435) (lf 1335435)) (node (lf 130854635749518) (lf 6862963506918730334248) (lf 130854635749518) (lf 130854635749518)) (node (lf 8781650092566125265038) (lf 140752455139384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913457) (lf 8707800041680603316260) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13892722831) (lf 1080971125167358006) (lf 13892722831) (lf 13892722831)) (node (lf 12953526441) (lf 7527109351664846848054) (lf 12953526441) (lf 12953526441)) (node (lf 1826967) (lf 90170691190796) (lf 1826967) (lf 1826967)) (node (lf 2056315) (lf 1062952873400696880) (lf 2056315) (lf 2056315))) (node (node (lf 12953329823) (lf 918821195066474526) (lf 12953329823) (lf 12953329823)) (node (lf 17114341567) (lf 918839882737614912) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 1099008059235991564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 1153051259596275772) (lf 3490079) (lf 3490079))) (node (node (lf 128105521160357) (lf 123154966773844) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 17181696012) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 1044939577892864062) (lf 128108608430249) (lf 128108608430249)) (lf 3424599))) (node (node (node (lf 11208302727) (lf 837759151492251678) (lf 11208302727) (lf 11208302727)) (node (lf 133053122240674) (lf 864783493069537320) (lf 133053122240674) (lf 133053122240674)) (node (lf 123709085573325) (lf 7674485120582419595272) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419363537) (lf 1153019372282200102) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1812127763) (lf 900825489529700416) (lf 1812127763) (lf 1812127763)) (node (lf 103916399648939) (lf 8855337975369133785142) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827037) (lf 855774093314916364) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 7010591508201761865778) (lf 2089087) (lf 2089087))) (node (node (lf 417827) (lf 819749699845537836) (lf 417827) (lf 417827)) (node (lf 35738356228145) (lf 8855355999663247949896) (lf 35738356228145) (lf 35738356228145)) (node (lf 8929278100447367282850) (lf 765702107344224292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326251) (lf 1153052360450097232) (lf 3326251) (lf 3326251))) (node (node (lf 15772115115) (lf 8264916051025648255006) (lf 15772115115) (lf 15772115115)) (node (lf 936859236700815496) (lf 950373881590972452) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 140753864228980) (lf 16040960235) (lf 16040960235)) (lf 3228003))) (node (node (node (lf 13490069641) (lf 878307491728326696) (lf 13490069641) (lf 13490069641)) (node (lf 34638441930803) (lf 8855256905078282829868) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085524113) (lf 8560036922513145774088) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846315699) (lf 1062942977795948586) (lf 16846315699) (lf 16846315699))) (node (node (lf 12416458889) (lf 927851487487967304) (lf 12416458889) (lf 12416458889)) (node (lf 4362575931) (lf 7527136375461634375738) (lf 4362575931) (lf 4362575931)) (node (lf 6510321741) (lf 1062942977795899404) (lf 6510321741) (lf 6510321741)) (node (lf 17249067249) (lf 1153035865762168882) (lf 17249067249) (lf 17249067249))) (node (node (lf 10847144904496058220550) (lf 1080963975791640630) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1153027620231151776) (lf 1008918473160163404) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906676933) (lf 140748898172970) (lf 15906676933) (lf 15906676933)) (lf 3522875)) (node (node (lf 59926672416805) (lf 8264979101420431556638) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 950367284923760682) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 801730896981262372) (lf 130307900154029) (lf 130307900154029)) (lf 3408241))) (node (node (node (lf 9887797121270128132100) (lf 1008900885470511148) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653869361651925158) (lf 7600977387255553949740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729159) (lf 7674692286165279014920) (lf 729159) (lf 729159)) (node (lf 17114783927) (lf 828760191729549360) (lf 17114783927) (lf 17114783927))) (node (node (lf 34636696870927) (lf 123158389325908) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823350956091) (lf 927843783457488954) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 140749434142732) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 1153035866164822072) (lf 3227913) (lf 3227913))) (node (node (lf 57727112241161) (lf 1144019868133081152) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026932878649893058) (lf 74772361117704) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577847527) (lf 140749435043890) (lf 16577847527) (lf 16577847527)) (lf 3375437)) (node (node (lf 1062952877763674276) (lf 7600977379558972555294) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1695823) (lf 17181696048) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541573198) (lf 6936804524210208047140) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3359103)))) (node (node (node (node (lf 2483101701) (lf 10939924564) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446953) (lf 7600833269868454576168) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412365) (lf 140750105600060) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722499121) (lf 1153049058962374692) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13892706439) (lf 878307492936286266) (lf 13892706439) (lf 13892706439)) (node (lf 1531963) (lf 8855274924974350483510) (lf 1531963) (lf 1531963)) (node (lf 1108007568218308758) (lf 101165807632396) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17114816755) (lf 1062953972912341040) (lf 17114816755) (lf 17114816755))) (node (node (lf 1319057) (lf 1080950781652107294) (lf 1319057) (lf 1319057)) (node (lf 140200551866551) (lf 927847081992372288) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876163) (lf 140748226936846) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 1153049060707205182) (lf 3227941) (lf 3227941))) (node (node (lf 1044936279962468488) (lf 1144037460319125600) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99135164195684672269221896) (lf 122608298491966) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108474212521) (lf 936856485370658884) (lf 128108474212521) (lf 128108474212521)) (lf 3391835))) (node (node (node (lf 13355835527) (lf 918841536971112478) (lf 13355835527) (lf 13355835527)) (node (lf 7852204083) (lf 8265042157312772997160) (lf 7852204083) (lf 7852204083)) (node (lf 132505178595529) (lf 936836692550746120) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419314385) (lf 1153022670817132582) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1237127) (lf 927847087293972544) (lf 1237127) (lf 1237127)) (node (lf 105015911211163) (lf 8265060179407863906358) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810587) (lf 1062939679260966924) (lf 1810587) (lf 1810587)) (node (lf 14093884494345342271550) (lf 9002839868166017318962) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1466531) (lf 927836090902626348) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 8855365006862502707272) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 846766900637040676) (lf 7047258181) (lf 7047258181)) (lf 3244337)) (node (node (lf 26941055131685) (lf 7084369466302363254814) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 1062972118612672548) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 8560036937906308562980) (lf 16846282987) (lf 16846282987)) (lf 3211625))) (node (node (node (lf 1138699) (lf 1080971124227833896) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 8264979109117012951084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8265082710607389065360) (lf 846751500763267080) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852564565) (lf 9002812842170206535722) (lf 7852564565) (lf 7852564565))) (node (node (lf 3959676955) (lf 1144024267454660680) (lf 3959676955) (lf 3959676955)) (node (lf 4362575917) (lf 8855301948771138011194) (lf 4362575917) (lf 4362575917)) (node (lf 761933) (lf 103358119936012) (lf 761933) (lf 761933)) (node (lf 17248952545) (lf 7010609525898806263864) (lf 17248952545) (lf 17248952545))) (node (node (lf 12282290311) (lf 918836588229263418) (lf 12282290311) (lf 12282290311)) (node (lf 565315) (lf 9371954907919625748556) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 104464342564912) (lf 15369543845) (lf 15369543845)) (lf 3473729)) (node (node (lf 33538124849165) (lf 7527136360068471586846) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 1098994318964588586) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080994218402152652) (lf 936838887815643172) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3506545))) (node (node (node (lf 1171471) (lf 837769597188259894) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 9371864818334892130348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974931) (lf 7674728314962298044424) (lf 974931) (lf 974931)) (node (lf 17249001705) (lf 140749434142768) (lf 17249001705) (lf 17249001705))) (node (node (lf 10551960982613777367054) (lf 1080987066810892384) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638576148511) (lf 1080966172667183162) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457348688) (lf 1098979471933243404) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195149) (lf 8560145037491505184828) (lf 3195149) (lf 3195149))) (node (node (lf 31338833158153) (lf 1008916277358231624) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302198343) (lf 1004417075240370184) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 936849888300892216) (lf 15503777959) (lf 15503777959)) (lf 3408207)) (node (node (lf 16040419495) (lf 9371864810638310735902) (lf 16040419495) (lf 16040419495)) (node (lf 100948774286038799349235726) (lf 1004417078058942514) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114734831) (lf 8707691955289546227748) (lf 17114734831) (lf 17114734831)) (lf 3473791))))) (node (node (node (node (node (lf 90119) (lf 107212988088350) (lf 90119) (lf 90119)) (node (lf 16040583335) (lf 1008893184392724510) (lf 16040583335) (lf 16040583335)) (node (lf 131405666967755) (lf 140752455090226) (lf 131405666967755) (lf 131405666967755)) (node (lf 17114718439) (lf 8707709969688055742500) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956875) (lf 918841538581725238) (lf 9731956875) (lf 9731956875)) (node (lf 4362543145) (lf 1080958476085788716) (lf 4362543145) (lf 4362543145)) (node (lf 974871) (lf 1153035862943596552) (lf 974871) (lf 974871)) (node (lf 16443580601) (lf 1062950674377408560) (lf 16443580601) (lf 16443580601))) (node (node (lf 8191210140627843072142) (lf 1144046259834699888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575611) (lf 7527172407557188288576) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564941984) (lf 140750105313292) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211535) (lf 1153029269363392572) (lf 3211535) (lf 3211535))) (node (node (lf 57727649128457) (lf 1008918476381487180) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503843527) (lf 14160363532) (lf 15503843527) (lf 15503843527)) (node (lf 108807456308923179341512744) (lf 855787294031331388) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342673))) (node (node (node (lf 1105927) (lf 139648916652158) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 7084369471799921393704) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 140753864646772) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488242360368) (lf 1153055656032239652) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 114909770817673) (lf 102265520816186) (lf 114909770817673) (lf 114909770817673)) (node (lf 94902964506261946789871642) (lf 864791189650931766) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007709) (lf 17181179916) (lf 1007709) (lf 1007709)) (node (lf 1144052310303654074) (lf 1062963868517138480) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 15101075617) (lf 900812294115098664) (lf 15101075617) (lf 15101075617)) (node (lf 17114325175) (lf 1080969471202066496) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 882783596853985294) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 1153055657777070142) (lf 3227943) (lf 3227943))) (node (node (lf 10994736873683535806474) (lf 756691604454309918) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912455614601) (lf 122606552743972) (lf 114912455614601) (lf 114912455614601)) (node (lf 8855486620552901755048) (lf 1062977066146562152) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440993))) (node (node (node (lf 9740205152082650513412) (lf 1080953531370700830) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7852236857) (lf 1008898681950863400) (lf 7852236857) (lf 7852236857)) (node (lf 123709085556937) (lf 738665108900970504) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153054011731804368) (lf 8560226090190170095654) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1319063) (lf 1008913531800387648) (lf 1319063) (lf 1319063)) (node (lf 9224227824150620029082) (lf 1008906378532257846) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728667) (lf 1062940778772611084) (lf 1728667) (lf 1728667)) (node (lf 141304358887615) (lf 9002857882564526833714) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 94569275629730) (lf 837769595913191478) (lf 94569275629730) (lf 94569275629730)) (node (lf 141300197744801) (lf 8855446071655795523656) (lf 141300197744801) (lf 141300197744801)) (node (lf 7852564517) (lf 1098968479770247204) (lf 7852564517) (lf 7852564517)) (lf 3359031)) (node (node (lf 24741897609229) (lf 8855256897381701435422) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 950352991003951142) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 6789167521225479897124) (lf 1941613) (lf 1941613)) (lf 3244397))) (node (node (node (lf 11476787339) (lf 900814494413422636) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091751) (lf 8265006130714777223212) (lf 105015777091751) (lf 105015777091751)) (node (lf 696403) (lf 1071931485487235080) (lf 696403) (lf 696403)) (node (lf 2023667) (lf 1153024870108856362) (lf 2023667) (lf 2023667))) (node (node (lf 12550627467) (lf 1008918477656555596) (lf 12550627467) (lf 12550627467)) (node (lf 12953559227) (lf 8855337977568157040698) (lf 12953559227) (lf 12953559227)) (node (lf 778319) (lf 130849266073612) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 1153024871048380472) (lf 3219847) (lf 3219847))) (node (node (lf 31338833174565) (lf 1144016569598197818) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 9372026966613175435342) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 17181179952) (lf 7986864231) (lf 7986864231)) (lf 3227973)) (node (node (lf 103915460059301) (lf 9371810767442782191646) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960629957) (lf 122607894986800) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994217999302828) (lf 140748494602276) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 107214598701110) (lf 1138823) (lf 1138823)) (node (lf 130854635782310) (lf 9371954882630858309662) (lf 130854635782310) (lf 130854635782310)) (node (lf 8781650092566125297862) (lf 1062972119954849848) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 8707745998485074772004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113809185431687) (lf 1008906383028650038) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416639145) (lf 9372026947921477763116) (lf 12416639145) (lf 12416639145)) (node (lf 1728663) (lf 78068546912268) (lf 1728663) (lf 1728663)) (node (lf 135256306679992) (lf 882808885621522480) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12953329823) (lf 837756401773658142) (lf 12953329823) (lf 12953329823)) (node (lf 106115691372703) (lf 8855337980866691924032) (lf 106115691372703) (lf 106115691372703)) (node (lf 876647) (lf 140751447654412) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 1153049060572987452) (lf 3359007) (lf 3359007))) (node (node (lf 128105521160359) (lf 1008919575893114958) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 122608163454988) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 1098981673909780540) (lf 16175145191) (lf 16175145191)) (lf 3473749))) (node (node (node (lf 2617368583) (lf 878296495940796446) (lf 2617368583) (lf 2617368583)) (node (lf 133603213631667) (lf 7084387486198430908456) (lf 133603213631667) (lf 133603213631667)) (node (lf 12396716465226540220488) (lf 1062924286097981448) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192107217) (lf 1044926379994775590) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114359947894926) (lf 1080971125435793466) (lf 114359947894926) (lf 114359947894926)) (node (lf 105016045559987) (lf 7600959378354602573878) (lf 105016045559987) (lf 105016045559987)) (node (lf 614427) (lf 801730896981164044) (lf 614427) (lf 614427)) (node (lf 1711434936395464764) (lf 1099008059235991600) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 303139) (lf 1008898685172187176) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 9372026958916594040896) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1153024868229808142) (lf 1990851) (lf 1990851)) (node (lf 3195179) (lf 1153049061915164752) (lf 3195179) (lf 3195179))) (node (node (lf 15772000427) (lf 7527046288075924013086) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 1004403882979688484) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 1099008062188847212) (lf 7315742763) (lf 7315742763)) (lf 3539297))) (node (node (node (lf 11342520455) (lf 774711505823563816) (lf 11342520455) (lf 11342520455)) (node (lf 1387172460931514418) (lf 9371954888128416448552) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 123709085556881) (lf 1153011673687425032) (lf 123709085556881) (lf 123709085556881)) (node (lf 16846332147) (lf 846770192460939306) (lf 16846332147) (lf 16846332147))) (node (node (lf 1319049) (lf 1144021520621748288) (lf 1319049) (lf 1319049)) (node (lf 1548349) (lf 9371954895824997842998) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 828755793682972684) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099197104318) (lf 1153025970157371442) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125355869642914) (lf 927841588460765238) (lf 125355869642914) (lf 125355869642914)) (node (lf 869299194305118368) (lf 8265069198701746569292) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241477) (lf 93469226172458) (lf 15638241477) (lf 15638241477)) (lf 3359035)) (node (node (lf 59926403964941) (lf 7527109338470707314718) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634004080183119200394) (lf 950357389318963242) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315497005) (lf 8707628904894762926116) (lf 7315497005) (lf 7315497005)) (lf 3211631))) (node (node (node (lf 909820593553129611) (lf 927848737165393964) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015642742935) (lf 8265042159511796252716) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544200349672429731908) (lf 7674674271766769500168) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17114783987) (lf 9003074050948594499626) (lf 17114783987) (lf 17114783987))) (node (node (lf 1810621) (lf 113262784577614) (lf 1810621) (lf 1810621)) (node (lf 1564735) (lf 8265060181606887161914) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 936846584397053964) (lf 1827023) (lf 1827023)) (node (lf 3514795) (lf 8707800052675719594040) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663433) (lf 105562780631104) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 9372026976508780085344) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 936846589766008882) (lf 16577798375) (lf 16577798375)) (lf 3457353)) (node (node (lf 103365704237220) (lf 8265042151815214858270) (lf 103365704237220) (lf 103365704237220)) (node (lf 1062970472298815690) (lf 127558314950704) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826572574799) (lf 8707664933691781955620) (lf 69826572574799) (lf 69826572574799)) (lf 3473789)))) (node (node (node (node (lf 1597579) (lf 107215269789760) (lf 1597579) (lf 1597579)) (node (lf 35737416605737) (lf 7084324435803647606824) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092016033906830) (lf 855787288863948860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856716849) (lf 8781587017975575740452) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671480971) (lf 1144014371850010678) (lf 10671480971) (lf 10671480971)) (node (lf 12953526441) (lf 7600896327959819272246) (lf 12953526441) (lf 12953526441)) (node (lf 2023623) (lf 93469226123276) (lf 2023623) (lf 2023623)) (node (lf 1040507) (lf 1071960072789655600) (lf 1040507) (lf 1040507))) (node (node (lf 15100813471) (lf 927828394321231902) (lf 15100813471) (lf 15100813471)) (node (lf 140200686117023) (lf 8265060184905422045248) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 140753326931980) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 1153052359107919932) (lf 3522847) (lf 3522847))) (node (node (lf 128104447385737) (lf 131951059927124) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 116009886548010) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145189) (lf 1062953976402378814) (lf 16175145189) (lf 16175145189)) (lf 3490135))) (node (node (node (lf 13355786375) (lf 878304192522305566) (lf 13355786375) (lf 13355786375)) (node (lf 133053390676130) (lf 8265006128515753967656) (lf 133053390676130) (lf 133053390676130)) (node (lf 132505178595533) (lf 738678308946083848) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347177) (lf 7010591501604692099110) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237015) (lf 900827140743299136) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 9371846809433940754486) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810643) (lf 882795691481792524) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529118) (lf 7674674294856513683506) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351843) (lf 864785696119324716) (lf 1351843) (lf 1351843)) (node (lf 35738222010417) (lf 9371864833728054919240) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876069) (lf 90170691289124) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 1153055658985029712) (lf 3457325) (lf 3457325))) (node (node (lf 15771984011) (lf 8855211861385427648542) (lf 15771984011) (lf 15771984011)) (node (lf 1044945627757707400) (lf 1004417077119418404) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846266603) (lf 747687701318516772) (lf 16846266603) (lf 16846266603)) (lf 3309923))) (node (node (node (lf 110512261177481) (lf 92369916166184) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339772796967) (lf 9371765739143089799212) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178546321) (lf 1153012773199069192) (lf 132505178546321) (lf 132505178546321)) (node (lf 9224480056519836713138) (lf 140748897255466) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165808402568) (lf 109964249694280) (lf 101165808402568) (lf 101165808402568)) (node (lf 4094124077) (lf 7600923351756606799930) (lf 4094124077) (lf 4094124077)) (node (lf 794717) (lf 140748897206284) (lf 794717) (lf 794717)) (node (lf 17249067233) (lf 9003074055346641010738) (lf 17249067233) (lf 17249067233))) (node (node (lf 88859811120682653817520134) (lf 1144014370574942262) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231119008) (lf 1080976068271833164) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676901) (lf 97867272699952) (lf 15906676901) (lf 15906676901)) (lf 3350935)) (node (node (lf 33538393350157) (lf 8855274911780210950174) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928820162573) (lf 1044951123436044330) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823917) (lf 828752495148138532) (lf 132507057823917) (lf 132507057823917)) (lf 3441009))) (node (node (node (lf 1207006484530044938) (lf 1008913530458210348) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 9076653869361651925142) (lf 918828887621337132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974937) (lf 8707709954294892953608) (lf 974937) (lf 974937)) (node (lf 17249001717) (lf 936846584397054000) (lf 17249001717) (lf 17249001717))) (node (node (lf 10551960965571011592206) (lf 131954482479188) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356211743) (lf 8265069188806141919290) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517712) (lf 855785088431357964) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 1153051259327840312) (lf 3293449) (lf 3293449))) (node (node (lf 31339370061861) (lf 918844284810657864) (lf 31339370061861) (lf 31339370061861)) (node (lf 125357748953282) (lf 122604673695752) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040911047) (lf 846777895753318456) (lf 16040911047) (lf 16040911047)) (lf 3391821)) (node (node (lf 129754989961380) (lf 918821191039942686) (lf 129754989961380) (lf 129754989961380)) (node (lf 61028331806735) (lf 950360688390766642) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503584177088541540430) (lf 7010591500505180471332) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3383707)))) (node (node (node (node (lf 4630585349) (lf 13087408212) (lf 4630585349) (lf 4630585349)) (node (lf 11216124835161333661736) (lf 774711500521963560) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62127843434573) (lf 140752455172156) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 8781713118765142343716) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892837519) (lf 900822190994817082) (lf 13892837519) (lf 13892837519)) (node (lf 34638710399019) (lf 9371783759039157452854) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288981) (lf 103364830920716) (lf 6510288981) (lf 6510288981)) (node (lf 17114816747) (lf 140750239547440) (lf 17114816747) (lf 17114816747))) (node (node (lf 1581217) (lf 1144001176435408926) (lf 1581217) (lf 1581217)) (node (lf 12819325087) (lf 8265069192104676802624) (lf 12819325087) (lf 12819325087)) (node (lf 1876131) (lf 738668407435853838) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 8781713133058793504830) (lf 3309861) (lf 3309861))) (node (node (lf 1044936279962452104) (lf 1144046256412147824) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 99135754527523827993837576) (lf 17181597856) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16175145161) (lf 1062957274937262148) (lf 16175145161) (lf 16175145161)) (lf 3490139))) (node (node (node (lf 11208417415) (lf 89620801552414) (lf 11208417415) (lf 11208417415)) (node (lf 4094058533) (lf 9371846801737359360040) (lf 4094058533) (lf 4094058533)) (node (lf 114912858284177) (lf 1044923083607834632) (lf 114912858284177) (lf 114912858284177)) (node (lf 9445818464107210014928) (lf 7010609516003201613862) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1499287) (lf 927848738507571264) (lf 1499287) (lf 1499287)) (node (lf 138001528610987) (lf 8855355989767643299894) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827019) (lf 1071946878649925644) (lf 1827019) (lf 1827019)) (node (lf 115457101795695841518534718) (lf 1153022671622438962) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351717) (lf 94567664353324) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 9371873840927309676616) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258149) (lf 855774099891798052) (lf 7047258149) (lf 7047258149)) (lf 3309873)) (node (node (lf 33538393350187) (lf 7379517371482252951582) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302231115) (lf 1098994318561935396) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 8707610890496253411364) (lf 16040943819) (lf 16040943819)) (lf 3228009))) (node (node (node (lf 1006739467) (lf 1144006675268616232) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091763) (lf 9371783753541599313964) (lf 105015777091763) (lf 105015777091763)) (node (lf 8855378520966094717072) (lf 855758700152225800) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958549) (lf 1153019372550635562) (lf 958549) (lf 958549))) (node (node (lf 1302683) (lf 1144024269602144328) (lf 1302683) (lf 1302683)) (node (lf 532541) (lf 9371810782835944980538) (lf 532541) (lf 532541)) (node (lf 15101305037) (lf 104457765781516) (lf 15101305037) (lf 15101305037)) (node (lf 17248952513) (lf 7231970454783723536440) (lf 17248952513) (lf 17248952513))) (node (node (lf 15503646887) (lf 927843787484020794) (lf 15503646887) (lf 15503646887)) (node (lf 614467) (lf 9372026965513663807564) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 127554087092272) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506497)) (node (node (lf 59927477723173) (lf 7600923336363444011038) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323595) (lf 140751649718314) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994218402152620) (lf 1044925280483147812) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3252619))) (node (node (node (lf 43432789794827) (lf 878304194132918326) (lf 43432789794827) (lf 43432789794827)) (node (lf 1515577) (lf 927836086876094508) (lf 1515577) (lf 1515577)) (node (lf 679959) (lf 8560226073697495678984) (lf 679959) (lf 679959)) (node (lf 17249001657) (lf 846777889042399280) (lf 17249001657) (lf 17249001657))) (node (node (lf 86441664369572064459407374) (lf 1080987068958376032) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705591) (lf 1144016568389894202) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315920) (lf 140749836845068) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244301) (lf 8707718990081450033212) (lf 3244301) (lf 3244301))) (node (node (lf 57728185999397) (lf 1080973871396290632) (lf 57728185999397) (lf 57728185999397)) (node (lf 6912860231) (lf 140752454746120) (lf 6912860231) (lf 6912860231)) (node (lf 1908841) (lf 1044936279357980728) (lf 1908841) (lf 1908841)) (lf 3457359)) (node (node (lf 12819193999) (lf 927828390294700062) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929465358) (lf 1062972119552196658) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 9002839860469435924516) (lf 16175194319) (lf 16175194319)) (lf 3506559))))) (node (node (node (node (node (lf 548871) (lf 107213659177000) (lf 548871) (lf 548871)) (node (lf 16040386703) (lf 1080950779504394270) (lf 16040386703) (lf 16040386703)) (node (lf 131405666967751) (lf 1004407182856798264) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718415) (lf 9002857874867945439268) (lf 17114718415) (lf 17114718415))) (node (node (lf 113809185431691) (lf 927848737836482614) (lf 113809185431691) (lf 113809185431691)) (node (lf 1405158271937331240) (lf 1144008871808499756) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 103367511432038938879508502) (lf 1153051256106614792) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17248886969) (lf 1098979471933243440) (lf 17248886969) (lf 17248886969))) (node (node (lf 8191210140077751713934) (lf 756691608480841758) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691405471) (lf 7600959383852160712768) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564843680) (lf 936853181466918924) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244303) (lf 8707800054874742849596) (lf 3244303) (lf 3244303))) (node (node (lf 101716168335525) (lf 1080976070419546188) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893165191) (lf 14965669900) (lf 13893165191) (lf 13893165191)) (node (lf 13282128667113555558440) (lf 1044938478381236284) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375445))) (node (node (node (lf 1006706695) (lf 139651064135806) (lf 1006706695) (lf 1006706695)) (node (lf 3959873587) (lf 819747496795750440) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418185) (lf 140753864745076) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312604388730732592) (lf 1153014974235623462) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 87970662170760) (lf 107214866645050) (lf 87970662170760) (lf 87970662170760)) (node (lf 94905178124558541550665770) (lf 8265006136212335362102) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 761883) (lf 747687700647411724) (lf 761883) (lf 761883)) (node (lf 7852630077) (lf 1098992666072973360) (lf 7852630077) (lf 7852630077))) (node (node (lf 12953329809) (lf 918826692624613416) (lf 12953329809) (lf 12953329809)) (node (lf 140200551833759) (lf 1144019866924777536) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990891) (lf 936826793187737614) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 8707800059272789360708) (lf 3309863) (lf 3309863))) (node (node (lf 90068884532266470469812234) (lf 8264898036627138740254) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595147913) (lf 950357388916310052) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 1071984265401319528) (lf 1925227) (lf 1925227)) (lf 3473761))) (node (node (node (lf 1188989886728839174) (lf 1080971123556745246) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 7852204069) (lf 1080956277062533160) (lf 7852204069) (lf 7852204069)) (node (lf 132505178579145) (lf 7231862342004387381256) (lf 132505178579145) (lf 132505178579145)) (node (lf 1153054011597586640) (lf 1153051258119880742) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1237129) (lf 1080969474624847936) (lf 1237129) (lf 1237129)) (node (lf 9224227824150619963546) (lf 1080963973643927606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056395) (lf 140748628738060) (lf 2056395) (lf 2056395)) (node (lf 140204310388927) (lf 1153024870645727282) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1026915284316102818) (lf 864791193677463606) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 141300197728441) (lf 9371954905720602493000) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 140748495519780) (lf 6778560549) (lf 6778560549)) (lf 3408183)) (node (node (lf 59926403964965) (lf 9371765731446508404766) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772278987) (lf 91265035534374) (lf 15772278987) (lf 15772278987)) (node (lf 7584194637) (lf 6936741473815424745508) (lf 7584194637) (lf 7584194637)) (lf 3309933))) (node (node (node (lf 13624270987) (lf 900827139401121836) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091735) (lf 8855301941074556616748) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728707) (lf 140746615554056) (lf 1728707) (lf 1728707)) (node (lf 2089207) (lf 8707746001783609655338) (lf 2089207) (lf 2089207))) (node (node (lf 12684894363) (lf 1008918479804039244) (lf 12684894363) (lf 12684894363)) (node (lf 12685107373) (lf 9371846811632964010042) (lf 12685107373) (lf 12685107373)) (node (lf 1040479) (lf 134148203610124) (lf 1040479) (lf 1040479)) (node (lf 3227907) (lf 7231979461982978293816) (lf 3227907) (lf 3227907))) (node (node (lf 22542605918217) (lf 900825488254632000) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 1080987063388209236) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 828760198708920370) (lf 7449927751) (lf 7449927751)) (lf 3342661)) (node (node (lf 130303739125925) (lf 7527172388865490616350) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 116011093688368) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 6789203550022498926628) (lf 1957999) (lf 1957999)) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 102265521307706) (lf 1335431) (lf 1335431)) (node (lf 130853293572238) (lf 9372026940224896368670) (lf 130853293572238) (lf 130853293572238)) (node (lf 8191291231262545068174) (lf 1071979319209607224) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946257) (lf 1153029267752779812) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671497359) (lf 1008913531129298998) (lf 10671497359) (lf 10671497359)) (node (lf 12416639145) (lf 7084387493895012302902) (lf 12416639145) (lf 12416639145)) (node (lf 1827015) (lf 936826793187459084) (lf 1827015) (lf 1827015)) (node (lf 140753999036600) (lf 936852081955274800) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 15100813471) (lf 864777999537930270) (lf 15100813471) (lf 15100813471)) (node (lf 140200686117047) (lf 9371846814931498893376) (lf 140200686117047) (lf 140200686117047)) (node (lf 843843) (lf 140753058463756) (lf 843843) (lf 843843)) (node (lf 3408159) (lf 8781713131959281877052) (lf 3408159) (lf 3408159))) (node (node (lf 128104447402121) (lf 1080977169931173966) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 129756532932620) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 140750106132540) (lf 15638257865) (lf 15638257865)) (lf 3490133))) (node (node (node (lf 4764852231) (lf 819744752982736926) (lf 4764852231) (lf 4764852231)) (node (lf 102266796662946) (lf 7379535391378320605224) (lf 102266796662946) (lf 102266796662946)) (node (lf 12396716473473078771788) (lf 140746615259144) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 141303419363561) (lf 1062940778772693030) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 936836693155233928) (lf 1144016570873266234) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 105016045559979) (lf 900819986669961270) (lf 105016045559979) (lf 105016045559979)) (node (lf 1007643) (lf 828752495148040204) (lf 1007643) (lf 1007643)) (node (lf 1711434935858593852) (lf 140753326932016) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 319523) (lf 1080956279210246184) (lf 319523) (lf 319523)) (node (lf 35738356260921) (lf 7600977402648716738632) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990819) (lf 8781505941087655018510) (lf 1990819) (lf 1990819)) (node (lf 3244331) (lf 8781713142954398154832) (lf 3244331) (lf 3244331))) (node (node (lf 102815948431499) (lf 7600833264370896437278) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035209) (lf 950362886474530852) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 140753327358060) (lf 7449960491) (lf 7449960491)) (lf 3162467))) (node (node (node (lf 13490004103) (lf 878304193193394216) (lf 13490004103) (lf 13490004103)) (node (lf 1387172460931514404) (lf 819749695819005996) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 132505178579089) (lf 747672308155727880) (lf 132505178579089) (lf 132505178579089)) (node (lf 16443662515) (lf 855777391849898026) (lf 16443662515) (lf 16443662515))) (node (node (lf 1515681) (lf 918844288233209928) (lf 1515681) (lf 1515681)) (node (lf 4362575931) (lf 9372026953419035902006) (lf 4362575931) (lf 4362575931)) (node (lf 1810525) (lf 846770192460890124) (lf 1810525) (lf 1810525)) (node (lf 9445881518900173848766) (lf 8707800049377184710706) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10846928731713944436742) (lf 100065222492214) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1153027620231151800) (lf 8855365009061525962828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 846770199171924010) (lf 15638241445) (lf 15638241445)) (lf 3391803)) (node (node (lf 33538393350181) (lf 7600896314765679738910) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 950360687853895722) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 9002776810074652622884) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3342703))) (node (node (node (lf 1206988890263601156) (lf 94568939421740) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 135802505322663) (lf 8855337969871575646252) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308438262711230546) (lf 1153022668803866632) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577880247) (lf 1153051258388316202) (lf 16577880247) (lf 16577880247))) (node (node (lf 120958896832666) (lf 1008919579315667022) (lf 120958896832666) (lf 120958896832666)) (node (lf 35738356244535) (lf 8855355991966666555450) (lf 35738356244535) (lf 35738356244535)) (node (lf 2089183) (lf 1062947375842476044) (lf 2089183) (lf 2089183)) (node (lf 3178761) (lf 8781587028970692018232) (lf 3178761) (lf 3178761))) (node (node (lf 57727649128487) (lf 1008911879311720512) (lf 57727649128487) (lf 57727649128487)) (node (lf 125907840344261) (lf 1004392885984198664) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 1062947379332612146) (lf 15638257863) (lf 15638257863)) (lf 3490121)) (node (node (lf 129753983303844) (lf 8855337962174994251806) (lf 129753983303844) (lf 129753983303844)) (node (lf 1062970472097464516) (lf 129756532932656) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503584177088541573222) (lf 9002812838871671652388) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3506557)))) (node (node (node (node (lf 106663500660870) (lf 109964250185800) (lf 106663500660870) (lf 106663500660870)) (node (lf 62125695672361) (lf 7379472340983537303592) (lf 62125695672361) (lf 62125695672361)) (node (lf 1712209) (lf 140750105501756) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 9002947946860493013028) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706443) (lf 1144021519950659638) (lf 13892706443) (lf 13892706443)) (node (lf 1581241) (lf 837769591886659638) (lf 1581241) (lf 1581241)) (node (lf 1630359) (lf 10737811468) (lf 1630359) (lf 1630359)) (node (lf 1007675) (lf 140750105313328) (lf 1007675) (lf 1007675))) (node (node (lf 106113677910161) (lf 86871082958878) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819325111) (lf 8855355995265201438784) (lf 12819325111) (lf 12819325111)) (node (lf 1925349) (lf 140753461166092) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 1153055657642852412) (lf 3178789) (lf 3178789))) (node (node (lf 1044936279962468516) (lf 139647641436244) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745161) (lf 122607895838776) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241481) (lf 1071961175657136190) (lf 15638241481) (lf 15638241481)) (lf 3539287))) (node (node (node (lf 10134610055) (lf 878307491057238046) (lf 10134610055) (lf 10134610055)) (node (lf 4094107699) (lf 9371810772940340330536) (lf 4094107699) (lf 4094107699)) (node (lf 114912858316945) (lf 87970057420808) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057856721) (lf 7674674288259443916838) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3691241495) (lf 918839888039215168) (lf 3691241495) (lf 3691241495)) (node (lf 138001394393259) (lf 7600977392753112088630) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810635) (lf 936838887815544844) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 8707691962986127622194) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368227) (lf 900814493138354220) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 927851480038883400) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 801730904363253796) (lf 7315726437) (lf 7315726437)) (node (lf 3178801) (lf 1153051262549065832) (lf 3178801) (lf 3178801))) (node (node (lf 8633913990596238000266) (lf 9371720695450234617886) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1044949476249747592) (lf 1044957720103157796) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726091) (lf 6789149506826970382372) (lf 15906726091) (lf 15906726091)) (lf 3342691))) (node (node (node (lf 13490266249) (lf 1008898686447255592) (lf 13490266249) (lf 13490266249)) (node (lf 34638441930791) (lf 7084387488397454164012) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353681) (lf 7674611221371986198536) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007157) (lf 6789203553321033809962) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 1008916280780783688) (lf 1269787) (lf 1269787)) (node (lf 499771) (lf 864793388674187322) (lf 499771) (lf 499771)) (node (lf 6241820749) (lf 97859890708492) (lf 6241820749) (lf 6241820749)) (node (lf 17249067201) (lf 1153051258925187122) (lf 17249067201) (lf 17249067201))) (node (node (lf 12282306727) (lf 864793392700719162) (lf 12282306727) (lf 12282306727)) (node (lf 1153027620096901280) (lf 1144026463994544204) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 16443547845) (lf 101165807632432) (lf 16443547845) (lf 16443547845)) (lf 3375425)) (node (node (lf 59927477755949) (lf 9371783745845017919518) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928551661581) (lf 1062965521945559082) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 846766893926055972) (lf 132507057627309) (lf 132507057627309)) (lf 3457393))) (node (node (node (lf 9887797121270128132100) (lf 1080971124496269356) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076626847213796245654) (lf 8265060173910305767468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729111) (lf 1153024867827154952) (lf 729111) (lf 729111)) (node (lf 16577896681) (lf 1062947375842476080) (lf 16577896681) (lf 16577896681))) (node (node (lf 10551960982613777399830) (lf 139648916504660) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956087) (lf 9371873833230728282170) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 936849882931986444) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326217) (lf 1153055657374416952) (lf 3326217) (lf 3326217))) (node (node (lf 26940786647049) (lf 927851484065415240) (lf 26940786647049) (lf 26940786647049)) (node (lf 125358017388738) (lf 1004403881100640264) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040911015) (lf 855785095008075832) (lf 16040911015) (lf 16040911015)) (lf 3457357)) (node (node (lf 12819194023) (lf 8265060166213724373022) (lf 12819194023) (lf 12819194023)) (node (lf 43435743043599) (lf 855781791305809970) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735787) (lf 7674674287159932289060) (lf 140203907735787) (lf 140203907735787)) (lf 3408255)))) (node (node (node (node (lf 2483134469) (lf 123156242235488) (lf 2483134469) (lf 2483134469)) (node (lf 1369155862660481064) (lf 8264916056523206393896) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 53331750412361) (lf 140752455237700) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510992464) (lf 9003074047650059616292) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600770206283894702214) (lf 900827140340645946) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33539064487979) (lf 7379562420672666271798) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385289) (lf 114359947362316) (lf 5973385289) (lf 5973385289)) (node (lf 17114816699) (lf 1062957271447273520) (lf 17114816699) (lf 17114816699))) (node (node (lf 1843361) (lf 774711504548495400) (lf 1843361) (lf 1843361)) (node (lf 17114325179) (lf 8855365002464456196160) (lf 17114325179) (lf 17114325179)) (node (lf 1925351) (lf 8707601871202370748430) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 9003074061943710777406) (lf 3326245) (lf 3326245))) (node (node (lf 1400875) (lf 6346436652957855711262) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 950352990869733412) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175145129) (lf 1062963872007028816) (lf 16175145129) (lf 16175145129)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 107212987596830) (lf 13356032135) (lf 13356032135)) (node (lf 7852236851) (lf 918826688598081576) (lf 7852236851) (lf 7852236851)) (node (lf 132506252353743) (lf 1062937482117349384) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153054011731837160) (lf 8707709970787567370278) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671546503) (lf 105564055699520) (lf 10671546503) (lf 10671546503)) (node (lf 102816351084699) (lf 9371864823832450269238) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826971) (lf 1098968476816801804) (lf 1826971) (lf 1826971)) (node (lf 141304358985967) (lf 7010609522600271380530) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 3020234789) (lf 1008900884195442732) (lf 3020234789) (lf 3020234789)) (node (lf 1441187619047669808) (lf 1008916274136907848) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852630117) (lf 936838893184614436) (lf 7852630117) (lf 7852630117)) (lf 3326257)) (node (node (lf 26941055131661) (lf 7527091324072197799966) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 1099000915631702052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 1153012775078117412) (lf 16846250155) (lf 16846250155)) (lf 3309929))) (node (node (node (lf 2885787659) (lf 1144021519011135528) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957927) (lf 7379562415175108132908) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855446076609906966672) (lf 936823494652854280) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16443654372) (lf 8707691958588081111082) (lf 16443654372) (lf 16443654372))) (node (node (lf 1269899) (lf 927853686511222860) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 7600959380553625829434) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 114354578391052) (lf 1843421) (lf 1843421)) (node (lf 17248821441) (lf 8560136028093227171896) (lf 17248821441) (lf 17248821441))) (node (node (lf 8486322021408760414342) (lf 102264245747770) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 1144027563506171982) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 129753110380592) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 59926403915789) (lf 864777995511398430) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 140752455024682) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 1062939679261065252) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3449251))) (node (node (node (lf 1216014781350232070) (lf 864791194952532022) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 4362543159) (lf 8265069181109560524844) (lf 4362543159) (lf 4362543159)) (node (lf 778263) (lf 8707800026287440527368) (lf 778263) (lf 778263)) (node (lf 16577798329) (lf 855785088431358000) (lf 16577798329) (lf 16577798329))) (node (node (lf 8191075032088930599054) (lf 1144037461594194016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216705567) (lf 8855446063959214129210) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345375905) (lf 855787287454646284) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293453) (lf 9002866895261339729980) (lf 3293453) (lf 3293453))) (node (node (lf 57727112224777) (lf 1144024266179592264) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893181639) (lf 116009482878988) (lf 13893181639) (lf 13893181639)) (node (lf 62129453998121) (lf 1062950677867495480) (lf 62129453998121) (lf 62129453998121)) (lf 3490127)) (node (node (lf 16040583339) (lf 8265069173412979130398) (lf 16040583339) (lf 16040583339)) (node (lf 100949364644900102929432590) (lf 1098994319501459506) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485263) (lf 1153022670682914852) (lf 140203773485263) (lf 140203773485263)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p27595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa6c09a86a718fe07ac63982451efe320a353c27d053e31a43758c5703720094003829b0b5a1a9c6398c2b00be3ebc0d2429f8dd6315c0dc8025000e089c14f8c7303d630ac63f805f0b5a1d2c636823b190600940dc86eb000e089c62b829f18e630ac02f81eb18fe16b41508c7918be3ddc372818b18fa14dc30c86e38b9e1f0c371872b03491b9662b85ad02c231440d2872d0dca1c8c0a8814f0ad200b4640820918651d2e62b8161030e064c6288c7d0ac605447cb81a48dd7009400381e505ae31ca374c6eb0f911a9e0128007059e058414d8c5f026a3dfc1178c8304a2091463681870326314463e85630c3221a410e41338fc21c82012c135025e04c40998c5118ae31a4353818718da1ba40f28c73048a009464146e9825e3144353818718da04cc634813118ae04d40a685190ab208d464182b3048a31ca353c131034e315a114c135037205120d3c1431efa08a4641400798be04d400381a703723ea40a341a7800e04d40d385550295192e3428c7c834f001c09a814b000e050c6418f7d0452315c12c8c7f0a7e179463d8c5f0a9e31f430c8c2b00be0f5c7ba81a68bcb04d42ad814a84b3050c6418c7f0b5216b46408c570452052463d8c2b07d608041eb85e4845304d40f28c73047e31a40a58519035208d20a1c1350ab2052a012c1a91efd001e62f8161004a31a40038c6d046e08ec3538f9d18e6320c62b81b903d63e6c6158c7f0e561cb42d686e30dca1cdc3e187231eee050c10e85cf04fe142429b815118fa062c62841439f3e317a003c02518d2192c00381e718be064c63e8c7f0c3214dc0c38c510ac605847d98c5f032631f463f86190a6e061c628856302c2096463c8fa10dc61c840fe8153005a30ca003cfb1032631f40c38c510ac60094634816118ae3eac7cd82290e5a1b943918153000e050c63f85370e95050e0c38c51032631f42b181610c96315c7cd872d0dca1c8c0a98007000a000439786e90f661cac37186f9004a31a47d5822902863ec40f58c73185608fc6418fb518f63d7c1e780769f6b1be429d85130b4e16bc6408fb500ee0f3c2ed4fb58c5632127d9c1511f473e8c390464b9f62064c63e818718a2158c0128c69026a053429a85550ab6156463f8c7b19060d6c325874b0f6e315a434c73b02a21c9637487248f6f04d40a6855b18f6155463f8c5f18560fac1eb88690bc91d2e3a585ad0e66144c37587b69f6306e462f8135029a3ea6615855503b231fa7cec13504760a1c6414f77879e0f5c7af8c7a8d4f04d411b823b18e6320c0f282878ab20532012cc5f026a00940a685190a9e15542ac823518fa31fc6418619050e1a9c0e081d71ee73ddc62b46a782c2087439b86e30e561d2c62b82b30d4e31ca3a5c5ad03450a1e09a8025029a146411982510ab2320c11a8c5f050e31cc15982ad18ae31e47ce833318d90a1e122833118da097463c402582c204d47d48c571f620a1c636818703263eac6288c7d04a23e6c2b182330e5a1cbc29686490c9e1a8437286e919061c8c3d9853902a63dcc00380251866144c00b85af0b5a03946408c7f03d6082416342879f6204d414382330c9e320c1228fb4850f3ea462b816118be09447cd872b0dc61d2c7d981eb18e60cd41434fb98bb63ede2da85b709993ece7d48c571f361cac37187371f623ecc7dac2e718e53ece63f81b902c2317c1228335190608747cfc6191f3e31f27cdcf9b18bd3ec67d48c57037204d47bf822f190609447d58c6d048a31cc0f58c2b18fe017c2d681a71f5f1cac39686e30dca1cdc3918c6d026a08d4329852d045e058462f8faf031609ac63e8c790c320ccc10e4faf84a22de45bd8c51029e009401680171866019c0318fad81da13327d5cf9d18ad3ea609a81e503ce31cc63f81a91efe1a9c6414fa78e421f8439b4fa58e563e8e3718fa18f72160a7cfc68119093e760b08c5f030e064c6288c7d0ac6054439186e50e5a3e6e6158f9980be06fc0d04f978e463e563f1872c9f2704d40a64f9187e21be27c7c35f0ab60dca7c6c35f0ab60dd27c5c12f02a13e2609a854f028d0fc63f0872a87d70fc425b83ea9f0f0f141f64f858f8e3e0e3cf86fe9f031bf43b2c7dd0ec93dfe32782349efb04d40a24149826a156c0a447c58f8a3dee3ee871a9ef3170403581b69eef0acc63948698afa21a40a6855518fe080430c864114f13dd62e7872b0fc21f0a2f2c0ab127117862f085170bc93dce098802d02a53dc63fa870c9edf00a42b181529edb037c03584cc8edb1f643b64f6b89d6114c281408981123d9a625c16f02c6312a7b4c4eb0db614127b3c0dd01fd3d962768f5487430e8424d4f638b7a18227b0c6a30d4214ca7afc35f0aae0dda7aec1350ab605322dec5bd0b7613321e3c3c7099a16ec20a4f5b81be005a7acc7a30b171fa43c445898b1614242c4477f8fd21e8a376c5ed0ffa0fe4376877e88ff121423f86b69eaf13b41bf83c10862103a7aac37f08253d4e34f86cc9ea308041634f4f8d3e194c11a4f4d852203527a5c6b705871c4c3d587fc856b0ad403481b685830b0c26582c09e93038c0804f4784fe0bbc113825a9e8b125402b83b49e87042479e4f4185ea3cea79fc4e3093a134427c4f3d81ba040279dc0b701ed32d629585170299311e09681409853311c00f801b1851311e65a8019188d) (q (ReplayFast.packedGroup 6 0x267c50e865705ba3f1c50f811f0f113fc679f833b1fdf1ea47f6c7ab0eb93fae16e8c3a9fd316743474fdf9f663f7c50f4fb389d63eca7f3c30506a13f9634a8f3f1faa3f8e3d08fe18fea1fca7ebcfd71fbe043c50f4fdf943a195c7ed4fdd89ce198c17b86b69fb713447d24fd7943a136432b8fd709e230ca7ecc7a11e7d3f5e18c83071422285416e8c689fab139c33183010d6d3f4e0d985329fa30c640608f489f6704947d944a9895228727e7c4a70d593f3635b8fcb8fe63f263fa875706753f1e17c84e91f8b135461d8f9d0fce11d43f487a309f13dde06d869709d202dc11382fb05521d3c3f4870f01ed31a633182f71f3912a626c84a88f13136427584df0a06141436a8a230f120bb417b82f91422267c0608f3c8f131b545118c3b0fde1eac3c787e70fd21fdc27384651f3a1ecc23a8a1b08d610e42198a1706ce2862254c4a908ca0b3432b8f770fd21e243f38c6908dd3f0e2758fc189be1412634c49d143e13ac26f85050daa31a27bbc4a91eee285423282cd0cae1e8c79f8a1f09d6137c28286d505d6288c61d87ef0f561e3c23784751f3a0bb417c8c33133d3efe1bf83b69f7b1fa43f344a9823e12a450f4f9f88ca13447cf4fbb89d20bc406d80f69eef3ddc7d0c121123d3dde7d082e514261a5c26c8465059a195c2758a1f093a3dda7d0c4d908ca195c7d98fa1143d3ed62328f76849b089c1264fb389be1b7c2824fb18f121da63f487689f5f1ab47d5c77f1e7d3ea611382a88f171f7c3c54fa588ca3e8624e8f9f88de3d6479f4f9d89ce1a5461d86b71f371f9c3f487f69f2f03dc24286b69eff0c7c36543098d3e199c27786d706121b2a3bfc77f0fcd17de33384ef0b1a14cc34e85f70d913dde35687ef0f561e3c23744a9859a135432b8f770fd21e243f386ad0952287424e846e9eef1e8c6394f738236247a642c4d50cae320617a8c81190709fc19d4c8189d21d5c3ac87f50fd21c343f38f41095e1ab263dc2cd04fa0a4450882f5067631e63ae87ab0f5231ce79f8a1c98db1eac3894c699876288a62fc33b18af1c34628c7f50ead312605e867304e930ee34a86ac986702e47a44c2b879613320a0c02302811ece36d86d51442288c2f686950d711c86022857b8e421f8437745798af615e424d41a38d3e19cc3654009826e15ec3d94007834600246348007047a31225bdc5510bc501a603484cc8013002463680071892090c0d1c1a318e52de629385dc90d3199c34647b182763dfa3d7c5af00c20692395c5a30d191c6e1ad83d706d91bfe39886498f3e1bfc03743a187e21c5a143c13b0c9e08ca131c13b0ca608ca130c1330e2d068e0758c3a829f0e0c00b414d80be01da004cc5f000e3124004816318a2058412f813b02f231f42b8815f007a00fc5bc8b7b10d208ca004cc5f0276001c624812d029e097c130829b029a315c0dd82870742057c0c6826318fa192c32481a30e2e1f8439587af1eee002403087b11901068e0038c49025a068a1d0c5210c950a1e14d80390e3630cc32783a11905053662f814f04c2097c09d800718922de45bd81fb03ee0acc6408c7918e6073c0a6861318fa32140c682868e37097c325c13b04650e860038c490a8a04b40dd806103421cbc3ee871b034500262d78561001109860a7825f045f04ec117414d84c20cc438c814d0439053e62f8007189204b40a787e10e2e0e840d18263800e31242a2826319050e860038c4903a230aa131c007189214f43254261800e312409681cf0492320c1308c7f0a86068e0d1814084c304ec3278261000e31240968b7916f615447b981410a8e14f41198c7b18fa098c1af83a106e93dce0038c490347007c615414f98a2317c0a781a282a30174037414f8e561c840038c49025a09440a8814f0a1a15a4002802d190230cc7cb81a51ee53e5e0038c4903763dce1008c568347314462f813b000e312411782330c9e320c7b9800718920a6c09681a318ae0acc1248c7283471cac39081a30342143400281529ee7073c0dd8f729eef04b40dd81a082a3001c624812d04a2097c628816302a10986130823290d3194424d47c98a9616923dec3a10b491ede31485a48f6700fc0af47b1840e30ca3a5c64f046100260d280090a251cb63ee87bc8df716cc2ee46eb8c561772372c7e30df51b8e2aa85dc8a6b15841f2c6130b050f7e7d3822286ef0f941ef84cc829704d42a7814a853f155414ec13502950a1e2b8815f007a00fc33d849a807700ec24d425986be0dda115c03f0935069e37d814d8fc61ce20a3c559004b04d40a34007800e04d40a58c2b029a06e40038555034e315c62f854f18fa31fc30c82590a6a179463d802500be0f5c371414d9efa001e0128007053604d414f814d18da3e743758c68829b0a7c09a8287032631f414f8025000e04d4641814d18d21b94639829d0e5a315a0a6c19318fa14e40c38c510ac60a7c0b08025000e04d41158227029a15542ad8c7f18f60d6c3968c570b5a054428987230fc61ec2396cfb10f6d1b96012800705361b9435346eb829a146411a46e5853e0094003829b05120baa353c135045d0a7e0b08025000e317c09a81b90dd6315c14f8c690d4e31b40c3819318a231f42b1829d18e607ac6158c7f00be16b429b86191f4a069214ec29b053a31e412e822e8d4f0a7c6348025000e) (ReplayFast.packedGroup 6 0x9ce1e084cc84e309c424c82729e933d2c07b4d9189e23f42511c2d30675068e18d81a2943f314419e4a1b80a60352044c04b002d020e27880dd01fe022404180168e8f036c12d82a90e8e1d3e3f4874e943311941b3846a8e8b1fd43a246018c02285633686710a651c3617a870d1b21267e2578fd4923f13ac22885008e1b1c341698fc88f1308f469c475f8ec21d7a3bec7fb0ddb1f643be438d89e20c847a44145923e287c3c4891f143e3ecc50a838d14461bb44cf82f914320512508c66b017a3d3424d83af006a0162376c6ed1422247c50f823389d6043c11946ed923e287c7d98a150dda267c50d838d1446247c50f8fb3142a051417b8a188ddb0e34511891f143e3ecc50a82f7028a137c275810f0dd928767b08a1c9e7b13840774c7386060b941a64a2181ba0c3227ac4a1085613d250ec317058a0b1c1168fd2942715c42d2491f943a2136268865d1f490d460258f5b01dd08ce06083231e7905165108fa1028a0d448038233133e28847d98a1f071a247c5114233944203741868a11028a0d4442680b90d160c1c3328a1304662874113865d1db128860a28351142a288450f84eb09be1a2c282866b18e62842510ca1506a205145109006a013110c20950079422400e335868a9fe71a547ea444b89ba112c280430789e20c1c7a447a98eae1d743fa87ab0e1a1ea47f980f68e2b1d8438a4fff862e09d27fdcd751b1a091c69d4fe389ba11342814f438142035248fc301123d051614b814498f309246f847498fbe1d2262fc6690cca14ca50dc38d14460be462f891f871a288c48f8a1b1fa9051650a814518e60a445084c739442317e3c48a1e85871a646c882c31fa928861c68a230d2a3f7450dcfe318e51f9e62f80f68f671fa43f386ae828b28541c68a231e86267c17c81450f66287c50cc4eb09be1bb63768502942f1d5c3ae87f50f561c343d480f7094e13e248fc38d1446139c2578f3b1ee631ca3d9c38d14460be413e8c78828b28541a88db3071a288c13e884d052228440a286951f95051612481451a8d1bb648f84170db628841c68a2309ce11047b5844d1436285c50c87b306f60ef43764fcb85ee3f2c7ee4c5198a21fca63ccc7905ba0cea7a1ca15071a288c278827d09ce02e41488f4314220bb43318ff914261a641678fcc9ff313c405c831d1e853fb62788c33863a30ca1c6c3510cce0e3450a86d70d160e3414b8a149faf13bc18a8f3c9ee73f5c3864d5b8d3a1a6c299465588d21a6c32a47138e263fb419e445389de1a7c19086d0871b3dcc22986d5143e1b4c48f8667071a356c7fc82d31ff53ff6270843707820fa27fccffb05da288434b8325142235f43fa870d1ffa364605b8fba9afb135427187570f421f9419e84fb0c361aba6adca2109de1b44349869f0d3a284c1698ff909aa138c6cb8d5b067a1d643ae87e90f561f9c3d486af0c1e13ea6adc6110c2636546c98c7b8a9217721c6c2dd071918966bb83351ab50e3622986d5143e138c26a86d31442247c36286071436108c27d87a90f561f6c3d187e90fce1e843fa87790c0a180463d85e70cce0d44312838d066636443468a210afa187c2e285c71ffe28621c6ca21071a35ec2e285c70c3228646be8fff89c2112450b85a506f615341fc83bb07dd189622986d5143e138c26a84fb0f521eac3ed86d31442199c1a886251af315f4346438d9af628846bf86af0c3e17842ee8553095611246bc83f9071a285a63dc4530daa287c27786c518f53fe617882ef133e28447f7c0c11ff131ee1488a1105ba3fbc619899f05ea31ec6c24fef85ba0cb450982eb05de3612229c66709de0d44345827d1ffe1b2c364900308a6287c51084d509c60bb418f86071426286c169842306763fbc27d50058f561ea2229c91f0246114a801c66709de12a47ffc69f14260b4c1968ffea003048c2824fff86a20bac78b865d14393ff6194899e9ff70c7c5094ff982163cf2229c66706a21a2448f84ef0a0a141c229844d0972115c50b8a190bc21b2450e8a210b8e0d9c2b585a50a9a3ca27fbc4ef065217ec36743838706126a7fac69f05d517de2ca85f68f6f15ac2a487b69fe711dc27c4fdf844a3f06148832518910d467b98350990b180430285328f13048c48f44a98bf61b221a8c789144613bc1a88a1f0daa3f021a8c35105da1e2451184a9190a285436b8352990b0d4425482dd1b1e12a4341874b9aea0ccc6ac43518f12288c2548c85133e0d4450a874b05ba36123a5c84d064e0c845088a13044e0b3c3a54d878d2e0b4c35643518f12288c33384ef0952213436b8309062a284c36583510c9a0a2c508823105ae089c75f4c858f12288c6428a15061212a4509884d05ae36141878a11044e1d2e3a58d68990b0b746c3869714261e2451184a91b0a321418d8a109b0f1e2451184a90cae0b7426a86ad1b1e36143f386810da61b143f48d871442362c3ac861306793ebe16e8fae9f2f139c7cb4fd78fea1e82186c4f1061a030408047899fae284c50e84d90cae1a643c48fc585ae1ab27cbc4f90f421fd438687f31f2d1e2632b8fd7142628743c48a151f663eac50f478989b2139c17982d318763e743f3848508ea1fa438787a30f1213e47dd8a1f021e267a3c4c4d918761f9c3f487a30f123cfc50f40bf89ce3f12044c0bf01113f5e7ef8a151fae))) (q (q (ReplayFast.packedGroup 6 0x152c29950b59ab61b22859c0db05fe1a647cb50b182ae065a2c9c5930b3614ca856c5b30a65401e36b90069f8b1a5c7e250739f020d6a7a4c5a30d1d06ce0d982c694cf13842664a65861e356c3654a6382ee3a22301c7670e3d17fe30185ff0a6529862a9837294bf0e2424d4a57816e3d2249ad0ad14c2298c53284df0cba135c49a847106ce42c452f4935a0e6299426f850314ae171c53384571269295e3c587eb20e6299426f86b1059a0b5c52b80eea16329947b58934a15f1a5c3ca50ad94ca41cc7f18934a15702dc7f986630ee21fe23a9c2a90ea61fc2854c6d5200d429e1e283eea14b401427c50a38d3e1b42850c0bd01a9427e1bf840ca13b1fbc80284faa1370ef43ca5099889e0fb284bc55706e942561bd8f6ea07f167c14c868e94cb40fc532503b89a212742128367207502360468016a11f167c14c8690a07f298c268849d211e40fc237509389c23ff41e0909186ea154c1f6508f8cba298a846c0950132005a845c31b0da1422636986670d1d1e762fe879ca10f014405350858cce1b22841c663207142062cc8532a0ff0f0420a501d882e407283ec55b04b141ee24c80d4a0f31bb43d350778172035283ac41b1edd41ce08d8934a0e30bec06d9034a0df1994118506d8176005a835c37f08bd020e05c8082a0d34094354506789be3da2832c5fd0819418e26f80ee88a31144800506181ba03041918100a0bf03047a9505da02e0e6a82dc4d920b319742374f4981b63d2282bc32920ab1a7c3654383806e0e0a829c57d076941461918f98a09f12ac35a504d81ee3cee25786b6933f3dc47f0899f1e75410e18090431fa9412e1b283eaa0930f141f450478aa21772822c3c30999141e36d85068187030c00b50438ffa31b407d4a5781c2295a280c6db0a0141067ac846aa07f162c3d184f88eef0d9c23683d90eee1e3281ec77d0d7140ee236901d8b161e8c27b476989ae0d9c80e846c87330e643b483d8a0731a5435b500987821032800c4df0a053d2634c82fb1e913f4e27b8f5908dd3ebe0ab82129f33055c13c4f6f877a0fe2625c4ab0d5d28860478a20942f0f0420747f582ae09c23f4c3dd09991f8e2a683728fc31c747c180788fbf19ac34647dd86ce11b23ecc0c30f9f00d424d47cb8aa2154c344849507611f0620e85c707b20fe43bc877281eb139407a435182360d42041c11101051ed626a8fae8f57138c50b47a989c61ea22fbc6d30bed0f1e27683c68f3f08547e9479d89da40220a0c54702811e6e27590008e37150438d476182da312a27ec1731edd04c60988f9881f313a407c436989c613f20a9c12f02a5069609881a4834304c40d0435b86b60da21b5c35b06d50db61ad836c87f713941fd446f88ca11ba235c46508d511c6232847089f7138c27d46b789ce1ada07ec4e901f903ee27480fa8d73139c35c46b589ce1ad235ec4e70d791006272840087ff13941ff43f989ca0fe21fec4e507f91d4e3b0875289631eac25846e78f561b9a3b7c7ab0edd002e3ee800a8de71f7437943bf8fc60efa3b1c7e30ec51c663f187188eef1f643bb47358fb21cd23b8c7df0ee11d0e3ef87428f271fa43c947758fd21dd23a0c7e90e811e563fa87948e9b1fd43a647558eaa1f3a3ccc7550f811e163aa87848ecf1d543b347098f3e1c2237ac79f0de91e5e3f087ca8e071f8438145138f6a144a258c79d09611e563cc84b08f271e6c25844878f2e121a3b8c793090d1b9e3ca8486877f1dc41df400b8dce002a81bc56302ab04bc0aa44f589c613d281ac0b701ef13a407b44f789c613da819c0dd021202e408046bb89ce1aea7a0c4e91e813f8e2758fe2a02b10ec80a4f67821a3f5a3d7c1310f5d3d4e2788f669e9f13bc7a94f4d82763d3a1bac35f06e90ad609c82b482bf04dc0af450589d61412281c4eb0a0514062758500879b0d8c1e6437186be0dc21b9c35f06e5103e276840e8a0f13ac283438986c20e220dbc139036d10462768410881b13b4206441389da104a20ac4ed08291b4627786d08d9313bc36446cd89de1b3211ac13b046908c609d82309e9702f47a6410589e2041207fc4f101fd04062788100820713c408146cb89de1b2a367c4ef0d9d288618c8f4a8cdb043451046558cda19527bcc1391ef140c62ce868c820f13c408340f581ea12b41fd502f86fe10f41db502d87820fb2815c59d0d1140a604780e3063a13c408581029fdf13bc1938feea04f13b41bf849a873f15fc1cf4f7f89de199c7bf43a7874e126a3eac4eb09ba1114281476b8faa1daa812c78f0fdd112e275844a8ed31da43ba50238a9e1692810c6670da6407e2778f7f8d3e3dfa80ecfb107310e3605c838c89f3138c27c501b98a20cfa80cc7570679405e3ef876aa02b17f47aa5013883229da3f9c7f509ce1fcc35b44a989de12a2808c69909ce0bf433186b69f2f3e5c23b84751e91403e33582910d1d3d56278809d1ea911b6232846ca01b0dec1cf47d58fbe1f527b5c1291ed5402e141821b067d401e333868a815f11540574f3b89d20c0479d41a389de068a3c7c7ab0f1d1de63fa87789fa7086c4a04c3389d604546194fd18d1219542fb4fcd8f5a1d7c1a0436f86de0faa3ebc7d90fad3f2624c868a8fcf13a43f34c578676315c7dd4fa59f7a1d627a4c4e71e913e862738fcc9e9713c406080e3020d) (ReplayFast.packedGroup 6 0xd7c1b083b4a38b42f406a51c381b6470617f91bf8d6e46f624280f6a36b04f46e381dd03850aee15d84cc91bf19cc8da48d391be106c21288d291bf237c20f88cea377134c20d83bd21be42fa8dcc35f06c2014c1d94cf999b233e40e08ccc98c3310c6308ddd02ce38b2868c35f06c243428dbc46706c219ac8dac0bd093546ce45c8367118146c647588dd06ce23e23b5c421201a1dac31351af8da642128d6d1450bb616d436450b7893a13da834c4d920d211ba840c5e70afa18fa153c157062e09e2152c2a7095e0a922c8c591210116ee2b585bb0a651ac636a866721521b3c85b86ca8d571aac25286b0a357172431151a982ae09da8d3cfe5118146964b282fb12a9455e09d8139059113f60169156825f04bc27e4fcd827206dc294801697d33f3479f4bb183fa029a5c6cbe503b230325c3cbb1170e2e340e78b8097632fa45d281d517612fa60e881db17d12f7e5f98b93037e2f7a8d1c59f0dc146862a78195004946360c7918ca33f0be44e6c2f31399467637a871ca2bf06fc8af519b87ae29a25d6c57702bd2dde877815096eb0ef434a8e0296df2ddc5b78ba502f62dd25b7c18102ea2dba5bbcbe5175a05dc5bb5199875e01628cbc0330062083a8cac91d23270bc44b25191a2f627928c7c2ff151d46362b8918b8066057a8c4c5a90b9d295e3318a56a30f1284584518589aa42ca4dcc2f905ee0bcc4dc5183a1de01ba8c0cf8302a145fe0d5806c93930c0417e89c8a2fb00a48b6517b85f62b728bcc2571f151c6638c8739043d018603081a4a2ef16bc0d251758c2615842c25173805a45b28b8c02d02a545be2b584ed09de16cc31486089f4f00147d3516d8ad2054a7cac0611f2945ae2e98532a2d300b42b18152a17f127485f4f739ee603ea8b3cfe10d7145962c287990e51302e018809e97db24a420d892687430e840d24bb7976e302c5f2817917592ede5db8bed02fa2e925dbc17503062eda8b1c02106b63e0403851618036311a3e2c54322ba1f142e7515f80be3e528aec01f188d456e1d58f8e9f2b16bc10f8f9503494566016915880e7087c0d38072a2b3158c8abc21f1f4f3e9c0a951558ece1bda8a9c05f03494536188914ca2a304a47f1514f86f6107c1fd514d822e43ea8a3c12706992d3e8a38b33083e2d3a8a4c4292291452e20e842116614526211842b165d451e20d8425167545162d985daa287028423143ad875a15341ba4451823e11428a0c5490aa21a2289fc4a1083e13da031c063002d44de25083689c07108c2f68da70d6a11d424084f720f20fe26d3c7fb0ffa1bb480283f908e613da3f9c4a108561fca6b0ccdb1bae077c7494d018b321a321b9c54d075a0dca2efc5b90aaa079c2ef4c4f9b56358430c8da6988b079c8974c43988a05e40b7818518853116622817f02d2313a670cce11a023a5a622d137188934066f281db19d133866708e0903a23412670c1cf03aa330265cccb91c0634040e88e90997344fc67081cf197144fe0ed81d51bb9371e89f8dc7199e071c6584dc7839a371a89fcd031c0a071473141c3838607240ed8dcc8387334c0e18cbaa27b44f489f88d90852233a89fc42b084a23a289ec8fd11ae10844774fd3893a3f4a89dc22710c1371e0ef8dc69c3f32fc70f81d91bc538866f28cc103b2388289cc2391a8d44de0b98db4a26b35dc11c8d3ca26744cc65681bb19ad44ce0e281bf1ba544c66658e4903a2370a897c555004944b68778c468d9b1b3436786711ab510ee2d0843aa257134c27b512989a610a427b51278c8e102c31f51258bf2110c32250c9a19213e286fd0df0f45448e07080eea24312ac1fc511f8792005a88ec0dd01dd098e16382630581446e50a86ce811702140458016a2331a5c3565117889202c288acd5b0c031b2c30086cca227024405651118f321c7a87cc11721f1443e0718102a17b125c1da4ec1a17a40d216ac2d51d813dde16b8f76a21b08fc12d46038c060d6a885c455016144260908352a20f06a40f851058b0a0114881c6f50f7d4406205845ea1ff0ef41fe50fd83520b0287dc08f020543e6188808f020943de18a86caa1eb171c34b86aea1e7089c17d82d71d7d43c618986ce896312c43f74ed39e6a3b4c1208e18a1df3dec37e505b8cba416c3c587eb1f8943b62e686aea1d743ac87790ed1c9a076c66450ef837607440e78ccea1db070c0e28cdaa1d743ac6eb8cab03923702875d0eb195207546e350eb837e06f465850e98ab23e4a873c4a509f115be26b846e87470e8c24d456d8ade15b424d50e589a211ba870c1ff0829437e3ba83daa1b7070c0e78e5498f3436c86f8c791d8d437e11f82411c11436e71290db1e2d437686e90e08fe71fcc27b50dda1ba08fc86f50e19b1a43846b850e388ca0dec8555025a04a30ea0d0c0610341438611e8d44a1bf092469b50dd9ad2090469d50db847a3b623cdc4df0f3543660d482c6849b0b5c1264f959f2a1ce221dc37f08760eda86bc2f5016e1eac19d50d580ae0a3485050d38dd2173a3f9c7f30f4143462ce83b0a19f08b432f4777893e1dda866cfbd0d59432e03280168dc716e437150c9933e1e82863c363099943162fd86ce9e9f17ec7a750c385ca4306182834ea17f134427b50bd9ee63cfa82cc7a30b16416285dc65d1f8942e62b58d5aa16f1a3c34e869b0ad6)) (q (ReplayFast.packedGroup 6 0x764725471385c21c4a16cc2d90d5d4a5e26c88d688fb11f407e529588920eda949c44f0161424684883e8a523146c00b528f889e02b2946c69f24f14a2e1e0843707d9496e92d87a2a51347bc567522b8b8e48aa3cfc79f23ee24ba389c5c90d5503de38980f6a12b106484a528782ae19cc1928278a50b1224266511780a6445a941c4d91b0d47e6169869723f21ab2940c4330a0549fe06a927d84f2056c02c505da0ba1e9293dc2eb0bae0fb227cc4d509f149e62fd92548f230d043af8790a4ef08648d55275880e126a939c60724a949c66b28c4102ee351a937c21b068149b610c926ba3de24f28c7c301231d49a61b38ac49f5f0c5c7d7443b80ae10ea933c6730636428a932c37f087a0eca931c31723d943b626d82df21d9498639286fc9ccf0864733525f82ae06622e0c5c10799497626f812323ad3d3e18f8f4e829f0d840a7525b9f7a1aaa92cc21905b60d02900c2df2401495e37286f0a4ab19cc19286d0a18b19cc19290c4a4a70bac8f852518ce60c94367524f83763822926c6950d2e2b72925c3bd0091492617c82f515991c8609780290e410cfe0b6833ea48f136c16f85cd248b0cec3f387b38eb212bc3d95243877a1de43ca84791edd49069208ad905f22c02920c2f105fe2caa91fc7531f8948f62bc815ea45f145491750698a5a14a41b19068a23f0d8c88f47d981be131405e91e723d21f6400b523b817a09e2337c15704f209c43378234a217014c88552398a2e146435252379ef2133291ac5b9036d37f609a813903d908f611e8dfca4670ba42f047e387521f8a918c0e10d3e0b1a917c51f0bb548b634b88d6a457173454652298c9a1a928d2d1a505fe0c044a25227a28a0832912c60708bd488e34b86951605488634b8695160146e628c85270bb542be27490ae8db31b648dc521f883644aa90ec5551f25098e0d48262811b024c7b24087810e023290dc093015948662e682e10d55485e1728305221148567328e55039e37421c3c3870829484e0d48210a423026c00b520f8ba214ca906c30b0699482e20d8b1ea41322444498016a0d70ed483583b8a40f3e6452542598aa60962902c03300b141062128367208213da901c411082a0dfc23152018b9a1aaa8ffc42512f947f61859146a3af038417380ee953b0bd41788a9c937326e48eb89d6a3f70ce47d286aaa3f33e9419e4ef99b0a13fc77c51f7843608640a251f585f21f9c2578fa09ddb3bb46bf51f1a3e236228f9c5c70d5547c678984ff1e0d3bb677a84ff1dd947be18f869f23db038417390d8a3d7037c07751e986c2119c24d4e678b96188a728ce5103b206fc7334e519d3e073472843c981be0f2403651e7827604dc13b51e5891611a411a8276a3c702b43198210a3af0bc48eb43b3876e0ecc2a68258a3c310a420e898ca3bf1fdc3a782a88093119426b8792808f011c0008048a15f036c85751dd817a014414680d49f330c9433980bd051a3e62418c82f1062005a8edc31d221d476621c85028fbb135c3ee45258a4a04dc09c852b0c1208328ebc2ef05e6271a3e2c1df0f8945660b79158a1eb136c87a5043816e410a3b4c49f0ed11f2e2a487ca8f6b19743da49c985ee27228a5c1bf22a52d3e8a48b4ea133108c8a54fd389a23f4a1dfc4e121310d761ae83be8c4b13bc31250498d2a3f720a0c4e1209104b609681408e37008438d430781720c1a8eac4df1ed53f0e08f8fc2a24317b489086b89f2f1a5417c8f96a3870aa43a8874f18da1fdc8e151d3882610441c3911ea3a313d421587a70fae189a183c113060d473e7b884e90d2e3eec06d847d0f291f061de84db0f81453e1de914e8c4b119c1b0866709350cc616990f4865f189419783311aad43ee08580dd21f521b60ea886ca39b024c22c42938a5a146c32f8c230525453636e8356a0b73b8411d8f1098470b94090830506990a4e08e83630a5214b423380150a3608d414981b9036e3e4c14b90070d4a3ed42f182e120b645348e684cd10ee2ff45dd8241184547360768dc6a29b03a46e3513b80a2169282dc36308ce1b741ab868b01d203b424884cc9f6b14a428d8c530bba2ec61af836309c2113c1f448d78cba3ed2431c4d1093a416a149c11d05260b3417480e910e2218c8a6869709b2197441680db11ae3f0c43a849d052e11bc1aa878705da0c2c3a6913b0551235e26c86ad0fde1e3c237849d0dbe21d2149d1cd023a146c7c9829d17620a4c0288357069a02c4176830b06220c4c31c811d0a52146c2ed844922a2235c41f884b108e210c41888390d2a198c26c87f2a39b14b411a811d21b92ec628d82e903e207d414e829300a22ec41a64877a39a171c2e68876a39b23a42e4886a98a7138462951cb86c60d842208093081d21b643688790bda21da8e4c2970cce1b5c34751b986260d52871c449237141a635284cca00f0a5c80348d786be14a428d85db09c20d8c2ee83e9082e0ba407780e10b8a3ff422488d7120222c446e84a10d2e23e4630c65d20d1235e07780e10d2a12fc06b846706c2235c3d08f711fc23f546308661090a42dc17f80fd00f6029c063849aa16f46dc43e4c618d6e3f5417682ff069a0a2c43e48d789d246dc63088ef11ae23cc447849f21c5318626a9137216e2352629c35f06c60fba621c44907d11d866218c610ec236ec0bb8c52a38f) (ReplayFast.packedGroup 6 0x3aee0138e07803201122bcc53b025e0d6c3b1872283bb07742bc445381c61a7c7a884529bdf05ac8bc423d847a37bc76282431d7508f611e8e0704723b8a11ec23704790b5611382d49c0b0354246849301764b7a6fcc4f101ba431a601d2f11805358633592d487ff1de47f083fe99630acc11a47db82f245723becdd51bf205bc6db46bd81ba040a0eec1dd0d7a073c0e88d028d7b077467181db1ac107760ee81df03a6336a2bcc5790d7a32ac0f08d608d7b075c65845799bbe32ec0ea8e04895b15e452f42e385c60d32251c64d2472197a1fcc7d10fb61de480284fb06d2128c23983f8890b11a432f43ff87fe0ff4240904e890717f496740f981f603e42418485095a12bc200877d0d794c8e34f86c8a6430e4c1ad403b83ce487201bc03700754c7614b868e943f0bdc50f904894470bbc511531b88ae141a98cc6d50a094c5e33386d3207d4be626c8f9d8cba235e46b84751f394b1e04d92c690ff21fc8f3c0bd0cd6479a972c65d1fa54a7e7ab8431040e082413c528584fe0cda8f3c29123cd410e82190be8b1f165c2c78d5aa3833e7c5904af795ee0bfc1788b2095ef2b5417c8af6a1cb2b742f68ada953b403c345854b201126e654e89b8a1571274872508b82424a7a3eec49f0fb93e5e26a8f9694cb139c85545c38ce62992198c4db06610f0e1e185c2a0871e8c7de90baa013193c32f4f9f81b63f847b8869923813dce17c85ed261135e617a82f91591320e333931093171e9c3eb87ad0ebe1e8c7de898b127a108c6bc42a799060a9c18d82910cce02f413c869f2012422a641cf73054e046c7cf86671fca199c34f831f0da2320c2f384d523de410c867c4fb1e7e4b92821c7a10f5a1e9c7b8875f0fae410c17a8f41257e12bc3da893ca087253498789329907254c8f7894105be410c17a87ad0ebe320a821cf3f13293dce15386670d3e3dcc05e831b21160a4413c900981c207ec07582c69ee704747cf811b12e21354153866709c203844a380b7201225ac303869f09de428c1768f72a0131354333869f084613ec3d187a71f7a1f5c8f7831f126a1b442e485e70c3e188c2be821712460a6497c868c9ee709cc2449285201201ec20b8f729fff199c7f2c60726213dce7b984fa9f3f4084153c11b023a0a9c7f284f30dc23e7c08d811d12e625544cb8f3f0f423dc47a084af0f693f967ff84f30dc23e7c34a8fe505f21ed434a84d5129e26544c5866320861fcc03d8f5712f13f964a38fe512d9412e4cf92fe9fff3ffc27986e11f3f403c148866b0d16152c05e8f9e9fff1a5426a8fff1f2e12b470189531fca26527ffd31b0f42213498e42a7a62e02f4153866b0522403c34585951f3f433c7ff4557875a0dd42ab868c854f4c5c08d82910cd6135499082a7132e127479f8f9f0f46195c2c5868d08da18ec31a904a9c0308541428340854f1a543da82f9052219ac05e811b01d60c5c15393191efa24f449582dd1c014c8608d811d09aa4c6c3d1858b052219ac4b6849d1f3e11b432b83650d1a4c7e31d863507d549f618b82a724f94c5e08d811d26324c7c16e9321132e4c5c79f53218d2a4c1c3da894ea63f24d4170931b0f424c7498bc65d262d4c76593899f15494c6e79f896ca633175c0d482e703e14c5e26a87a31f7a30ec4b98c8112a94c5613f90d6a627179c988c31f21454c3e2119276a5973cfc32e92ca9af308642e4871324b2189c32b827d1af1320616e8c80a61b1f9c19d90cd895e43343ac530b8bf646ba984cf711fc21ae435d84af2379439e2ac865e88ff0be43ab875d0f563f8480290e708fd4c1e34a82dd1f9709fc7e551d18afe4742982c1f1053e07b232dc2e10cb5098e17280e1060a098a658c1d919614c0e32e8712a603135424e88d6a5ff1e8427d52fd8a9e3e4a97dc5510cbd4be632b8712a5ef1aa412286aea5eb1a5435752f38bce0fe2978c4690c954afe16f92bea5df181c96752e784324b9a1b7c44906dd4b9e97390a2a5db401427c52eb836201b2963c3c1070d4b0696392c116194b1e21592c68cb7172435746598b2e1a32289c6590cb6144a860c6dd05164302974c4d509f54b9e2f391aaa4f7113c93d52e58846262a971c3c500d9380609f8e00a18f119c86352e189aa1aba96fcf5b09994b6696c8966a5bb0fbc1f583c108c14b6e05e828d23514b662158970a5af135461d52d5851a0a9a969c55707dd4b462118ad4a59f024c21b92cd87821042965c77f0e254a161e0928508290b6634b85c905b14b261e0843507d905760ae820c84e713b41395211812e48422adc4e10bb207d42ad83ee88630f04218909e8f3b0c7c300437f86fe1e7282ec41f20ba44fa960c42b258131f663e8e1102ce3912963c423160d482e214920aa58b2b5c17d8aa4a58710ac2148b04a583107c58f515781c2455a8bdd18f22f62aaa845c67321154afe10c833ca57b077c6af52bb8f520cf295cc7550e514ade05e832aa56b0dec89b87a10ef241d2959c5e725630c5c90952afa14a1d72849c437212502be03d80aea55b02dc17a80fa87f7029c058807b082e0fea54ec2f915394aae0b6917ca55347dc10a8a4aa54f0cbc6c252a5827604e4160479d81261e72951c37b08320e6a01cc03902bd285e21b8a16a543147c2ee529f81c20b9479e529d899203ba94dc08b014d4a662e28cf9039a)))) (q (q (q (ReplayFast.packedGroup 6 0x15b42d24893811e4caa448c10b22250d064a9889311220d04515811b0767014494d4341959e2a6c1d98aa9158e2acc5658f3f0f5a1d7c16e828506760d044e2821514a52ace4a98acf15362b1c08d816109be3dac92e8fe315660dc452985e1157a3df41b385cd027e38328edc08f23b54a2626f8123263127161d98aa905da40cc4e282f925114a0e34b8465096242ea567cacf138a224444991c3817242349a04acf87662aa4169869701b60bc49a38acb267e2b3c7cf91c30eae1f9419d823b25062b1a9a3c3b315521a5c3da8ac6a68b3f143f287ef1ee240147dd92df88ee13e2916c2e11b11407628a856b0cbe1a221d9c953245a4b7c08e8297158e1974563849d157a134c8208ab300a6286c24b856f203a0eca9a1d06d01a94b7e7d98acaa45b224444984e12116454454d8acb052e48b426484cb01be022496f522d958e1274268811d01de0b3491651d789c2475a94ec4e1253a0fba138c13b026e09c2990c53b2641365e2b485af1b2d31f69a18db902e631f29a1c13d02fe31f29a0c1091ea53e8e7d1815298530074614533d8a92176a31ec5f70c792a76335829115394bb67bc85b900d206da76ac49f252d253e11c8ed4874316b44a7805f07414abe2348234a5430bec2ff527f817a49fa943c3c5002d4a1606d85fea503036c935c65d0bfd477e3cf89352257248c10b89709aab355c11d8d54a1ab171c8fd4f819f0201da7f3c39322c53d262bf8d5c91bf13bc46f47cf81761f3a52fca5f1a6937a60e68dc098e714549504a5f9a9a071464b43cd8b7a10141e64997825247724cac2491bcd264e11f823c9307260c11d82471bd1260e6f982411d6125e63258303046925b698e854b200d032e02580530196297a4afc2991e91253e2a181df22b924f63bc8fe11ede120435a491789be048c281481d851619ac13a481b8b9a171c54241af817a09d20d1c4dd2501018e0d1896d023a018c14b8c73035d1fce32f868c835f068c4b6811d00c60b9414b8fe7129e068c4b680630612265c172811d060e245c18090830fee3ef42e1899309aa1a5433180e1052e207440d86dd132a1fcc32d8979127a4a9c00b81af23d612e427082c903e246e4325477fa5da1fba2e1c1a31f6625b21a9c31106a50c36188810d0699044e3bf912a80c7257c4c182d7034625b42e18997017a19ac145881d10360c2c13a8225219e245c089830d00c60412867c69901b60bfc8e150a58cd602f434587b104e9262e34c82fd1255260e4c1891703464cdc4b64983929e257c17d80db12be068c4b685c3132e1a6449582d712bd24ae11391df20211c46957833c880711d485241a385ba1c4448b8983132e100c4c984d505f211fc859895f03460cec4a780bd1ac20a144954711821241844c54479851e4a1a200c70f0e221e4c37684790801100e8678983132d0e2605e92db21aa013411a852108d2194c24d84cd08060e22867d26b131619ac1698697219e245c17880db23863e7c112875706760a1496d892aa4db10fc280526ba4d6265c942895f24da49be05e8d60a4db257c18b892b24d6265c867891705f20a1408f82911aed49ae4af923f8cce1b5480f5045a08a14ca867c23313153c6e26f8c81821e14122fbc5f70d3646ba4c5c94f0347068c98389969307170c0d1896c8d630a1493745c3903a206c8e486d7200e152c358894f0b861cae290865e8d633c6c48b830912be401c14b881d10361cac4c983130d611cae26a82fb01b6195c2ff46598d2e48fa2ffc697044e0b5c91f431b85321caa116d0710d2e0b4c7b88d7c83474cfc4c9933b122e068c4a7933d19020a9c4c182f5016e09fc923926a83470a4499f89930cce068c17682f11892257c7a6925523de49e430384d5132a262c86741a385224cfc4c9881d1036199c9a0895f0346499c18d86d31892265426a82dd045a49b419e87590eba1ea47de9005095e1ab427a90cf0cae25e432c85fea683036c1678291017a13543d4833b050a4a1c4954c81922e4c1c4cb933d267e264c16e8c80a67f1b547e14c818cce0bd405b827f06761f9c86b87570eba129c23a84a11ee21d1480284fb12f203ec12d807b1902195c120933f0da6265486784291eae260a99fcd8f0d12351c17385971f254cf648b82f5016e09fc4af8c57859e315a99dc32920654a16983894e9e770b74942447f8eae11fc3d48fe108ea3cea18cc31920654ce618e82c4a66f0c4481952a78176013c06a4c5198a2404282ec4a106f641723a5c5490d210cbe953832f0e954cd601991988d9f199c36740618b5a0182134c26900792e6e5cd8b9909354cce2eb83ea807b00240af803d093513f62b4816309f94cc600680589b8f079c8d041c39b8e070c0f081cb19514cbe3089188a2ab183c8c44f23803a45540224f198e521ccc6cbc153000a069227fcf191b2e13fc791532d85e61ae2995c10b1ea54ca606e8106825704ac28250cd894e4332993c32320654c9612e822ea5e3059c0bb8e30a0d741ac23152df823a3812948cc7707263c121c0c38107690b8e18282e2a33b0b5c9805179884610a44f95155a33a04b286fc3bd0836171c86f84faa09f14ec1c9804722aa0d6a7ebc29f03e23df278dc11301723f5a031c29701aa00c40314e9d826a4a4414e4e439d3a390c0b781631e36052c7054f5186220d52762c64f0461) (ReplayFast.packedGroup 6 0x14a428d83e70cbe401c352933705fa3eb414d852d04a208c4248868b0686089c5fc43e78092047414b914d00921f0460791c7052e0a6c296825104620f9c9b8822713290f9e29485230092170c38787c1181e471c8038609023a0a5c14d852d04a208c483b822707ce265611e926b132a260a1f3c011002a027c296851b1f260a740c5883f041e11840f383e7227a208c9b18ed10c223b3a935c23d048a260a8e3c52d0a36197a17ec2fb05fa212a607c049023a14a48e48297053614b428d8c0f0d4a197c3468491069a3eb61b184671d8303a47d64c0f8e1e012499b880500920bb48e487c10b86036c1288a5726f524ae760806280931c3c02488148f831c3c02487c1102920fe02b85a3238d1f06387829b0f8220fc40646cf8dae1b3a41fc2970a5a02f433593208f830c2c406470f8b8601244438293118a1c3c45c90e3116a107c82188c08e1f2314460841b2085170e024829b110e14a4291851b09d646dc7d9881522a241c445c88c90bb6171c99f8f1b119a182441b832b05fe17b478e44ff8bda1f02024c83f110e012416984eb236e3f0c99f86db11160d0444b84d9135620348a88884809320fc9a084ff110e012406d82f10e1e49ac2e1470fa67e454449588ea80931a5c06d84e5077a303c024870f1e814a0e36a86db1209303e1698fc30daa1b6c26d88f9135623d241fd34109fe20fc44384e5181e0ef426d80db250623ca607c83f11ce303c47e8bb11041303e41f934109fe036c178829b181e223c05b82cf04fe1f9a607c60b110e14a4296846706c2148c46f91b7052219ac48086090bda08d460792db27170a1442c5341907e4e2c05c9341011e20829c6c65d18d14e2e14d8f1b89e2119c26f80dd1e361b54834535d82224d729c4c28304360ce227fc887107e210c8f488470022005427591b710620bbc196829b0a52148c706933f082e212c304832b0bda13fa935c4d924d547a636d8fc2907f47a441f538785e64df241fc69705a6135441f82f101b64e163d49387067611dc27c87a10f461d349c2483f8d2e1ed441f538789aa0b4c34b82f101b61f9c7dd870f0e9e4e167de82a90476361a8f4d38323d14dde3d092e8a3d3135434b84f1017247a49c287a10f463f847de9377202242ec47c53859e7e13c48db888b260e23e29c1c0b90c494dce36d937288971b6c225538188aa43429bfc73f043d137614784dca6fb1a642f686b8a6f7240447c8ec1112d4dde330866b112e0bcc35b53738f3620121f3c35f06c613841f34ff78cce1b4c7fb536f859e3fc2759c22705de3aca478c4eb09be038486348ef8cd64dca476c2dd252d22f6070832a910f23b4443937711e24dbc98388bc91db23b4477937989d646da9bbc8ed267e23ba9bac6950f694dce27591e8a6e306540a5536f91da3ecc47748ed909a23b2668c66b09e203048f44293852e0a4a2fac5f503a2071472745f599ba06ec66845f38be614342fa536d85e22c0a9b5c51b0a52176a907c5d5241d15e62d48578a6d3171c26d83bd083a1dda3e0c37b06ce1f029b3c19102854d962d6914aa6c73a047478237046a39d2821c4d52085333666c8caf037633329b0c65d21554d7e27c847520713d0e7a18e0c9c6305d4718535d81724152495c699059e24aa9adc09d08b94d6617a82f914a94d5e0b28e82a6ab19ac2cf828f0d1d4d4e07082a71e79163e187867305161b5c2c786caa6570c3c14586d706a944d60858f3ca18b0ca487d50518cce428a7eccf6b1fb1406636990c494e302449954a6f9f3e4062376c0571579114622886ec94d344d46b5445188a225067d9893488a31f5499f84df08a247548ec89411272250c49d84db05ba26ae20e85c70d2a4bd42f68937927a1f92258c4b121e9219e05c934090cb02e404780fe8ddb24dc7e186db14de4cfc53886951c1a105c7d9893510ca219c8a88083088229a44d58a6b0b8e0be42f686b9127a1fec3e886ed0c4643fc8fb807b210d1376060866b20a104ae26e812a895b04dc09a8196845708ac25653519272109449b534f8f6209da8b2c4d922c94d361858354a69719a42c6868e9c6f4d2c7408e3702c637da9a5d34b1bb605ac6dc534b82ca05d471553499ebe3d123c4cd670f1235d2990c23504e94c6e2a590b89c730074990458f8cce163c3474e299c7205e47145165893e11ba87bc44907d942e633386cf21721b2a838c12926351f8e3f18688820b31b48384103820a040c24c84cb21ed1d1e1138746a027459420f9012a2cb29b420d8a688c1f152431485dc8af3183c2b483f500fe17c43aa870a825f05cc2b18393003a15042bc812f0b9645929a3c1b91eb91cbe2e2905e8b031cbc2c0426184c245f27d1c5631f454c6629392faa61306e490e4d3387a625d264acd33192a06ec6494d3383a206fc69952d5837a3252889c5270bc51cbe396872ea0bf417c88981d9039a3532889cd51037e357a82fcc971942070464a505580a22af2800c5c923f5046608c8df89fa302f496a4f6b85f24c22706c11f20011e1e3c387dc9bf3023c82f47c98cd6403c3e4868a959f0be47cf82d320312b2e1bd83bd07f52b1e3578f9b0d712af614c80d49567199c7e84aa98cce1b4c2fb8688953702e44494a5381ba13c42338df9056241a23c3c7870ef24252515c66720a90ede2d183b6938b199c36a905692a7)) (q (ReplayFast.packedGroup 6 0xffc97f40f38836134c23a848109ee41e47b740d9809240a4451407d8762028c44385f5100e01f447480d911d61f042118f7326ed036644388e908460124451866706124c4445c85e707f249dc8f7886a80fb028c1d885f5100e0124443829302be0cfc294851b0bb6171c400841b09a60ef41ac84fb21be1e843d187751f7a0f6401080f3113601f42f485eb01ea12bc06c90ed0d5201bc7c18513114d03d620d84d309f61e847b884ef1e8242da079c7790cce139418986d701ea1b2c79090ff0d2603cc921433f81460ec42fa815f0526199c443841b100e0d7c1b083092622179c2e392b507f201f43d288b480fb171c20d83f90c3e0ef426984fb0f461dd41ec853b21be00843d0877920ea0df487f807d0c464ad4987821b0b0e1eec372806e82bf0a4c4438807009222b418488c90836134c27d87ad0ebe199c18f9311203e179c95a88d906be119c1b085230022237c029883f06820ed442d815f05ea1a1c1418e35067e31aa149c887100e01241ed88ad120a172c14988c88b97106c26982f909f61e844cf8341062e19ac8db82911fa2301c142885a87b714a42918609110e201c02483db10564dac20d84d306be0d8427d92b50f42172c7b9884e8b97106c26984fb0f421de487f807b256a0d7c1b0889b119a22d44cf88811072172c95889349057146c29485db110e17b446684f308360d7c1b086e10b8e3cc46d78459014a3abc1da821b0b46217a1edc82b10a64dac2e388870836134c27d87a30eea0ef41ed804911620b940908d89220e21b46af48538a52148c304882b0a36221c20d835f06c24ad42ed884f91ba171c41ccf2f07f236ac30f80a520a520ae1838886900f012441a883b110e201c4158c83109520ae1838846900f211c443883b0bce201c20d835f06c24ad41fc88390f4b187c2be8053076917d61d880a30092221c00a8011270217d43d2883b106a20e462984a11096487c3d087a30ef23f847de914f00f620ac41883172562084c416884f102e20da427c69521d920ae629884b1056412441b482b860a20aa3e0c29311711e96443804901460ec49c088d30bea0a4c3e08c530f4a028c1d8938111a6221c42788dd094223ac26984f70f421de408d91b11596010482e484f81460ec49c088d3109e233c44184d32095213e9c088d3226e1e844cf88852076222a3d2d3810a36213c45a88b9094246dc05e8291243e35843d28853202e0a745b78bb7008215f4806484f98a64e0428d91b705222dd447588dd226e1e843bc914f00f63ebc42f829d050a213a5bac2f9017a19ac1b0831702362e6a427cb97181202945b747c1a70214b4451889f1136134c250921f0f421de48a7807b0f8222c4864887d0cd646dc148823525b6213c142811b172d1f0608d8625018e029a2fad38111a6012444385e70bea1f0441d92b510711f069c087c1119e179c469804916ea3b3c6c588b89d9f44dc7b587a08f834e0446988870f82362e36e92168f83179c9c0860b1b163b3c3bc87a1243e42fc25087c09d9f179c9c0860b212a1f042fd8fd911b9362e45a88c1212a41e485f45f59146227c25090950ef217d21d8c0a30761314e33386d326452dd6451902111d51ad626983bd1b4e24f435a87a108ea13da403c5c710750ec640c83b11046201c02488110dba0a5c861482b8426205e36e852300220b9486190c1052a057a403c887083601244088015002220544038805013e4ba43d087a31f7a205c25790ed101247bc413899f1ed64acc40648179f2e408441348078092204482b8827102a0f9e9ba80628763221c40c841b00922044279835f0a52146c305845f0bb6171c7938307104e0c2440a806306be0d8485f83670f4e205c3eb83b10afa168c313821b100d0c1e2698b748147028c183882b110e362c4028ecf101a0f9c6294ecf902a201423383610cd60c5c8db82911fa2237c403882705f20a146034d8b81460c1c402882b110e14a42918309104e0f9c406828b1d9e182441185ed054e0b941718d8b05c22022767c6dd21850f9e26a8ff30ffa401489f881707ce3b3c85f8062860f20ac051830698a7299c413430789e24e0c18391b71763209c40a9307101920ae051804910210fa62f686630d690f9e22390d081eb179c2f683e71161028e0518049110e03d4149889a81eb2ec445690e3113e107c45390bf0f5a1d7c3d08fe10ef23dc408d837b07d221f441588b12706189441a80b505ea03d4805807b210e213a415c2f722410fa65d888ad21c6227c20f88a7217e1e84268811b08ce0d8466888df07d23dcc45840a3a1e2299c05143e986be0d8c87191b71e96477441c84b3008220ac250841f227e0fa43d2844f202e211c2bf900c8147221c1af83630a52148c8458bb118a6438c2708fb50c1217141f482a70146105c4258837108e20e42f6837b226e0fe43d086230ef23f8410c9121105a0bb490950578cce1b4c82b50f182163ed68eb8fb494cf1a7c277836308ce038453350418f46487a1a9c10d06a53b3e211882289631a5c27283bd096137267cd92f4996703049944c43837e3292607ce651d2e07047894bf98652023c10848f5889e4cca46ac49d20811f0647a938111a91c3e2708c428beb1e8490f45c386260d3a1f3c6670dae43c20e1d1b503850bf62fa8dd91b9206fc659404980920a5c14d852d0f82) (ReplayFast.packedGroup 6 0x5843bb402b8a9e00ba005c17d0c5e182c0dc800b19ca077c6f0854f234231940158ea1005f05242d08374805701741ea85410722458a005c1b906fa002c66181f71992071c4118caa80170fd42d4857d05da06e40e681df07aa017401787070e0a1c2c2bc835d0f0a1d543fb87f9085e10b437385f10be6405c271850f0a22159c2b284d50d2a121c3b88793005602cc005802100320e72243cbc703ee2f22017c05d07aa0fd403f80810002009c017802b0b4e121c41387cc890f0f542d485f10be6159424386e70f06209e37280708dcf10bc250842c890f13a424386e70e2a1ff482645a7974246845b945798b521c2c3aa85f10be6159481c437d87ea16a441d857902c206e47c48cab02ca1a1c66c417d8c5e18d431d88170c1606e441381f71072169c0e992fd06fa322c65e8ca70b520fd40be883b8ad245cc95c85f08b4f06e46858d11198a32441fa802d0ad220ec8d08c2d02da4aac393872902661c243aa873700fe17c4111805b0b4e06dc15782db1a0520ee2b4802d0372077465d82af02c645cc39387290e121d5403f85f100b6169c0db4839904e07dc31786350c76205c0dc81d103b24bf46de8d1f1c263874016805d07ea01fc383872522e605f6343817c906b00b41fa882da2e61c9c384807e90570e441e989270b4225d2413c62f0c6a18ec40b81b9041e2024411c54f0316009240bc1b903fa080c40b4821837a340a40cc1b91f25205e40b92fd1011205e0dc881719c63aac7528e2f09e2377c8d08c6300523d747c48e5102c20e448be857b1c0d205e0dc881709e2073497e8dc0902f06e466481c725fa32aa0e5c817103233240e58cda903307840e68e4c902f338c72981c91d25205694c8cf9037e397a408d2991d09202640481d103b206fc6e64809901232ec0dd8cd2901307040e98ca8900f07440ec8bb89003091c4a740bf85ba02fa3fdc55109091f6e24f88ec8fb3127c50c47c180ae3efa363c4950d8e10323ddc3911a6508f63dd898304791eee4c98994857b4b7423142bb857a0aea2bcc02d00ba15e23d2cccd0f4a37540df8dc48f4b07440e28e4a8f3b325452f479b827e292a23fc2f908fd09a624c82688efb1a7c3ce44538642114a1ffc01d209d008e01183fe8eef07947be4103862a040a3bac127210d1b8e333896c8d7707443ed46b589a62352030c1c100c1187e0f386e28c1f16cc3074603808230a22fad1cb0091170603585c08bd7046c88b45e9897e1f622e5c10b0159161e24691e48a4f135c3bb452389b242ea28bc2f9231d144e33485710d1d13de06d84d505a64aea278c1df038a394a1ffc5470c0604b21edc543188d0ec60e981d919250df66ed81d9196d0d661ac837d1bb605bc708437d82d2058c75143599c8a38ac0bc8db882fb05ac6fd81d9195d05c60be83590efa05ac0b88ddc82fb0df4714817502fa38b21becdb71b6a060c6dd435982c605a49ab433f8b722dea189c41b131d0a4e29385170cbd0a2e6cf83d71b35057e2a19160822f313c08b86110c26369208bcd5f0c1a3572079cc470a1245c206cc42307f24c3a051c22f1ad501f62339068809301f47d980a30092036441a807d110e20dc9b98847022e212c2f688f10d2603cc48b915124ba105c41d882d127a1f9487640f381b2028c40240d981b201f444380f302be1b6c4648815118247548a888b526d222e20afc07d0f3603cc06c881481e73ecc03e40d980fa4de403e8049110e005400880d910fa03cc9048117112e0be42f686950d721fdc7de880d24ba454443090ed1109045e91f807c81e741c440640d980fa012406c933f11620bd4275846720921ff463684df20d2035c81a40d980fa48fc17a807d260e23c43498fc3250623e426c865d05ba09fc35687f10ebe0ce410c882724ba21e204fc4d902bd01f603e80491156027c480831f00fa0124455809f12020c244628667110e28ac85186d30bce23f434f8a6723da239c43a841d11e6399c3e98fbd0cba480204fc07d0146210c02488ab0a520054291851b00221acc07988c505ca0a4c18988fd0c120cfc06c8359013e422c8a388e70bb60a2c2e3888f06023c7206cc8fd0a52146c08b8821111e422c18088e70bb603621accd2f0602223c1458c2310410cfe03e80f3118a012418288aa862701f407988c5009222ac182807d01e6231436e804911560b948848820852701f407988c5009222ac17280a3110e005400885e70bda23f436e8305102e442404f8212822f23f4294851b00f64ac47d788750bba21642e482171d5503ce03e80a310860124455811705f203ca0afc2dd2719045e983888e81e719ac18b91b71fa20a449c58c06814701f4079810f022e028c6688049110e204440680e3138a209c0af90671045057e82487fb0fae17b40af881909be475c2818809082e49da0afc4db13560b3483141178146045c7d98814822f01f4079c0a3104103662e38f1c8147042c05191db1e35028e085804900fa476c455407d876201f405190290092431445840a3910e028c1d8807d01b2134c024815f022e03cc2f688ad2702227c89f87a11fc2042c6fc904910f903ce20d84d3077a369c07986bb05ee334443e4117910e012420d889b022e1a5435a4117822e13c423385230bce17b445683110dba023c87c8f510426126414a826882bf0ec4814807c81eb))) (q (q (ReplayFast.packedGroup 6 0x168c0ce48439caa0714674483f9d5e20ee0ef8ce8907308ec5d34827998237940df8dd0902f07646fd47db8a3208d23e6c2271d991e261de85268ce338840e981d11a2909260d581ee848b3abc1a48d5e848718143389310847f08dc11f87b1049108fe3c18237847e08dc6b48243048a34dc0a18d70846f08e411d82371b1a050c69d423f9aea359c3c4823f02863602124cffb0f9a09241228d388f9b36041218d448f5324bc21489268f0b34fc6bd82391ad91e0e11a851905391dde33386ca8ee313541988429213908c61188ec50ca21a2a165c69f05951d9e4048ddf1ca6071467147639fc240149af475584fe3aca399c2390476389215ac2b5246d166e2cd8f448e171c2c3998e790472378a399c2470476374a390ccd70476339a385ce871baa090473947079cea3a0411d8ea68e0b036c17887a906751bfe33386d32055141e24585bd18bd10fe21f85068c1b18348c446ef8a8200841ad46e7881611722bdc0430af645f2308c8270de117c629e817f188d169e0b9859380321c822bcc72f194235440e28d4285170a2c64f45678092445430445658aaa07ac7c945118d361a74642911a8a1f416c76144e3846a08f2150cf011d8e0a847324487a3ce2232089c429022643d2217cf7706810e662e38b28822b3f242a5868e820302e408a8100828f081c720410785223122060c0c1011e041a08cd33f085e04641cc814720e204a42288fc30d021a0c243851121d20e2208cc147025211441c5832d0aca051c094811914ba476c4db907122a229ec91583990cae29549ac84e305ba09fc8fd44e3828e41c4546839923ee0a6402890e9033a1a047e1442f828e04a4228838b065a15921c4c051033904661cc8147085e195c08c91f907120bb417990fb136d10be8a884d909b629d208cc2d3028e41c41cc865722321f947f084e320223e7c21791f7068204644da442fa6ba10ba271c2d3053645442f0812908a20cb453d8a8d0b8e109c929438985e247e20a3d33f12861acc0a38145023e0e242878932859313646344147a3d20cb40b091df0732138c08f8fc308a21a040a38f490681051e08f845107163f0c34186811e96051c02c815b0591138e196816123be0a0c17b901b21050e662b3933f0a1e383420b91e9267e138c0a2811f08a24544220857914f62a345408a870b8e136c2bf837b077a127c1b383988af347a42b384e30a230bdc84187ff0ebe0514141857923ee14422bcc2dd0671159e27184eb065a047c99f8e0d08a20e2c24380bd0cd60a447a5868d0aca49f450893350b0d15963358291023e3d2c2f480bd11de479c70684df09d63d0c1a8844101120bac0d8806d062e130411582788abf46f481c44e3823e0a6485484e3260e2a1c13f865d1b01144604f8a848a1f250c278c09f00c5138e2288389090f295434a87db149d0e263358fd11e9619ac14c84eb0bd2137c1c48e0c885f26a44cb8908885b09fc16982271d61100e34c82f306763e84201875c87ff2a1453e85ed150d069e0d3821e87cb18442d483d70b9d0e760b79168860705bc93091688593065c0b88144858f158429c818307c909562b48f8a82ab16bc8bb86130ac21ccc3aa85ee81671bfc8bb402b80562e7c0599371016603440158b9f02aa122c346415588d2439a059c0b3179600ac5cf8b7102aa2f3c1638bd504aa06140f58b8317ae0b245e982990bc90b261eb83fe858f00ac5cf815502fa2f3a135c7670e0201e212acbd500562e7c5b884891eba2f4c1da8393243a2f4c5c18bcb098212d45eb83ef03b2466a0aac0b304fa123407580d481672f445e5802b173e13142618469091a055416382c90c960944135825d06062f145e78335170609545b88fd701aa046c0cd811f00c60914217896f17a63f4c1c880b284ab131425a80cd01dd05560aa8b8282fb064c0a5415588d208d45e68bd100562e7c0aa8b711fae064411b8bce82ab11a411a8bcd17a205545e2802b173e08dc1ce8187179d055600c8bd108d208d45e6815504aa2f3c14c839c82ab10b45ea802b173e08dc1ce8193179d02ce5e58019085a2f540b6802900562e7c09a80450dde1bc4099876302aa4aac2af850917b20d6c0be80b2885f00ac5cf813508d2119c83e8f8d1eba17942c985d303e110b65e5816d005200ac5cf90370e4e1bd4022838b07263e345e9439d80562e7c11f814317b50df62ac868c86db185410f435d8a9218dc2d2402f8ad605f2015c02f049200aa017cbdb005e2f3c3418bdc82fb11a423385492159059e013804481670f5c5eb402f848600ae5e880eb1729002e31d86350c5e06e440b817d0016338c7558ea51a5201741fa802b1d3e00bc05981dd1bbe13c41578f7909c20fb2059d1a10292318c0b0818b004e20b4717402f80ba06e41b98c63004e01fc3838725005e377c0a485a11f1d00be27881f71c5e059c8b9402b8c5e18d431d881702fa002c6948ea51d560fd4671805d0c160bb40dc836500420f4c98f802b234207746ef82cd068613c42a381f7055e38bc7bc802d082201fc58887070e161c943b2878522e60db421781651fe100ae6718ea507a634a475583f50156318c4c083911eca25d2005c17d0c7606e40058cdf03be4bf46ed400b82fa18bc31a863b102e06e40058c8d03c207340ef8d231a4234748d080ab186200ac692931f1056) (ReplayFast.packedGroup 6 0x2e7e50585c713ed2e5e4c285c713312e560fe8f009707024c38e91811a5902ce2f081b90bbe1554732914500be02cc78a4b799f2245da1ccc39916292dd630c85371f452dbe5b78a890b8e29da460c51916f116fe2df86a490fb1a6443e87f711812dce87a8f9f0fc92dc60e88d3a96df17242e68b5896af076464d4b5582da36fa40bc1d1102d144e28987c896a714648894b4b8b92173458b4b139eee2c02054c3ed01520f140444aeb9f3e2b42567d0e515a92ae636e834e943311d450c87e4956719745924a8d837e3272540c37507dd26ae1e2909089ef0bc427b46ef89b626aa31ec6d30c790f3626083cc8bd303442f4460d913e474a1d0c5370c19071e0e383a08be309f49354269891a09a224cc01b0be10c8e1eb86ee81830c8c06041158932045219fc1e9067d1aee29e86ba8e8f0a4485242fb85f61d1a31ec89f0c7929ee3698ab2879b12dc1e64a7582c2390a115c4eb0faa068c1154a1186521442003cc7d000d11ee23d8a1094e7113c7c34a6f8bf62fe2300c36106c60fe2288c5110c0111ee23d86b694d70f148bf4a679b3234f41208d6a94c70ab41174a5fa60e0d0252ec0892535295619589b91e010f0e1e188fd21d128fe11292da947723ac9884a2b8caa23aa432c5f9235d15d67b090448a0f141c7b1857509350446088886494333f8481c4a178092022a508c4e5213527d60fe8efc938b0be45374275855e0acc13a49b58cd2199490749a9850a28ea1dbc4950b3e0edc9a4499f84fe0a145144997884a25fa446cfe1202222324cac5892206011a4c9c215149906be33581ae931f0a1419d496d8176012c06a494f813a4b32071c0e3063a4362499cc51271111be812846e921319ac05e8291153a09d247ec5d922d50cde10a83368ed30dec20c876891f33c041998ee491e3154c1dc48ef82f63a5a476c29100921b4c342822f156523ae303804919090cde141833691d3356c84248e79f320d02471c21b1259238602980aa8fa713bc80791e7236e0c9498d86ca82b305646ad40918122285a1fec6230fa21f4c3bc8fbd18960ff246fc05324c9237605d80d491b33ddc56447538ea643d246ac667228246b2469d20308bd1d2621492e88b871b5c2e146e38d22199432f46cf82424caa365c2912005114e2298f9923ed114e54282151f32291a223c8f911ee005a20ac053227505960b2817081cb0f14072808525d50ede2238057076d0df62a7837c87f310540244315852e0c3e093914c84df174c0d681f08467199c368410391aa040c99b89f4820708cc575810316ae1d248c28b52846708cc1378b1307f23fb44fa426f80c60a5c611423384660474589423387f23fe44fa4103820627d41378b1304660c245754233820627d41378b1311c6238436b91c90dc642e41878f771571043608e8d8e820708cc58983150cce1b5c365869b099612e436788e311c2043408180ef203a08041748d5b14ea450482f423388a62bac167823288a70c844698f67021a0b9424c8453221d234e1908b1304661a7c46948d591aa2c4a469c2df11a51d263a48fb31625235616e823387f227d41198b57218a018a119c23315721a547e548d3a3da29d2467c1091b1d0fe61fc8ab904de08cc5ab47f980a640ba1fcc26f260e2d5a137c26f16aa1d245a987f915720bd41fc822d15d50fe6333874916a609bc5aa83f926211fe63a48b5304de2d543fc8aeb24ce0fe62f386071696108c1fc930f23de29d23fcc74916a609bc5aa82f109ee086c3fc426fa62e28fc142874916a6135416e870504dd1fe67cc8a3e8e931d245ab928900c51d261199307157109be8108aea846708cc575874900c627d4567826f16a6265c51f821b20e22d52119c23304de2d4a119c23313ea0be416e83171c1a3f0c08f84171df20b9c8f48a750bc22d542e48d9484df13543a489f505f242cc23f8aeb05ba19ac19d8fd104dd1d2619190fb00c509be1428a3e84db09b4137822a8d531a5433180b706023f543fb87f91f7a1d2435486af25ee4432460c2ff26f917062e084cc8dd714ac28e86ea9163012427690c69003230445881d31001230611c823b1c3d1cce3998ebd1be2091c76c48b1995a374c0ec8dec8e671ccc6ff82411ded22b6899913090a71e9438582390476214a455c0290ac64412410c3930b4d05ee4108e6503aa33520b2c8ab02f646340b28e8902c638ea0b2c1651c6122ae6ff8de5030205ac626918d1b7d228e0bd8dff1bca0604626417b82f631bc0ba8c6682f705ec53147098e121cf20ded215037a493c74b41bda1b606f46f2489f86c20d8c2068048910f0d841b18049088641923ecc4d70fb122168098a7f14e61094535488387be095243ec4e5249520860df81bd1a09072e0e5887d110606fc410488390fa398c0ea8cd290fb075c0ec81c1199d20761858225103921e61388894901339cc6f381d31d6d19be05e866e876320241d88d4303a23282404cd35257a325a3b3c8090ecd21b68d090e90d2121ae0c48f7c90c30764724485fa43a204240ac7db1f25204640a881090b73b24774823b1e3d21662058566837706ec0e88cd49087210c6f247678ece21640ef8de890b332ac0e38cc890a732fc0df8dce908f211c5c0885303a62ff411c8c0c90a72f9411c8be0908f2e34423884f977607645d248478472077c5fe419d80ae)) (q (ReplayFast.packedGroup 6 0xd6a12cce0900420e2c1db832303be09aa059c365014a0e2c6828c771d2e09641eb8f13016623bc2ef860b16620f941dc40b39a0a02941c58e9718ee00840598f0d030a14ec2a086fd02a201bc696800500be011473286f704021e648ba8f148a83061439686f322ea01140b38f15028f00a40a38d2c816734140528e97071631dc12c854107ae3c4c0108637016515061c583d71e2600841b28f0907720f4c03c86fd0df21d941f8835b0a16454c73285df07cb168462243d7804207641eb826b064509666828e97004238246708177025a3c8c38e80050c91029633182591d2e34141f280a50b564c2430585411e1218dc3168f0d1e2a186c37c8f8307e21cf43868d2d00621c6c3d7c0a100b11c6e0b0821e8e1b15543d78e65043e079c0b080248c37158401081511a5a00c4050805902c20624720806f1f4e087a2a0c0210e1a150437e86f90eca0fc430d8f0d0a760e3c1ad461b8c52371c78a85cf9cca017c8bb45ab814a182c1f28d050042096474b8e0919c2151c22d871d0e3e3e0c3cc85411e1218dc3168f0d1e2a05e42b0858288b7382409686bb02ea058c7868ee51c82463412f868518f102961f28d0504b23a5c08684f308b6177c732817b0b563c2405284628b57017c010854114c21be478683f111c645dc78a445b9a0a008474b810d09e63824670845b0e3a3e0c0a88d2d0a82450c78445418e1a01e222dc12d0d7605840b18f0d1c82152450943e59a0a008412c8e97021a3c4c0ec854107ae186c7848b730c1624e41f280a100f234b437e870100ba1d9437491630e36173c25085ab252d0f9678985411d2e0764010810d09e6116c5c18d2d02a21c0437483e50bfa3c525c1c031224e065402c49398c363c24682825903ea24e4052c0a51b1d24e678983d71d2e076449c4b738c363c246828f1307ae150474b81d90042096408684f308c6028403c8d2d0dfa01743b291630e3612842689059217d238e2b588e28c37341478983d70a823a5c0ec802104b20434279861b15da01e478a86fd0eca0c8c1c78f0d0ad62dcc9b88d051d2e3c4c0ec81f50bfa22125b9ca7903ea238e0ca902284b30964331c3711e0909663318f0918ee3a5c68288e31e2609643058b318c6e18b478687bb1e2909666828e9718ee198c4718f131e12096400c810d09e611641f98b310bbe39940bd805f00de1be41f8870322ee3c542058d2d169b009c03f4b319a0a31dc00c8e971c1233840bb85471706311a478cd0500323a5c7048ce102ee151c896807891c73c2400c810d09e607642a083d700f21bf437c87010eca1c0c3748e3907ca3c3478a863108b20fcc2058d2d004e017403f466384b2105c08d80b084b33a5c6828c77021a13cc12c86631e12118c31b862d0c163c3478a81850f763c147c78e0919c21c6638c86ba8f7706148af8e6500320e4c29d917511561efc72086f51d7607e469646639a0a1eec33143d591c610a48ff42599a0a31dc74b810d1e260764478860b04b23c241ea8f051f1e38240bb871902bd0f560868c7711e2076400c836507ae15044ba807925221c0478686e90c620f9478a42599a0a3a5c78981d907aa4d444ba81f507220962530c38f14c12bb603c8f8522a929861e9853b22c5295629b83d71fcd28760dc85e091e313cc2318f0907aa238e4c3842b12e91c361ea83d31e26198e5308f048aa7176c99e88f0876f0f541eb8f0906a70eac7824283840234b2086cfc3021909667c78f04821b0a0c3868283021a0c6412c8283021a0d4c4b7831d1e023d3c4cd82f712a10a0e08682591796038460e8283062e4a94148900f236e4d2c2ca8a1c8507154c1418299211e40fc77283b706e23c14471827f157649a455842838aa624647a78951133625bc49680b70cc60a0c8fa45539e9e0c14780891921822544180899a84b3043414d85530372341474b81a9220e399402f81310e623e0c037802104b23c12471cb1516460d9c58548cf9332238c4b747e3a2b23902086c8cf02191f2684c8b39084e2d32386c10b1b1d198621389848bff0274433410d821a0d5c7e18660881329542ff84088cc3363c08d89190e1a198436593550f9224b414882851dc91f2632b8b1515b22cac7cf87e509b630ea386c7d30f92258498b870d1eee28a2386c95105061c323e4c7d30d6f2b647bb8aa68cc329542ff89e086af047414b83568bff0cac8bd8f008813279419589bb13923c021ccc9fb14120d9c4f8410d821a0e642048fc3173e2f32204c399183230747e18a0d13c2274c50589f717421a543778b9f05e61f944ff8f131e023f84917832b0d721adc05e85e70cc2403c148902709364cf43e489ed0b72055c213820f08123c221cccb731f862e5c08d83991a0a17fc33388d51e260f541eb8f091e0a3d7c3f145ff95da040c06d82f10d2e136494b865d093e17fc5988abb00a63d2a5cbcb97179b23547894b739f862dcc5e5c11b1b1d2dce5b989989793036c25845538bc22dbc7894399982e2c545948ad90732136c87a8f130fca199c85791ad0aa634141e88f04978f0bcc4864bc5921e25cc5ddc2ff12ad2ee626d92f4976f171c4ed49cd939a27ea5d3c2f9232527564ea8ba726da2cb25d2cba516320bc457849d593c6283c17989d4974f0be417f8ada974b0be417f8ad296e725844cd891916e626125d0d0f513ed) (ReplayFast.packedGroup 6 0x95609a8033031215dc02c8205086e159a039c01b00e2016c78a815f1e1a01842aa80451a0a0f8478280211d2e079c10080251a5a06240a883031c81016e03080710aaa006c0228d0507c23c1401083e307ba3a5c1e78c19183a02ac73285b91b8e079c78680250c2605840c882a3057606dc02d80728157017c5bc807680e301840228d0507c23c1400d8e9719c201c437e8f7b08b501c60388f1500c201146708d0507c23c1401083cf02a201dc696805f04a901c6030804519c2382468283e11e0a008400d8e97079e116c38b871d02663e0c0a880771a5a001402f8e6503f239040b1916c80c33a5c02283cf1e260a0c78686190a6e01c47848d0503b20d3c78a806101550d3e29b83a115da1f1c00183139f0601d212ac2011cc901867898e97040e34b40fd8e65181e0182038cf1305063c3429b8e970c3201c400d8045079e34140ec82551e2a0c4c055ce4102de158c0558e65040245646964313806606248078bac84ab3c4c022801b00e20a0c68283131d2e07647868619079e16a42b083a10f861f1c374813307e21e5c7c1873f069e39040b7839d1b2e09542f7821d1a5a399417b8b94869f01141e7818902ce34b402e80748627006c74b83d706a50a0e03881a1a6e2006a0b3c0310f5d057e1d7816682a73c340a3cd05003e1f8435d40ab8b5a434c78c40618b5a3dd403040719e263a5c7048045079e34140fa80711c8202ac786861902f21f142d485ad1e2a07ec7324071803e3a5c0e98543008a0f3c0b183db0e2e1c7438f83f11f061ba49b280708157006c7048e9703a6063c0a2817501a23b92038c151265e0a0a00dce97008a0f3c63b801b062602ac0a38f091a0a05ec0388f0d030a0e540a98d2d03f2164c7204153803201743088eba80e331dc74b801b062602ac0dc81471e1205ec4118e4100e2183c78a407182da00a40228d0500320f3c30a92ab0e461c9c09986e50dea1cdc0388e07044601741c88d2d1e0a07f40a4819311f1051e0dc8555026a01141e783e11e0a34140bd801d0b72051c78a862d040234b4013805d00e21bf437c87650e0638e4786856b00fe0fcc0ff8566828f16e40228d0507c23c140d08f0d0c6e31ea055c313003631dc74b8045079e0d3c7848d05003201e437e86f90e4a1bcc1f880ab02a63c340c283951c0e057c0a34153808a006c1898e9718ee0d3c6828019079e01e437e87250df20fc4055835b1cca454c286836d1c8200a40b6815286db18a42b585b30aaa04d4103818b0f6e0dae7ab82050acd0d6e189804500363a5c63b834f1a0a00641e780790dfa1c9437c83f1015618a430f40ab9a0a31dc74b8f15255639042e78f151e12079c0fc8d2d01564b341fa893a869f01141e783e11e0a341400e80790dfa1be439287650de60fc471c8f0d06b63904014816d25563c541a78e6522a614340a9435b9a0a0f8478283cf0ae2062c1ae838b06b6142c8a98c451cc90c4e00d8c771d2e3c4c68281d9003201141e780790e021ba437c86fd0e4a1bcc1f893651cca0f3c0ec83131e2a0d3e00c82011a5a009c0fd8e4102da010a189d32f25560e8429f8e411e1a3c5c0c5814285473a5c47c834f1269006e63b8e97008a0f3c704801b02ee0a8c6828ce111e23c1403c83e10dfa1be47c18f091ef61c941f8873d22c21424285836d1e2a151c10081fb1a5a45c472042a398ee3a5c7048177003601141e78f1303a60f6c38e8f8300f2341212cc01b230612620d0c6130f75059e31888e2821b3a5c73281bd1f2902ce2fc897e814b007429d8167220645d202ac313130d011668280a5071602cc7828055008a0eac1b98f091e1a043401d8e6500be3a5c30e82a311de087c39d87370e5a0fc40d2850b0a1a1612086ce0919c202cc782804506e63c3468280a507563c2474b81790c3a1c62022c05503423a5c01d817b1a0a029402a80b31e0a068401d8e6500be31dc74b80190716011478483a91e1a01bc37e85410a720962022c05518ee068474b82a31a0a02941c58045021a1efc786861d0b110a8e0b0829e821b31dc6828e970342006402a80a507160434022873d05461bf43798e0700520a7c0c58e40854701e4214821e8343341463b801901663c14052838b1c123a5c670817703423824623854504b33d7c78b4045803201120afc01902a2495c0b3405581663c140528d051e26057c1d58373076e3c24786861704b2191c4c380550bc909667868f131e12185c6828e0903be07d43238a7882bf3c4c0598f05014a341483e8c7700320e2c70481df1d2e05dc0af81a18e3a01167c186f500de001402240b3814a341412c8e9707ae3c4c98480a501660e2c12c8d051d2e0f5c78983d3075e3c3429d8417021a13cc01d8e6500be068469680a107723c5430985610b0245da0d0c53b00be09ac1e884d30042305c60d81510dfa1be4392876507e20e741b581a522ee068472090bf0b623c543d082050f2a0a8c78043d39a0a3c241e981b911de46842ef8f0d0c8a2984100805d1a590f4e1e98021064601e4285853b0df23c341f88dc70a8f454c73243d787160f5a1f2c05d14c10a0e78a82831cc909660598d05004202941c5810d09e638242a382591e263a5c67083231e120ebc78686bb02f21c7438f8f830f3205448ba8d2d1e2a02841dcc62d22010c8e01083d320e601e2135c0211f02))))) (q (q (q (ReplayFast.packedGroup 6 0x25cc09e894687af04447d989350b9201c434382991efa0f7c1eb417f986e35740bf8d3487bf350c61f817f1b490f6e4d18a25145a295c51b43d793462894519813d146d01c60388101821e41da038c0eb1f661b6c080811105ce01c415880e107b60b9c15783d687b7137c28188b10bc211341ee88131c090f5e408893482033ecc03883a9065501c603880dd020101c6075807087330e648c88aaa827b1364354407180e23ecc08886db05ce24d426f8503059a35dc1eb88cd11962c9c981865d0fd61d0c1279343027a06c43d243d785ce24d41eb91510bc22d2c6bf43d7882e0b9c49a85c905ce243c06a80bb1e9624d4180887f1102005c77681b1243a1e921d0cbbb121d01c67d98111059a0ea41d08aab15ba2c9c4f2924d00e211d494b43a19aee0e6628b89c9137503de2e48219257e03dc25387b2825304a47a5426b85f22f1a088c26b021e044426f86d5017241dc8198867157a1a1c529908d040604d43b0885c86d743d4081426b84d6044419682cd267e383408f8f4b082e0f5c8ea915108820e84173822f13720cac1ed89fb140627c41cc85c706d50f6e1ed846509b219741ef91f30fde1e3c3ec8b3d17922b9a1efcabf250a2bc21edcafd02062b245af80db09b6089c5fb84b0874345441ed89b713f628244f883a126050f6e8a88f4b07b6046432e93030fde1e3c181827f157e1f6455a43db82062d0c5648d79150e2d7c13f821906721d5c3bc8aca87af0cb408f8f4b267e09ac08883d705ce08bc4dc832b07b6275c4e38a090eaa089c32e86831d950f6e1ed84d907bd0f5e7a580630cba0f5c181811887b30f6426d83db07bf19744aa928512c90f6e46c8afc87b32bc47bb8abe87af09fc4aa43d38cba0c0a1c8c2b70b810dae1de837b09b60f643b9877907f50c0e92c8fa50e2509ae08886db267e2414481826b2386283a135d33f04d62d748a8899c84d7047c7a58341016e0bd413f933f1eee491c58182e70231044636d830305ce0e448a885e123aa048c07082cd1e960dc413581190432287c088836a87430e843f7436b8b920dac6ce89bd137e0d9c4e0426b8d2a0d04824809f0fee09ac54243d1935a1bbc4d74391860630cc1d4839086d70be434a92bf0eae1d647b88fe11f7a0dac2af43b78b8e2ee21d4c11f1e950e4618182e70db60b3452f8373143e086408c437392160db617c835286d7129c32d4303859a0c0c35984df09d6037403e810f017241dc8198867157a1a1c1768099012a080c74e8283002e1d8442a431386261fda181c303065a1acc1668e0d023e3d2c11789b906560db48a891d508820dcc1c88a5706d50e461c883310dde1fbc5608aad07431e3c3ee4391956e040c9c38f9b0a450dce1b9809f15e61bbc081437395261bbc54a436d8d66047c7a5835b93720d6a1b5c933013e1d5414c89a486b70b341a9c28300c50d3e87a891286273ef45dc43038db6047c7a5834105f602e483b903310ce2af434382030132025404f8a471d3a1d8217dc09f15f6295c50342cb877a0aee1fd80a70ef61e0403d87930e2a11f2141c4d905050a8e18f82ca854306e417542838d2a3e72135c1031f7a43b212cc4db0205095626c846e8443017c12c4207885225a2102c14718be3fa202ac055133105360a6842508362c1a0d3c495228106865a78b4516b210645b0418f8cce1a220bdd1490f9105d606e88bc82c32ebc5f381d11715057e2cf859d00b1054e20686c7070a42d20a6cb0b08322c720a3c5510e9504c60c5933482570f7c955410d89c24a2a02dc52d06c623ac02d40f381a21a3a052c5630a7a160c888915c8103017452a40798a42407203acaf713b9000e03a800300f101de24584c30d9101c605b82fa80c30fc46cb405b86c20fe2022c393014900ee0e2801f0299006e74b801b00c2016c784803b00e2155403b8f0d0c3a01140dc802502c206240c88e4102f60804696839d02661cdc11181ff11f1011674b805b1e1201dc786861d00e200ec030801b008a0f3c68280811cca017c03a86f91f060fc439e8131043e05840b781831c823b940198bad040a097c15040818aaa079c10080251a5a06243f14077834201c66708e091d2e01c47868045079e051a038ce0900c200ec03880738372183a038ce97008a006c030803b00e639040b183cf00e23994682801f00f21bf437c8f7b07e2311c285914a80e718a42b585490b6604dc0c787b7040e0daa038c03b1d2e01141e78d05003e01e437e8f7b0e4a080469681fb1c82058c079403b80c200ec0dc921d19c100ee78a8045079e01cc038803b00c101ce73285af1a0a454c02f83130e6101c674b8045079e38240a98e0900b63c2474b8f150c2a01c4696807309fa3902039c05b1e123a5c70480711a5a3c5430a801b231a01cc086821102ea099477240739e2a3a5c696805b1e120fd430a8045079e07dc7808d0500ba01d437c8f830e061e5c39e80810be60be4110407180b63c2474b8f150c2a01141e780711c82058c682801f034e01e2038cf15008a0f3c0fc8e651a0a007c055405b80e20184984806100e2155400d8135008a34141f08f0500420f8c74b83cf00b63c5431685b302be3c3429d80731cca017c03b826b0dfa1be41c5872507e20694098850d05360954720816f073a3e2c69682510142102c0248461190204ac20482090a21) (q (ReplayFast.packedGroup 6 0xd426f807109d60bec10d891d174e24c402b822b08ba0aac1ec42fb838a01f40d68035059a08ac48e8965174e262406d869706621f943f8874d0ebe0aa419c8225044e0a144aa89310cd64b6a158c0bd23ce0a447ad82fa80fb219c06e81ad006a137c275807d104a4232141d35b10cd08ae08f87d5035a00d4166896512fe018c34b8ed4838b1b6c01a899c835b0b9c36d8035133a250c031865d06060a1413f893124de255201ac03523aa45440388e0d0882105c02580510db606b436f8041059a071417e82eb04560ac437783b70fca1fbc7f0876f207211d42408283166e0e7c52142b1a2a20a0c081422ba3aa454470685f5045619ac8f38291002e0ac40d581ef06fa0a720e2c6db006a3834220807122a201440d6812305ce17847be81c506e60be408c8767055e12521b9c2cd07620f420e2c071006a034417391d500a21b6c0d682cd06e60be41418a85148e0a140e2437393de281c1aec6951da90d6e1c8876686a717242e689f885fb1acc17c82f313aa273437789ce838b0b9c1ed82af1cfe33d40ec81d11dd215946fa41ad806a01c4045ce0d0142219a01ac071006a01341a986db038a13ac36f84df0d66047c0d691d9055608ac074807d03460bac70682fd026a07940f59371002e022c1e442fd823e1acc0e2835309d601c436f84df0db606b48ec82ab0656034401a804d01d201f40d182eb06b6013406882fd03de04e40d5801686b719ec2568017012e059e0d583c8806b01c408f84df035a476402c80351c1a059c99883530db6071427586df0d660aac11581a301d2031c175832b13720d74245867b0cca0d6c1e386a503d613341e6811686bb00d45cd435b80e2047c26f81ad23b2016401a800f1c1a059c99881c509d61b7c35980e900fa068c1b882eb091619ec33a86690cca0f1c3528533099a15741e681e9232d0bf68dc81e925f61a34680918d244d0ac68dc922f25f60d7434642ab8cd602f48f3829108fa447c074805923524abc15841c5823e06b40d186db06a60b3417381c5023212642e482ab0fca3f848248372838b06b4038811f09be476420541ad8dbe1acc36d83531c1a01c42758049035a117402783af074a071406880c701d20bac1ad82fb8cd6479c346849b002e1ec42608587035e080c8bf41c59c1a01c436d81ad08ba015c1c58353023e137c27582cd01c20b9c2f084510f3e3df40688767055e0acc1c881af08b62faa0d6c6b30db60d4c0e281ac84570bec1a041ad823e1f5436f8e0d09be01c427582eb01a2031c074811113720cac1158a6b01a2012429280170066082c10981ad0c12145429086690ad61fca115c7d5009213ac60580130356019c17e855707de17645cc804909d608ac1fc42fd891619a433284cd11fa48e45404111818e0344024866b23ce044417e847d14d6005a23ec0330b0e1f3a17ecc0b02ce080c03391a90b0e0ac6266865304690716706811f01c20b9c3ea80490db6137c03884eb0232102c24c821905fa0abc158847d038a1d9a23ec1351efa11f40269286838b0f742b284cd00562e140e28ba285fb1b6c173811900e2047c3ea840b059a0d4c70680e108b6126426f84eb043212545f583dd0aca133415b82fc893313c41a044958432172474d447d9eba48741f7445b85ee0dca205c66b017a0a4493e4353859a40cc176835287b7217c3d242bb9f32251a155c69521da1252094c225219d0446337927e81fb3f343b340718daa0f6c7d981110db603f4091807104fa0b3459682bb20ee278a07ec4b107b604447d986d50db601c413e80fc82032c9c34a840a81fb137c0918503082e47541668129020203f4173893516960aac26d8437089a10244ec4437886e2c9a226c4db0fba149c3c584ab0fd61aba204c44d161d0aae22d8b1881fb137c09185030882105c2fa91d5059a04a406a839901d2493420580fd13b627744ec8bb70f1103f6926840b09b2119405a847d0d5e1f947b8874d1fc2126406d90af01fa0aac20483bb00f6067c465806d20d912c68a883da89332b745698acf127a2b52205cb270206102c58d43db81d601c413e907707b5125697a84d902050f6e36a83db05ce3ecc08883a907bd11f62e38b1908df2b4c52b8aa087b704447d986db07b625c222dc695086e136476a89d9089b1aa454f443782062a9426d86a913bd102e2f68937076d0fee7af91c487b73ecc08880710daa24d413e82cd214217241ed40718daa01c2045c6e7022d01c604581111f6601c436d88c902021a1c1fd42bb964a2acc26c8c3b0fca3d2c7f08ff30681022e0888fb30db601c4045812323aa454448b8b0d162e105c2208b1f06f60ef415d82e7126a2d2c2938b2485770ef426d8b2d0d2a278c2738adb13aa036c15d408b82223ecc36d897100e3022c61981111f6601c4045868701ba137c275807d07f740cc4338299211a080c09a876110a1022e075808a87b7243c09ec973128e018c7f984d91b91022e0388291027a0b9c36d8fb300e21a1c08883df22a2022c91781eb014e0a641ed80390ec1022e7d98111027a0b9c1ef85f500e21a1c14c83db014e0fec09a808a88133fcc5518aa1151e21f455243fb83de07e43b043f98a0e08321efc90f12e6255c52b8946827b01c4148813c87af2fbc4038b8e827b1b6c0888fb309be140c49a85c907ae17842268063121e) (ReplayFast.packedGroup 6 0x24fc08d80e11e7a0c541848b6f0d522a2a228c2f1016e09fc62b444d94b6048c43988750d2e0b5c26c85230cba4a5c76a87e508ea29b47f0844114a2163c54582ff2071110606d92a08873219453f43ff828a0f3c5448b6f23ee15fc213862684b71eac805423189aa0b4c382412380c608c454181230872096c1188a8309be11344d88f690a06114454382f90d2a3f8c220810314fa0ffc81e9094889b08c45418445821e137c01a911c887308c44a08a8284b708c499f8a828463018c11889b110e221bc041423184622a1c12d8a4f0872295c52c443984622a1c12d8a4f087224d408e84d505ca038435484451e7a040a222c2e510360c54031443984622a1c12d9307149d096e1188a8709e6135412d893505560be417d8935052219ac16e8feb0676195c14286cb0d1a468c0a2425b8522096c17291fd00c5096e1188a87230a2962118c25b126a08c452786cf00c508c612d89350612296411382510dae0a5c08e82311ae5096e21c8a4f09aa0bd405b887110de0b7413f90d706761f9c92284750eae1d643ae84af0b8a1d147de900504b61ab497482250cae29ec542881b0846040c031810d14f910e621c8a5909ee4064229443985ba4a3454292670c0e29f421192e90f5a1d7c358926f0289102e3708dd087b7310c6a943d5848234e21dbc1e11d5d0ba664b8c9d039e324a06bc2e901ad048633580bd0a264d3c36540d781ae37f409083c701ae0a5c1a68775076e029a1e3c093142d0ede6fe9305035607f40ff860101110c361af8ffd00910b8e1ea897b0cc22662137c7d91561098e026801681af035c1748297023a483206bcfb3061a035c4a880d707b6098c174829704de102c1a0426f852e242c406811d04de0b8c4a591a5128a0b5c1db8a190225098e06b83db12a9035e18680d707b6098c1e3891914ae25821e3cb1314190d3e031852312c1035e174829708160c342228263078e035a137c2e909c23cf413791eb1bfa131425f84c90ab6317c21c40d785d2243448d811d05ae40444c587f701ae3ef479e834e888b098c1ed89650d2e0b5c980806288730a5c00b87cf26850f1e1748297078e102e08e914c878f098c1ed91a508160f1c21bc49d00c50f1e21b90830ffa401452b83c6886f26244b2899d0d2e0b5c11380db0ea5102e08e82e91e7a035c49543db85d20f6a186c2e9052e0c32204c22f04790fe6371868e809b013446e43df8cba45921edc2970b850e861d0895287b3125c06a43d783220f46053929b012601221e3c9632252256a0bfc17f078e30d40c28d40879b0f441e692f116a90f461e68c4d02c631521e6cc6725e237921e3c17f02f205dc61e43c3854e475a02dc0490126016a1d3c0850356478a02dc51b00b50e963c390810ed10e8633d83a6873f3d648554399a27235ca135c1970d0208f20b4c26b074102960b480a4815706fc055439183724aa20d0c03523e1067614c819c82f705ec0d0415180320542022c185008906be14881ae84d3124c13443738a3e0f0a1aec17311550d6e04e8049211906ce35181b285630be41584331884a259a193c41f16210aae17c82aa8607110c90d42459c4219c441d824485fb19c441f8e208377210c0dd882685f71f943b187ee85630cf4155c75708fe3dc47f084a7094a46fa141c21723a104f61548477047604f212cc49d230d04f626a825880e301c409e8048812329c424b809084b31dfc88c422b864e40ca0e2c72f1b5d06b68e787e4827b181c928411181b63ea2045c4db022100d601a84df011504461b3849f0cba409423541018cd628fa045c0eb0a0901c61928510809f26e41cc403589d60b3403886df09be00d4088804f23aa4cfc70680510116105c22b8441027a06b40e2807d020211941158b1916422f2456e422b820249340e2822b0b8e0edc2268aeb0fc908ae76a8b04838b276c4f289d913ba13fc4ef413d81c20b9c49a85e11efa2d2c1eb835a809f1b547068417022200d426f86df00e213ac166813d0db6013c22e828305560e6417d822b00fa49340e282590b8e10dc2268408838b276476a89de809f1b6c09e811f1c1a044401a84df0dbe01c4275804f23b20ebc1d28049038a0bac15883de85f72c9c55589e515ba01f4940425995b6295c1a0422b963211bc4ed41c58092219c8198209211a147429588c70bb6045a09ece0d0222105c01a86df059a0b9c49a86db169604f421c81c500c611344b341c596322c141ae8102827b00d436f82e7126a044436d8b4b0bc2038470684df00e213ac22e805722563df45f7835a8223454436a81c501e200d426f86df00e20b34706811f088a04f417580e90222096434a822b1daa2b5c52b8aa484572a7c52b8ad0822310cc22284eb022104f616686df006a1b6c0e28e0d088a06b41738935027a3834222840b00e104f62e4813c838b07141154259961e2c9c9268ed48457383422280350dbe0b3492680631daa259a0e2c6df006a30cc48741ad965a2c341ae8b2480fb136412c403589be01c427582cd006a1b6c03e812323aa1b542818fe3082e110402881ad01a203a40e285c704561134524821b050a15fc5f18e851d063edc99e422b947a086c1428d56838b040c59a8a410cba086c142879122c906b68ea804116922dac5ae8b6509b20d9c24f846d1f624a8a03ec6d5038a01f40d68e0d0db6))) (q (q (ReplayFast.packedGroup 6 0x4ec13e843c82c704e409d82a28283050499d8141037a070c21682d309aa13cc09c8135026e04ec370846f04fe089c1d98e5d1be238cc80887f70ffe3ef43af92f5067233cc0b181c688df050405c93271126202a216c2ed206505060e1813502760504140c23104fa0b4c140823b048e260c13dc0eb1a6d05060a08137027610b417682ef105e19cc05e827a885b211414d82dd028206f42958139026a004c28e813b001e11bc8f3883104fe089c23e8755085a395c6f386c505d63ae473981ef19d6176c00f83cf015511f6007801323ce20c414c8829107a4e247d2852288df004c09d800f23ce20c413f82271d7a0a64414821b1cf5050614d81c309e606f4009813b001e1b8423e814123ce20c419587cc828306f40e184f30dc2050414088250cae046c237447d85e20bcc424446f826a04ec236cd471ae609046d94435a3ce09fc43d43b3953620920e1c3b3038610d442090c5103d10d609c813b086a22a407082a2886b3ddc24344338d3e455a1d9d33f038706f41d988c311fe0b740e1827d027204d4219843500820b9c0f788a90b8a11b442b846f0bae23945dc87e5051e2232237c81f06c60a3c54d832a88db23fc46182f30b8a0b7409a813b08da23942eb86e111f6086c6f28e7b048247ea236c2dd17721f947f09011090d10d621a843f827204d43ce443581d610ca0e1c1c3076700d421941c3837a230c09a84350082070c1d98285027e08546ea4435837a14bc09a851d027610d421ec65f0e6510d609c8135026e0ecc37081710c6a07ba219c139026a37f48758040876704d409b885707ae1b820dec1bd07660d0c06b8139026e10cc375820c8867035c0208139026a1d9a1b1c139026e0d8a1ebc59f032d0ece06b8041038704e409a81ba837b035c020852b027204d428e81c30bba1b7406b8041027204d40de43638a4a024c1054361817619d434187cf01a90d7e8f6804086a3046c18640fb8eae1d747b8900525be03ea186c01107650a2e00881392195096e89781ca83e300440299342834700447ad846a82bf02dc17a849d04b502d6173804080b7004408e83b2809310cc70640118a6202d402d81f1009213b4294852d03460a2c29880b500b607c4008830d06a2057c294851b05ce176c43b86e11b5d0a2e07581f1816a0c340af85290a36176c05a811b016a10d40f8835f05160f5c197804906c614c41b083c721c10f5e00880b5061a057c46485c711710d7e05a843503ea14c428d83d705390a2e21a81f50a36357c6c4828b066a35fc14c829c85170d7c6ce8011016a0c341a8815f0092232446288b908520a2c21e91b3116910d600880b5061a0d440af85310082016c43b86e11d5e3c4c0ea8d14848b035c020824507610d462fa80b482bf221c05a40fd89be49b2062d0ef0075005610081ca8023035c00a851b0022031407e8fcd05ca3e4c22940fd81ae010428d8f930ecd031606b85290a36178c1a885dc816b146c05a80d7018a3e4c14b804909da14a429680110cbe401c21f80fd07f2057c21a40fd81ae010429480150a36004436e85dd08a60b9407e443f8a3614b432f900701ae3e4c14b804909da14a406a907b1f921a3436e843598f6114c17281a38d4a3eb205ac1a3267e012427691b7016a223c426888a816b10d440281a30cce14b4298851b016a3ddc51d889a816b068c333851b0a5a14c47bb80b51476229a05ac2dd04fe189405a839b89b2197418441a38a3614b4062865f086a012427691b7002a00440d188cd1096225c22382dd05ea197423680351b19068e0628435009213b48db846f006a068c21f8e0d09be11ac891817507360cbc41b888114ae226a237c46f08fa20dc8d3888088fb4dd4983888a88df223c479809f118911b600a8011119a225c223890104fe0b747f8446b806a418a062c11d018909161a48244818b012427691b7018a2ec2233d1ef0081117616e801a88b7008405540c5818a189222bc2dd1d7e3bfc11d8eda88a7077402041cb839611360f8804088730cac0278a66886b14c41ffc35b10cd0e6e02484ed06be119c1b080c901a2126c33e867f1f8641aa1a8c049086a17f444f43159a9e2a346ac41f383e6070c020412382364152020c041109a048a184c2f526190a0626a9344828b0aac17c833a8283036c7cb404b89c2113c94989ab01110106020804b1281046626f80352245012e08c8041927e21cc43a8083062a26cc140893f10e621d40258041002e03940a24041927e014c5368123093e0144020814114a20a0453b836706120b9449a809f0cba2a2c3ec869f0f1a1db43eb92a308720ffa184c281028a26ca0a0c281136624fc08d887310ea02f47a5866b05220104029804b024629b400b849f028229dc1b387dd0f1a1db49518a7f010e0f2413a8145889a0baa0a0c87310ea24fc05e812302363d2c0298a6d093e012c00b91dd028a0a443358557050203b407480411366424c1e2814114fe0fbc22780a10b8a2a24036857f04ea1dac226821b12690a06091893f023621cc43a8281017a3d2c335804100a60d4453684b3096a138424f849b14ee0de41b387dd0f1a1db41cd8417110a021c05642819366048c49f887310ea294418a80d100a60d440288a6d099e13840a28a7706e20a0432e836708823b7452d82dd061224d218ac93f023621cc43a929a8613) (ReplayFast.packedGroup 6 0x25404c89e3001a246a04cc09926764cfc505884d140d026604c8a0f12060ffa04cc32d0d661b8423f809590ce025404c8487801e005a23fc47f140e137c01a86b3065a120489189d489031a5416e92f888ff1acc196811f0dc111f664b81d7194104160828dc31b9e08ec6e2406182660182131c3490af1030e33580c304f10046008826288df00449084205802208120a9c01102a505660088158888f0044366443f802223a2054c011015110f60088574886b0044508443380222972216c01113690fbe00888fc87b7004462f43d7802214421e1c011241d0ece00890b8876300449a140878022021a1b9c01115510d560088a7a86a700443be4311802217da061c01101850c3e00885ba851700442c840838022020a044c011011106d60088a14824f00446ad405b80223d6a025c0110a65005e0088016801b0a5c008812701ae003c006804b1eb63cf418785e101ae0a2c020404b824e25b2006c0110096049c006800f14b9012e008800f1846035c02080170096016c7bc83cb00ce1dd47be87670bc62dec28c82350275016e0088127001e012c022801701d2308c06b805b0aca0f1c056806d0c7206d419f85e30fb61cca02dc127001e035c020805b1efa0ec2025c011001e005c09383c50622442c025431181da308c06b8041005643dc1f78f8d06ea425c3ed8164851707740e58f7d05161dd206ac48d01a906f60de8e1e85d700d437041a983520102160c3410b8e2a8215ad2c116162c742108b28852b154480441cd839a304a144d2d912dd0a06370873284a7094c5d58c1104822fd2129c25310722ef2129c239048e2ffa0e8cc13178608e460241cd9786091c61341399c32091c79a402b81ae00ac1a481cd18f616e41a180410f3a183c09c41cd839a035c020856500560d243ce41cd8056035c46080450b72411c36b85b901ae138417286a50d1a122c24882b4838b071467d824119d5071611c824719e100ae00880d711820114020800f0056411c2d985b50b720dcc0dd402b85ca00aa073cbc3172607445f9402b81ae00ac46081c48057035c022861f0aaa17742da85b701ae01040158bdf09c2133407383db1ac900ae0158bf1037e2e420e2c2350e6504e6411820c820b041473082391cb5041612382411cad01160758253008a0414144934c820b035c7be81c4808b011406b81c5052a3df2022c0d70082011417281d30502089c0e286a704a604e40759233059a0d5417681cd033e0a941888751020a0d4a0e6c0d70082204416081c1039a1c82129c04501ae0104075872f01ae010402281c505ca3df41a3881506861fd4140813901d63d7401a92fd05d6094c02b91c484a70b8c231870703b2341c67b825319d90bee5ab8d56858321846654139838a035c874404581d648cc6d780d7038a43a417281c52466035c02088150582011409c823b1d5a344c0df8e6c827339dc67781bf1cb101160e280d725fa32d417288151f260d0c1a38f5d246600d47bc81b700ca0bac17d82132406234c435805518fe04e47938f2f0e0e011479542fb8a32145417d86a50c1213b41be848b1d810bee01a84ef0c0e1afc22f805518423b02175c2e501ae071465a81b700ca1dd47be42c1868e03ac9198d7e850317241a041df971a2e220dec1bd03be3ab40e881bc83df3b044278b8083a717342e48aee838f2ecc5da84cc838b035c919804101d60ec20e1cba3100e2dfa0decd1303a6339a0b2c70b1002202440b8cfb048232ba0b1cdeb1c2e08ec6fb413b90a622b209cc0d7008248cc6988c8f03b2349a02ac05523c204e42118984827347844c04137a6322dea007c1bd001e071409b8163038614bc09a851d027622fc32f849d047a1ccc16686d304aa232a09bc1bd001e070c09c8137113104e60e284d51f8a1fbc3c79361117d04de40981370a56147408d813923ae17740864139837a003c0f781c2826f06f400781c3117604dc4638423038d04de00781bd117606f4007816323ce070c09a8137027221440b8859d1166107c71b863b02c907be46388b70852071e97288be838b197445f4163801e06f414c8851026a04dc0b1868701a20f320b1c1bd001e04dc09a829910a203443b0413985320f5a007c00f0386058c0e282e7027107160e381c482730b040b1400f801e0bec0b1400f82c60b340e1800f02721a5c98091e7111104e68f3887a801f058c0de82eb059a003c0e1852f0a3a04e4140865f114a228404f903b115e1bfc44e413989aa1a5c980806305de1a5c09c813503de171435787e51fc2420c53783b286c707bc02042fb85ce0b0602080eb087d0a0609c81350bae07ba0b1c163038614bc09a851d0276071c0e281090cbe43720e3c13502760a0442688a4838b20cc34b919d1079058e0e181c5254a0bb409c813505ba058a0e2d1570d2610cc3da88f682c70bec26a92f50b8a07ca0a0c3c30081004e26a80f7043211dc388400f85ba070c0a0800f086a203c8f3887b153620cc17a8ff11149003e0e180e102c60714007827d04fe21e418b8894801f03840b18825001e40a4424400f85ba003c17a91e71129003e009800f1fe2111a0e2c1bd038613cc07081630dc20b740e38145038a004c007880305820c5c418809f10790b06070816306c5071629581390a3a04ec18e82c105ce01042ee80eb0389071e29781350a3a)) (q (ReplayFast.packedGroup 6 0x4c2c1a04121820e199c07b869f016a02bc16685c90026130c17686d10bce03647ff8ac0820f03dc05780b5020e21345644107815e003c155937501ca018c1a88a2681ef041c18480f70ce602f408d84ef2032048c09082151f8103de05780f7109a2a5a184c107015e0c247cc89448613248407b8107015e0b344a2901912c61ac43ae8243a00a3cfc0314107820e2bf442680f6820f03dc1f382cd01ee0514142810701ee02bc9ba8a96820f046c8ee884d146103de01a82cd01ee2c0416a8af881f71d5c3ac8f711fc23ef47e7855e81ef03dc01a80af153219cc2778f99064a1f4c08380fb042b4abc14880bd1e961ec411a868d0a320e8207dc0350236258207bc035015e406454c40e5859a3802057c0af08a2039405a80b704fe0b3417a87e7094e3fc498a833b0eae1d7480284fb082e3dc4956807b0942018c4708ae081cb09fc05b82f518ae02bc05a827f016e0bd401a82cd0fce129c184865d15f1032e10d90d4815f08540078383023602bc33384ef01ca09fc05b82f504a20b348108f7f063e090c1a88fe51aee2e64065803d0fce0cec7f8868718723524253875d1b2640140b984fb148e108c52140af842a046c166827f01ca051405b82f5262a0cec7f884a1168603dc07d8053015e12c21c1c32d0541085616680e504fe0bd47f8806281cb0cb407282a1016e0bd401a82cd01ee408400640e581ca00d4983899a81cb0bd400780e506a2199c196811b054209fc01a82cd026e291410a8383001a4e243ad87d7262200342e48a450bce46ac31084170afe2cfc02980b0826f197419682a1006a0b34810800d07224002072c32d006a141404f865d0786264c526813f0452378c08d82a1001e04dc0728432826f00d45ad81370b9a377a282c00f05ea00d41668b691fe61ffc3af833706a229121c1c3832615140e369877689ff03ac7a543c3801e0d420aec00f03d205741e144fd89b230ea27bc5f9062244921d2c3bd0a4e17141d244a9824e12a2273c0eb20c10c4e18990108933155424c408f811e172a1c9c54f0c810d7629d839306b9022e01a82cd162a2c8c595808b1615133e32e8b1a89873cfc32e925a851b0a3400844b186763fc41558b6a895f0c1476044ad8d1a1f7c83744a5845e1ec436541b98372205224cc1b90df5096e0dc8b5282cf06e412d4137837204da020c16700810e9e1d38040892b43f402040d781ae0102249c1b918e512360dc88c0885b10b402043ef87de0102071c0e300810926124804088f706e497e445d837221b2229c1b925d910260dc91de87db06e491a43c3878601021d4c1b91f110e6e47a8040870706e47fa434d8372411a1a1d25d00810c360dc91a0861706e4874414983720522182c1b91ef10c062e9804083d707ac02041e983d201020f3c1e7008107960f28040835706ac020402583720092173c5d100810b6e2eb804085a306e42f141b7837206da0fac1f5008109162ec8040844f175402041ed83da0102094cfe108f5030600680a3848a3f0a006c999001a04a45b680c100820b441a082db23de2bfc11382e70602282c19480eb01450c061688341018201040948b6d23de3ddc57f42e785a20d04060804102522db48f78aff05ce0b441a080c1008204a45b691ef15fe089c16d8b2905ba0ca41178ebe85cf3ddc50542d182522db4060804105a204a45b682e72676282a173c12916da0c9434b8b2905ba0bc406d8107044a0aa43a687e50a462d9a16dc12916da03040208b2905de0b468f78afe82531acc3708b2902521172161d263008104a635980c100822ca41738aff0dc204a48198a0b058624241a041299332030402082e70d661b8408d8a9b0656048605e81230522286c09040c185a204a40608a0a82532ca41808b6d05f20c1416d82cd05a204a41c8829106160c5c3708eea8617271457f412985a20a3405e830116da0b6c166866b24de04a48d4430586022db416d82cd05a22ca413e8285149619ac99380bd1fa246a4505812982522bfa180c2d116520c04142920686030b444cc81b91f320a4408d879b1efa34e216dc99916520b6c16881b911f6046c186829114961e6c7be82851be5030606e80c113310b461808a0b05a20c1457f42d186160c0450580dd068206e459482d1133243140858b6d1e7a40445ac8b670fee135c7de8b6f25e90c2e150830114160c1618e90fb13310c064cc834116520bd447d811b16ce0b6c1868a4b0f360cdc3ac8741165209fc32e824e83a7074c23f824516521b844b8866709de003c592830109c2197408d936110c6162c3c58adb0f461fac9a990bf059a105c35585c5205a0fb405492c10982019c1c180168603074c592865d048a2ca424e8971162e1ad4586936111be162c8208b1e848b074c23f933f048a2cb4592865d060a0d0418090830fee162c8b28b0d23aa25c2182c11f09be00d41824245823e137c01a824506820c1633583a90bd203ba16ac4d90cba0be434a88d6848b4cfc16e827f016e4c1c1cd8b6a83a7047414b86df001a035c020800f048a0d0c182830b05c20d04117834d21d248747c98f7d1eba0df4287804d0b36016c79e81d308c60b8c16a434d81ae10241a688c125f50d3606b8452848b047414b86df001a035c1a68045005613842468297005609121a6c297069912367be8f931eba0df42cd92dc88ff) (ReplayFast.packedGroup 6 0x53456a86970b3a4b8432287e50da6470204cc9dd06fe2762049c08f0016046c05680b10126014c4f44091882e023c04882db0132046c88580ad13ce024c20f89f28133024416d80d70016046c8858303064e2c12048c417011e171404880e501ae024c07880990bd627e204cc0d7059a002c2618b248123105c04780d701ca024c0788091001617ac0834091882e023c06b85eb024101d604c807501ae024409d8417016a02bc101826e84ef2444215891a84df13841e090908407003c2378f5682f7024c07580ac815f17f417585e7082e45140578b170f964b0a057c4170b8a002c057826f13f502be01a82eb082e22443e582e2812304ec06b8075012217fc057409181ae105c03a8035013202d42f3817b16562b64926809113c2490435c87f71f7a148c5914091812225ba0bdc3c102f6027406e840f092e03ac07f417b8016179c01a89d3141a488417986b90fee3ef42918a04827701d42fe8099082e00d409d800d084e0f3c06b85fd05d6179c8a2803501ae05ec3e58b0a827701d42fe80990bce105c2e282cd01ae10a405a922325c21f947f0813b01f3024c072c11b015901d604c85e7082e171416680d701ca02d407c820304ee106c4b58b21249a2ee404787e500ea459a13bc203082e0b345698b190d3225a4970808f0fca276c7f08ba50d71080e20b800b0406106c1378989011e27ea137c2cd0d2a4b843f28fe10d72467c179808f12b5080e166826f16a22ba426a820284df002c20b82cd09a606b410a82038d2a080a10ac9cf011e25720d6c991011e280a07cc0b5013203942f385c5006a0b3406b81ad01f22c7457a8b6309b64884101c2f3158d06b620b8035015e023c4c240f9806a026405a85e7082e035c1de817b029a2cac56c896f249a136c04789e101b64904470807b01f21394200417b816a1714005818f0d2a05ea0c7c035141a023c4cd417b801600d41668bb90fca3f8435c82ed05e6258487d89d2827725c44b1932d133903de01a81230016019c211891481cb0b6c04c85b30c1200d406b86e10ae601e204cc5b301ae181c2fd80f70d8a03948a28099027643140adc5eb01e1055e01a89a7001628d209dc03501ae048c0058137084640cc48a413781ae40cc033412392de108c4b5409983a6002c04c40e5882e00d412280e502f6014c02a4121a2f2048a083c035020e0484091c0af083a032a090d20b08462c42083c00d24162c5a07bc0f70aa215240c740f78bf6181c007803501ae01c41a9843501ee041c090842f15b5048601a86b708462b547bb8aa2820f27844ee842313c503de06b86070bf6003c21a80f107ae082420b800b01ee041c4708066820f105c21188e1122903de20b88e1123503c601a82b5001603c400689ef083e2802078c03501e2032c21089ec81e310ac21189e881cb09142a9817a819700d44ff800b163902be01a89f700162c52033c035123225bc005c00b01ca036c17882cd0d2e13549c240338da613da005c0af006a002c4a8803500ce0034057800b00662b1423280e505e20b3434b812309b2148c3f287ef215e1e3c1dd8ed505aa11c45588acd06ca199c387831b1576267c0658a2880cf046c072829b065a003c07884e124f64a4c9478067011103c6057800b006a2b1432e80af001600d45628abb09ae046c078878b221609ba078c7eb01ca0b3488c4033806603dc068800b01ca036c17880af09d200d408d80f101624a4c34b910b15762ac422184db15860dec16540f1806a0034019827d01ca0bc416680af001600d414c8a2904360ce43ac8fbd0a462b12019c00b015e003c01a80f10d0200cc4a883510286228c514403381e2152c01980f70e56105207bc035001602bc4a8403381e21a042a58677001e1634254803281e3002c057803512a203dc01a80f1001a002c057805300a22ac44cf8a290afe086c74140f7801603940578035059a254408d83d9158a1a5c76a8ab1252a0fea078d089006a02bc0058acd059a0b545624033865a03c400580e505360cac17880af006a2544029805102862ac484b899f14522b147738df506ce04fc1cd8aba8017039414d80330f6203dc19282910cd60cb401a868b0dc20cb407b8325052219ac345868d00fa13fc9b8803301ca08941788035059a167c0058363033e0a943a78759219e0cec1428a4c80fb18d4175403381ee0c9427f8291017a19ac196803504ee07dc019868b0d1a4dc409d83630c6a1b82019c29109fe03dc19680bd01ca0a6c33591a904ee07dc0198203001e195c0a180e9002e4b8c03683bb05420d8c2e280e5059a01f40d686aa81f7003c26084c500da005a07bc0e5053606bc25280f7017a0a44335827902ae06bc11280e501b60bc414d832d006a0b3437084ef042a046c467833d0eae1d3434b82a881ef02f4148866b04f2055c0ad832d01ca0a6c15081af044a003c80c874701ee3d2c00b87b1074e40c499840f781ca00d4166811b219e266a072c0f701ca19ac05e829104ea02d407582910cd61e741be881881cb02bc08380f7006a02d40908acd24921a540578123001e00d416680fb01ca28a41a88950824700d432e8ac4824303dc34f80af006a041c05a800f02420bb4281800d12a20d44562899f07a504860578035020e03dc05a8951015e003c01a8351158a267c09b410781ee02bc083869f0242)))) (q (q (q (ReplayFast.packedGroup 6 0x24c01981e903d61a0c51580908137024c01e8301048a0b6c01981e903d6003c06b80b509c203ac07492af046a08bc99285210ca6097c04d906104e6159c343828f06b2041a049c03d05b600cc0f580d7016a03ac04987850f620272050c0c50d75024e01e82db016a0c0401981eb01ae0f7405082eb01260274399409385d61fec3d88092814300f407484ef01421fec07b40a1807a091418080a1001e06d434640a1807a03a405a830103d602843fd87b10d0202b41ee809309de03de03680c78d364bea049c1d1012502b601980eb016a02843d881eb0f09028601e82db016a09141e7803303d207ac007803501ae0274082870b050228ac32a83ef015a02840b181c5003e02ac77782391da1028601a828109de094c074806d0d821cca04ec0e901d64abc11a8653013a0bac0e6806d0141027695784ef00da36846bd82471a7d01b61f187e880b3082442c403d807a0164316862b01390166036805903d201d404dc25f04ba0832036c059007a00cc0f5806d0c6e18d404d80a182723bca04dc227201101b602c803d001e01b4315842d0d1a193c3d8803d00b20ab40ae864a80db00f4007842d0d1d016602c803d013618e431b862d044e0b9c04a803303d207ac00780d7016a0284063819924be03fc03640c781d618e49388106814303441fc406d81ae0cac0278dd918ba337472782211d31016606b81eb03d2025401e82e7044e026c05a805901d618e431b862d0c1603da02cc0e901d618e431b862d001e465c090805908aa110c05080c70422083c07d801700da12f4136923c80b3034431c800f040a0162090c0d1001e065c85880ff009e0cac53440ff836a056436440f782fe36c46a9915f194902be5fd82391811026e07580331b4603ac04d803303d61a0c3c2409d806603ac6d1409b83d600cc04d80eb1a7d026e01980fe8123027465b8dcb1bb6384470a805f02a900f601981eb0122026c057803d01cb1a1c3428ed2807b026c048803303d6035c01e82eb01ca34347548f2d1c3215440bc86bb0a7a451438f8f330f3214d201ec03d015e026c048803303d207ac35984ef01ee3b4c0908bb3196e372c6ed8e1100be055470a86bf1d8104860198091013602bc07b80ff81d6027207bc68311a900f604d8091006607ac06b84b7098212f42648fb90aa200f4072c2eb1da500f60f4809109920a8c25b84c1097a3ee42a880af013648bc04a803303d6035c769867d01a20a4414c803d0ec2041a057c09b012200cc0f580eb0f09026e07b933d0b6e039401a80af08be234c04d8097090d02be07b8549245e003c01a841501fe046c05380af010a07c207fc0f7012207ac34380cf23724bec23640f783d600d407b8299033a0e2423140f981d611b207bc0e503d203e410782110122025406b8121245e003c06b80f70aa210fc80780fe824348bc01a82eb0d8613bc192803d23161304469811b014d03de0f5873304ca235407b410782ae041c0058a33208628b2083c9a52086268207fc0b5065503e60078035078e11bc22f40e5801e00d407283c7077103de0f580d705d602d406540e581d6035c05a85b3245e46e407282eb0c121a942768405173a3b02072c0350c0e116422f8053014d032e027832b1e4a382c1208ecc815f473423140ad8ad615c4106409d9ada09046d040999d6a37dc1208ef081271ccc9148ec0812346e405a823480eb02d4117403381260264048800b006601d420b803501ae261403382db001a253c01a80b512c2035c0338417131a0d3c09b87e505da0ca47f0937d031d02660498091001600cc06b8099012a03dc48982db1235026603a84170132027420884130992125c08480fe8133024c048800b006601d404c82770862244a04cc0930122002c01982db1225024e048800b006601d420b85c5059a024c04c842909a602b484f8f55098e246c05a890d0d2e4b843f8875f0876241c1428a230806242c93c891c815b026420d8091001600cc20b85c5059a245405a821526764c9c0d683131299026604983cf0122002c0198075082e171401a82cd01ae019c7aa84db016a01544b086970d5e1f943f88fe10ebe02640c782f32092254426e898f1259026601980d71fee019a049c033012200d404980d700ce25ec20c85ff1319024e005841b084a25dc2ff8910812300cc01a80d70122024c198896e8127024406b803500ea00cc2e2896f01ae00d404584170836134c4b5909f0776035c80a890f059a02d44ab869725c21f94857846500c5024606b803500ea00cc04582db12d1022e047808b0511023e4b7842912e1022e045808d0862081c58b408d824625c2045c00d162a10c4091403380ea00d406b80910066022c58a82db259e17ac15a408b812200cc03a8417006a035c005808f13ee0b6c967815a8067105c019805301d602c2019c41701ae0244019800b011e00d44f6841902f6032a019c091006a035c046814d1616109c00683cf001e00cc045408d812201d420b803501ae024c006841d011a2c72049c09100ea105c2e28035059a035c1bf8b1d09b6167432286d316561a545dc87e5016a023c56c89e101b60bfc094409180ea105c06b808f0122024c21284290836105c04c800b13de02345004099884a10a420b920b011a2c32049c091084a106c20b808f016a01d42e28035059a035c049809901f2) (ReplayFast.packedGroup 6 0x1544246865e809b0b8c6d1403f84320122017c02f01be0132017c095267e047c017800f08660122017c02f05224cfc08f803f02ea11aa01fc11f007e11aa026c11f08d500fe017800f1f8619f406886830d0e0a4414c933f09be047c7b480a301c2013c0ac84c5267e00d427580bb09360de401f82dd1dfe33fc71e8c151df631c432e85a70afe0e5c5138a4914ca2692017d33f09be047c7b4800f01463f0c01a84eb224603bc2228159098a037c0268361006619ac332802f02ea013c22b804f09c6179414f929d10b62edc16085c721e62b4a07ac67d20f502860508cde8117012499f89470116255c0bd896f09aa0124220933b121d022e0bd896f0246049c03180f5073e25c44b78063093a01241c6890f09aa204c27a9129217e259c4b4808b02fe05042f3829903b9049e024817b12de042448782a712d240844b7804912e21d243d18fbd2432119a091c0b502f625bc07a89710e2603f612187ee81eb4084024c063009221344b74049809203f40918970809325ac031804912d2137c07a86db0a02247c20b83a512cd0126225804901ea25aa091c4df023e01248ec81cd12cd03d60da812701ea111448781d1128e047c14881cf047d03d64b989710bda0fcc34a896f0246135427d80f51c060c1c3d0807b07ee25a43bc8fe107d244844a382ed03b632cc4874127824e243c22281e4824f07940e8894703ca06d440984df023e47ac09341e592e625c41f9869512de048c26a84fb060e1e844b48fe107d2251c26e81db121d077617089710b92248c204813f1d263a5424c8dd683b725cc34a897107e625bc09184d509f642cc3d189571f7a050432d897083a325cc52b8957023e073e26f81b5224507364b485c700c6127c4b9869518c1072604f81a500c6410c4b241c5863e48c20b4c169232a2f120b9c13f02e50706491892d07ce24c20dcc0eb20f505ce70d8dbf02e631320dac09f12e506b604f891c834f027c005891c834b00d404f899a83474dc49b3868e8103316c66d8e931d22348c0408e8c832f0b7416b8ad082c3065c0b081d503b62e8a0cec65d09f905ee32e8062813f018c34a809f059a4c0204fc035059a1a540bd80630cba13f43f2874d1fc2027c4b082a12022254433680bd12320bfc06d881d0551027e03180eb006a0b944b78067013e36444a8417b806a035c4b7817b09e225420bdc0d709ce019a0aec52300c50486014815c815b07dc0e5409d852e04840bd82e501ae16e416887db0aaa0c1412d833f008a027412980ad1d8203ac36c85be832f06740b0417b82f604842dc80d704b6287416885550aa2065c55c417b82f6035c67080d702f60d2c082417b824216e40bd80d68243035c090856501ae03ac3ce419d970a073c5bf40a19d1e076c6ed403b814200ea0ccc18f0271065e4bc823c82ef05dc18a418f831e0d1c36e802a831f035c13181f2831b1ea4496417fa54e04de270813682f71554168417782ee075496a41779a9a072464b4147828e0f6a0b7ce97076e33a2085c10b2239037606e9134825b219426386d30bf218f420681a7025905760b78b7481271a7404940c384e2030a0adcfd70271007600e835c82b3047c0d1415580a64a520a9c0c508b9025e0dc81e48083025c020414d8ece0d8a09dc34d004504e687581ec826f016c077412f801e23b2096c153088d04a60ee81f4824f047c146412183964c24875411185b60faa082c10505d207545b8410585d235640ed8d3481ff0fb40f340fb8aaa0e4a07cc0631fb6266c4b782c912a103de0978cc681cb33540e08d14818b064411440ab815609ec2f840ab84fa02aa056c0ad048e08e460040ad977e08ec5d440a1847a03ac05580a1015608f40758d44815708f40758247047235c2050c23b1a6d027611e80eb007500b6016882c81370e646c1409389de16f4842409185321a32043c06312ce0d9c4b4407981a2033c0584071871e14ec1914061859a044202fc05f120d016602c8c0280bf002c491405997820904612403d88b2021c053403b9b020f546b34033802e1f3c1d8402f8ca208d2011c09301a2024c067802f004600f401983dd07c20c0416d81e903d6003c01a80d7007602d41ff822f07a201641f7846900be11841da848f1d821a6c91482eb0195017e963846f0792005a02cc00f006a0e04230838508de41fa01dc291012500be04980c901ae00f416d8245060200cc01782eb0046003c1ed86890ff600ec03c8608807713b493a402f87ba003c27788eb0c0a049c2348ec0804700f401980930602091416d81e903d6003c343807107b61a14011803b00f200bc304916f00b2101c105849b04ce298c07c403b8126034400781eb007a024c01980d705b61a1c01a8245060201c41ed802307c20f3c0f4803b081637946608e2308b6383a01dc3cd007632246338c59185e007c055403b8c06017c01d8d091a2e331c09680610e2d017e7348e711c4e0984096403b80be00ec37e86f91ef60fc4623850b0349008e1f0824505b60f3c2b8818d07de1694134846907160ebc1d18bf316fa2f0c60f8177004501de6028bc30482309a038c00f06a601c411784ef0d0a28ac03b843f019215b2019c093006607ac04d80e5007a0b6c1e7803303d207ac06b809105d638646868e6b1d520284796409181d600cc6d1800f007a091435980eb0136)) (q (ReplayFast.packedGroup 6 0x1de44708f6f0892040a048c47508ee002c3ab875b0e8a1f5c7a389d1016a4c4c93b40618856108c4f580378ff227f2004c0630da6002c007805b006a0b3408d8083140a282426a8695001202d404f89c105ee3f7463487ff0cae1d7c03283371349002600782a10012002c007808313a2046c4b68037065627043aa8ec5095900de011800f023601f48ee8096800f003c02d80910236020c01b82a10046001c3698061164e277c56b8a57154a01f414891dd12da025e0a18249002d0186926800f0106046c01a82cd0cba13643568fab13c22b64054844105222a9a003c0370542008c00780910236020c02d80350dc2074c003865d09b2018434180a9012e02260298a1b0bd6022204bc39f012d02a626c865d006a0b344f08ad90d2e110455380bd14363b54585406183a6001c26c865d006e0a8400780910106016c01a807d00c2278456c8441154d018626c865d001e020c16680610ff242ac2c5878b0f461fac85f911925a1018626c8023059a025c3d18fbd00c1025e24e84f5217e44a4582810d01e1018626c865d22322b441cf84f4800f00dc00780910106016c01a82cd1646277c56b84d50d2e001c58484f50f421e8c3a68fbd0d5a195c03e8aa5258a0182004c11b0011001e01b800f0122046c56b8697006a2c8c26a808313be0a84011805b059a014c3fc84ff16362a9496284230882018432b874d00ca1f94519800706d500de00780910236016c01a82cd016a025c01b86e103a613bc333869f0b924b2c05492ef163602ac0aa8489029e0f1476040ab8846135412c8b0906d20dec3d087a30ef23ef435784ab25e64c42054c1d30b9200d437084d500b6040c50e80a904b22c2489487a31f7a1c4c32b8065050628ca054c053011241541148a33027e085c6ef4089819242f47af8868806f025c05a800f0122046c16686d3013e02ac32e8fab0d564b5c90c85c51632138422783bf14e6130425e8017011202a407a803681571354007808302360b3459389df154a1a547f986a90fee1ff42e285cd1f7a401408186ad09c24b24267910b227e2c2204fc00f023602f4148866b04ea0f1c18b91e2812f003c048811b0106016c01a82cd13c22c8c04f8b2b033a1f947f08ff3154e02f404b409f813e038405a800f0122020c08d805b006a0b34369800d0b921c4c3f587ed0e861cd4055886900ca09f40ab813f042e092c0f18225033e0a8a055c09f006a003438987ef0f1e024408d8b2309b2016c34183df08e22c2c1b280532389027e01a865d16450246048803512dd025e01a8b2b0d2a0b3403e82910cd62c8c94b8ed5033a11d458587e50dda3f840a1903905da49040d78275052a0532048c17b09aa02440da86d325b213ec3d181b50da6074c26a82cd1f7a1c4c88c809681230244128808a812303f426a805b059a024405e807d052219ac27f865700ae4b5c88c86ab0286171404f86d315ba02d413a8766813f074c2e48097816a255a048c2cd154a06742918aab151e1b4c05a930303a5002606883d0800f014c0aa836f0892002414e800680fb0a443ef40758566025a032c05101ea024202dc68701da027c007811b00fa008c4b6801700b64dc4124405b801e01f404f811b00b6005c01180e700ea00d405880a701aa18ec03286e102961a0432a80aa813f1a04343807501ee027c2d1814a813f01f403a80e7016a03dc01a8f8d01f21b8431d8111013d03e603a865501ee4dc400780e901d603b406a814b015713bc14580110d3a30aa04cc035057a4b7404c82e3015608e40b140f781d600ea04cc03525ba026203ec47b01ce01d400780f700fa152431a848d092613bc34382a1143a1a0412980e109c210f207bc68701f1039e03a80d7068e039c07b847b01ad03e603a80f78d02059203ac68100ea035c1a382e501ce03dc04b80a5860a4abc0de82350ca63b04052824703bd03de03a80e70692417c06b40c38a9a1ef203ac0f9018601d47a6925480eb045c03a40c38d0e045c07c86c50d7e047c05a92af004613bc11780ed029a03dc0fd80c2823f045c05a937109fe08ba08bc0f905420acc156905100e611ec0a640f980fa00d407c82b3016a1b842ca859f004a053207cc0f900fa053401a86e10b3e1e0a07cc0350dc219ec343863b0b3a0a84957800f045e03ac07681ab006603e425e9091013d03e6007808909fd027e04f81a51312265c0e440f79eda0d8a05cc0b9256d010e00c804281cf0d1c31a802a813300d423182e3013103960be8688818b19c407380e51a2a075c682830b268e34641148d09103214642a78cb11a1e33cc11d8cfd018a061c07b8c2e81cf07640ea8f13268e3ca41858f39037e39bc40c82290a32153c6588f371dae08ec77a80c5030e321c4108e4680cb01940a640bb8532033c0a1801f017612e426580ee817704e4341877703fe4212052c1c303dd0136231804c803f007c34186850cf24c72051c4c1090a1fec969405f834e06d200fc0eb0d0a1a0c02f8023003e15649b3829d030e35946d78da91a960484620401f81d6017c34286830046053400f820103f232946d48d47022e02946a5401f9aca32946d48d471a361aec00f8b7680bf03a407586850d0600d4166865706160a840dd82fd01ce3dfc15b82af067e1fec051806d0c8a08040fd86bd251e017c14780f880bf03440b9805e8147) (ReplayFast.packedGroup 6 0x1854000804b061a06447858ee100423bf4012807b1a55009600381fd03950086199804e800b001c025800100323c1c749861500d2179c033892f01f60092000c0070002008471f4001800e340c00c8f0700d23a4c30a821f0e761ce439286e522da0004002806e8043001c03b80071a06006478380690096179c0338d2b00ba0fd40168e3f004231d47498615043e1c245a64021826a06240354019800e3a4c0298ee100d2009c033802912460ccc77e81cb003207dc71f4019800e3a4c010801918e900a60038027004231d4749804b0bce00a4021818b1c7e0066681801900bd010e0038067009201144b886d30c7d00a60038e93004231d4034804b00b6062c71f92ab00521c9c37a80431a05016e0038e9300a63b841998efd0042066c00380ac80a7033c02d4027800e36240038053004e0cb40108c751d2601a40958e3f00ef07e40e54053800e035c02585e708f60112013c0071d2604947898345009a3b8406b832d00d2012c2f38d2b06163c446818027044601142a780250316084a013c00700ba008463a8e93004e3c4c03480670e761cdc39686f30e060b1c75d807f1e160e2c1f980528063001c08e803d1e25008600381cb000e01dc0188e3f0042001c03c4031800e012c74980690bce019c0c4920502620e2c1d58f0b008a3c0c29d91750f324dfa010c00700ee340c04087230dca00c4695805d004100c6003804b00ee020409987371d263b8403485e700ce00c40fe8efd066608740228195233102060038e930ad23b840348def22e63bf40fe8d2a80ef001c0258e93061a3c2c2b08077032206247708e3f00f634ac0408f11058e1ee40998def13e90206185804a80f7001c025839d0e521e64163830b1e2101de114804a8043001c025806f000600841e7915b1e0501a60038e93009601dc63a807b1dc2060c034407b800e01dc63a807981a6362203bc0071d26012c0c081851dc205f4785407581a63b82035c60d125101a69b88f0a80cf001c08d8d8880cb0e544ca4061932a31d202fc16d005215ea02dc0071b1100760038f0b003a4d1c7814059800e0372027c16b04ae220a01ac1fb1c7d00ae003830b027216e42a882d109c20d34670863502c22e1c369803525f6001c270912301c21a0c22581390c9a193c99c82c503ee09ac0b8811b005501361a5803c8097001c094401385be004a01cc66b0d1d00d60db9229060a01a2011c0230db600d4670402384521b6c2cf88190aaa18fc0a99347006a072c10082e1018a020200fcfb3005d002e062816e800f002c0038a9d00460a1c005c023003e03ac011800b0286001c04d40238046002c00382970d161994365864b01ae001c34883a90e65008e0058023016a08a401180b5000e00e4075800708d900e615981ba804700e400384a50e6603ac00384a500721b2c00780230d12199c1ff8438804719fc02780c901d203b400384a500720a8401186cb0016003c01a805900ee15b41ff804d06aa195404980c30096165c96e846305c63b4a027c0d101d6003c1e84039800e1b2c005800f00b6033c068829d01ca145433383ff009e0cac02f8079014e105c01c8a75020d016e003868b0d224dc40dc404d800e1b2c25280ca80170a64007800701d603b4008805b157a06e408a8fc9207e257c1ba8007006a0a4c09d90a70016013202dc00f053203ac00880e901da001c01a805100ae016c81f80f30d16155c0d18599090a4024149865f027619340a690a7057a01ac17184cd015e071a02dc6650cd6192c33284910916015c02880070532003c02d8061099a01ac1e581470299016e873805a80c3199400780610b3e0eb433b828b0b6a0262030c6670cca001c34892fb094606c40a6405b8532001c3458691032a06e2029c63b08c101167498f0b0c263c3a01ec0d7000e05dc00380d7007a041404e84e101de448c06f80fe807b48b401e81e108f900f66ac81d9193900ee30b861d1d2500ae49682a7120d0026004802b013a001c08e8f3c8057035c0cc84cb097e131425d82bf08a500260948007800e035c1a38053005600240c7803b05661ec4052403b800e00241a383490076001c17280070012063c1a380530056011406b84e10146211c01e805a8013001c06b834700a600ac1a4800880b7035c17284ae80130c2c82f80750011014e36e8006807b1b5c251400b801e00d401e80b08013002400581d905f6326411d8ca2806f2134031400b9ade36b411d8d7e801335546b14007800e002c02d80350012025401b86e108fe002c01a865d109a01843f787eb0f1e1d0c1ef89ed00ce00d4166805300ca13fc13e829913860934127815713a604fc05a4061806a4c0c29180b513a500de0058009012a1b4c01b81ad006a0b3432e84d900f6127485582550b1627c403087a3090644fc501407b8cba00d416689ed093e09545064061941a27c481d89fa806f1b4c0058095035a03ac8854009806a0024370933b0016002423f80350dc2016c0318a0509aa018401b86570d0601944f591370f463ef43898d87016a2742032c11b011100de02d800b023600d4502806109aa199c03e80651382269410d809109ea0da44f5807b006d024600587ad0f4e1d7c3eb8f3b05da0bbc4e892e7016901ee01a800b140a1354166847301223cec17682ef13a202d485185c90bce188c1fe87d100f6))) (q (q (ReplayFast.packedGroup 6 0x17240244035804e003401a803da64e27c201ac009003a0094015c02f000d009e00e8673005608ac01d8035004e00ac99f822b003a00ec003877113ce011c2659272804f00ac1158026806b3f944e5402ba67e19cc00e8007004a00ac93380038bce00742338fe501b2000a015c2911f32256408d8052804b0bc406d82d30d2e08c46be8f710e9a04f47dd400d804a00ac006801c804b009408c802b803e00240cb800900561acc3708025003100ae00e82dd001e009401582910cd602f4029859f0fbe1ec48d4402b803a0094359802b206626e401a402b801202e4195835b1ea500960128109004f046c4884025804a0074013833504fe0a1400f800d023625644a489250202433a013c01d003e001c16e8144804b0094004801d005e0032012c109001200740178007004a0b74158402580120074017800713960bcc4f5849d09a20b3c388401d8012007c003884d161100360039375001a0c6400e400d801a00769838aae801b00244f582f90d66001c01286e1001a0b7405f8a9d04760072012c00705220c6433582dd0d2a1ed4006828513d63f1c32b868d0b3e28e2006c69505ba1ed40a289ea800f0024585806115c6001c01389ed063a43ec4bd400780122c2c0308ae301c213bc34f866708ce01a498593110402003416f82190b9200f40128001143a187c036837700e6001c015804307ca0112030c00916160b4c03589ed01b60bc40308b47167e136432e84410cb23f7c558406b80c22d1c862897a80c300245858b3f05e61202013cb47260e2ac414882f905ba0c5c93789a9004d0176070811b008d00ee488811b000600ec4f6933f22a2419c4f889e713de1bbc16982df0686272a01dc00313d600ec4f384e100ae218c4e5403b893a487c3d1858b0cba15ba00ac5cd0001000e0048003005e2ce2001c00313d223440418976800700540018ade802b00ec00a8b3c807700245839375166d000e030800312ed00568108b3b002a0024583806903520c7c10c82df0075005600486670d3e2c1c17682f500ba08cc55681fb002901860048b2f09a62c1c8598b3d0ee2006c59d40038012017c56f8b0711a208c413e811b12da000a025c2df0093287400040418012012200dc6670da6006c2cf868901761a3a00dc0410da6199c007804b06e61a241aa85f90b2a18a400d83b28097010436986850bf646bc063863e8083003c84485fb0621006e09782b9029a0184025401785ba0062005c04108de0e1c00b40098016002400d4007800e0282034c0070389019e003810a80cb001c0714061800e059a02fc00726a50176003923080b7001c0d94057800e448a02ac007046d014e003823e809f001c0ad404d800e0cba025c0070899011e0038f3c808b001c65c4043800e3a3201fc0071be500f60038be68077001c7454035800e3612018c0071dbd00b60038ee28057001c66d4029800e39f2013c0071db500960038d228043001c772401d800e3b1a00cc0071b1d002e00380d70032002c08e803c80334c2406b4009809a035c00480190095006e00383568033001c015823c800b001c00d4003800e04da000c0070006000436d8f128003001c0338003267e3ecc27980c1000200fc7494001800e019c0028003267e3ecc00c8efd02d24a9427980c1035212541af86530342001c0008f0f03e600ec785854f061d0066003800100323c3a002c007000a000e01880070006362200ac2912475000e00380011e1e019c0018e93002a0074024890f0bf6102426e808a803b001c00a8e9300063c4c0008f0f043200742fd847e803b0054033801d0212246200ec01500ce0f9c084891c802b001c0008f0f002a3bf400cc1ff0395005600380671d26000c7898019002a007419980cf1dc1007636980488033019c12882f501150056204801504320be4473899c802b0aec0244003800e005478980011e1e000c3178e93003a3c2a001c0071e261b84003800300023c3c03380191e0e181c02a4019800e0004787800300ce489200ac00700063c4c0008f0f00ce042400c8f070c66117c00a8923125a241c493892f0e921e847b5860712610056003806700023c3c789800300323c1c00a8d2b0c66118c1c5805718ea011c37886e502a2340a00cc0670006105c00c82e3031a01542d187c08033001c033810900063c4c0008f0f0c5e3c2c00c83711e06018c043838f00e224444ba897b23763f6405989768033001c0008f0f1e2618bc785860b00ce0e2c00c8025004224b2012c0070716019c5f6802180ae018200cc5f90876070200ac6332201000e00383cf002a340c00186fd0de60064003838b008e033463a4019800e0064749801d800e06140c1807518e900660038f131e161a04788806702f500560038e93000e3c4c0008f0f00ce0054785862f09c204a47c692dc802b001c00c8d2b000e000400a8f0e8033001c1e780011e1e340c0e580030dfa1c941ce8034800b043c6c44001800e000400e8e928003001c002800100323c1c034804b0bce019c3208643061a062c63a81491a064c7c4158f02803b001c00c8f070c2a0014034804b00ce24bc0c4818b18ea01947854005800e000400c8f0700d2012c71f8e930c2a00140108c750256009477e83331dc2064c00e4025804a001c71f80191e0e01a4695883500ba340a010c0071c7e001474980191e0e) (ReplayFast.packedGroup 5 0x1eb47de875f064a48ec01a82dd02ba258c35889208003001c00e801300824cfc00b800100be0062000c01500824cfc00080270056005a000c0090082199c0008fe50031000600a8041267e199c00380bd05224a7c1e0800d002e135402080230002009489b87a31f7a0b64005402ba086018a005c6070015005602090190011001e0118041002a00e420b933f002e00ac20d812d000d00e6020933f002e05ec7e98062803b007412880092676007400f903300c60bb416e930704fe3fc44cd401da64e0074222895100720f9c4aa403980364c9c222933b003a0b740018004806b499c0fd8068805f1f9c866833a805700ac00a40098012022a015c009011d009e004808c804b002414440238012204a00ec009128d00660048956802f00244b74015801225a2009c009121d00360048970800f00244b5400380121b82000c0150002007400989ef00062b94006800705de0d047f7897c800f0074000800d267e001c00b834104fe000c572936f1681005e0068013000208ac4f74013801a000c000801d002a2b940098007046209f400b8341064a013408d897c802f0054000801d0026001c0018ae504fe08c200ac01b0019004e99f800d801200ac006800315ce218c5a14003802a0034001805d12fd000e00e8013002a000c16f8007001a2cd42e684c31685005600d801500ba005a00ac00300022ccc00e8a1d05be005200bc00112f9004e000800d00264cfc5a440138046000e004802f08ce00740038003001a27c45a182dd093a1ed498a869305862ad2001c065001a1a7c25c806712fd000600b800108ce004c00180171396431400989588003000400180131396005c00e8fff0075000600b80130c16007481983210b920b7c0008a1d00b22562009c0132676005a009c01300062442009c017004e000c009801d05a600ec4f59093093a044c4f34013a18a005a001c017004e00640098017003a199c0128a9100064c42009c01d006a0bd400b80390026119a01cc035003a00f40078351007200d400e8a2f02be2b8201ec01d006a0bd400b80130072119c4ac403985ea08b201ac017004f4cfc0034017801200ac006897f0012182c27986e1003a046c00b40198c16003400e802700322cd42e3804b0012182c01380430dc2003401a8ae701c2236c00e803d043628f414783170586016c01c86a1051500f60048027001a006459a8043000e1d243d387d70852171c30586e10c4e15f48074019804e00340218007006a2b9c00c814113e228844bf40198012182c01380430dc2001c00e800d006a2b9c16f8019054e00f2021c01d004e003401a8ae712fe182c1a1915105be)) (q (ReplayFast.packedGroup 3 0x24001800b010a0002005c299002100260288000800f046c0004005800a014c0038005009e003c02b84b3096a06c40194007800a19ac332864b00a90016068800f07a20002001c0a70003018c426801d003e24640018951016e000417a82dd04fe05ec0174003803e00dc00380bd000a01f4365859f0005001600082dd003a2464002801b06da266a002c00700020b74002900f017a000e23c8002800b1a04002400785220004003892d05ba05ec142802d0042050c340803f006205e40144007852200041f3800712620b740bd8285005a00840a1868100c600fc018817917d1001e00082910cd6006c21b84f90f46) (ReplayFast.packedGroup 0 0x78007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27595 : (runProg 6 (evenMask 217) (s27595,get4 s27595 0) p27595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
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
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h74 h76 h78 h87 h88 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u78 (R u76 (R u74 Z486 74) 76) 78)
  have u66 := (R u78 (R u76 (R u74 Z496 74) 76) 78)
  have u106 := (R u78 (R u76 (R u74 Z498 74) 76) 78)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27595 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3930,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1190 87),Z5294,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2022,Z6528,Z2022,Z2022⟩,⟨(R u87 Z2828 87),Z7453,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z4476,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R u26 Z1415 26),Z5493,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2222 43),Z6871,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3089 124),(R Z7646 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z773,Z4708,Z773,Z773⟩,⟨Z1591,Z5746,Z1591,Z1591⟩,⟨(R Z2482 u108 108),(R Z7004 u70 70),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3380,(R Z7775 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z1006,(R Z4876 u8 8),Z1006,Z1006⟩,⟨(R u107 Z1818 107),(R Z6044 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2649 u60 60),(R Z7360 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4032 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1225 u8 8) u23 23),Z5323,(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨Z2055,Z6658,Z2055,Z2055⟩,⟨(R Z2862 u64 64),(R Z7485 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z386,Z4522,Z386,Z386⟩,⟨Z1477,Z5664,Z1477,Z1477⟩,⟨(R u43 Z2247 43),(R (R Z6928 u16 16) u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3150 109),(R Z7670 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z817 78),(R Z4788 u8 8),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1614,Z5773,Z1614,Z1614⟩,⟨(R u113 Z2512 113),(R Z7095 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,(R Z7814 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z1063 u23 23),Z5197,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1866,(R Z6301 u88 88),Z1866,Z1866⟩,⟨Z2673,(R Z7386 u16 16),Z2673,Z2673⟩,Z3758⟩⟩,⟨⟨⟨Z141,Z4234,Z141,Z141⟩,⟨(R u26 Z1316 26),Z5396,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2084,(R (R Z6778 u16 16) u64 64),Z2084,Z2084⟩,⟨(R Z2889 u88 88),(R Z7538 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4568 u106 106),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1513,(R Z5687 u106 106),Z1513,Z1513⟩,⟨(R u109 Z2322 109),(R (R Z6945 u64 64) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3241,Z7699,Z3241,Z3241⟩⟩,⟨⟨Z906,(R Z4809 u8 8),Z906,Z906⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5803 u106 106),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7302 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3564⟩,⟨⟨Z1099,(R Z5252 u106 106),Z1099,Z1099⟩,⟨(R u109 Z1918 109),(R Z6346 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),(R Z7411 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4324,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1389,Z5465,Z1389,Z1389⟩,⟨Z2100,(R Z6824 u88 88),Z2100,Z2100⟩,⟨Z2999,Z7595,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4626 u106 106),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z5719 u106 106),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6977 u70 70) u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3314 u126 126),Z7737,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z989,(R Z4854 u8 8),Z989,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5843,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z7340 u16 16) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3620⟩,⟨⟨Z1115,Z5272,Z1115,Z1115⟩,⟨Z1981,(R Z6452 u88 88),Z1981,Z1981⟩,⟨(R Z2784 u126 126),(R Z7431 u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3992 u8 8),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1194 87),(R Z5302 u106 106),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2029,Z6548,Z2029,Z2029⟩,⟨Z2834,(R Z7460 u64 64),Z2834,Z2834⟩⟩,⟨⟨Z331,(R Z4490 u106 106),Z331,Z331⟩,⟨Z1444,Z5499,Z1444,Z1444⟩,⟨(R u107 Z2232 107),(R Z6882 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7651 u64 64) u88 88),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),(R Z4769 u8 8),(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1602,(R Z5755 u106 106),Z1602,Z1602⟩,⟨(R u49 Z2490 49),(R (R Z7021 u64 64) u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3388,(R Z7786 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z1018,(R Z4882 u8 8),Z1018,Z1018⟩,⟨Z1833,(R Z6064 u70 70),Z1833,Z1833⟩,⟨(R Z2653 u60 60),(R Z7366 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4190,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1258 26),Z5358,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2063,(R Z6724 u70 70),Z2063,Z2063⟩,⟨Z2867,(R Z7502 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z401 u70 70),Z4534,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1489,Z5668,Z1489,Z1489⟩,⟨(R u45 Z2307 45),(R Z6933 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7677 u64 64) u88 88),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u76 Z821 76),(R Z4792 u8 8),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u87 Z1618 87),Z5779,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2516 113),(R Z7114 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,(R Z7829 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u87 Z1070 87),Z5210,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1875,Z6308,Z1875,Z1875⟩,⟨(R u49 Z2682 49),(R (R Z7391 u16 16) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4250,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u26 Z1325 26),(R Z5407 u106 106),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2088,Z6787,Z2088,Z2088⟩,⟨Z2893,(R Z7567 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4576,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1517,(R Z5697 u106 106),Z1517,Z1517⟩,⟨(R u109 Z2326 109),(R (R Z6959 u70 70) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3258,Z7708,Z3258,Z3258⟩⟩,⟨⟨(R Z932 u66 66),(R Z4840 u8 8),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1667,Z5813,Z1667,Z1667⟩,⟨(R u113 Z2549 113),(R Z7312 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3575⟩,⟨⟨Z1103,Z5258,Z1103,Z1103⟩,⟨(R u109 Z1931 109),(R Z6401 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u62 Z2749 62),Z7415,(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4338,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1394,Z5473,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6833,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7617 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u78 (R u74 Z703 74) 78),Z4636,(R u78 (R u74 Z703 74) 78),(R u78 (R u74 Z703 74) 78)⟩,⟨(R u78 Z1559 78),Z5725,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3322,Z7744,Z3322,Z3322⟩⟩,⟨⟨Z993,(R Z4860 u8 8),Z993,Z993⟩,⟨Z1754,(R Z5856 u106 106),Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R Z7344 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3653⟩,⟨⟨Z1130,Z5278,Z1130,Z1130⟩,⟨(R Z1991 u70 70),(R Z6460 u88 88),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2790,Z7435,Z2790,Z2790⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4008 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5315,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2046,Z6562,Z2046,Z2046⟩,⟨Z2844,Z7474,Z2844,Z2844⟩⟩,⟨⟨Z335,Z4498,Z335,Z335⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5654,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u107 Z2236 107),(R Z6897 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7655 u88 88),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u76 Z808 76),(R Z4775 u8 8),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u87 Z1606 87),Z5761,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2498 49),(R Z7031 u70 70),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3464,Z7792,Z3464,Z3464⟩⟩,⟨⟨Z1029,(R Z4888 u8 8),Z1029,Z1029⟩,⟨Z1850,(R (R Z6098 u64 64) u70 70),Z1850,Z1850⟩,⟨(R u124 Z2663 124),(R Z7371 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4208,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1302 u90 90),(R Z5367 u106 106),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2076,(R Z6736 u88 88),Z2076,Z2076⟩,⟨Z2872,(R (R Z7511 u64 64) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4552,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1496,Z5675,Z1496,Z1496⟩,⟨(R u45 Z2312 45),(R Z6937 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7688,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4798 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1627,Z5791,Z1627,Z1627⟩,⟨(R u113 Z2520 113),Z7159,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3524,(R Z7839 u64 64),Z3524,Z3524⟩⟩,⟨⟨(R u87 Z1082 87),(R Z5216 u106 106),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1884 u108 108),Z6316,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u49 Z2699 49),(R (R Z7396 u16 16) u64 64),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4274,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1360,Z5449,Z1360,Z1360⟩,⟨Z2092,Z6800,Z2092,Z2092⟩,⟨(R u113 Z2934 113),(R Z7571 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4594,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1521,Z5708,Z1521,Z1521⟩,⟨(R u45 Z2330 45),(R Z6963 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3263,Z7720,Z3263,Z3263⟩⟩,⟨⟨(R Z958 u23 23),(R Z4844 u8 8),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1674,Z5822,Z1674,Z1674⟩,⟨(R u113 Z2553 113),(R Z7328 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3595⟩,⟨⟨Z1107,(R Z5262 u106 106),Z1107,Z1107⟩,⟨Z1950,Z6414,Z1950,Z1950⟩,⟨Z2764,(R Z7422 u64 64),Z2764,Z2764⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),(R Z4348 u106 106),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1407,Z5480,Z1407,Z1407⟩,⟨(R Z2180 u10 10),Z6848,(R Z2180 u10 10),(R Z2180 u10 10)⟩,⟨(R u107 Z3042 107),(R Z7631 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z724,Z4672,Z724,Z724⟩,⟨Z1575,Z5731,Z1575,Z1575⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6990 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3352,Z7757,Z3352,Z3352⟩⟩,⟨⟨Z998,(R Z4864 u8 8),Z998,Z998⟩,⟨(R (R Z1779 u66 66) u106 106),Z5978,(R (R Z1779 u66 66) u106 106),(R (R Z1779 u66 66) u106 106)⟩,⟨(R u113 Z2605 113),(R Z7351 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3663⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z5284,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R Z1995 u70 70),(R (R Z6490 u64 64) u88 88),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2810 u23 23),(R Z7443 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4020 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1216,Z5319,Z1216,Z1216⟩,⟨Z2050,(R Z6598 u64 64),Z2050,Z2050⟩,⟨Z2853,(R Z7478 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u87 Z343 87),Z4514,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u124 (R u76 Z1459 76) 124),Z5658,(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R u107 Z2240 107),(R (R Z6921 u16 16) u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3121 45),(R Z7662 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z812,(R Z4779 u8 8),Z812,Z812⟩,⟨Z1610,Z5767,Z1610,Z1610⟩,⟨(R u113 Z2508 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,Z7805,Z3489,Z3489⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4894 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1858,(R Z6262 u16 16),Z1858,Z1858⟩,⟨(R u124 Z2669 124),(R Z7375 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4220,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1309 26),(R Z5384 u106 106),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2080,(R Z6771 u16 16),Z2080,Z2080⟩,⟨Z2880,Z7526,Z2880,Z2880⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4560,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1503,(R Z5681 u106 106),Z1503,Z1503⟩,⟨(R u109 Z2316 109),(R Z6941 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),Z7694,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4805 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1647 u64 64),Z5797,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2524 49),(R Z7297 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3546,(R Z7851 u64 64),Z3546,Z3546⟩⟩,⟨⟨Z1095,Z5247,Z1095,Z1095⟩,⟨(R Z1889 u108 108),Z6334,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u113 Z2714 113),Z7405,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3793⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4296,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1371,(R Z5458 u106 106),Z1371,Z1371⟩,⟨Z2096,(R Z6817 u64 64),Z2096,Z2096⟩,⟨(R u62 Z2952 62),Z7584,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u45 Z633 45),Z4608,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u62 Z1528 62),Z5712,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6972 u70 70) u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3299,(R Z7732 u64 64),Z3299,Z3299⟩⟩,⟨⟨(R u87 Z969 87),(R Z4850 u8 8),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1678,Z5828,Z1678,Z1678⟩,⟨(R u113 Z2557 113),(R (R Z7334 u16 16) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3615⟩,⟨⟨Z1111,Z5268,Z1111,Z1111⟩,⟨Z1964,Z6438,Z1964,Z1964⟩,⟨Z2779,(R Z7426 u88 88),Z2779,Z2779⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),Z4368,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1411,Z5484,Z1411,Z1411⟩,⟨(R u43 Z2216 43),Z6857,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z3082 124),(R Z7641 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4692 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1582,(R Z5738 u106 106),Z1582,Z1582⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6997 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3372,Z7770,Z3372,Z3372⟩⟩,⟨⟨Z1002,(R (R Z4870 u8 8) u106 106),Z1002,Z1002⟩,⟨Z1784,Z6006,Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R Z7355 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3680⟩,⟨⟨(R u87 Z1186 87),Z5288,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2017,Z6504,Z2017,Z2017⟩,⟨Z2821,Z7448,Z2821,Z2821⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3982 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1191 87),Z5297,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2023,(R Z6530 u64 64),Z2023,Z2023⟩,⟨Z2830,Z7456,Z2830,Z2830⟩⟩,⟨⟨Z328,Z4480,Z328,Z328⟩,⟨Z1418,(R Z5494 u106 106),Z1418,Z1418⟩,⟨(R u43 Z2223 43),Z6872,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3091 124),(R Z7647 u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z774,Z4718,Z774,Z774⟩,⟨Z1599,Z5749,Z1599,Z1599⟩,⟨(R Z2483 u108 108),(R Z7005 u70 70),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3382,Z7778,Z3382,Z3382⟩⟩,⟨⟨Z1007,(R (R Z4877 u8 8) u106 106),Z1007,Z1007⟩,⟨(R u107 Z1819 107),(R Z6050 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2650 u60 60),(R (R Z7361 u16 16) u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4036 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5326,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2057,Z6696,Z2057,Z2057⟩,⟨(R Z2864 u64 64),(R Z7487 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z388,Z4524,Z388,Z388⟩,⟨Z1480,Z5665,Z1480,Z1480⟩,⟨(R u45 Z2299 45),(R (R Z6930 u16 16) u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3151 109),(R Z7673 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 Z818 78),(R Z4789 u8 8),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u87 Z1615 87),(R Z5774 u106 106),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2513 113),(R Z7109 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3500,(R Z7816 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R Z1064 u23 23),Z5198,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1869,(R Z6302 u88 88),Z1869,Z1869⟩,⟨(R u124 Z2674 124),(R (R Z7387 u16 16) u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4236,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u26 Z1318 26),(R Z5397 u106 106),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2085,Z6779,Z2085,Z2085⟩,⟨(R Z2890 u88 88),(R Z7545 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u107 Z558 107),Z4570,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1514,Z5688,Z1514,Z1514⟩,⟨(R u109 Z2323 109),(R (R Z6947 u70 70) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3244,Z7701,Z3244,Z3244⟩⟩,⟨⟨Z922,(R Z4812 u8 8),Z922,Z922⟩,⟨Z1655,(R Z5806 u106 106),Z1655,Z1655⟩,⟨(R u49 Z2529 49),(R Z7303 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3566⟩,⟨⟨Z1100,Z5253,Z1100,Z1100⟩,⟨(R u109 Z1924 109),(R Z6348 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2731,Z7412,Z2731,Z2731⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4328,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1390,(R Z5467 u106 106),Z1390,Z1390⟩,⟨Z2101,(R Z6825 u88 88),Z2101,Z2101⟩,⟨(R u43 Z3018 43),Z7601,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4628 u106 106),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1547,Z5720,Z1547,Z1547⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6978 u70 70) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3318,Z7739,Z3318,Z3318⟩⟩,⟨⟨Z990,(R Z4855 u8 8),Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5846,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7341 u16 16) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3633⟩,⟨⟨Z1117,Z5273,Z1117,Z1117⟩,⟨Z1983,(R Z6454 u88 88),Z1983,Z1983⟩,⟨(R Z2785 u126 126),(R Z7432 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4002 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5303,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2032,Z6552,Z2032,Z2032⟩,⟨Z2840,(R Z7467 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u87 Z332 87),(R Z4492 u106 106),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u124 Z1446 124),Z5502,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2233 107),(R Z6886 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7652 u88 88),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4772 u8 8),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u87 Z1603 87),Z5756,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2491 49),(R Z7023 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3390,Z7787,Z3390,Z3390⟩⟩,⟨⟨Z1019,(R (R Z4883 u8 8) u106 106),Z1019,Z1019⟩,⟨Z1837,(R Z6066 u70 70),Z1837,Z1837⟩,⟨(R Z2654 u60 60),(R Z7367 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4192,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u26 Z1261 26),Z5359,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2066,(R Z6725 u70 70),Z2066,Z2066⟩,⟨Z2868,(R Z7506 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4536,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1490,Z5671,Z1490,Z1490⟩,⟨(R u45 Z2309 45),(R (R Z6934 u70 70) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7682 u88 88),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R u76 Z822 76),(R (R Z4793 u8 8) u106 106),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1621,Z5782,Z1621,Z1621⟩,⟨(R u113 Z2517 113),Z7141,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3517,Z7833,Z3517,Z3517⟩⟩,⟨⟨(R u87 Z1071 87),Z5213,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1876,Z6310,Z1876,Z1876⟩,⟨(R u49 Z2686 49),(R Z7392 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4252,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u26 Z1329 26),Z5408,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2089,Z6788,Z2089,Z2089⟩,⟨(R u49 Z2902 49),(R Z7568 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u76 Z599 76),Z4586,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1518,Z5698,Z1518,Z1518⟩,⟨(R u109 Z2327 109),(R Z6960 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3260,Z7710,Z3260,Z3260⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),(R Z4841 u8 8),(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z1670,(R Z5817 u106 106),Z1670,Z1670⟩,⟨(R u113 Z2550 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3581⟩,⟨⟨Z1104,Z5259,Z1104,Z1104⟩,⟨(R u109 Z1936 109),(R Z6402 u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2750,Z7417,Z2750,Z2750⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4340,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1397,Z5474,Z1397,Z1397⟩,⟨Z2176,Z6840,Z2176,Z2176⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7622 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u78 (R u74 Z709 74) 78),Z4648,(R u78 (R u74 Z709 74) 78),(R u78 (R u74 Z709 74) 78)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5726 u106 106),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6982 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3328,(R Z7747 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z994,(R Z4861 u8 8),Z994,Z994⟩,⟨Z1755,(R Z5859 u106 106),Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R Z7345 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3654⟩,⟨⟨Z1139,(R Z5279 u106 106),Z1139,Z1139⟩,⟨(R Z1992 u70 70),(R Z6462 u88 88),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2793,Z7438,Z2793,Z2793⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4010 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5316,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2047,(R Z6568 u64 64),Z2047,Z2047⟩,⟨Z2847,Z7475,Z2847,Z2847⟩⟩,⟨⟨(R u87 Z336 87),Z4500,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u76 Z1456 76),Z5655,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u107 Z2237 107),(R (R Z6917 u16 16) u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3105,(R Z7656 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z809 76),(R Z4776 u8 8),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u87 Z1607 87),(R Z5762 u106 106),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2505 49),(R Z7032 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R Z7793 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z1030,(R (R Z4889 u8 8) u106 106),Z1030,Z1030⟩,⟨Z1853,(R (R Z6100 u64 64) u70 70),Z1853,Z1853⟩,⟨Z2664,(R Z7372 u16 16),Z2664,Z2664⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4210,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1304 u73 73) u90 90),(R Z5376 u106 106),(R (R Z1304 u73 73) u90 90),(R (R Z1304 u73 73) u90 90)⟩,⟨Z2077,Z6742,Z2077,Z2077⟩,⟨Z2874,(R Z7521 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z417 1),Z4554,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1497,Z5676,Z1497,Z1497⟩,⟨(R u109 Z2313 109),(R Z6938 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,Z7689,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4801 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1630,Z5792,Z1630,Z1630⟩,⟨(R u113 Z2521 113),(R Z7294 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3525,(R Z7841 u64 64),Z3525,Z3525⟩⟩,⟨⟨(R u87 Z1083 87),Z5217,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1885 u108 108),Z6326,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4276,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1361,Z5450,Z1361,Z1361⟩,⟨Z2093,Z6801,Z2093,Z2093⟩,⟨(R u113 Z2937 113),(R Z7574 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 Z608 76),Z4596,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u62 Z1523 62),Z5709,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 Z2331 45),(R Z6967 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3295 124),(R Z7722 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4845 u8 8),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1675 u88 88),(R Z5823 u106 106),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u113 Z2554 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3596⟩,⟨⟨Z1108,Z5263,Z1108,Z1108⟩,⟨Z1956,Z6422,Z1956,Z1956⟩,⟨Z2770,(R Z7423 u88 88),Z2770,Z2770⟩,Z3827⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4350,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1408,Z5481,Z1408,Z1408⟩,⟨(R u43 Z2212 43),Z6850,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3044 107),(R Z7633 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z738,(R Z4676 u106 106),Z738,Z738⟩,⟨Z1576,(R Z5732 u106 106),Z1576,Z1576⟩,⟨Z2435,(R (R Z6991 u64 64) u70 70),Z2435,Z2435⟩,⟨Z3353,(R Z7758 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z999,(R Z4867 u8 8),Z999,Z999⟩,⟨(R Z1780 u66 66),(R Z5981 u88 88),(R Z1780 u66 66),(R Z1780 u66 66)⟩,⟨(R u113 Z2612 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3671⟩,⟨⟨(R Z1146 u70 70),Z5285,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1996,(R (R Z6492 u64 64) u88 88),Z1996,Z1996⟩,⟨(R Z2811 u23 23),Z7444,(R Z2811 u23 23),(R Z2811 u23 23)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4026 u8 8) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1219,Z5320,Z1219,Z1219⟩,⟨Z2051,(R Z6599 u64 64),Z2051,Z2051⟩,⟨Z2856,(R Z7482 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u87 Z345 87),Z4516,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1466,Z5659,Z1466,Z1466⟩,⟨(R (R u107 Z2241 107) u108 108),(R (R Z6922 u16 16) u70 70),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u109 Z3143 109),(R Z7663 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u78 (R u76 Z814 76) 78),(R Z4780 u8 8),(R u78 (R u76 Z814 76) 78),(R u78 (R u76 Z814 76) 78)⟩,⟨Z1611,(R Z5768 u106 106),Z1611,Z1611⟩,⟨(R u113 Z2509 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,(R Z7811 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4897 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1859,(R Z6264 u16 16),Z1859,Z1859⟩,⟨Z2670,(R Z7377 u16 16),Z2670,Z2670⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4224,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1311 26),Z5385,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2081,(R Z6773 u16 16),Z2081,Z2081⟩,⟨Z2883,(R Z7530 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4562,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1506,Z5682,Z1506,Z1506⟩,⟨(R u109 Z2317 109),(R Z6942 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3236 u64 64),Z7695,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4806 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5798,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R Z7298 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3547⟩,⟨⟨Z1096,Z5248,Z1096,Z1096⟩,⟨Z1890,Z6336,Z1890,Z1890⟩,⟨(R u113 Z2718 113),Z7406,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3794⟩⟩,⟨⟨⟨Z194,Z4300,Z194,Z194⟩,⟨Z1383,Z5459,Z1383,Z1383⟩,⟨Z2097,(R Z6820 u88 88),Z2097,Z2097⟩,⟨(R u62 Z2963 62),Z7586,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u45 Z634 45),Z4618,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1530 26),Z5713,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6973 u70 70) u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u124 Z3307 124),Z7733,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u87 Z979 87),(R Z4851 u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5831,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3617⟩,⟨⟨Z1112,Z5269,Z1112,Z1112⟩,⟨Z1967,Z6442,Z1967,Z1967⟩,⟨(R Z2781 u126 126),(R Z7428 u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3831⟩⟩,⟨⟨⟨Z300,Z4470,Z300,Z300⟩,⟨Z1412,Z5487,Z1412,Z1412⟩,⟨(R u43 Z2217 43),Z6863,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z3083 124),(R (R Z7642 u64 64) u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4694,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1584,(R Z5739 u106 106),Z1584,Z1584⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6999 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3373,Z7771,Z3373,Z3373⟩⟩,⟨⟨Z1003,(R Z4871 u8 8),Z1003,Z1003⟩,⟨(R u43 Z1789 43),Z6008,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R Z7356 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3682⟩,⟨⟨(R u87 Z1187 87),Z5291,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2018,Z6512,Z2018,Z2018⟩,⟨(R u87 Z2822 87),Z7449,(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3984 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1192 87),(R Z5298 u106 106),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2025,(R Z6532 u64 64),Z2025,Z2025⟩,⟨(R u87 Z2831 87),Z7457,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z329 87),Z4484,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u26 Z1424 26),(R Z5495 u106 106),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2224 43),(R Z6873 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3093 124),(R Z7648 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z775,Z4720,Z775,Z775⟩,⟨(R u87 Z1600 87),Z5753,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R Z2484 u108 108),(R (R Z7008 u64 64) u70 70),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3384,(R Z7781 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z1008,(R Z4878 u8 8),Z1008,Z1008⟩,⟨(R u107 Z1827 107),(R (R Z6054 u70 70) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2651,(R Z7362 u16 16),Z2651,Z2651⟩,Z3696⟩⟩,⟨⟨⟨Z88,(R Z4046 u8 8),Z88,Z88⟩,⟨Z1254,Z5353,Z1254,Z1254⟩,⟨Z2060,(R Z6710 u64 64),Z2060,Z2060⟩,⟨(R Z2865 u64 64),(R Z7488 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z397,(R Z4530 u106 106),Z397,Z397⟩,⟨Z1487,(R Z5666 u106 106),Z1487,Z1487⟩,⟨(R u45 Z2300 45),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3153 u126 126),(R Z7674 u88 88),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4790 u8 8),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u87 Z1616 87),(R Z5775 u106 106),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2514 113),(R Z7111 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3501,(R Z7817 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R Z1065 u23 23),(R Z5202 u106 106),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1870,(R Z6304 u88 88),Z1870,Z1870⟩,⟨Z2677,(R Z7388 u16 16),Z2677,Z2677⟩,Z3760⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4238,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u26 Z1320 26),(R Z5403 u106 106),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2086,(R Z6781 u88 88),Z2086,Z2086⟩,⟨(R Z2891 u88 88),Z7552,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u76 (R u74 Z592 74) 76),Z4572,(R u76 (R u74 Z592 74) 76),(R u76 (R u74 Z592 74) 76)⟩,⟨Z1515,(R Z5693 u106 106),Z1515,Z1515⟩,⟨(R u109 Z2324 109),(R Z6955 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3246,Z7703,Z3246,Z3246⟩⟩,⟨⟨(R (R Z930 u66 66) u90 90),(R Z4838 u8 8),(R (R Z930 u66 66) u90 90),(R (R Z930 u66 66) u90 90)⟩,⟨Z1661,Z5807,Z1661,Z1661⟩,⟨(R u49 Z2531 49),(R Z7305 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3572⟩,⟨⟨Z1101,Z5254,Z1101,Z1101⟩,⟨(R u109 Z1925 109),Z6350,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,Z7413,Z2734,Z2734⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4334,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1391,Z5468,Z1391,Z1391⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6826 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7604 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4630,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u78 Z1548 78),Z5721,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6979 u70 70) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3320,(R Z7740 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z991,(R Z4858 u8 8),Z991,Z991⟩,⟨Z1731,Z5849,Z1731,Z1731⟩,⟨(R u49 Z2586 49),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3635⟩,⟨⟨Z1126,Z5276,Z1126,Z1126⟩,⟨Z1986,(R Z6456 u88 88),Z1986,Z1986⟩,⟨(R Z2786 u126 126),(R (R Z7433 u64 64) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4004 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5306,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2043,Z6556,Z2043,Z2043⟩,⟨Z2841,Z7470,Z2841,Z2841⟩⟩,⟨⟨Z333,Z4494,Z333,Z333⟩,⟨(R u76 Z1447 76),Z5505,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u107 Z2234 107),(R (R Z6889 u70 70) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7653 u88 88),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4773 u8 8),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1604,Z5757,Z1604,Z1604⟩,⟨(R u49 Z2495 49),(R (R Z7026 u64 64) u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3460,(R Z7790 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z1024,(R Z4884 u8 8),Z1024,Z1024⟩,⟨Z1840,(R Z6068 u70 70),Z1840,Z1840⟩,⟨(R u124 Z2659 124),(R Z7368 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4196,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1293,Z5363,Z1293,Z1293⟩,⟨(R Z2072 u8 8),(R Z6727 u70 70),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2869,(R Z7507 u88 88),Z2869,Z2869⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4540,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1493,Z5673,Z1493,Z1493⟩,⟨(R u45 Z2310 45),(R Z6935 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7683 u88 88),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4794 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,Z5785,Z1625,Z1625⟩,⟨(R u113 Z2518 113),(R Z7144 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3519,(R Z7836 u64 64),Z3519,Z3519⟩⟩,⟨⟨(R u87 Z1072 87),Z5214,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1879,Z6312,Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R Z7393 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4254,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u26 (R Z1330 u10 10) 26),Z5411,(R u26 (R Z1330 u10 10) 26),(R u26 (R Z1330 u10 10) 26)⟩,⟨Z2090,(R Z6792 u64 64),Z2090,Z2090⟩,⟨(R u113 Z2924 113),(R Z7569 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4588,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1519,Z5701,Z1519,Z1519⟩,⟨(R u109 Z2328 109),(R Z6961 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3261,(R Z7711 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R (R Z934 u66 66) u90 90),(R Z4842 u8 8),(R (R Z934 u66 66) u90 90),(R (R Z934 u66 66) u90 90)⟩,⟨(R Z1672 u88 88),Z5818,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2551 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3589⟩,⟨⟨Z1105,Z5260,Z1105,Z1105⟩,⟨Z1939,Z6406,Z1939,Z1939⟩,⟨(R u62 Z2754 62),Z7419,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3820⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4344,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1403,Z5476,Z1403,Z1403⟩,⟨(R Z2177 u10 10),Z6842,(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R u107 Z3037 107),Z7628,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 (R u74 Z716 74) 78),(R Z4652 u106 106),(R u78 (R u74 Z716 74) 78),(R u78 (R u74 Z716 74) 78)⟩,⟨Z1572,Z5727,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6986 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3337,Z7755,Z3337,Z3337⟩⟩,⟨⟨Z995,(R (R Z4862 u8 8) u106 106),Z995,Z995⟩,⟨Z1756,Z5865,Z1756,Z1756⟩,⟨(R u113 Z2603 113),(R Z7347 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3656⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z5280,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z1993 u70 70),(R Z6476 u88 88),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2795,Z7440,Z2795,Z2795⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4012 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1212,Z5317,Z1212,Z1212⟩,⟨Z2048,Z6569,Z2048,Z2048⟩,⟨Z2850,Z7476,Z2850,Z2850⟩⟩,⟨⟨(R u87 Z340 87),Z4510,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u124 Z1457 124),Z5656,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2238 107),(R (R Z6919 u16 16) u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7657 u88 88),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u76 Z810 76),(R Z4777 u8 8),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1608,Z5763,Z1608,Z1608⟩,⟨(R u113 Z2506 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,(R Z7795 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z1031,(R (R Z4890 u8 8) u106 106),Z1031,Z1031⟩,⟨Z1856,(R Z6242 u16 16),Z1856,Z1856⟩,⟨(R u124 Z2665 124),(R Z7373 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4212,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1305 u73 73) u90 90),Z5377,(R (R Z1305 u73 73) u90 90),(R (R Z1305 u73 73) u90 90)⟩,⟨Z2078,(R Z6764 u16 16),Z2078,Z2078⟩,⟨Z2877,Z7523,Z2877,Z2877⟩⟩,⟨⟨Z512,Z4556,Z512,Z512⟩,⟨Z1500,Z5679,Z1500,Z1500⟩,⟨(R u109 Z2314 109),(R Z6939 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3232 u64 64),Z7691,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4803 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1636,Z5795,Z1636,Z1636⟩,⟨Z2522,(R (R Z7295 u16 16) u88 88),Z2522,Z2522⟩,⟨Z3531,(R Z7842 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u87 Z1084 87),Z5218,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R Z1887 u108 108),Z6328,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u113 Z2712 113),(R Z7399 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3773⟩⟩,⟨⟨⟨Z186,(R Z4290 u106 106),Z186,Z186⟩,⟨Z1362,Z5453,Z1362,Z1362⟩,⟨Z2094,(R Z6805 u64 64),Z2094,Z2094⟩,⟨Z2942,(R (R Z7577 u64 64) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4600 u106 106),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u26 Z1524 26),Z5710,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6970 u64 64) u70 70),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 Z3296 124),Z7728,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z960,(R Z4848 u8 8),Z960,Z960⟩,⟨(R Z1676 u88 88),(R Z5824 u106 106),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u113 Z2555 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3613⟩,⟨⟨Z1109,Z5264,Z1109,Z1109⟩,⟨Z1959,Z6430,Z1959,Z1959⟩,⟨Z2773,(R Z7424 u88 88),Z2773,Z2773⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),Z4352,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1409,(R Z5482 u106 106),Z1409,Z1409⟩,⟨(R u43 Z2213 43),Z6852,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3079 124),(R Z7637 u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4680 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1578,Z5733,Z1578,Z1578⟩,⟨(R Z2456 u64 64),(R Z6993 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3357,(R Z7765 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z1000,(R Z4868 u8 8),Z1000,Z1000⟩,⟨(R (R Z1781 u66 66) u106 106),(R Z5984 u88 88),(R (R Z1781 u66 66) u106 106),(R (R Z1781 u66 66) u106 106)⟩,⟨(R u113 Z2613 113),(R Z7353 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3672⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R Z5286 u106 106),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2006,Z6494,Z2006,Z2006⟩,⟨(R Z2812 u23 23),Z7445,(R Z2812 u23 23),(R Z2812 u23 23)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4028 u8 8) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1223 u23 23),(R Z5321 u106 106),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2052,(R Z6600 u64 64),Z2052,Z2052⟩,⟨Z2859,Z7483,Z2859,Z2859⟩⟩,⟨⟨(R u87 Z346 87),Z4518,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1468,Z5662,Z1468,Z1468⟩,⟨(R u43 Z2243 43),(R (R Z6923 u16 16) u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3145 109),(R (R Z7666 u64 64) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),(R Z4783 u8 8),(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨(R u87 Z1612 87),Z5769,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2510 113),(R Z7070 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,Z7812,Z3495,Z3495⟩⟩,⟨⟨(R Z1041 u88 88),(R Z4900 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1861,(R (R Z6290 u16 16) u64 64),Z1861,Z1861⟩,⟨(R u124 Z2671 124),(R Z7379 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4230 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1312 26),Z5389,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2082,(R Z6774 u16 16),Z2082,Z2082⟩,⟨Z2887,Z7531,Z2887,Z2887⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4564,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1507,Z5683,Z1507,Z1507⟩,⟨(R u109 Z2319 109),(R Z6943 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3237,(R Z7696 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z883,(R (R Z4807 u8 8) u106 106),Z883,Z883⟩,⟨(R (R Z1649 u16 16) u64 64),Z5801,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7299 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3550⟩,⟨⟨Z1097,Z5249,Z1097,Z1097⟩,⟨(R u45 Z1892 45),Z6342,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),Z7407,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4310,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1387,Z5463,Z1387,Z1387⟩,⟨Z2098,(R Z6821 u88 88),Z2098,Z2098⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7587 u64 64),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4620,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5716,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 Z2357 109),(R (R Z6974 u70 70) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3308 124),Z7734,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u87 Z980 87),(R Z4852 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5834,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2574,(R (R Z7338 u16 16) u88 88),Z2574,Z2574⟩,Z3618⟩,⟨⟨Z1113,Z5270,Z1113,Z1113⟩,⟨Z1972,(R Z6446 u64 64),Z1972,Z1972⟩,⟨(R Z2782 u126 126),(R Z7429 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3854⟩⟩,⟨⟨⟨Z315,Z4472,Z315,Z315⟩,⟨Z1413,(R Z5488 u106 106),Z1413,Z1413⟩,⟨(R u43 Z2218 43),Z6869,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z3085 124),(R Z7643 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z750,Z4696,Z750,Z750⟩,⟨Z1585,(R Z5742 u106 106),Z1585,Z1585⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7000 u64 64) u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3375,Z7772,Z3375,Z3375⟩⟩,⟨⟨Z1004,(R Z4872 u8 8),Z1004,Z1004⟩,⟨(R u43 Z1801 43),(R Z6028 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2628,(R Z7357 u16 16),Z2628,Z2628⟩,Z3684⟩,⟨⟨(R u87 Z1188 87),(R Z5292 u106 106),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2020,Z6520,Z2020,Z2020⟩,⟨(R u87 Z2823 87),Z7451,(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3988 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u87 Z1193 87),(R Z5299 u106 106),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2028,Z6540,Z2028,Z2028⟩,⟨(R u87 Z2833 87),Z7459,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z330,Z4488,Z330,Z330⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5498 u106 106),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u43 Z2225 43),(R Z6880 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3096 124),(R Z7650 u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z776,(R Z4768 u8 8),Z776,Z776⟩,⟨Z1601,Z5754,Z1601,Z1601⟩,⟨(R Z2486 u108 108),(R Z7010 u70 70),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3385,Z7783,Z3385,Z3385⟩⟩,⟨⟨Z1017,(R Z4879 u8 8),Z1017,Z1017⟩,⟨(R u107 Z1828 107),(R (R Z6056 u70 70) u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2652 u60 60),(R Z7365 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4048 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1255 26),(R Z5357 u106 106),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2061,(R Z6712 u64 64),Z2061,Z2061⟩,⟨(R Z2866 u64 64),(R Z7500 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4532 u106 106),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1488,Z5667,Z1488,Z1488⟩,⟨(R u45 Z2301 45),(R Z6932 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 Z3176 62),(R Z7676 u88 88),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u76 Z820 76),(R Z4791 u8 8),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1617,(R Z5778 u106 106),Z1617,Z1617⟩,⟨(R u113 Z2515 113),(R Z7112 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,Z7819,Z3505,Z3505⟩⟩,⟨⟨Z1067,Z5203,Z1067,Z1067⟩,⟨Z1873,Z6306,Z1873,Z1873⟩,⟨Z2681,(R Z7389 u16 16),Z2681,Z2681⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4240,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u26 Z1322 26),(R Z5404 u106 106),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2087,Z6786,Z2087,Z2087⟩,⟨(R Z2892 u88 88),(R Z7563 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4574,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1516,(R Z5694 u106 106),Z1516,Z1516⟩,⟨(R u109 Z2325 109),(R (R Z6958 u64 64) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3255,(R Z7704 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R Z931 u90 90),(R Z4839 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1664,Z5810,Z1664,Z1664⟩,⟨(R u49 Z2532 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3574⟩,⟨⟨Z1102,Z5257,Z1102,Z1102⟩,⟨(R u109 Z1930 109),(R Z6353 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u62 Z2748 62),Z7414,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4336,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1392,Z5469,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6828 u64 64) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7614,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u78 Z700 78),Z4632,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u78 Z1553 78),Z5724,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6980 u70 70) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3321,Z7741,Z3321,Z3321⟩⟩,⟨⟨Z992,(R Z4859 u8 8),Z992,Z992⟩,⟨Z1742,(R Z5853 u106 106),Z1742,Z1742⟩,⟨(R u49 Z2587 49),(R Z7343 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3641⟩,⟨⟨Z1128,Z5277,Z1128,Z1128⟩,⟨Z1990,(R Z6458 u88 88),Z1990,Z1990⟩,⟨Z2787,Z7434,Z2787,Z2787⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4006 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5309,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2044,Z6560,Z2044,Z2044⟩,⟨Z2843,(R Z7473 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u87 Z334 87),Z4496,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u124 Z1448 124),Z5653,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2235 107),(R Z6895 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7654 u88 88),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4774 u8 8),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1605,Z5760,Z1605,Z1605⟩,⟨(R u49 Z2497 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3462,Z7791,Z3462,Z3462⟩⟩,⟨⟨Z1025,(R Z4885 u8 8),Z1025,Z1025⟩,⟨Z1849,(R Z6086 u70 70),Z1849,Z1849⟩,⟨(R u124 Z2662 124),(R (R Z7369 u16 16) u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4206,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1301 u73 73) u90 90),Z5364,(R (R Z1301 u73 73) u90 90),(R (R Z1301 u73 73) u90 90)⟩,⟨(R Z2073 u8 8),(R (R Z6730 u64 64) u70 70),(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨Z2871,(R Z7508 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z404 u88 88),Z4550,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1494,(R Z5674 u106 106),Z1494,Z1494⟩,⟨(R u45 Z2311 45),(R Z6936 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u62 Z3182 62) u64 64),(R (R Z7684 u64 64) u88 88),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4795 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1626,Z5789,Z1626,Z1626⟩,⟨(R u113 Z2519 113),Z7149,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3521,Z7837,Z3521,Z3521⟩⟩,⟨⟨Z1076,Z5215,Z1076,Z1076⟩,⟨Z1882,Z6314,Z1882,Z1882⟩,⟨(R u49 Z2694 49),(R (R Z7394 u16 16) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4272,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u26 (R Z1333 u10 10) 26),(R Z5448 u106 106),(R u26 (R Z1333 u10 10) 26),(R u26 (R Z1333 u10 10) 26)⟩,⟨Z2091,(R Z6794 u88 88),Z2091,Z2091⟩,⟨(R u113 Z2928 113),(R Z7570 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4592,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R u26 Z1520 26),Z5704,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨Z2329,(R Z6962 u70 70),Z2329,Z2329⟩,⟨Z3262,Z7719,Z3262,Z3262⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4843 u8 8) u106 106),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1673 u88 88),Z5819,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2552 113),(R Z7323 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3591⟩,⟨⟨Z1106,Z5261,Z1106,Z1106⟩,⟨Z1943,Z6410,Z1943,Z1943⟩,⟨Z2757,Z7421,Z2757,Z2757⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z4346 u106 106),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1404,Z5477,Z1404,Z1404⟩,⟨(R Z2178 u10 10),(R Z6847 u64 64),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨(R u107 Z3041 107),(R Z7629 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z4656,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1573,Z5728,Z1573,Z1573⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6988 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3351,Z7756,Z3351,Z3351⟩⟩,⟨⟨Z996,(R Z4863 u8 8),Z996,Z996⟩,⟨Z1769,Z5972,Z1769,Z1769⟩,⟨(R u113 Z2604 113),(R Z7349 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3658⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z5281,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R Z1994 u70 70),(R Z6478 u88 88),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2809 u23 23),Z7442,(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4016 u8 8),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1214,Z5318,Z1214,Z1214⟩,⟨Z2049,(R Z6597 u64 64),Z2049,Z2049⟩,⟨Z2852,Z7477,Z2852,Z2852⟩⟩,⟨⟨(R u87 Z342 87),Z4512,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u124 (R u76 Z1458 76) 124),(R Z5657 u106 106),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u107 Z2239 107),(R (R (R Z6920 u16 16) u70 70) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7659 u64 64) u88 88),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z811,(R (R Z4778 u8 8) u106 106),Z811,Z811⟩,⟨(R u87 Z1609 87),Z5764,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2507 113),(R (R Z7035 u64 64) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,(R Z7796 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R Z1037 u88 88),(R (R Z4893 u8 8) u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1857,(R Z6256 u16 16),Z1857,Z1857⟩,⟨(R u124 Z2668 124),(R Z7374 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4216,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1308 26),Z5381,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2079,(R (R Z6767 u16 16) u88 88),Z2079,Z2079⟩,⟨Z2878,Z7525,Z2878,Z2878⟩⟩,⟨⟨(R u43 Z531 43),Z4558,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1501,Z5680,Z1501,Z1501⟩,⟨(R u109 Z2315 109),(R Z6940 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),Z7693,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4804 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1646 u16 16),(R Z5796 u106 106),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2523 49),(R Z7296 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3545,(R Z7845 u64 64),Z3545,Z3545⟩⟩,⟨⟨Z1093,Z5221,Z1093,Z1093⟩,⟨(R Z1888 u108 108),Z6332,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u113 Z2713 113),Z7401,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4294,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1365,Z5454,Z1365,Z1365⟩,⟨Z2095,Z6812,Z2095,Z2095⟩,⟨Z2946,Z7578,Z2946,Z2946⟩⟩,⟨⟨Z618,Z4604,Z618,Z618⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5711 u106 106),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u45 Z2334 45),(R (R Z6971 u70 70) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3297 124),(R Z7729 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u87 Z967 87),(R Z4849 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z1677 u88 88),(R Z5827 u106 106),(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R u113 Z2556 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3614⟩,⟨⟨Z1110,Z5267,Z1110,Z1110⟩,⟨Z1962,Z6434,Z1962,Z1962⟩,⟨Z2776,(R Z7425 u88 88),Z2776,Z2776⟩,Z3829⟩⟩,⟨⟨⟨(R Z272 u14 14),Z4356,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1410,Z5483,Z1410,Z1410⟩,⟨(R u43 Z2214 43),(R Z6855 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3080 124),(R Z7639 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4690 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1579,Z5737,Z1579,Z1579⟩,⟨(R Z2457 u16 16),(R Z6995 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3359,(R Z7768 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z1001,(R Z4869 u8 8),Z1001,Z1001⟩,⟨(R (R Z1782 u66 66) u106 106),Z5992,(R (R Z1782 u66 66) u106 106),(R (R Z1782 u66 66) u106 106)⟩,⟨(R u113 Z2614 113),(R Z7354 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3675⟩,⟨⟨(R u87 Z1185 87),Z5287,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2009,Z6501,Z2009,Z2009⟩,⟨Z2815,Z7447,Z2815,Z2815⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4030 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1224 u8 8) u23 23),Z5322,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2054,(R Z6652 u64 64),Z2054,Z2054⟩,⟨(R Z2861 u64 64),Z7484,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z348,Z4520,Z348,Z348⟩,⟨Z1471,Z5663,Z1471,Z1471⟩,⟨(R u43 Z2244 43),(R (R Z6926 u16 16) u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3147 109),(R Z7669 u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),(R Z4784 u8 8),(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨(R u87 Z1613 87),Z5770,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2511 113),Z7078,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,Z7813,Z3496,Z3496⟩⟩,⟨⟨Z1042,Z5193,Z1042,Z1042⟩,⟨Z1862,Z6298,Z1862,Z1862⟩,⟨(R u124 Z2672 124),(R Z7384 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4232 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1314 26),(R Z5391 u106 106),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2083,(R Z6775 u16 16),Z2083,Z2083⟩,⟨(R Z2888 u88 88),Z7535,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4566 u106 106),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1509,Z5686,Z1509,Z1509⟩,⟨(R u109 Z2321 109),(R Z6944 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3239,Z7697,Z3239,Z3239⟩⟩,⟨⟨(R u26 Z894 26),(R Z4808 u8 8),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5802 u106 106),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R Z7301 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3551⟩,⟨⟨Z1098,Z5250,Z1098,Z1098⟩,⟨Z1913,Z6344,Z1913,Z1913⟩,⟨(R u113 Z2725 113),(R Z7410 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4312,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1388,Z5464,Z1388,Z1388⟩,⟨Z2099,(R Z6823 u88 88),Z2099,Z2099⟩,⟨(R (R (R Z2997 u90 90) u106 106) u126 126),Z7593,(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R (R Z2997 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4624,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u62 Z1534 62),Z5718,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6976 u70 70) u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 Z3309 124),Z7736,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z986,(R (R Z4853 u8 8) u106 106),Z986,Z986⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5842 u106 106),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,(R (R Z7339 u16 16) u88 88),Z2575,Z2575⟩,Z3619⟩,⟨⟨Z1114,(R Z5271 u106 106),Z1114,Z1114⟩,⟨Z1975,(R Z6448 u64 64),Z1975,Z1975⟩,⟨Z2783,(R Z7430 u88 88),Z2783,Z2783⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),Z4474,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u26 Z1414 26),Z5489,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2221 43),Z6870,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z3087 124),(R Z7644 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z772,Z4706,Z772,Z772⟩,⟨Z1588,Z5743,Z1588,Z1588⟩,⟨Z2481,(R Z7001 u70 70),Z2481,Z2481⟩,⟨Z3378,Z7774,Z3378,Z3378⟩⟩,⟨⟨Z1005,(R Z4875 u8 8),Z1005,Z1005⟩,⟨(R u107 Z1815 107),(R Z6042 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2647,(R Z7358 u16 16),Z2647,Z2647⟩,Z3686⟩,⟨⟨(R u87 Z1189 87),Z5293,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2021,Z6526,Z2021,Z2021⟩,⟨Z2827,(R Z7452 u64 64),Z2827,Z2827⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27595 ok27595)
