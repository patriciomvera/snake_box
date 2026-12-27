import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s30135 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (node (lf 417827) (lf 9371702677753190219800) (lf 417827) (lf 417827)) (node (lf 565315) (lf 136347495694408) (lf 565315) (lf 565315)) (node (lf 1648386740300070990) (lf 9003056020057410568204) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 92918464454791) (lf 13086818332) (lf 92918464454791) (lf 92918464454791)) (node (lf 10994736881380184383522) (lf 864791188308672540) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8781650092566125265038) (lf 114359947386960) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121032761) (lf 936856485370658884) (lf 8121032761) (lf 8121032761))) (node (node (lf 44531361898505) (lf 107214866546746) (lf 44531361898505) (lf 44531361898505)) (node (lf 1369129474381381648) (lf 1116979577060130846) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 14564368537) (lf 129756532932668) (lf 14564368537) (lf 14564368537)) (node (lf 3293453) (lf 1044928579018096682) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 9371657637358869921808) (lf 1253401) (lf 1253401)) (node (lf 138001528610987) (lf 1144008871808401452) (lf 138001528610987) (lf 138001528610987)) (node (lf 7315693605) (lf 639588116927201292) (lf 7315693605) (lf 7315693605)) (lf 3522875))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 837753100017549336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503843527) (lf 950340894362599432) (lf 15503843527) (lf 15503843527)) (node (lf 15906709713) (lf 936826793187835918) (lf 15906709713) (lf 15906709713))) (node (node (lf 9597722763) (lf 927848736225869854) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416811) (lf 105559559241756) (lf 59926672416811) (lf 59926672416811)) (node (lf 1745107) (lf 116009617195046) (lf 1745107) (lf 1745107)) (node (lf 2056379) (lf 801730896981262372) (lf 2056379) (lf 2056379))) (node (node (lf 88520417976457) (lf 1116998271643877440) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443138213) (lf 774711501327269928) (lf 16443138213) (lf 16443138213)) (node (lf 2056415) (lf 639585917098639368) (lf 2056415) (lf 2056415)) (node (lf 3522841) (lf 127550328602672) (lf 3522841) (lf 3522841))) (node (node (lf 972865490711134356) (lf 6863008529720864587792) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35738356244511) (lf 9150449851752004452406) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047274535) (lf 738667308461096972) (lf 7047274535) (lf 7047274535)) (lf 3424585))) (node (node (node (lf 10000375941) (lf 927848735286345744) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 9371900836136794882072) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 1004396184787566604) (lf 1663051) (lf 1663051)) (node (lf 16712114419) (lf 936830091722620948) (lf 16712114419) (lf 16712114419))) (node (node (lf 3020136461) (lf 1116999921246863400) (lf 3020136461) (lf 3020136461)) (node (lf 59927477723149) (lf 1144050653250650140) (lf 59927477723149) (lf 59927477723149)) (node (lf 974937) (lf 122606955495466) (lf 974937) (lf 974937)) (node (lf 8523800687) (lf 1044925280483246116) (lf 8523800687) (lf 8523800687))) (node (node (lf 7748434236364146507923) (lf 1144030864524427348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 9371810772940340330536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 747672308692598792) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 1062963868517138480) (lf 3326245) (lf 3326245))) (node (node (lf 33537051025429) (lf 954842291477479440) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953575583) (lf 7600923351756606799930) (lf 12953575583) (lf 12953575583)) (node (lf 13282196222757367775272) (lf 8560054939110678544396) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3359063))) (node (node (node (lf 13355786375) (lf 954870333587488792) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061833) (lf 864783491727163420) (lf 31339370061833) (lf 31339370061833)) (node (lf 12249124504285802430476) (lf 950350790772703252) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16712130803) (lf 104464342564912) (lf 16712130803) (lf 16712130803))) (node (node (lf 113809185431691) (lf 1116999921515298860) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040583335) (lf 819741998432305182) (lf 16040583335) (lf 16040583335)) (node (lf 2023623) (lf 1044951123972915250) (lf 2023623) (lf 2023623)) (node (lf 3219847) (lf 882796790993616934) (lf 3219847) (lf 3219847))) (node (node (lf 954846693886673028) (lf 684626314640162832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524816023577) (lf 9150404810258172526636) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 936823494652919816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244337) (lf 936856480001851452) (lf 3244337) (lf 3244337))) (node (node (lf 8191075032088930599054) (lf 927825091356753944) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356260913) (lf 1116998268757803072) (lf 35738356260913) (lf 35738356260913)) (node (lf 15906726059) (lf 855760899175546892) (lf 15906726059) (lf 15906726059)) (lf 3195235)))) (node (node (node (node (lf 155659) (lf 3228021) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 774702703623634968) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 9150539936938691559502) (lf 1663171) (lf 1663171)) (node (lf 17114718439) (lf 738668407435853838) (lf 17114718439) (lf 17114718439))) (node (node (lf 92919001325701) (lf 116561319460892) (lf 92919001325701) (lf 92919001325701)) (node (lf 12550774955) (lf 100062001020956) (lf 12550774955) (lf 12550774955)) (node (lf 6510223439) (lf 1004396186398179364) (lf 6510223439) (lf 6510223439)) (node (lf 1121531563521933528) (lf 747687701855387684) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 44533509398541) (lf 102265520914490) (lf 44533509398541) (lf 44533509398541)) (node (lf 11289920815357227327522) (lf 9150512888952648220702) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 761883) (lf 1071972722542493758) (lf 761883) (lf 761883)) (node (lf 3326223) (lf 882798990016872490) (lf 3326223) (lf 3326223))) (node (node (lf 31337759285257) (lf 756683907067609104) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998013082) (lf 954857685445673004) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906709733) (lf 666609713886167052) (lf 15906709733) (lf 15906709733)) (lf 3277117))) (node (node (node (lf 872488965) (lf 3342721) (lf 872488965) (lf 872488965)) (node (lf 10847144904496058220550) (lf 7600923333064909127704) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259987013) (lf 950352988990685192) (lf 57729259987013) (lf 57729259987013)) (node (lf 15839592656) (lf 7674728318260832927758) (lf 15839592656) (lf 15839592656))) (node (node (lf 11476787339) (lf 1116999920575774750) (lf 11476787339) (lf 11476787339)) (node (lf 33538124898317) (lf 116553870278684) (lf 33538124898317) (lf 33538124898317)) (node (lf 1744981) (lf 122606687060006) (lf 1744981) (lf 1744981)) (node (lf 16846315707) (lf 936838887815643172) (lf 16846315707) (lf 16846315707))) (node (node (lf 720655664502898824) (lf 113262784528456) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16376021156) (lf 7084369471799921393704) (lf 16376021156) (lf 16376021156)) (node (lf 2056395) (lf 7674512142180183867400) (lf 2056395) (lf 2056395)) (node (lf 3522845) (lf 107756703416368) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 9150404794865009737744) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 1144014369366540342) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040927463) (lf 7674584201973245181964) (lf 16040927463) (lf 16040927463)) (lf 3440973))) (node (node (node (lf 13221666949) (lf 107212048171024) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061863) (lf 756691601501437980) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053955576127045770) (lf 116007872462860) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712114405) (lf 90170691354660) (lf 16712114405) (lf 16712114405))) (node (node (lf 774698310208405636) (lf 878301994438541356) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 756691603649003550) (lf 130303739076749) (lf 130303739076749)) (node (lf 581655) (lf 1062965521945559082) (lf 581655) (lf 581655)) (node (lf 1148555360443678942) (lf 8707745998485074772004) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15944596496389) (lf 136347495694403) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107989974220161190) (lf 1144006672785145896) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827023) (lf 765686706665242632) (lf 1827023) (lf 1827023)) (node (lf 3260711) (lf 936846584397103154) (lf 3260711) (lf 3260711))) (node (node (lf 10478164998020038606868) (lf 7822347307946563190800) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105015911309471) (lf 9371810782835944980538) (lf 105015911309471) (lf 105015911309471)) (node (lf 136904835915945) (lf 801717702841729036) (lf 136904835915945) (lf 136904835915945)) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 1144021517937393688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 89464347826477860678565896) (lf 1116985074618007580) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 61028197556295) (lf 116008409301012) (lf 61028197556295) (lf 61028197556295)) (node (lf 17114783987) (lf 129753110380592) (lf 17114783987) (lf 17114783987))) (node (node (lf 113810124972175) (lf 878307492667850806) (lf 113810124972175) (lf 113810124972175)) (node (lf 130854635782310) (lf 9371765731446508404766) (lf 130854635782310) (lf 130854635782310)) (node (lf 1777753) (lf 14965768248) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 1098969576328626214) (lf 3285391) (lf 3285391))) (node (node (lf 1677910023) (lf 774698303697944592) (lf 1677910023) (lf 1677910023)) (node (lf 11511308769138242289688) (lf 9150422824656682041388) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1990887) (lf 936823494652952584) (lf 1990887) (lf 1990887)) (node (lf 3195187) (lf 1098986069003108412) (lf 3195187) (lf 3195187))) (node (node (lf 8191210140077751713934) (lf 1143997876691763224) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592305) (lf 9150512907644345892928) (lf 4362592305) (lf 4362592305)) (node (lf 9224444023324234301610) (lf 1098955282677432332) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 9371720692151699734552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125358554259650) (lf 9372062995410194464846) (lf 125358554259650) (lf 125358554259650)) (node (lf 2089199) (lf 765690005200125966) (lf 2089199) (lf 2089199))) (node (node (lf 756683911430455428) (lf 139651063988252) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167038635) (lf 102259413696540) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412305) (lf 122606552842276) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905708339416) (lf 765702100364902436) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10035389090457605750792) (lf 1144016570873266234) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12282388627) (lf 1116979577060327454) (lf 12282388627) (lf 12282388627)) (node (lf 614427) (lf 1098994321514725456) (lf 614427) (lf 614427)) (node (lf 3178773) (lf 1071950177185005610) (lf 3178773) (lf 3178773))) (node (node (lf 10330573028832560988168) (lf 9371702673355143708688) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738222026781) (lf 1144008871808598060) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443613413) (lf 765699906978791436) (lf 16443613413) (lf 16443613413)) (lf 3440961))) (node (node (node (lf 1409392645) (lf 878288798419763216) (lf 1409392645) (lf 1409392645)) (node (lf 15503532199) (lf 9371810764144247308312) (lf 15503532199) (lf 15503532199)) (node (lf 44535120437257) (lf 116007604027400) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443662515) (lf 1098966279941685268) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 878296496611885096) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 954876376337989660) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632852) (lf 1062965521677123622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 137455329968348) (lf 1098968476816900132) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 936836693155233928) (lf 139651063988296) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16375906452) (lf 9150404808059149271080) (lf 16375906452) (lf 16375906452)) (node (lf 1810525) (lf 936836692550746120) (lf 1810525) (lf 1810525)) (node (lf 3473695) (lf 130849266171952) (lf 3473695) (lf 3473695))) (node (node (lf 2080595979) (lf 837748701971038224) (lf 2080595979) (lf 2080595979)) (node (lf 69823216672799) (lf 9371873831031705026614) (lf 69823216672799) (lf 69823216672799)) (node (lf 16040911015) (lf 747674507178983436) (lf 16040911015) (lf 16040911015)) (lf 3440975))) (node (node (node (lf 2617319431) (lf 878288798956634136) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 86866250678300) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436383245) (lf 122606285078542) (lf 5436383245) (lf 5436383245)) (node (lf 16712114389) (lf 1044925284241702948) (lf 16712114389) (lf 16712114389))) (node (node (lf 94567463469188) (lf 878307491996762156) (lf 94567463469188) (lf 94567463469188)) (node (lf 129753983254668) (lf 6715389548831227346974) (lf 129753983254668) (lf 129753983254668)) (node (lf 1827033) (lf 14160429104) (lf 1827033) (lf 1827033)) (node (lf 9408965512754617893054) (lf 801731996492890150) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10182981044251920580612) (lf 139646433230915) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558569) (lf 1116985074618466344) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 74770817613832) (lf 843877) (lf 843877)) (node (lf 3162411) (lf 127550328635448) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 1116971880478933008) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 9150539925943575281722) (lf 140200551866527) (lf 140200551866527)) (node (lf 16712016041) (lf 882782497342357516) (lf 16712016041) (lf 16712016041)) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 94568939094044) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447385737) (lf 864785690750451740) (lf 128104447385737) (lf 128104447385737)) (node (lf 100948774286038799349235726) (lf 950373880517230612) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577781943) (lf 114359947362360) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671480967) (lf 100066497658934) (lf 10671480967) (lf 10671480967)) (node (lf 35737416605737) (lf 837756398552432670) (lf 35737416605737) (lf 35737416605737)) (node (lf 5973385241) (lf 127557509644344) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 93462515286058) (lf 3350935) (lf 3350935))) (node (node (lf 10671562903) (lf 79169669267472) (lf 10671562903) (lf 10671562903)) (node (lf 33539064487979) (lf 7822284272944942678060) (lf 33539064487979) (lf 33539064487979)) (node (lf 1597603) (lf 7674701293364533772296) (lf 1597603) (lf 1597603)) (node (lf 3424567) (lf 1062977062656868412) (lf 3424567) (lf 3424567))) (node (node (lf 106113677861009) (lf 9371657641756916432920) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362543153) (lf 9371900858127027437632) (lf 4362543153) (lf 4362543153)) (node (lf 15906726061) (lf 1044912086343712780) (lf 15906726061) (lf 15906726061)) (lf 3342697)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 11342749829) (lf 9371765728147973521432) (lf 11342749829) (lf 11342749829)) (node (lf 1630279) (lf 1144050653250650208) (lf 1630279) (lf 1630279)) (node (lf 17114718415) (lf 78069352562702) (lf 17114718415) (lf 17114718415))) (node (node (lf 1138699) (lf 878301993499017246) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 1144016568389681180) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 1044951123033391140) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523833403) (lf 7674611236765148987428) (lf 8523833403) (lf 8523833403))) (node (node (lf 114908697059469) (lf 927848738507571264) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308920467) (lf 6862963506918730334248) (lf 16308920467) (lf 16308920467)) (node (lf 1810643) (lf 630578717843881992) (lf 1810643) (lf 1810643)) (node (lf 3293461) (lf 97860561813552) (lf 3293461) (lf 3293461))) (node (node (lf 119307817394325) (lf 7822194185559232315408) (lf 119307817394325) (lf 119307817394325)) (node (lf 1423172670715281452) (lf 9150422830154240180278) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 16443547813) (lf 882793497290637324) (lf 16443547813) (lf 16443547813)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 878304191582781456) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 927825092565123096) (lf 15503646887) (lf 15503646887)) (node (lf 99135164195684672269221896) (lf 1071972718918615048) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528306159701) (lf 747678906030800916) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 24740957921293) (lf 107213658587176) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416781) (lf 1117009263874179100) (lf 59926672416781) (lf 59926672416781)) (node (lf 9002984002601856041108) (lf 122606955397162) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 137455329968348) (lf 1062939679261130788) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 3422724115) (lf 1144027568137027662) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930791) (lf 7600923341861002149928) (lf 34638441930791) (lf 34638441930791)) (node (lf 761941) (lf 738665109706276872) (lf 761941) (lf 761941)) (node (lf 3195173) (lf 936856480001851440) (lf 3195173) (lf 3195173))) (node (node (lf 12550660251) (lf 7822284257551779889168) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117051) (lf 1116992771199860790) (lf 140200686117051) (lf 140200686117051)) (node (lf 1908841) (lf 765688906225369100) (lf 1908841) (lf 1908841)) (lf 3391829))) (node (node (node (lf 4765048839) (lf 878304192119652376) (lf 4765048839) (lf 4765048839)) (node (lf 57727649128485) (lf 1144001175226662940) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124504285802479684) (lf 116008006647822) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 2023543) (lf 93469226172458) (lf 2023543) (lf 2023543))) (node (node (lf 43432789794823) (lf 954870334929666092) (lf 43432789794823) (lf 43432789794823)) (node (lf 12819193999) (lf 774706003769131038) (lf 12819193999) (lf 12819193999)) (node (lf 1728711) (lf 116010422566962) (lf 1728711) (lf 1728711)) (node (lf 8120967233) (lf 801731997163995174) (lf 8120967233) (lf 8120967233))) (node (node (lf 14295408787) (lf 684626310076760080) (lf 14295408787) (lf 14295408787)) (node (lf 66524279136297) (lf 7084369473998944649260) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 1062924286098276360) (lf 876647) (lf 876647)) (node (lf 3309867) (lf 882809985133166652) (lf 3309867) (lf 3309867))) (node (node (lf 10551960982613777367054) (lf 756688302966538264) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 9372062984415078187066) (lf 17114325151) (lf 17114325151)) (node (lf 7315742763) (lf 1071933684510490636) (lf 7315742763) (lf 7315742763)) (lf 3473761))) (node (node (node (lf 79790579942186610048679940) (lf 107214866432028) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127554691580040) (lf 94564442800156) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405666967695) (lf 1098994317488193556) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528440295481) (lf 114359947362364) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9346855575561) (lf 1144014371850010678) (lf 9346855575561) (lf 9346855575561)) (node (lf 11215908654132547092496) (lf 7822284265248361283614) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8120901705) (lf 116011227922492) (lf 8120901705) (lf 8120901705)) (node (lf 3293449) (lf 1062942977795948586) (lf 3293449) (lf 3293449))) (node (node (lf 10671546503) (lf 1143993478645252112) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550600218) (lf 927836086473392172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 8781587002582412951560) (lf 7047258181) (lf 7047258181)) (lf 3309881)) (node (node (lf 105563922038928) (lf 7084306412609045069848) (lf 105563922038928) (lf 105563922038928)) (node (lf 12953567392) (lf 1144027563506122824) (lf 12953567392) (lf 12953567392)) (node (lf 1957999) (lf 7674701295563557027852) (lf 1957999) (lf 1957999)) (lf 3309933))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 1351843) (lf 6715389545532692463640) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 139646433230920) (lf 581699) (lf 581699)) (node (lf 17114718443) (lf 87970460172302) (lf 17114718443) (lf 17114718443))) (node (node (lf 92919001325703) (lf 113254932439068) (lf 92919001325703) (lf 92919001325703)) (node (lf 10994736873683535806474) (lf 100060390408220) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092016033906830) (lf 130856044986478) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8120901689) (lf 1044949473497514064) (lf 8120901689) (lf 8120901689))) (node (node (lf 44533509398543) (lf 927848738104918074) (lf 44533509398543) (lf 44533509398543)) (node (lf 11215908654132547092496) (lf 1144001175227007006) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 16711884953) (lf 130856044576828) (lf 16711884953) (lf 16711884953)) (node (lf 3162383) (lf 1062942977796014122) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 6346436645261274316816) (lf 13745439023113) (lf 13745439023113)) (node (lf 855786745484361882) (lf 7822347323339725979692) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852564549) (lf 7674485122781442850828) (lf 7852564549) (lf 7852564549)) (lf 3178813))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 9150422813661565763608) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 116009215262728) (lf 13893165191) (lf 13893165191)) (node (lf 15973843176) (lf 1044913185855340558) (lf 15973843176) (lf 15973843176))) (node (node (lf 10403029131) (lf 954870333990141982) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898341) (lf 1116998268757737500) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728707) (lf 950357389050527782) (lf 1728707) (lf 1728707)) (node (lf 17114816755) (lf 90163711967268) (lf 17114816755) (lf 17114816755))) (node (node (lf 114908697043081) (lf 1116999922857476160) (lf 114908697043081) (lf 114908697043081)) (node (lf 16443138197) (lf 9150359772062875484200) (lf 16443138197) (lf 16443138197)) (node (lf 1728715) (lf 639585917635510280) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 129749620293680) (lf 3375389) (lf 3375389))) (node (node (lf 972861642219094152) (lf 7084369458605781860368) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823350956091) (lf 954863182198407222) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449927751) (lf 738667308729532428) (lf 7449927751) (lf 7449927751)) (lf 3457353))) (node (node (node (lf 11074117765) (lf 954852740864573456) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174565) (lf 1116976278525444120) (lf 31338833174565) (lf 31338833174565)) (node (lf 647243) (lf 116007872364556) (lf 647243) (lf 647243)) (node (lf 16712114419) (lf 81367887446036) (lf 16712114419) (lf 16712114419))) (node (node (lf 80999653353768227677749252) (lf 1144006675268616232) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 6346436652957855711262) (lf 95119232770189) (lf 95119232770189)) (node (lf 729111) (lf 950363986388828202) (lf 729111) (lf 729111)) (node (lf 8523735103) (lf 1062939679261163556) (lf 8523735103) (lf 8523735103))) (node (node (lf 1220629) (lf 1144030866671910996) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 927833887450136616) (lf 105015642841255) (lf 105015642841255)) (node (lf 778319) (lf 747672308961034248) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 1071971067906097200) (lf 3162407) (lf 3162407))) (node (node (lf 33537050976269) (lf 79171280240656) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114341567) (lf 7822284280641524072506) (lf 17114341567) (lf 17114341567)) (node (lf 13282196222757233557544) (lf 8707628891700623392780) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3408215))) (node (node (node (lf 11208351879) (lf 89620398997528) (lf 11208351879) (lf 11208351879)) (node (lf 57728186064937) (lf 92363808899100) (lf 57728186064937) (lf 57728186064937)) (node (lf 1695823) (lf 950352989795991572) (lf 1695823) (lf 1695823)) (node (lf 17114800375) (lf 107762877497392) (lf 17114800375) (lf 17114800375))) (node (node (lf 87420906365063) (lf 1144008874291871788) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040386703) (lf 7822239229252087496734) (lf 16040386703) (lf 16040386703)) (node (lf 1630359) (lf 1062965522482430002) (lf 1630359) (lf 1630359)) (node (lf 3227907) (lf 1044926379994873894) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 9371630615761105649680) (lf 1237015) (lf 1237015)) (node (lf 66524279021593) (lf 9371765739143089799212) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892581) (lf 1044909887320424456) (lf 1892581) (lf 1892581)) (node (lf 3309873) (lf 1044942872669356092) (lf 3309873) (lf 3309873))) (node (node (lf 8191210140627843104918) (lf 954846689523630104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592317) (lf 1144019866924679232) (lf 4362592317) (lf 4362592317)) (node (lf 16040943787) (lf 1044912086343680012) (lf 16040943787) (lf 16040943787)) (lf 3228003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9371900865823608832078) (lf 1613893) (lf 1613893)) (node (lf 16040911055) (lf 738668408241160206) (lf 16040911055) (lf 16040911055))) (node (node (lf 92919001391241) (lf 13087014940) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611234443) (lf 1116992771199516700) (lf 11611234443) (lf 11611234443)) (node (lf 5436465169) (lf 122606552743972) (lf 5436465169) (lf 5436465169)) (node (lf 136905708437736) (lf 747687702123823140) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 44533509398537) (lf 107214866743354) (lf 44533509398537) (lf 44533509398537)) (node (lf 11289920813158002606098) (lf 954849988864278558) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 680011) (lf 1098994320306765886) (lf 680011) (lf 680011)) (node (lf 3375377) (lf 936842186350624810) (lf 3375377) (lf 3375377))) (node (node (lf 10330428896601853558792) (lf 7822176171160722800656) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126002723126591642) (lf 9150539918246993887276) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16443580645) (lf 666609714691473420) (lf 16443580645) (lf 16443580645)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 878285499884830736) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 7822284261949826400280) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 116007603929096) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990771) (lf 87970862825492) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 1144003926154002462) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723179) (lf 6443040796) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135043605) (lf 950363986120392742) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 1044925280483147812) (lf 16846250171) (lf 16846250171))) (node (node (lf 7674566190327676371080) (lf 116561319460936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16376021140) (lf 819747495990444072) (lf 16376021140) (lf 16376021140)) (node (lf 1663131) (lf 87970057420808) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 114354578489392) (lf 3359007) (lf 3359007))) (node (node (lf 2080612379) (lf 9371765723749927010320) (lf 2080612379) (lf 2080612379)) (node (lf 34638576148511) (lf 7822347328837284118582) (lf 34638576148511) (lf 34638576148511)) (node (lf 16577798375) (lf 8560027917512914272268) (lf 16577798375) (lf 16577798375)) (lf 3457357))) (node (node (node (lf 13221798021) (lf 1116999919636250640) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 774706000279355420) (lf 26940786663433) (lf 26940786663433)) (node (lf 5033730061) (lf 76972189777932) (lf 5033730061) (lf 5033730061)) (node (lf 16712114389) (lf 90170691387428) (lf 16712114389) (lf 16712114389))) (node (node (lf 79174300680324) (lf 864785690750451747) (lf 79174300680324) (lf 79174300680324)) (node (lf 95119165653132) (lf 756691605259616286) (lf 95119165653132) (lf 95119165653132)) (node (lf 974871) (lf 1071972721200316458) (lf 974871) (lf 974871)) (node (lf 1148555360443547838) (lf 8707800041680603316260) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 46731190542357) (lf 136352529055840) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161174) (lf 927833888658145320) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2089183) (lf 765686707470549000) (lf 2089183) (lf 2089183)) (node (lf 3309863) (lf 1062947375842558002) (lf 3309863) (lf 3309863))) (node (node (lf 10478164998020038606860) (lf 954842292282884112) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140200551866551) (lf 102261024423994) (lf 140200551866551) (lf 140200551866551)) (node (lf 16712016101) (lf 76969572433932) (lf 16712016101) (lf 16712016101)) (lf 3391835))) (node (node (node (lf 1122313) (lf 107212987154460) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 1144006672784883740) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556239) (lf 116008409333780) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577880247) (lf 130852622024752) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 107214598111286) (lf 13892722831) (lf 13892722831)) (node (lf 130853293572238) (lf 7084387480700872769566) (lf 130853293572238) (lf 130853293572238)) (node (lf 6510288981) (lf 116011227922488) (lf 6510288981) (lf 6510288981)) (node (lf 3293443) (lf 7674728331454972461094) (lf 3293443) (lf 3293443))) (node (node (lf 3691192343) (lf 819734300642738192) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 9371783753541599313964) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 1044909887320457224) (lf 1892547) (lf 1892547)) (node (lf 3227955) (lf 1044949469739221052) (lf 3227955) (lf 3227955))) (node (node (lf 88521357598865) (lf 6346391613663047041048) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738222010417) (lf 9371873836529263165504) (lf 35738222010417) (lf 35738222010417)) (node (lf 1941613) (lf 855760899175579660) (lf 1941613) (lf 1941613)) (lf 3228009)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 10773348921001831055364) (lf 819738699897421848) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 116561454579844) (lf 1117009263874277460) (lf 116561454579844) (lf 116561454579844)) (node (lf 1958095) (lf 765690006005432334) (lf 1958095) (lf 1958095))) (node (node (lf 756688309476966532) (lf 774708756708950046) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12550758539) (lf 927843783054671900) (lf 12550758539) (lf 12550758539)) (node (lf 6510223433) (lf 950363985986175012) (lf 6510223433) (lf 6510223433)) (node (lf 136905574121688) (lf 765702100633337892) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10035389090457605734408) (lf 1144021520219095098) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308953267) (lf 1144001175227203614) (lf 16308953267) (lf 16308953267)) (node (lf 1007643) (lf 5239505895649074839560) (lf 1007643) (lf 1007643)) (node (lf 3195157) (lf 1098971775351881770) (lf 3195157) (lf 3195157))) (node (node (lf 10330573028832560971784) (lf 6715389541134645952528) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 33539064438813) (lf 9372062976718496792620) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906676933) (lf 87970325856268) (lf 15906676933) (lf 15906676933)) (lf 3473729))) (node (node (node (lf 2483134469) (lf 774708755769425936) (lf 2483134469) (lf 2483134469)) (node (lf 100616656707719) (lf 954846689523990552) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 950363984107126792) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577880243) (lf 6272631656766815633428) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957195) (lf 878301994170105896) (lf 1140957195) (lf 1140957195)) (node (lf 59926672416805) (lf 113256140750876) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002018649834406084) (lf 1071972720931880998) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16779215084) (lf 90163980468260) (lf 16779215084) (lf 16779215084))) (node (node (lf 936836693155217544) (lf 954876383787122766) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1499191) (lf 837761896110571560) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 6125057697579801018376) (lf 6510321749) (lf 6510321749)) (node (lf 3490079) (lf 134148203708464) (lf 3490079) (lf 3490079))) (node (node (lf 3959676955) (lf 9150422809263519252496) (lf 3959676955) (lf 3959676955)) (node (lf 106115691405495) (lf 954863183003811894) (lf 106115691405495) (lf 106115691405495)) (node (lf 16577781927) (lf 747674507984289804) (lf 16577781927) (lf 16577781927)) (lf 3457359))) (node (node (node (lf 2617368583) (lf 774708756306296856) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 954849988058529820) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315529741) (lf 950349690858405902) (lf 7315529741) (lf 7315529741)) (node (lf 16443547861) (lf 1062939682751217700) (lf 16443547861) (lf 16443547861))) (node (node (lf 94567664820356) (lf 94568939323436) (lf 94567664820356) (lf 94567664820356)) (node (lf 12819194023) (lf 7084324430306089467934) (lf 12819194023) (lf 12819194023)) (node (lf 1777863) (lf 14965735472) (lf 1777863) (lf 1777863)) (node (lf 8523817057) (lf 91263223595046) (lf 8523817057) (lf 8523817057))) (node (node (lf 10182981046451145187332) (lf 139651063988320) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35737953558553) (lf 1144006672785342504) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 882780298319101960) (lf 876645) (lf 876645)) (node (lf 3195179) (lf 129749620326456) (lf 3195179) (lf 3195179))) (node (node (lf 10551960965571011592206) (lf 1143993478645809168) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 9371900854828492554298) (lf 12819292319) (lf 12819292319)) (node (lf 1117020816129425576) (lf 936825693676109836) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3375457))) (node (node (node (lf 40133852274697) (lf 107213926793244) (lf 40133852274697) (lf 40133852274697)) (node (lf 92919873962120) (lf 94562832187420) (lf 92919873962120) (lf 92919873962120)) (node (lf 100949364644900102929465358) (lf 1044951121959649300) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9372063017957968363702) (lf 127554087092280) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 13892837519) (lf 107214598307894) (lf 13892837519) (lf 13892837519)) (node (lf 26941055115281) (lf 9150422816960100646942) (lf 26941055115281) (lf 26941055115281)) (node (lf 6510288969) (lf 129756532932664) (lf 6510288969) (lf 6510288969)) (node (lf 3547567) (lf 882798990016774186) (lf 3547567) (lf 3547567))) (node (node (lf 10268893319) (lf 954842291477118992) (lf 10268893319) (lf 10268893319)) (node (lf 34638576115755) (lf 864785692898099244) (lf 34638576115755) (lf 34638576115755)) (node (lf 8929278100447367282850) (lf 7674728314962298044424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178809) (lf 1099005860212703292) (lf 3178809) (lf 3178809))) (node (node (lf 88521290481808) (lf 6346436649659320827928) (lf 88521290481808) (lf 88521290481808)) (node (lf 11806208975238779568176) (lf 1116998268757999680) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1941733) (lf 1062926485121630220) (lf 1941733) (lf 1941733)) (lf 3178861)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 15369314469) (lf 7084387477402337886232) (lf 15369314469) (lf 15369314469)) (node (lf 5302198343) (lf 950336496316022792) (lf 5302198343) (lf 5302198343)) (node (lf 16040960233) (lf 855761998687174670) (lf 16040960233) (lf 16040960233))) (node (node (lf 1006739467) (lf 878304192522305566) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 105557948629020) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448465) (lf 1062965521542905892) (lf 14027448465) (lf 14027448465)) (node (lf 2089211) (lf 8560054952304818077732) (lf 2089211) (lf 2089211))) (node (node (lf 88520417992841) (lf 954870336271843392) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213631667) (lf 7084324435803647606824) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810635) (lf 630578718380752904) (lf 1810635) (lf 1810635)) (node (lf 3375385) (lf 4026990640) (lf 3375385) (lf 3375385))) (node (node (lf 119307817394313) (lf 774698307187736592) (lf 119307817394313) (lf 119307817394313)) (node (lf 1423172670715166748) (lf 9371783759039157452854) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 15369543845) (lf 936836692819181580) (lf 15369543845) (lf 15369543845)) (lf 3342663))) (node (node (node (lf 9463472261) (lf 864780748316999696) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298439) (lf 9371873814539030609944) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527523827993837576) (lf 950349690724188172) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1675405039932162148) (lf 765693303735009300) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1946296333) (lf 92369916264488) (lf 1946296333) (lf 1946296333)) (node (lf 33538124849165) (lf 1144030862041055260) (lf 33538124849165) (lf 33538124849165)) (node (lf 9003002017000365523092) (lf 950357389318963242) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16376496348) (lf 855774093315112996) (lf 16376496348) (lf 16376496348))) (node (node (lf 3422773267) (lf 116559172075604) (lf 3422773267) (lf 3422773267)) (node (lf 65424767508519) (lf 7822284270745919422504) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820701) (lf 8560027915313891016712) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 1044942872669356080) (lf 3227941) (lf 3227941))) (node (node (lf 12550627475) (lf 864770299735310352) (lf 12550627475) (lf 12550627475)) (node (lf 12953575607) (lf 1144014369366736950) (lf 12953575607) (lf 12953575607)) (node (lf 66527500509225) (lf 765688906493804556) (lf 66527500509225) (lf 66527500509225)) (lf 3424597))) (node (node (node (lf 9597689991) (lf 864780748853870616) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 774711497837576220) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249052440094292082700) (lf 116008006680590) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8523817079) (lf 93469226270762) (lf 8523817079) (lf 8523817079))) (node (node (lf 9961593089371192508422) (lf 94568939520044) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040583339) (lf 9150359766565317345310) (lf 16040583339) (lf 16040583339)) (node (lf 2023635) (lf 116010422599730) (lf 2023635) (lf 2023635)) (node (lf 211114286383168) (lf 91263492096038) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 10268876933) (lf 6346364587667236257808) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136281) (lf 819749695013699628) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 801715504489578504) (lf 942183) (lf 942183)) (node (lf 3326251) (lf 936853181466918972) (lf 3326251) (lf 3326251))) (node (node (lf 88521357582479) (lf 774702701744455704) (lf 88521357582479) (lf 88521357582479)) (node (lf 9371810785588751548574) (lf 927847081589669952) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7449960523) (lf 1098955282677366796) (lf 7449960523) (lf 7449960523)) (lf 3490145))) (node (node (node (lf 79791760605864921497911300) (lf 105564055535644) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127554691563656) (lf 1116987273641295900) (lf 127554691563656) (lf 127554691563656)) (node (lf 8781650092566125297862) (lf 116009886548010) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121131113) (lf 127554087092284) (lf 8121131113) (lf 8121131113))) (node (node (lf 26939175854093) (lf 1144021519950659638) (lf 26939175854093) (lf 26939175854093)) (node (lf 1369129474381414440) (lf 9150449838557864919070) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5973286937) (lf 116011630624828) (lf 5973286937) (lf 5973286937)) (node (lf 3178765) (lf 1071950177184907306) (lf 3178765) (lf 3178765))) (node (node (lf 12282224791) (lf 7084261372214724771856) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276715) (lf 954857684640268332) (lf 105015911276715) (lf 105015911276715)) (node (lf 7047258149) (lf 9002947931467330224136) (lf 7047258149) (lf 7047258149)) (lf 3326265)) (node (node (lf 303139) (lf 7822176175558769311768) (lf 303139) (lf 303139)) (node (lf 12953567392) (lf 116554675683400) (lf 12953567392) (lf 12953567392)) (node (lf 1648386740300103782) (lf 7674728317161321299980) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3342701))))) (node (node (node (node (node (lf 90119) (lf 3178869) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 6862963498122637312024) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 1144050653250650184) (lf 1614019) (lf 1614019)) (node (lf 16040943823) (lf 936836692953399310) (lf 16040943823) (lf 16040943823))) (node (node (lf 84122371432581) (lf 113262784528412) (lf 84122371432581) (lf 84122371432581)) (node (lf 90068884532266470469812234) (lf 927841584031383580) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1712209) (lf 950350791846445092) (lf 1712209) (lf 1712209)) (node (lf 113643491687329514818043960) (lf 6272640672762163413028) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 26939175837705) (lf 954865386523361338) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 7822347315643144585246) (lf 1466419) (lf 1466419)) (node (lf 136354006204568) (lf 134154579509308) (lf 136354006204568) (lf 136354006204568)) (node (lf 3244303) (lf 1098971775351849002) (lf 3244303) (lf 3244303))) (node (node (lf 31337759301653) (lf 6715371526736136437776) (lf 31337759301653) (lf 31337759301653)) (node (lf 1126004372998078634) (lf 927836087681400876) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564517) (lf 720657313635139596) (lf 7852564517) (lf 7852564517)) (lf 3195197))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846928731713944436742) (lf 9371783742546483036184) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1035941177349128326) (lf 950349690455752712) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15973843152) (lf 1062927584633257998) (lf 15973843152) (lf 15973843152))) (node (node (lf 11476770955) (lf 89620801650718) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 1144019866924613660) (lf 24741897609229) (lf 24741897609229)) (node (lf 1990867) (lf 116009617260582) (lf 1990867) (lf 1990867)) (node (lf 17114816747) (lf 90163980402724) (lf 17114816747) (lf 17114816747))) (node (node (lf 114909770817677) (lf 1144019869408149568) (lf 114909770817677) (lf 114909770817677)) (node (lf 16443023509) (lf 9371720700947792756776) (lf 16443023509) (lf 16443023509)) (node (lf 2056403) (lf 639585917903945736) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 134148203675696) (lf 3391773) (lf 3391773))) (node (node (lf 972865490711134344) (lf 819734301850910736) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738356211743) (lf 100062001168438) (lf 35738356211743) (lf 35738356211743)) (node (lf 7449927719) (lf 7010501415318493364236) (lf 7449927719) (lf 7449927719)) (lf 3375437))) (node (node (node (lf 13221601413) (lf 954870333050617872) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 1143997876692320280) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772278987) (lf 122604942131212) (lf 15772278987) (lf 15772278987)) (node (lf 16443662549) (lf 936830091722686484) (lf 16443662549) (lf 16443662549))) (node (node (lf 95117487743115) (lf 1144021519011135528) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 6715371534432717832222) (lf 130303739125925) (lf 130303739125925)) (node (lf 680007) (lf 950367284923760682) (lf 680007) (lf 680007)) (node (lf 69827243663423) (lf 1071946878650122276) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 15944596496403) (lf 136347495694371) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802505322675) (lf 954855485617012776) (lf 135802505322675) (lf 135802505322675)) (node (lf 1040479) (lf 7674593206973476683784) (lf 1040479) (lf 1040479)) (node (lf 3211559) (lf 1098992666072973360) (lf 3211559) (lf 3211559))) (node (node (lf 10478020865789331144716) (lf 1116971880478736400) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 140200686117023) (lf 864793389479493690) (lf 140200686117023) (lf 140200686117023)) (node (lf 16712016103) (lf 8781415867995595816972) (lf 16712016103) (lf 16712016103)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 107212585041944) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 954855485616750620) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523139655) (lf 116008409235476) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130791) (lf 114359947362352) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956871) (lf 1144021519279570988) (lf 9731956871) (lf 9731956871)) (node (lf 16040583311) (lf 819742000042917918) (lf 16040583311) (lf 16040583311)) (node (lf 2023575) (lf 1071972721737187378) (lf 2023575) (lf 2023575)) (node (lf 3252619) (lf 1062940778772791334) (lf 3252619) (lf 3252619))) (node (node (lf 1677910035) (lf 711647907975233552) (lf 1677910035) (lf 1677910035)) (node (lf 11511056563710617518104) (lf 7084387488397454164012) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1876163) (lf 855758700152324104) (lf 1876163) (lf 1876163)) (node (lf 3326257) (lf 1062957271447273532) (lf 3326257) (lf 3326257))) (node (node (lf 8191210140627843104910) (lf 83569326391320) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356228145) (lf 7822347334334842257472) (lf 35738356228145) (lf 35738356228145)) (node (lf 16846250155) (lf 1062926485121597452) (lf 16846250155) (lf 16846250155)) (lf 3342691)))) (node (node (node (node (lf 1106053) (lf 3342709) (lf 1106053) (lf 1106053)) (node (lf 10773096719422698307588) (lf 774702705234247704) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5704851525) (lf 1117005965339394126) (lf 5704851525) (lf 5704851525)) (node (lf 1958119) (lf 747675607495917582) (lf 1958119) (lf 1958119))) (node (node (lf 6198790635083801870468) (lf 136350381572124) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772000427) (lf 1144014369366392860) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412361) (lf 116009483042852) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905708437720) (lf 8560036937906308562980) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10035389073414974177288) (lf 1116994973108994106) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11289920815357025861650) (lf 9150539910550412492830) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 679963) (lf 1044951125986181200) (lf 679963) (lf 679963)) (node (lf 3408145) (lf 1044928579018129450) (lf 3408145) (lf 3408145))) (node (node (lf 10330573011789929414664) (lf 756683908678221840) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227823600260169882) (lf 9371900847131911159852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 7010429357724455305228) (lf 15638241477) (lf 15638241477)) (lf 3375425))) (node (node (node (lf 2483101701) (lf 89619861569552) (lf 2483101701) (lf 2483101701)) (node (lf 12282306727) (lf 864774697781821464) (lf 12282306727) (lf 12282306727)) (node (lf 57729259986953) (lf 950357387037261832) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852679219) (lf 855771900063236116) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 1144021518340046878) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964941) (lf 136347495497756) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632900) (lf 950367284655325222) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332141) (lf 1062939679261065252) (lf 16846332141) (lf 16846332141))) (node (node (lf 936828446616682632) (lf 13087014984) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134152365310100) (lf 7822239234749645635624) (lf 134152365310100) (lf 134152365310100)) (node (lf 2056347) (lf 87970057486344) (lf 2056347) (lf 2056347)) (node (lf 3408159) (lf 127550328635440) (lf 3408159) (lf 3408159))) (node (node (lf 3959660571) (lf 7084387473004291375120) (lf 3959660571) (lf 3959660571)) (node (lf 69823216705591) (lf 927841585239539766) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638257863) (lf 8707601870102859120652) (lf 15638257863) (lf 15638257863)) (lf 3359055))) (node (node (node (lf 1105927) (lf 1144021517400522768) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 819741997224149020) (lf 57727649128487) (lf 57727649128487)) (node (lf 7315480589) (lf 122604942229516) (lf 7315480589) (lf 7315480589)) (node (lf 2040053) (lf 882795697656070180) (lf 2040053) (lf 2040053))) (node (node (lf 774698310208405636) (lf 864785697394393132) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129753983303844) (lf 9150341752166807830558) (lf 129753983303844) (lf 129753983303844)) (node (lf 103367511432038938879508502) (lf 1098994318964588586) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1148555359906676926) (lf 765703199339659302) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 46731190509573) (lf 139646433230883) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107986125593821334) (lf 954855486422417448) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826975) (lf 7674611221371986198536) (lf 1826975) (lf 1826975)) (node (lf 3326247) (lf 104457765879864) (lf 3326247) (lf 3326247))) (node (node (lf 85837127663780156267462668) (lf 9150539902853831098384) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819325087) (lf 1144016568389795898) (lf 12819325087) (lf 12819325087)) (node (lf 15638241449) (lf 76969840869388) (lf 15638241449) (lf 15638241449)) (lf 3440987))) (node (node (node (lf 40133852209159) (lf 92369915805724) (lf 40133852209159) (lf 40133852209159)) (node (lf 128104447402149) (lf 819749693805658140) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197523471) (lf 950363984912433172) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114783975) (lf 10737909816) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671480971) (lf 927848737836482614) (lf 10671480971) (lf 10671480971)) (node (lf 130854635782286) (lf 7600896314765679738910) (lf 130854635782286) (lf 130854635782286)) (node (lf 5973385289) (lf 116011630624824) (lf 5973385289) (lf 5973385289)) (node (lf 3318163) (lf 801734195516145706) (lf 3318163) (lf 3318163))) (node (node (lf 3691241495) (lf 837748699420655632) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399027) (lf 864785691287486508) (lf 34638710399027) (lf 34638710399027)) (node (lf 1925315) (lf 1062924286098374664) (lf 1925315) (lf 1925315)) (node (lf 3277107) (lf 1062963868517138492) (lf 3277107) (lf 3277107))) (node (node (lf 106113677910169) (lf 711652310450946072) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362575929) (lf 954868680561950784) (lf 4362575929) (lf 4362575929)) (node (lf 1639370194860933164) (lf 882782497342455820) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3260777)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 819738701508034584) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125357547602052) (lf 1144030862041153620) (lf 125357547602052) (lf 125357547602052)) (node (lf 17114718443) (lf 78069352497166) (lf 17114718443) (lf 17114718443))) (node (node (lf 756688309946753158) (lf 878296495940796446) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 15772115115) (lf 102261024309276) (lf 15772115115) (lf 15772115115)) (node (lf 5436416017) (lf 950367284521107492) (lf 5436416017) (lf 5436416017)) (node (lf 2056315) (lf 7010528450110397169700) (lf 2056315) (lf 2056315))) (node (node (lf 79724190736521) (lf 105564055601216) (lf 79724190736521) (lf 79724190736521)) (node (lf 12550824083) (lf 9372062969021915398174) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608356753915930) (lf 720652915320127496) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227925) (lf 7674728333653995716650) (lf 3227925) (lf 3227925))) (node (node (lf 88520954929289) (lf 7084324422609508073488) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738221912093) (lf 837769591081353270) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906676901) (lf 87970325954572) (lf 15906676901) (lf 15906676901)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 878296495001272336) (lf 4630618117) (lf 4630618117)) (node (lf 127005875314855) (lf 83569326751768) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 1044951121154342920) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224480056519836713138) (lf 738671706776043540) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740957888523) (lf 864783498371137576) (lf 24740957888523) (lf 24740957888523)) (node (lf 33538393350157) (lf 1117005965339246620) (lf 33538393350157) (lf 33538393350157)) (node (lf 8117540287063797563540) (lf 1098994318696153126) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16779215068) (lf 936838887815708708) (lf 16779215068) (lf 16779215068))) (node (node (lf 1204243) (lf 113262784675918) (lf 1204243) (lf 1204243)) (node (lf 34638441930803) (lf 9371783751342576058408) (lf 34638441930803) (lf 34638441930803)) (node (lf 794717) (lf 6272631650169745866760) (lf 794717) (lf 794717)) (node (lf 3522847) (lf 882809985133166640) (lf 3522847) (lf 3522847))) (node (node (lf 10671579283) (lf 9371783738148436525072) (lf 10671579283) (lf 10671579283)) (node (lf 12953575611) (lf 9150539923744552026166) (lf 12953575611) (lf 12953575611)) (node (lf 15503777959) (lf 765688905688498188) (lf 15503777959) (lf 15503777959)) (lf 3539279))) (node (node (node (lf 4764852231) (lf 878296495538143256) (lf 4764852231) (lf 4764852231)) (node (lf 31339370061861) (lf 86867861291036) (lf 31339370061861) (lf 31339370061861)) (node (lf 6241689613) (lf 950352989393338382) (lf 6241689613) (lf 6241689613)) (node (lf 2007269) (lf 91270203015206) (lf 2007269) (lf 2007269))) (node (node (lf 1171471) (lf 107213927022636) (lf 1171471) (lf 1171471)) (node (lf 11476983951) (lf 774706002158518302) (lf 11476983951) (lf 11476983951)) (node (lf 2023641) (lf 14160461872) (lf 2023641) (lf 2023641)) (node (lf 8523817025) (lf 91263492030502) (lf 8523817025) (lf 8523817025))) (node (node (lf 10268876947) (lf 1144050655733727352) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023607) (lf 9372062974519473537064) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 936823494652854280) (lf 942181) (lf 942181)) (node (lf 3244331) (lf 130849266171960) (lf 3244331) (lf 3244331))) (node (node (lf 10551960982613777399830) (lf 9372062961325334003728) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325175) (lf 1116994970223116346) (lf 17114325175) (lf 17114325175)) (node (lf 1925227) (lf 1044912086343614476) (lf 1925227) (lf 1925227)) (lf 3408225))) (node (node (node (lf 40134926016521) (lf 100066497314844) (lf 40134926016521) (lf 40134926016521)) (node (lf 127554691580068) (lf 927836086473162780) (lf 127554691580068) (lf 127554691580068)) (node (lf 100949364644900102929432590) (lf 1062965520469164052) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2039929) (lf 104464342564924) (lf 2039929) (lf 2039929))) (node (node (lf 7600770206283894702214) (lf 1116992774085738550) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416605713) (lf 9371783745845017919518) (lf 35737416605713) (lf 35737416605713)) (node (lf 8120967257) (lf 130856044576824) (lf 8120967257) (lf 8120967257)) (node (lf 3178761) (lf 936842186350526506) (lf 3178761) (lf 3178761))) (node (node (lf 12282175639) (lf 79171279880208) (lf 12282175639) (lf 12282175639)) (node (lf 32439015923739) (lf 9150449846254446313516) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 8560226073697495678984) (lf 7315726437) (lf 7315726437)) (node (lf 3211577) (lf 1071986461069115452) (lf 3211577) (lf 3211577))) (node (node (lf 105563922088088) (lf 6715371531134182948888) (lf 105563922088088) (lf 105563922088088)) (node (lf 12953567392) (lf 1144019866924875840) (lf 12953567392) (lf 12953567392)) (node (lf 1941677) (lf 1071933684510588940) (lf 1941677) (lf 1941677)) (lf 3195245)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 837753098406936600) (lf 11611185285) (lf 11611185285)) (node (lf 4899528711) (lf 1004379691844468744) (lf 4899528711) (lf 4899528711)) (node (lf 16040960209) (lf 855761998687207438) (lf 16040960209) (lf 16040960209))) (node (node (lf 2885787659) (lf 878307491057238046) (lf 2885787659) (lf 2885787659)) (node (lf 33538393350187) (lf 927847081589604380) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027440272) (lf 1071972720797663268) (lf 14027440272) (lf 14027440272)) (node (lf 2056435) (lf 8707628904894762926116) (lf 2056435) (lf 2056435))) (node (node (lf 114908697059465) (lf 105564055797824) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061901273685835922) (lf 774711499716657192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2056413) (lf 630578718649188360) (lf 2056413) (lf 2056413)) (node (lf 3408153) (lf 104457765847088) (lf 3408153) (lf 3408153))) (node (node (lf 720660063086346376) (lf 9150359758868735950864) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564735) (lf 864791188845625398) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 6272631652368769122316) (lf 1892455) (lf 1892455)) (lf 3375433))) (node (node (node (lf 11074084997) (lf 878307490117713936) (lf 11074084997) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 954846690329395224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877768) (lf 1004392886252634124) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1675403390463279188) (lf 765693304540315668) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 3020038157) (lf 107213658783784) (lf 3020038157) (lf 3020038157)) (node (lf 59927477723173) (lf 136347495694364) (lf 59927477723173) (lf 59927477723173)) (node (lf 729171) (lf 116009885696042) (lf 729171) (lf 729171)) (node (lf 2089087) (lf 882795691481989156) (lf 2089087) (lf 2089087))) (node (node (lf 10403094675) (lf 116561319559252) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 864783493874843688) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761885) (lf 8707601867903835865096) (lf 761885) (lf 761885)) (node (lf 3260709) (lf 1062957271447273520) (lf 3260709) (lf 3260709))) (node (node (lf 12550627467) (lf 9150449830861283524624) (lf 12550627467) (lf 12550627467)) (node (lf 106115691372703) (lf 9372062982216054931510) (lf 106115691372703) (lf 106115691372703)) (node (lf 13282196222757368004648) (lf 7231889365801174908940) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3473749))) (node (node (node (lf 10134560903) (lf 878307490654584856) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999397) (lf 819747494782369820) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124497688330010636) (lf 950363984509779982) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 8121147447) (lf 10737877040) (lf 8121147447) (lf 8121147447))) (node (node (lf 87420906365067) (lf 107213927219244) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040419471) (lf 9371720695450234617886) (lf 16040419471) (lf 16040419471)) (node (lf 1728663) (lf 950363986925699122) (lf 1728663) (lf 1728663)) (node (lf 3187075) (lf 1044926379994841126) (lf 3187075) (lf 3187075))) (node (node (lf 14295441557) (lf 7084234350616960499728) (lf 14295441557) (lf 14295441557)) (node (lf 35737953443865) (lf 7822239236948668891180) (lf 35737953443865) (lf 35737953443865)) (node (lf 942187) (lf 7674647250169005228040) (lf 942187) (lf 942187)) (node (lf 3178801) (lf 1062953972912341052) (lf 3178801) (lf 3178801))) (node (node (lf 105014166282383) (lf 819738698689249304) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 954868679756546112) (lf 1581121) (lf 1581121)) (node (lf 7449960491) (lf 801717703512834060) (lf 7449960491) (lf 7449960491)) (lf 3514795))) (node (node (node (lf 79791760605869319544422404) (lf 107215269134364) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 1144008871808172060) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 10738098224) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121131065) (lf 129753110380604) (lf 8121131065) (lf 8121131065))) (node (node (lf 44531361898509) (lf 864793393975787578) (lf 44531361898509) (lf 44531361898509)) (node (lf 1369121227708629008) (lf 954849988058873886) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8120901657) (lf 116012436029500) (lf 8120901657) (lf 8120901657)) (node (lf 3195149) (lf 1098971775351783466) (lf 3195149) (lf 3195149))) (node (node (lf 12282159239) (lf 711647912404434960) (lf 12282159239) (lf 12282159239)) (node (lf 105015911276699) (lf 94564443029548) (lf 105015911276699) (lf 105015911276699)) (node (lf 7852630117) (lf 720654015100207116) (lf 7852630117) (lf 7852630117)) (lf 3359035)) (node (node (lf 319523) (lf 756688306724732952) (lf 319523) (lf 319523)) (node (lf 12953567392) (lf 1117009263874179144) (lf 12953567392) (lf 12953567392)) (node (lf 1648378493627318350) (lf 8560172032700990390284) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3162479))))) (node (node (node (node (node (lf 155655) (lf 3195253) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 7084324427007554584600) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 954876377143345230) (lf 1630403) (lf 1630403)) (node (lf 1958123) (lf 6272631653468280750094) (lf 1958123) (lf 1958123))) (node (node (lf 92918464454789) (lf 116559171977244) (lf 92918464454789) (lf 92918464454789)) (node (lf 10994736881380117200906) (lf 954863182198259740) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465225) (lf 950352990869733412) (lf 5436465225) (lf 5436465225)) (node (lf 136905775554793) (lf 747687701318516772) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 44531361882121) (lf 954870335869190202) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289668611578869858322) (lf 927828391100006430) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 761931) (lf 1044951124778221630) (lf 761931) (lf 761931)) (node (lf 3293455) (lf 855777391849996330) (lf 3293455) (lf 3293455))) (node (node (lf 31337759301641) (lf 7084306408210998558736) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126004372998078618) (lf 9150512896649229615148) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6778560549) (lf 6272559594774731063308) (lf 6778560549) (lf 6778560549)) (lf 3244349))) (node (node (node (lf 1089541) (lf 3277185) (lf 1089541) (lf 1089541)) (node (lf 10847144912192706764834) (lf 864774696171208728) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 44535120453701) (lf 950350789967396872) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973810384) (lf 1071934784022216718) (lf 15973810384) (lf 15973810384))) (node (node (lf 13624254603) (lf 107212987695134) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964965) (lf 113254932742172) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728659) (lf 116009617293350) (lf 1728659) (lf 1728659)) (node (lf 17114816699) (lf 882795691481890852) (lf 17114816699) (lf 17114816699))) (node (node (lf 114909770817673) (lf 1144021520621748288) (lf 114909770817673) (lf 114909770817673)) (node (lf 11946721428) (lf 6863008542915004121128) (lf 11946721428) (lf 11946721428)) (node (lf 1728667) (lf 7674485120582419595272) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 104457765879856) (lf 3440925) (lf 3440925))) (node (node (lf 972865490711117960) (lf 819734303461523472) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823350956087) (lf 1116992771199664182) (lf 69823350956087) (lf 69823350956087)) (node (lf 6912794663) (lf 7231862344203410636812) (lf 6912794663) (lf 6912794663)) (lf 3391821))) (node (node (node (lf 11074183301) (lf 89619862126608) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 9372062965723380514840) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197963) (lf 76971384471564) (lf 13893197963) (lf 13893197963)) (node (lf 2007283) (lf 90170691289124) (lf 2007283) (lf 2007283))) (node (node (lf 95117487743109) (lf 819749701120606252) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 7084306415907579953182) (lf 130303739125901) (lf 130303739125901)) (node (lf 679959) (lf 1044951123436044330) (lf 679959) (lf 679959)) (node (lf 115457101795695841518534718) (lf 7674728330355460833316) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 46731190509587) (lf 136350381572192) (lf 46731190509587) (lf 46731190509587)) (node (lf 855784546461073558) (lf 92365419773992) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778271) (lf 8560036922513145774088) (lf 778271) (lf 778271)) (node (lf 3227943) (lf 1099005860212703280) (lf 3227943) (lf 3227943))) (node (node (lf 10478164980977407000588) (lf 1143993478645612560) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819325111) (lf 9150449853951027707962) (lf 12819325111) (lf 12819325111)) (node (lf 15638257833) (lf 9002776796880513089548) (lf 15638257833) (lf 15638257833)) (lf 3473751))) (node (node (node (lf 13356032135) (lf 1116999920173121560) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 92365419511836) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028331806735) (lf 950357387842568212) (lf 61028331806735) (lf 61028331806735)) (node (lf 16712130743) (lf 127554087092272) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671497359) (lf 878304194132918326) (lf 10671497359) (lf 10671497359)) (node (lf 104465014505614) (lf 9150404802561591132190) (lf 104465014505614) (lf 104465014505614)) (node (lf 9076798002143725928598) (lf 14160461880) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3260675) (lf 1071947978161750054) (lf 3260675) (lf 3260675))) (node (node (lf 2080579607) (lf 756683904920027152) (lf 2080579607) (lf 2080579607)) (node (lf 11511308769138242404392) (lf 837764095133827116) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1925351) (lf 882780298319200264) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 1071964470836232252) (lf 3162419) (lf 3162419))) (node (node (lf 8191210140627843072142) (lf 1116976278524887064) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592313) (lf 927847082797678656) (lf 4362592313) (lf 4362592313)) (node (lf 15772246187) (lf 1071933684510556172) (lf 15772246187) (lf 15772246187)) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 10773348923201055662114) (lf 9150359763266782461976) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 97926681115941660810297348) (lf 1144027563506270286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114718415) (lf 7010510423617259749390) (lf 17114718415) (lf 17114718415))) (node (node (lf 684626317392527492) (lf 136352529055772) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102815948431499) (lf 864793387331960860) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523123217) (lf 116009483075620) (lf 44535523123217) (lf 44535523123217)) (node (lf 1121531563521933528) (lf 765702099828031524) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10035389090457605750796) (lf 1116999922454822970) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12550856883) (lf 9371900839435329765406) (lf 12550856883) (lf 12550856883)) (node (lf 1007691) (lf 1071972723750453328) (lf 1007691) (lf 1007691)) (node (lf 3457297) (lf 1062942977796046890) (lf 3457297) (lf 3457297))) (node (node (lf 10330573028832560988180) (lf 9150341744470226436112) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738222026797) (lf 1116987273641721900) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638241445) (lf 738678309214519308) (lf 15638241445) (lf 15638241445)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 107212047613968) (lf 4630585349) (lf 4630585349)) (node (lf 11342766215) (lf 9150449835259330035736) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874309) (lf 116007603994632) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577896691) (lf 936836693356052500) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 774711505823563816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538393350181) (lf 139646433034268) (lf 33538393350181) (lf 33538393350181)) (node (lf 102762089264516544363790356) (lf 1044951123167608870) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443613405) (lf 1071946878650023972) (lf 16443613405) (lf 16443613405))) (node (node (lf 936836693155233932) (lf 136352529055816) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 134152365310100) (lf 819747497601056808) (lf 134152365310100) (lf 134152365310100)) (node (lf 9224371956932425629850) (lf 87970057519112) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440927) (lf 129749620326448) (lf 3440927) (lf 3440927))) (node (node (lf 2080595987) (lf 7822257235954015617040) (lf 2080595987) (lf 2080595987)) (node (lf 69823216705567) (lf 9150512902146787754038) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638257831) (lf 6272640659568023879692) (lf 15638257831) (lf 15638257831)) (lf 3408207))) (node (node (node (lf 1006706695) (lf 107212584484888) (lf 1006706695) (lf 1006706695)) (node (lf 31338833174537) (lf 864777994168942620) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315529797) (lf 950340894765252622) (lf 7315529797) (lf 7315529797)) (node (lf 16712114405) (lf 936838893184614436) (lf 16712114405) (lf 16712114405))) (node (node (lf 94567664820362) (lf 864785690951942188) (lf 94567664820362) (lf 94567664820362)) (node (lf 129753983303820) (lf 9371702681051725103134) (lf 129753983303820) (lf 129753983303820)) (node (lf 1777875) (lf 116010422517808) (lf 1777875) (lf 1777875)) (node (lf 1148553160883421374) (lf 765703200144965670) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10182728842672787832836) (lf 139648916504672) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107989974220062870) (lf 9371900844932887904296) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12986944728738600517712) (lf 74770549178376) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424553) (lf 107756703416376) (lf 3424553) (lf 3424553))) (node (node (lf 10478164998020038557708) (lf 9371900831738748370960) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114325179) (lf 954865382027067450) (lf 17114325179) (lf 17114325179)) (node (lf 136904835899561) (lf 855760899175481356) (lf 136904835899561) (lf 136904835899561)) (lf 3539291))) (node (node (node (lf 40133852209157) (lf 107213658325020) (lf 40133852209157) (lf 40133852209157)) (node (lf 128104447402121) (lf 837764092583575580) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465414) (lf 950367283447365652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114783927) (lf 104464342564920) (lf 17114783927) (lf 17114783927))) (node (node (lf 13892706443) (lf 954870335600754742) (lf 13892706443) (lf 13892706443)) (node (lf 130854635749518) (lf 7822257243650597011486) (lf 130854635749518) (lf 130854635749518)) (node (lf 8120901717) (lf 116012436029496) (lf 8120901717) (lf 8120901717)) (node (lf 3326211) (lf 93462246850602) (lf 3326211) (lf 3326211))) (node (node (lf 10268893331) (lf 864770297587531792) (lf 10268893331) (lf 10268893331)) (node (lf 34638710399019) (lf 7600923344060025405484) (lf 34638710399019) (lf 34638710399019)) (node (lf 1990851) (lf 1071931485487333384) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 1098992666072973372) (lf 3359031) (lf 3359031))) (node (node (lf 106113677910161) (lf 9150296712871999160344) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362575921) (lf 9150539929242110165056) (lf 4362575921) (lf 4362575921)) (node (lf 1941739) (lf 936825693676208140) (lf 1941739) (lf 1941739)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 11611218085) (lf 9150404799263056248856) (lf 11611218085) (lf 11611218085)) (node (lf 1026937276495052932) (lf 9372062998708729348180) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114718439) (lf 936826793187737614) (lf 17114718439) (lf 17114718439))) (node (node (lf 756688309946753156) (lf 819744752982736926) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8633913990596238000266) (lf 1116994970222805020) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510223377) (lf 950373881590972452) (lf 6510223377) (lf 6510223377)) (node (lf 8523833451) (lf 7231889378995314442276) (lf 8523833451) (lf 8523833451))) (node (node (lf 88520417992845) (lf 107215269199936) (lf 88520417992845) (lf 88520417992845)) (node (lf 16308986035) (lf 6715389554328785485864) (lf 16308986035) (lf 16308986035)) (node (lf 1827037) (lf 6272523563778688778248) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 8707746001783609655338) (lf 3277077) (lf 3277077))) (node (node (lf 88520954912905) (lf 774698305577123856) (lf 88520954912905) (lf 88520954912905)) (node (lf 11658630518499585654812) (lf 837769592691966006) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16443547845) (lf 855771899526365196) (lf 16443547845) (lf 16443547845)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 878301992559493136) (lf 4630683653) (lf 4630683653)) (node (lf 12282290311) (lf 1143997876692123672) (lf 12282290311) (lf 12282290311)) (node (lf 99135754527527676485877828) (lf 1062965519663857672) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2007157) (lf 7674584206371291693076) (lf 2007157) (lf 2007157))) (node (node (lf 1946263563) (lf 878307491728326696) (lf 1946263563) (lf 1946263563)) (node (lf 59927477755949) (lf 116554675683356) (lf 59927477755949) (lf 59927477755949)) (node (lf 9003002018649834406036) (lf 116009885630506) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16779149532) (lf 1044925280483213348) (lf 16779149532) (lf 16779149532))) (node (node (lf 1543675923) (lf 1117005970372755534) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 864783492264230952) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321693) (lf 738665108900970504) (lf 6510321693) (lf 6510321693)) (node (lf 3178789) (lf 936853181466918960) (lf 3178789) (lf 3178789))) (node (node (lf 10671579275) (lf 864770298124697616) (lf 10671579275) (lf 10671579275)) (node (lf 106115691405471) (lf 9371900852629469298742) (lf 106115691405471) (lf 106115691405471)) (node (lf 9076870068535266164902) (lf 6567806579146423091212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375445))) (node (node (node (lf 2617434119) (lf 878301993096364056) (lf 2617434119) (lf 2617434119)) (node (lf 26940786647049) (lf 1116979577059786780) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315431437) (lf 950357387439915022) (lf 7315431437) (lf 7315431437)) (node (lf 2007253) (lf 936839992696242214) (lf 2007253) (lf 2007253))) (node (node (lf 43432789811215) (lf 954857689941966892) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040419495) (lf 7822194193255813709854) (lf 16040419495) (lf 16040419495)) (node (lf 1777815) (lf 14965768240) (lf 1777815) (lf 1777815)) (node (lf 8523620417) (lf 1044926379994775590) (lf 8523620417) (lf 8523620417))) (node (node (lf 117108257235091) (lf 1144050657881211000) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772715033) (lf 6863008545114027376684) (lf 31339772715033) (lf 31339772715033)) (node (lf 827427) (lf 1044909887320358920) (lf 827427) (lf 827427)) (node (lf 3260715) (lf 134148203708472) (lf 3260715) (lf 3260715))) (node (node (lf 10551960982613777399822) (lf 711652306021744664) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551833759) (lf 1144016568389992506) (lf 140200551833759) (lf 140200551833759)) (node (lf 7449976939) (lf 1062926485121531916) (lf 7449976939) (lf 7449976939)) (lf 3440993))) (node (node (node (lf 40134926082057) (lf 107214597963804) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044928033423917192) (lf 954857684640038940) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858300559) (lf 1071972719723921428) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528440393785) (lf 107762877497404) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1187857) (lf 1116999922186387510) (lf 1187857) (lf 1187857)) (node (lf 35737416572945) (lf 864777994706092062) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510288921) (lf 134154579509304) (lf 6510288921) (lf 6510288921)) (node (lf 3227913) (lf 1044928579018031146) (lf 3227913) (lf 3227913))) (node (node (lf 10671546515) (lf 1116971880478375952) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550665754) (lf 9371810775139363586092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 8707800026287440527368) (lf 7852597349) (lf 7852597349)) (lf 3277113)) (node (node (lf 105563922088080) (lf 6862945483724127797272) (lf 105563922088080) (lf 105563922088080)) (node (lf 1581246) (lf 9372062987713613070400) (lf 1581246) (lf 1581246)) (node (lf 15906676909) (lf 1098955282677465100) (lf 15906676909) (lf 15906676909)) (lf 3244397)))) (node (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 7822257240352062128152) (lf 15369347237) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 950337595827666952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927441) (lf 882783596854083598) (lf 16040927441) (lf 16040927441))) (node (node (lf 2885804043) (lf 107212987498526) (lf 2885804043) (lf 2885804043)) (node (lf 26941055131661) (lf 954868679756480540) (lf 26941055131661) (lf 26941055131661)) (node (lf 696403) (lf 950352991003951142) (lf 696403) (lf 696403)) (node (lf 2056427) (lf 8781415881189735350308) (lf 2056427) (lf 2056427))) (node (node (lf 114909770817679) (lf 107215269396544) (lf 114909770817679) (lf 114909770817679)) (node (lf 12013838485) (lf 7822194198753371848744) (lf 12013838485) (lf 12013838485)) (node (lf 1810587) (lf 7674476113383164837896) (lf 1810587) (lf 1810587)) (node (lf 3424537) (lf 114354578456624) (lf 3424537) (lf 3424537))) (node (node (lf 7969714099905612644488) (lf 9371720687753653223440) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356244535) (lf 7822284278442500816950) (lf 35738356244535) (lf 35738356244535)) (node (lf 7449944167) (lf 738667307924226060) (lf 7449944167) (lf 7449944167)) (lf 3408201))) (node (node (node (lf 13221568645) (lf 107212047974416) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 9150539907251877609496) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 950352989259120652) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1675405039932047444) (lf 81367887380500) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 3020005381) (lf 1116985077504344104) (lf 3020005381) (lf 3020005381)) (node (lf 59926403915789) (lf 139646433230876) (lf 59926403915789) (lf 59926403915789)) (node (lf 729159) (lf 116009885728810) (lf 729159) (lf 729159)) (node (lf 8523833455) (lf 936838887815741476) (lf 8523833455) (lf 8523833455))) (node (node (lf 12013707411) (lf 1117009268907638868) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 9150449844055423057960) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810645) (lf 747672308155727880) (lf 1810645) (lf 1810645)) (node (lf 3309861) (lf 1044949469739221040) (lf 3309861) (lf 3309861))) (node (node (lf 837756402512576650) (lf 9371810759746200797200) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200686117047) (lf 864793387868880954) (lf 140200686117047) (lf 140200686117047)) (node (lf 13282128667113555558440) (lf 7674611223571009454092) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539285))) (node (node (node (lf 11208302727) (lf 927848735823216664) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 837761893560287260) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285802479628) (lf 950349691261059092) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8523800631) (lf 10737909808) (lf 8523800631) (lf 8523800631))) (node (node (lf 9731956875) (lf 1116987276527599660) (lf 9731956875) (lf 9731956875)) (node (lf 12819161231) (lf 6863008537417445982238) (lf 12819161231) (lf 12819161231)) (node (lf 1827015) (lf 950373882530496562) (lf 1827015) (lf 1827015)) (node (lf 3195139) (lf 855775192826740774) (lf 3195139) (lf 3195139))) (node (node (lf 14295408773) (lf 7822104113566684741648) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023593) (lf 819749696624312364) (lf 66524816023593) (lf 66524816023593)) (node (lf 942147) (lf 74770817679368) (lf 942147) (lf 942147)) (node (lf 3211569) (lf 1071961172301299772) (lf 3211569) (lf 3211569))) (node (node (lf 105014032031887) (lf 83567715778584) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356260921) (lf 105559559307328) (lf 35738356260921) (lf 35738356260921)) (node (lf 16040960235) (lf 76969840934924) (lf 16040960235) (lf 16040960235)) (lf 3162467))) (node (node (node (lf 84122371432583) (lf 10939334684) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994520700901422022666) (lf 837769590141796380) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8781650092566125297806) (lf 104464342736958) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306077753) (lf 134151156957244) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 26939175854089) (lf 878307492936286266) (lf 26939175854089) (lf 26939175854089)) (node (lf 1369129474381414416) (lf 86867861635102) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16711885013) (lf 127557509644348) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 93462515351594) (lf 3244301) (lf 3244301))) (node (node (lf 6715326495144419672198) (lf 9150296708473952649232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911211163) (lf 1116987273641525292) (lf 105015911211163) (lf 105015911211163)) (node (lf 7315693637) (lf 639588116121894924) (lf 7315693637) (lf 7315693637)) (lf 3391803)) (node (node (lf 352291) (lf 9150341748868272947224) (lf 352291) (lf 352291)) (node (lf 1581216) (lf 1144030862041055304) (lf 1581216) (lf 1581216)) (node (lf 1648386740300103758) (lf 8707745985290935238668) (lf 1648386740300103758) (lf 1648386740300103758)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p30135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8433e8d7a8f0b1e1c6b085591a8a16946bc83391ae235340ff87670f0a1b743a88283013e3f9a3c2cd551ac200246a28d6907d63f6c69484170ece08fc3ae878305f21e1435dc0f70386032468f439987d61e1c6a681ff0ece0e6414044179f6a35747ef800f1a8a1d9c004823f1aaa358418f8d291ad20fac7f487510dba1d743c182f901ee105c2d28d790d76349c07d80d31a3d1e166aa83eb0ece0e6a35dc7871a9a1d9c6aa80a105ca347c6b881c30d75105e6aa8d611f6a35740048d6907d61e1c3b3823f1fd21d4436e8783063e34a420b8d451a9a3eb469380a10f093fa620b80990f0e35146a681ff0ece002411f827f05063f242ac85dd1ae23eb46bc8fe785ca349a20bcfb51aba026400787871a9a07fc3b387430e8a1b7437088050ea60a0c2a9855d0bb235dc2ca831f064234a420b8d7a9f6b02643c38d4d03fe1d9c7da87450dc21d4c13f83711ad13ed604c8fbb0f0e3ed27ddc7871a8a35340ff8767001208fc2ac855b05061d4c3aa86e10dca35843a2876b066e3eec1124fb59a8a35340ff8009047e3ed41134fdb863e3ed46ae47879aaa35843c38fc587d635a23c3cfc51ae21e1c0fe8fc51ae235843b38009047e355416c8d271fa63f6a7f2c6dd1fc93f167f386dd0e863584004823f1f8a351413682d70c4d3f9e3b38009047e35547f2c75d05f53f8e07d82f89fc307f419b83089fbf085c0044fdb9f8a014c6b88fdb04513f763a188190eba0be236fc6df00153f6e2d282db1af11d9e14c8d691aaa0a746a682b50ece347a7e2c1fd0672089c11285a500a635e416e8d269f7f010c068478785a635123b6cfd1060100266aa820300120a643b682210086347c15a8d688edb002414c8d550b2a35dc15c82a11a3e35343b3c0430e43029406846f390321d9a35dc3e106de0e5a359c6f30e4100260048d608c7b3efc3b345578d66147435d40099ad21db46bd8d5507d6002468f8fdb0c7a154c2ab85831ae63edc1628d4d013a0a0c3a886dd0f061e14694831f1f891e1668f8d6903860e6a31ecfdb0b2a002468f8d551ad20fac3b68d7b1f8a3f743c282c5063e353469481ff013a070c1cd87830f0e1b74372875110120a0c2ae8417882e18f27eec0091a3e35546b483eb0eda35ec02580471ae634a40e184ab07361e1c37288090cfa18fa7e2c76d1aba3f143c2804706553f161008fdb1aaa35a41f582c51f8a35327edc59b1aee002468f84571ae53f3e33e863a8f331e64405c7ff101500266aa8d6907d6010c3c282c31a9a07fc0048d29063e35747e2c3711f9e0e667e283989f7f20643c1400980861e143b68d7b043e002420bc4a9095635cc0a8c405082d00266aa8d6907d6010c3c282c90eda35ec6bb857d058635342ec81ff1f7e17b43f987f70dba1b943a8871510120a0c31f800300120d8c0a84fbf8eda35ec6bb857d0bb235544c2c5ed05f63f5c3fa4785840608842c785950c511db66b4876d1f7e0b0c68f89851aaa0c941908d291ac235740e1803107d6080409c83970f061e143c386dd0dc21b943b3875f0e2a0c1c17d8357029d26163b68fbf0586347c6aa83211ac235741f5836d1ae20b641698d27025a351407d8249066e26141dd89869fb31bf47ebc81b0ebd3efe3b685991aaa080c7db8221064a0c840078027008634a46b08d5d1a3e070c1f58fd71a3e35cc101836b052e17847df4fd7840204e41cb87830f0e1b7437287670e2a0c1c0a7833506ae35c458c83b516351db62cc8d55040635340ff876d04420c9419080431a5235846ae8d691a3e0fac1b88fc68edb35340ff8d5504063f5c6b482cf0eda010c7e787510eaa0c9419086dd0dca34a46b08d5d0eba1dac1f582ff060e0bec07b8333066e098c6a28d750b5e032c00b823c8edb1db46a64fd79a9a35a47eb876d86e21db27ebc2c91a3e35a46a681ff1aaa0c9469483ef1f8d1fee37887fa9fab20643a147478dca1d1a3f2c5610de21f927e7c2991f9e35527e9c2fb1fa31d0c40c875c82fb05f41a74fcf9f9e0a0468f85d9059235da7e7c09d053e09fa7e6c7451f97206c3a94fc986de35a2183c139060d1db61908d5c8dd31ba43b64fc783860274154839704fe3f167e087829f873f0437d459b880a012c2cd84148e331014025859b082d1bb637687189f8320643a84fbf88ae35da7dec81b0ed13e861008251066e3e847ddc00706151c063e887009f7314fc25b4fb78406012c2cd82209f6b0cdc6b04fb38fee3ec6407873a9f5f179c05682968fc71b943f185609f5b07fc02982289f5720843954fa9899a1cbc40a87c493eb0d7c1aa836113e93e9e02885a1045134ee30585728f47200c3d1437d849a090469d43458c6608241a2831d06f60df405746ab8d561aa42b94f859f0a07a47d2c1b700493e8e1f583649f4316841154f9f8faa170e40e87b88b83170c2a885c09f3b14ec25781c71f371eec40a87269f3314dc0e3854f1f2f1c9440e87d49f2b110c22d4f93888e120a7c8c6a11f1f0a241c44f8d8d4e1b327c5cd3f1a9e09446ab4f898e56208438d43858a0606920d3c7330fba208a0cec1a709ae06721c1c3850a5a0e0a7c3c5d90bd93e160bb81b503d13e0e7c18a95071e29e27c1c391072a2d9a7c0c54703563df22fbc5f10bee15ca7bfc1b903c53df61d28f7b82da07527bcc0a3014e14ba7bbc1fb0421) (ReplayFast.packedGroup 6 0x233446890758aae1a342f985ef207537860dc86a1079a0e246f090738cce417c0bd82d5069d378635081b9071222bc5b9854d0a6e15145ac8de1140e05ac27b829520e607e44ca81e500e203cc0c88b6f0e3e124440a87d71aed41ce2a680e703d205e427284d7119a2344838cde705de08f4837c5c50c9a1a226f3c4e509ae18347f485570c361a226f0c6a103720e242a681711f6a07a40f58995019e02ec6f086c305ba379a836c14b16e23eb63268faca0d705544c15069a0d22ddc36c8b90a0d31b5482cc6d316e52c861ea86ca915f2c84457905882b3057c0ac8024a0bf15340bd81b903d1415e05d81c6869305d41a3834b09aa260c11b81a302b600921a3c34709ca0d22803c1671ff53f5e337901c8ea71d4c7eb82f8964b14040d04b238a3a147c1c34b1f8a9a401a3ddc49f0a76052c8148727102a1eec82f4983810a01fc01248af930622bc59186d3164a2c6e2a5869b0cde0efc3654b19903a1dfa58bc49f081a12b2561c03b01991dbe410876e8c2b185452d47c190421f042664a5b8cd219b42b949f389ca1b2a3d9c8030f65260e58b8a5b1636416482b8ac313e6260c59081ab0a8e22bc59184f50a6e1b4c592869b0a96125c2a787d310421cac7bd839d20b527ce4578b2303e22c844f986d306b62c9434d854b163e40dc58c83b920b52c7e0a58b1f20cf195c3c350658e5620843e984890a9d418e0a5818e9637418c1ff8b1aa0c722bc59186d91641418624f853b0296063c38e881d0f72417e20684aea0af415c592905d878a153434d905b8c221b3282ccb21115e2c8c36c8b1aa0af2c8445786d3164541262a683d11efd12de0ae84b6a02f126c2404b1d8cce1a32457c8af164122c62e5904d0ae522be326868b209227cc45788b10b96171458e901720ab41342b9869d0d69414e264818ca0a31cac3968821103a1c8c3db87cb038e403680684aea09f1034740504d8bde1a7c358501789ee14fc80b8b1ea08f1534823504b89e612642a750498c9a140c34686610d1616ac326868b115e22c42e585730bde155a823c3b71efd3eb62508fac8e6b1e5c39a50458a5a1ad2821c72f067a410640a8770a07f1f5c81ec8150e3d40ee33286610ae540e635086b49013203c404503782d60eac81b5011a0221caa81bc4f70a8206cc81181d48d471a943518572a06b12943518634a0671504249854ea063128425b502f82da4012816ce6f07d63982815c0b1025112ce25084b2a05306b41c881c8a04f0724812cfe50e393f160d581671f8a0752811cf89031d406e0b39004a02f1504299849f14b6052c249840d095e3e7c6bb40978a960f6480d4095812a003404b4fed8b963fb2324c6630a961904324869b202d3fce0a5849f1fe540861878382a03f198c80ec54b20371a6c3655019861e0e1a80bc6c9202b180c3048572a027140c0d0501190421f4a807c1b701ba07827fdc4f1093e3fea3cac7db0fba1e52806c44b0a29207e410881ea01703e40e35009861e0d2a803c3c902f63dfa6bac3cb1ae940162a383a10366075268ac0bb00e63452801c43f20031ee47ffc81d0f3d3ff640a87ba9ff712c40c78ff98f72207438e4ff78d4e198c2a583b90d953fd63dc881d0e593fce2588ff18f76205439381c89fdf16a43644fed8cc6152c2e285730d4a180c3644feb8a961a6c33186c90c12180c3468fe98c8219242b94fe78fba1cca7f2c81d0e493f7e39588210f193f6e0ba866f06953f260d58f811f8b07247ddc72b10421c8a7dac1711efd3eb629f84ff096d3de633186511af313fc3464d7789ee153a108c03904211d0e1b084fd03211bd603d874310321bd26bac6a71ae319bc36545b58aee19ec2de4067840a16d40334d61808203426aec28d0ae5032605280c89aab1ce440d875f05f91cee39d880f0fee17b2163c5e1014a0b1c14b4d4d85f235167eb87389a531a042de40d3815614ba067c0cf001e034a693c5030345203627281a28fd717743f547898ffe1e223f5c09f05051e1e29f86b48f0b3de406847679f821cda3a8c80f101218ea378cfd50e6d103e20084ab081d1b9639c8fd705f51b860e1839a8d27175c2f6439b813603ec061406780ce08f2004c0091ad10e66378880c801335546b083eb07360e642ac8553001209b46ba8d610ece08fc6aa82fb0ec21b9434087eb0b790e66004839b04da35d4370859f1af235a41cc87511ae11a2e34584d50d251b866b48009073609b46ba8d610ece08fc6aa83eb0dc20c846bd85770cfe0bec2de87838ec21da640787ea8ea30b841cd43998f0e35347e483988dc31e1c6a68d5d06e20e666aa83991ac11b760de81bb00491aee0ff836f07c23f1a20bc04d00490e6e3c38d451a9a07fc3b38009047e35843c2839b1aba0cdc11387450dc21d4c3b48d6906e23f842ae8280873735846aa8fc51fbe1e1420b87871a8a35343b38009047e35546b48219063e34a46938d770bb21d4436e875d0f060be435d839a9a4f002413c861b1af235543c38d610012349c3b3823f1a9a35143c285dd1fca1d460ff87430ea208a400282829a4f0fc46aa46fd90361bf23c2c009042e002410c8d691a8a16946bc85590f0e35340ff87670f0a0a041418fc9013e3f9c6b847859aaa35841f58785001235143c38d4d03fe08fc3a887530dba1b843b9874506ce08940028fbb1aba)) (q (ReplayFast.packedGroup 6 0x52c24f84f70a6e15046bb8f990fa61f54410881d0f921ee48064295940e13dc29b854106ae05ac14a871f102a1f5c8418d76a0cb198c7f5c5032151067e1b188cd11a23fac0cf8b729fd7140c7f54b218c921a320cfc36302f22d944578b77164226540cf8ad316da140c83290ab16b1419627983af0d3214dc2a081ad02da197c84b872b0e5a1cbc3998821103a20543ee87d30f961f14411854f217a1b1c242848d0882142c2fc8b6f099a152420c847a96432c845b650598cce1a427d2c64d0d152c8629b854109e6412c03a84990fae20543d08503119a234432689f30d1a1a2c33085b91162420421f4817a11e2652247c0bb1b35067e28188cd11a202160f581710a9a039c0f081b5036e260c0cf8d61025101fe0f581710a9a039c09881e100fe02140da8fa486c722bc0bc8b75091e2dcc503836309fa2d940d686d316ee2c8456990850e362084395881696431a6c29b85411ae22d640b582950e3e20543eb854f092e12244ca90b516dd123e2478b7502f222bc5b98b65035a14dc56986d316ee1a6c27a8b21132a42345b64b218d362b4c2a387db16de419440bc69b0a96422c5ac866f16411f6e2a5860f0d9213840759016891f2dcc5ba905916ee1a6c6b88b590cba22bc1ac85370a9a42ec4ca90c316da13d42a0869b119a23442dd904b0fb61f5c3ee8815102e1e84342848f0c6e2dbc82686b10c1e17cc52d86c8a187265427a85370a8214fc5b884970a9e1f5c40a87a1217e2db2860c5b90d0942fe2dd8075081a10fa85dc69b216a2dbc0f58b75115e13d42a081710a9a23344688b6d0b76124c20d8443217620843d6847108de03542fc81e10d9206d40db84d51306069285ec5370a8206b428a849f096e2dc285dc79d086e10345b890b98a0212da6b8c54d07ae35c285bc3d90d9942d62a6860f01d21b242709016a163127c2575059a0b22dd2852c0bb039541de1e786caa0c70d7c1ae8a0ea0af052c7fd4de19fca1e3a089c0bb02251e1e20d843c869314f482b417982f21a84457834920ee42946f08a0d06ba059c858872b10421c6c83184f11712192c3c350b18356151c7c081d516be0ea46ba8b90a0c7418c0c78b8902863eb26f0d0a50692378427584f72166282a6f0c34920ee37846ba86d711c6193418783290656011c11085950aad37861a490770d421b5c8588de1171a42ce29f907ca16305e483b90a50dae0d2445786a11bc206ac2a38a1116c60d740b3814b20463df2852c3490a06429446d88dd215f193483a50ad8a061a32852c349214a41da855c6672153193434650a784060ca279ac40d1e694296281864d0dae1a3433188e511c641d2851c6630d19424e0238160a10314fc2068b70a0ef23345b9834902f222bc326907d0aae14fc5b884eb20ee281c84083570d162d642c4830f210f0ca4843832a8693424c1a48b8f0daa426c5c850a18e5e41041a046eb80161f443754de78796379a1a4d0a106922e4c84dc6a121350d2636b9092837b0c3c1e39019037606f41a444b78cae12da850c6d92125427e2c48572a13b059c0c7509b879e416a84cc61b0aad424e8498b72a12f151c1d88f7a9aeb152c6ba509396ea076c0bc8b7509ea14dc0d585470a96424c39588210fa6420c2a750958c221b22849c6a11aea422c5ac5091893e050c258508f819e02ec24b8d9aa117151c845508d89ea151c2dd8075209612643e987d71042205439587a1087a13240ea839d20b6076a845cf7b21130e7482d5087808e0882842c16706c60a52841c49316d9420629f8b71093e14dc0d5854702ce052c14a871d0e3e207440a87250f721f5c0e384af08a235da6f0c3cf1bc11c367f2870ca0ff20843d6507d8d42193435a50198d4240620c9c6370d09062e0c984c30315416e2a5905a9f7312847dc5073892214dc2a08443021e1c2c387882110061eb43ec8471097e153a260c4c309820d02087c0bb0916043a247c5bb09f201d420d848f087941c636a8b90a0d31b647edc6d717253ed626b84e50d1927ce33285c50d11076e3698b7682f305e40ed8ad915a61a841e789f29bcf0c3c7ed49f39bc21b6456d41db8d420f442a581db13e641f26f0c54b0cc61b2a14ac19100ee2db20edc3d10a961a840dc838902e207a416e8f8c82f341a46f08b9315ba3ed40bc83c902f641f20bccb771f6a06e4350864d079a0e2414a907d09ae13940bc8de720e2076c47185570d12171430d823d05dd41c673083e31cbd379e0bc84e509ae238c47288af05ee267c0738de70d120bbc2e2823c9f6b22bc5bb90710a9a0f347da81eb133e033c05d8dcd07c6373a838c54d05ee267c0f583cd1f6937868348de120e21b5c56c4fb98c963ee2838c3cd20e241cc36b8b8ea0e71a840dc9073071141c635081b9079a0e241c388af0dae2d7c5c783a720fe0a5483e907103f2266c17b8e60a0e305e407384e509ae23741049070a0ff2d7c1d388af06a215347da81eb13360bdc78e507d837215347bf81e920f7039c0fc507989e2418a25bc4a10a7e12da835c1710a9a07ac0f081a5034203748354de1a0d21a844578ad316ea06e46f09079070e41ec5038357061e2d6283dc6a103720e242a6817103d202a42818387119a2344326831501e200940ad81a3007a0cc283cc8af07922d641ab8a0720ef140c32690769f173b5c1338f8aa0ef) (ReplayFast.packedGroup 6 0x3e767ce8b709f331f542e18f9921613e765388a07029614ec2788f992162170c3ea854f16e53e662068b6c9f0b16342084d3b8dc61bfa458c8190c4d067e0cf8a7090530d5c7ff482780c2139a410c45908de41fc3d2481d8b8a22c240dc5432019055e28081569033177c69d48158a8e3f12409c53b1fe5203e0ff8fc6900f15347c24803893e3e72400c5411f311ffe2769076868b006c1a247fd8a92405a3fac541209508462c382108d2715d4349437d84960df2183c201060d1e5e1298fa683af151c0eb422583fa0892185c20106150c261008308861b0804186422983fa08a2113c1fd044d0a0e0ff828284ff07fc13f428583fe0a12140c1ff05010a1e0ff8286841f07ec107421583f60852238c54308e112c624f84b0895b127c25641d38a8e074a0ecc54703b11b1e2a286c688eb150c23a446f8a8611ba239c54308e5084e0fd8212841b07ec10647818f2e1e02371c80f0dc51c5640787148def203c37b47c990361f2236fc81b0dbd1fc640d88068e27206c389473990361ce23f0c81b0fe91eae40187aa8e1f200c387479b902a1e6a3e2c81510251f0e40e87c28f4f20743d3478b90421f123bec8210ef9107e3c5841e8fbf1e2c41447d18f1620023e7c78b0fe11c1e3e887068df31f4437c47cd8ffe209a3bbc7ff0eed1c5e3ff87168ac320642b047cb90321ff2381c8190e0515863ef85608f931f842b045158f9e14523e3c7cd0a291f163e485148f871f2c28a44cd8f8e13323cdc7c509991bbe3e184cc883f1e6c20f400b8dde002a373c6e700151b8e371800aa1171684115c1fd045542260b681d58a8e0752842c4f70a9f15042a74f7d8a8e3df27dcc54b1f7141662819058a0b71a6c82d47eb83fe1faa7c6c54b1f193e4e2a48f92882310142084635894a18d20a0c4a7028108861018220847b081411e44bb894212ea25ac4a1096912e625084b8889310242244413880a104a20ac405082911f62a4847c884b101c2124297840e0a5a23fc54908fd11ee2a4847a8903152424044838a92120a368c54b0da11b262a586c88d9b152c366431d84120c721c2c1750709079e2a681e683c315340f04f7f8a9a3dfa0f1c54d03c507962a681e48d97152c36546cf8a961b3a82fc3c920bd40d63349034858f081c1634faf840e3eba83bc495217d41c62dc868aa0931a3434589f30cc222c20f4c54d03d1403e1ce84faa01b074c28884709fff05ac6bbc4f70a82064481f8d769fdf049c04a4fb98cda3fba7cdc6530c8a4052590c69b1ae12c662f78a5a8fbb16ac2e947ad9a3a36cc1298df08f432c6439640978cc6025a0abc1a1034a055c4c147918a9a403a3bfc6370d151dc620d8f9508723ffc3d3476b82ea068a3a7c54b0d4e41da399d001086d1c7e0b8904889f7151c0b381d4852b14ec0a5902882f31a7c34e8572810b067c0bc88af052a021426884d50a0613fc38f907109f51cae40a87a0895f127c0a590291f3612ba392d0990d151c7e5be8b6717122834287c07706ba1daa27dc4fb06ba1b5c50844fba10a1b5c5904085852a021425bc69b0cc61eb21bbc5731fd2198434442698be64032042c295033e05e4457808506ee09a425b819f052a22bc1bb8b7d141a01dc3b58b891f72050c0c5871d103a1c9429e9028896f067c14a8085115e05e41bb8b6704d309a4842437786a20d748558a0284d314dc36b8b8114222c8403b8fb9028613ea042c295033e05e4457850f010a0d448558b5e810b22bc0bc819f052a143c5c888af02f2067c14a850f16ce02141c881ad21562b641d186990a8a0f6c5af865f1efa05b4396872f0e66207440a87dd0efe1dc4411837906821b1c13e82230bf20ba2042c19f115e05e414a850f16ce0e8c34c8391035a2df446d88dd010a266c17b807507e61e343c787911042207440a877d0e4a1d3c1bb83050c9a12dc7d28b890b7214ec13490290416050c196450f8a1e0d4436b871e8a1f421484485370a82143c36b8b8115ba13cc249854f0fa620843958f810e3d42261d1839f0e3f42ac5b1450f8e3e0e4429b86d711ca238c287854105ee412c3ca83f2a10b1b5c5b54295833e0a5426884d51fb641c634d9094a0c737841f947298f2e1ca2590ca1117022e3403b876b8a76052c27dc18b204a40a214ac8af033e1dac831817916423f6c14a8b7d16ce2b6450684fb00ee059c0c88f8920092c863dc8b20a01b17bc2b94fdba01a3f6c5c7500d8db241c23b5c19f02f21dac8068b7ca0d31a6c844502f8d361eb2806cb210d36152c4578179033e1dac5b38f83171e0d7c27c87b915b2151c1d086110d9219643378b5f205e05b4395872f104220543c687c507e60bdc4cd84b70fb62e245c2849f083613323dcc69b0f713dee3238b7f8caa4052590c179033e1dac0cf9071171d1dae83482958d360a5436c8b7e852b1b6414a81ad0f5a19bc29b854116c20e7c3dc8adb1ef61cac41087d320961dac3ed899c8f73152c30890b68f5b152c84a476b89e614dc2a086d90a9e12345c3471f8dae2e02287c085133d0d8e407876a852b1b645b4419f96e6067c1b18179115e281c29b854116ca06b414a8b770a961a6c33186c90bf2183c5b787b909fe2dc45b6848d083635dc38f87d30a1e20843d6846e8f73198c46888cd16410a5650381ad0d320a545ac90ab09fe2dc45b684930e3f))) (q (q (ReplayFast.packedGroup 6 0x50c32b8b6d097601cc2058439087e13243408d76902f06147ff8b7083b740fc825419f89c2120a0c2cb7314e206140368817033e2dd45388a0720961f5c81e8e2f16b2076c3bfc69b0d9719bc1ea86ca833f29c4503814b0a6e01b40c2819f0ba21dfc3eb904b102f121440b4e2f82d60d6c83c4d7b80da125c4ca4d4d881a14e480190b09a630ebc27d4d2d808a1052691c0a1019932062e8868a95a742fc25848d1846a19c42db45cf8d16173c20a477f940e13c47fe877f0961233635386ca91971ecc39847c98c6e4242399c3d3217519e633583130c690a4e14983888b931114302847a885706e40f4441d887e061e80084ac830b01b40fc41838076033400b808e82fb27cc82a41698b7a1f243f4416581420342036c06d21062dca0acc1670356074a0a4c7d31f56074a095c40d2162116406ec7ab0f7901be29c840d0e6642c2036c06f140e2dcc0a490b70fa641fc0368163099205ac0b38b5915a61b4c5bb83d70cde079c0f180d501d214b45b781590da101b60368a0716e6052485b87d7207a1f542e187d31f5613dc2a0806f033e06340c7835b16b229c429b80dd15a610ac5b8865702fa19f471840dd83560372036c1490256281c036806b16e642dc3eb872b02ca29c2036c06f140e01b40c281831a5901b65b98149140e04ac53890b70fae1cac0b2818900d905265b9814902d22dc47ff8b7482d329c429b8a0709ee3e6485b41598bf211d20a4cb75140e050c8368a70825705242e48b71140e2dcc27b816900de067c717815916ea0d6c5ac8a7120961f4c3eb8fab207a05f45698167025601ac0c6417d82be2334468817c82b305240378e2f0b922dc45038b7309ee067c46688d114e2412c3eb903d030e34c40c6808102c6059c569879102b1061e5038b7300de05a42e48b7114e2412c3eb872b0fa613dc2a0819f030e14fc27f865116da3204259840b083a1f0421b86590b721a3a20ecb6d0ca213fc2168ff31d0505265038b7309ee15040b4806f033e06240c28d3116da232c1ad8a71209605243e9841d0ec203dc11f83031cc91076640823f1f621d1c1068e4f04e209ac7418e570cf2422c20e87c09197050c2e48b711f5a2dd22e4cb73140e13dc46585c902d214cc2a787d50b8642622e4cb7316ea17244658533140e13dc2a787d50fae2db4467c5c30e5640f4258818d0c6e13247d345c996ea232c5b98533140e13dc037819f119a23442a787d50b8612c4858863716da10cc74185c90b9e420482a439987321dea095c1ab1002074c05880d50255232e503814b14e11fe66a68f768d27110c238443d8a2211c20b4c06f1ce1037606e81d480df281c7ce8b750d2601ba0b2c4fd0286052c5b8853f0cae12ec2058b6d0872106c24d8b6e80df10f40378125024e047c53880f7033e08fc50388cf11962dcc29b904b1aee1f5c0b28169207a062c0a48d4f1a36348c04d86eb0ec60c0a21eca071f3a2dd421e869386b62d64037811f14e2067c5b981f520961f4c83f8b6d09362dbc20d844308de17e41e990bc8cef12ec2cd83308c7317ac2ab442b893e42c4258867708561e6a263c69b0d9910f6037811f14e2281c7ce8b7516e607d42a0853720961f4c3ea85c300da131c0c1816b16b2417c5b281ad16da10f45b8853f0cae126c5b784430f161a5435a443d8a6e13f40a2c40d216101b682587d7207a1cac3ea87a70fa641fc29b84fd119e232c83c818f16e2050c0a481450a7e195c24d84bb16da2dbc205806d08363e5422180b7086e116423786eb0ff21a4a037c06f14e2281c7ce8b7509fa2dcc82587d70e5640f431c8d7b031a13245b68681087935ee5038f9d16ea2dcc31c835b16b229c482587d70e5607d403784fd033e2334468814302962dc429f8657206212ec269840b16da10e421f841b0cfe2dbc2cd8d7b01d211f41968081010e111c18880248c73281c538904b0fae40f4395853700de3e745ba84fd1aee062c264814302962dc432b853f0976102c21c8b6c81bb0e7406e8fd716ed03761ce83af202e2d92037ca071f3a2dd40cf88cd11a22dcc0fa863916e214fc06e835b16b2195c037815f02fb05f40ed406f940e06240cf80f7047e390425d8b6d060601bc3b08fb1041a166c71b40dd8c722dc429f84a1140e29c45b9904b0fa641fc0fa806b1f3a2dd427e88cd11a23d24264818302d62d6485a8b65035a2004058812d1c8a038c06e50b58a9a06e4350905f0a5e0354074844108e22dba7a4c63916e214fc5038a7116e6412c3eb903d0fa641fc0fa8f9d16ea13f40c781430cae40c426a8b6d0da62ddc34d90b50d922dbc2fc8f1f883641da75ac58d082905f60bd83d70cde05f440380dd81ba056231cca0714e22dcc82587d7207a1f542e187d30a6e15047ce8b7509fa03dc24f814b216212c401786391d6a061c33b87c1085710ac5b64eb5940e052c0cf823f20f205ac0b28e451e3e0c0c3b08fb106c608341858eb5063e3d2285fcff9031942f611682eea17708b41a7417d846605f285bc5352109426633e84b0a12b178c14b508f8c1e423634d86c89f373e6c3645077888611ba838c31f04da0d323edc69b0fb5412e29b9084a02f08b4806c30f068d3fce25990310b9e3fca7cecf9d1fff13fc0cf864b0d16173c7d6853f09663fce02484149f8f039c82f4fc5845a0d1a7d3d0710879) (ReplayFast.packedGroup 6 0x224e449816714e6052c56a864d0d1616e42e88997115d224e539814b0a76224c31b84b12016170c56a87d52065224e34585d1115e172c2e285570bde224c03b818d207a1f5c819489391aa234c0bc86790ae5109e2a2814b0a76127c036842711ba236c5af816b0cbe224c5c7835b1c5e3fec38d871d0c6e3eac3e08fe50f4e3ffc20c8ad90aae07bc2f585f3133602ec0e381a90a2206b422f8b67090a122c3509039076e0e1c5c2851b062e206423d489382d6224c1ab8fd7115d224e8308b7c884f01b4213889303de2d6c0a5899d119e29dc1ad83f7076e2da40d68b81892e02ec400499d8da626725adc16b14ef1b4c5b048cfa0f21b4c81e900f1339224e036842703e603dc801814b0a7601b43698b6115b606ac7ff8b810e5a153c7f285c3038e11448584427829614ec21381ef1126233c8014893829614ec44988cf919e264c31b84b10b861f5472049938d1617444578b5b00e2125c41448938c9a264c34585d1115e0d5c449442783e603dc801864d02961a2c2dc85d1115e109c1ab8b5b132f01dc2498d4c884f052c29d849f20f21c6c38e903d0b861f5c858854f084e10345ad4893a0c2265a213cfab0a8a197c7ff87c1084e2b52419c465200201b4449883316362e4c5398add0356059c53b900a9067052c29d883311ba236c5af8b8f172205ac1ad865d1c5e1a6c7fd871b0c6e1dbc2ab85f316324074364839d202a0cf4182903490673fd429d814b10660fdc1e2906d207a403e3eb90d0906707bc41988352006267c86c8ffb078a407431b8b190aad3fd60a5853b03e603dc8018ff515b62b44717871d0b8642c42068ad494ef19f483c8a770e353fd629d8b810a9e06ac0a590cb20b6403c1ce90b11fea0752865c14b21c641b2807c1ab029614ec82d839d03aa1cb47f28451038d2e060d587d314ef3eac865489380da1194800814b0a76439453b8b1b1702233c4cf81ef1126059c80586370d161744871900ea1cb237446d90db172129de03684652002052c29d90e503de29dc4cf88cf1701439603684652002052c0f980f72006224c80586370d16174445790e3031a41e403b835716b5438e0d5853b0e3a40f47f285c30fae22560e390b108a2153a449cadd1126225486d500fa01e22ba467c0730fea1264467500f80ee0632805c1ab029614ec25887b71f562b4e80783f68e53059c0d584f1029614ec56984b10f6e1efc7d587292016074a870c4430f161c8a86fc6370c7104ae276812aa1bb0f0c80e413d82ce06ac0a5853b20f23fec38d86371f5613ec698839d027a2d9a86cc99306b62672836cb931c5e2d8a80bc5890aad29de1e2901e94eb03cc2414a4b8a721f0a438c3b307ed11960368a7908ca2c6c53e88710da629ea438c46510e2292c539c3bd07ed21c62328b1b14fa276c53b8a7921b229bc53990011a623eac3e984932185119653c8a7713b640042328a7b10e2292c36987b914f921c653689db200229dc53c846510e621c4867869b202e29bc4ca8fab0fa6430c242848914ea183c3648b190c49405e34d887310e20ee47f3d01d0d9a19a458c9015104719542ab446594da14cc439887121b629f423290170c9a1a2c2e888af092e41b2232c65f02d61504299849f21b229bc0d983ab132a1cbc7d58fe70e6a1f4c41190c3090a1a643cd85150d8e106423284410bf211ec53a50db8d36192433187250d91436643988710c9a155c34585f30bde17442e29087062e15ca86ad0d51421434e8698b8ca1af0eec1fb48cf8faa233c3eb50d58da6283a869c6d31715434624b90c2a19f29ec3698a7ca19b102429750cb83aa43261ce83f6a18f0ed41fb50c58c620e1a5bcc60f16f1430e299854ea17f183c23d50b787861b3285ac5331f32265284cc40d1ec1424e11b8024a12316a42c58572a11706e480c413d861e40641958329027a424a20fc22d04e9002e20f800aa10708bc13950819f5634c22c8c59120ef177c2b9440b81ae102c239506d80e220a4536505f81ae0432818c0d703a506463eb903d0fa61dbc0b5818f0322050c035832b04f20c14111833e9a6306cc698501792d207bc525500382d6059c4c981ef15a140068008a0b09ee2e22800c4f109d628327ffc1ab212d3fce0d581d481bb12b406e846096ef14e47ca80dd09592d663918fab20fe10fe5ac81d280db10fc85c806c96e71f4c2a74b7181ae38125b6c5f308291b4635386d082af1e440ab443f96e610fc0a18b6d16e22dd629984eb092610346bd4b198be62c625b7c4430f1529c63308634901b011420941a189ca068221fcb6d16e62dc429984eb00da124c206854f0fa61f543eb907f0b861cac2568a71010a3f5c5ba867b0da610fc5bb806b0d362dbc36484d510193f5e2e88fa496df17e43078f1f16dd3e9e28185d10d213e760f480ed81da03c40124f99a022153a7a4c08b03393a0e34d8e718cc61b2272bc31b0c69393e05d8dfa9c8b134c27181a29c83125c2a74e378f661f62718c17103492d965b284b09af742c45b2c5c30faa153a5acc4c908e1281e2449076932b0eac0d99088881714440e941859fca071a036cb731af6102c5038a7100da26545b9904b0faa1e9c0c28b710a7e14dc27b80bb100214440d6845f16ca17ac40bc6a10d6d102e5038a7100da26545b9904b0fae1cac40b8b75030a2dc429f853709ee)) (q (ReplayFast.packedGroup 6 0x1b4c5f7517f97922f143698bc6a2fb0b8413c517b8412081c1c551798bd215ca3cbc1fd0f2d324614d8c90a2ef004c06850f9808643e28b1d163042545d60b0801b1ac145ce52386d7148545c62c7916f8086088261ed16f188a31341578c3ca2df45bc64582b5192145be15882bb19ad45b636b8b50a2d706cc27d516981821ea627c87a8a2cf163c1389165807a08828a8c26f22a1458e37c873ea22b0a7c88a46e180621b828b0c6d31519457e16983f6a2bb191c2b9515b92ee25e48acc6d312e933a65508aa30da62a92669ccd319d1455e1ab8b84a2ab16bc11e515380be016c17550938516424a628c0d718a145462d7805f0479451601881c322890bfe23282fe8a43148428b9016a29f049c313514d8da6299a0d3c1a70d8d452e19086b4a2930cdc52e514789e62f7256fc3a9074e0e8c56f4cd387da0fbc66951458e02030a11dc23b069933a667483f119ad450e53386d714d545064c3898d0dae264289fc051225d0c261b98335061144f619c8226a277027c141513980a208aa89bc5dd050544d6029912ea267017c01251319fa6089a897c5a5045144b62ee9112a257014c2d08228a25315442ac8984a24f1f4c86151258b8a3fa2861c4eb2185448e36b8acaa2432cf42448b38a23f1f3c3a65113a2260be288ec0330419446e2818690a23300b47bb5115813a445288bc59b082a00fc13d51158bba0bf4889c46505053f4602985a105fa3f441145111813a0a0a807c3c1201d443e20d848d08e1403e0f7900ea21b00ec08a90e4a21713fc29f864b09654426305842108f5441e2c6803f02a1417e245905e81bb13b406e45bb8cba16ec3424e9b9b9a3a9415f8f2e9a7f00fc75a4d3385863efa2cbc5930b2e155a3d4c4930f51073e0e78259049a099469941cf839e097c1238d3e839f073c69b4dab9b563c34760829b1e5936ae6d5829d055e3a6a6d5ceab05463bda6d4cda91d8237c41588f2c9b5336a46ea82af1b5536a615d82b51d550a966d48ebf054a37ba6d4c2a9054636a2882cf0b1b7e0aec74c501d866204fe09f831c8c2b407434d8614a207003c00d8160a203091c1268ea4a1ff007c00a80d0a1fb0d6c81b50fb807a43e62ca822096cb13ac5b250f78d02377a87ac6811dfd109e2758426a1e7052c829444b88961cb2878c71d21df3f940e246739f2e072a0e7c2531d0d073629e80c1039907160e28509039d16ae2d586728ca714fc2f986530d6143b623990eb8a0e153a874cdf70cf637c2873c04521cb028406550e3814a032a23cc49d0c5211e43114f9b8d6e3e6c35a433f83fa080419f485590aa1f5286dc5c70c1a189a0c2c72d017614f40c250d989fa063a868c289059914ae223802489c7120423f84e30a5607a27cdc69b16323e6a865c0df01ca0092860c087010200920edc1db20f1185630a86cc8f53103420d85330f5142de31b90c0a16b06e40f2506d8a3e3e420bbc1b502ee078a82bc289059d225627585370e5a3eac7f285c30fa62252829c4eb0a76125c05d854f10021f5428887a70b86117c86f84b0a0a316fc03d87ef8df21fba819c6d3179d408e01d80caa0331b4c5db50178bea1ada808c2890705403e07381e49b0b02ec6c24b85829613c40d58b84a01705ac0b38a4ca00f197432d8a8ca0070f04800c0e703cd2dde30886228f533e545bb87a91ff71cac33d84369feb14ec0b590569b3b06ac27d4d4d8bea155a06ec539081a03725c2c16d204642225bfc5f505a12b5656a8b8516fe3bc415d8db4970b0a6c15882af1b752dfe15182a51b992b5656a8ea51b3e0aa47474ad595aa367415a8e9296b70a6c15982af1e1d2b5e15182a71e5d2b5614f829d1b4529de7998ddb05523bf250cc533200d265e27a8996941317d41664a058da628624f5c167204613ea4cbc4ef09fa28f24c9c5ad0b56139a469c8d308f9256e51f84f71825234e172847a919f162c0bc48558f4e117a2c5c58b202d03362fa80cc90a705ac0c748338cb619745dd47a3876a3e3a232cfcb0ebd0f1627a8800827b01b4232813d14162e244198ad714e607bc4cc87a31716235c46c88550d360f147f347a38a6e2d7432689930f461a2c03985d1105222ba419cb89200220cc86b8b5c906720cc5c5885310ab1b4c5c648538d36235c46c90dd0cd22c642ab8655202a42da419c53711ae236486d8b8d1ffe3eac3e9854f0f47124c5bd444b9fca072a21dc1671a621cbc33e903d20f104f6232806d027a112c8008a0d0876280c58d8a11119e2832225d001141a14ec2ab85eb0f461f543d388330a764004506843b14062c6c50885570be617bc3d187d50b863f943e98541093e27ac0d588532162071c225878b0d2a1a6435a8a050767147c1d9901890a7283442a885302860cac18986d30ae6283c449c5c50d1510ee21d8a111126233e369864d141d224e21d8a110a76155c2f587a30fa61f547d587a71ffe27ac419c1ef12b6125c05d8461081a28223d1c54f0926282221dc85310aa1a6c86e86691632155c5bf86cd078a0ee44f58625140a121485a4427a022430a09ed00108ca01b4419842714e6224c21d8b8f20022b6409e867d201510ee0a590010a762df4326868b0b7217444578077081a42c43de87bf0f461acc829843a91274004539889307ee0ecc3698545029614ec24f8adb16d206ac34c90511a61) (ReplayFast.packedGroup 6 0x11d639890ed0f6612fc23a4adf9f122b7a2ddc4f90b75495e27592569caf19ac72b51d389ea474a0a2c4ed028908ce1018232883b13b420e506189e241823b8c4870ee1437633190dca4db13cc24c80d724d949c627f864b16391ed62489261224d11ce06b87b508e549be3538e70a4db106c875526189224982935c41b24d3197c84b850d0f811b461e786d0a4cf0ae46d1498b931601cc5a24e179b06041470b45618ac218ea932d0cb025920a603b8828a4c7172c3455261a0fe3eac06b843d83b2075c264843ca4bf010c902525d8eca0bf2866c4a32199496e0cb8278a4b3020c3b5500d846e40328d7c209235d495e29984ac80d308bc034525585ea0bdc45752539dde0aa46e5440b81ae102a928c0ff1c31102e20584c908e943ae3988fab0f661f4c8758470a49f124429a854f0fa63eac83f924c9c8314d472045098a12153a1dfc66f077e1b3a926c443087f035c21f524ba0fe1f4c84250ed8e623eac3d987d321d949260928628a48f10843fe4bc587262f12922c23700d1490e34d91f6a48317e4175523f8356422281ad03520290a4e36e8293004948f61c9806ca477052c2585239816204a291bcbc307562e7a91ac393242d48ce2cd84baa4632cf43698b408e9b1f443a651d1878e47420a0c155028148be15b845e825304a409980d5090a11c27c4c3a91f1140461879010a45b092c89f43df87be0f9472f4e75a05a39d21c1c209040e0e0a8f1c53f23c548ae1ca9216a45303ac30987fc8873106c2438438a44f018c11e52258d9214ac80a47b58f6a1cd40e95223842e4342910cf3d05951e863d08378a43f016c012521d9bc2072a90dc2890595486605d840d100505060dd8140833b02240ad819c8ac3158440252178a7a03040e5506d879e41b290ac0c11405484e182832ca42315ec10a520f93b6085c4ec520b8172072a808c3c7202147ae20691eb1e3f121c78f4b5981ae110c5ac81caa3d747ac905520d881a482e2778539095942f61e390bca41342e460a520786be0d54597520585860322901c66f07961b422c9c5930821457632a915ca403184c23f45e78bce11228ffc48b1f2947f67b084571bdd04463858110a3f717ac22e51f9845a40328fac54723e947de33786c8a3eb110c06b848b1196074c26287c30e5947ce2218a4aa3e30ea41d28bba8deb1e5c02886f4a3df08b48e051ed842e2dfa8e4c69b239240ba8f5c7b30f79257e4fd807512bd104e20984110b3600fc2c6827aa3d3103450f45978b2e104280ed01d0651479e2c4827a8a0f178414b44618406081c165445d88ba141c23051e5a3ca0ebc1d58bbaa3cb2f5c1d88b96a3c7195c33b51e189aa135c1a651df842e0b4223bc4770a5d4776520840d146d18f631e8396a3b70d0c18e51d982ce40c28ebc4d10a5d47561828326a3a713bc27c8bfaa3a30a2417651cf8c2603ac23f4f8d87723e328e6c77d06f1472e2498bfea1270bbc84982ec883f085c20f51c996321ada8e3c05f012146be10183269f130e941d08b9a95bf2b7c8d78af49197110c06b81d3119611c23a1c3a102ce45ac7c48742a01b0f1c80651c58b8e173435151c39d5a2b5c77c51c1842e09ca8dfc4070946139a6edcddb09122a9a79ec0c5018e00926edc48709262aca0a0c315028105be6ed84ab1b1105060b781409d4f3ca475382bd1e79068626a81a080d305cc03451bd841208141a64f339e523ccc2558e3ea35f0e848d74a4b893e292a8ddc8871112009243ac87710ea00920c3c187086d46e61ea866f02ea42ea44cc331064e18c418e40ef81de3e4a44bc8971132009285ac3cd21693dfe1e68f7ea36f0e8c1cf8a8ca36705ec1e981e6890303ac30c8480828b14e40a251af873e0e8c57445bb86b216ea7e8c24d1fa1429629e90a480df13b4037511189fa46ca845c29f22212d962998b6495af0a6c56b495b932e256a801c54b235d0f260f7900284230f2484541fb83f608426bdc4eb0a6635ea823c171208d46d635090668a570c5c81a4423890211fc211852a84670c3c10d82190465411e0f6904688df123420d846e9043110c41051b38cba0d6c34247d9892e11843ec90c2a36306e40f041a583d605c40d28791130546be25184070a06198c273502da05a0f7c1f08e5ca35b3d4c6ef84571e9d46ae3268556a33b13dc278893ca20b14b435b437d8da621a20e7c1cf233a0df474682571a8d0a961529104a353174413c5081a1021eda8d3c37f0a5d3c0e1538f0305663bba153c29b054e3c8a8c9c66f232524a624484931251215629a84890886215486147d98f561f628d2c49b217d468e8d186d90dae255a8d1c92323431b4c493519f890e426285fc409080e42fa8cec1cf1aae3aac1228ed6a33714cc33990c2a33323ec8cbc5032155465628184a3080e199c8c9c17509cd109e21381d4a3231014885518f818207128c6c3bb0639462e1da83f8888f0f0c82d4347881a246a11ac931081a250a119c347046608d436e86ab070d0386070844708f93bae79c8eeb049609046b991671d8d32462fc85b90c45204e278881295a32d8c56883af16ad322e8c483f69913322c6488cc1055e3222648c29d1921322e66b8c8b054632e28c4c3b5058d461e16382eca30b01140a8c59302a1420e24a8bde8103020484151838c1a181c2b94d33814a34ca8c0cbf117da)))) (q (q (q (ReplayFast.packedGroup 6 0x3a0c470908d11be2c6434d86cd073a47dc5b0864921361ee45b48adb036605b421384850c491926337864916f2195c46b4b798c9219bc5bc844700da1b6446f88e120d62c648174b798c9219bc46bcb8b0db24b4a324c66f0cc63a0c2fc86491af242b45058b7b211e2de49258b828c93192c46c88d70c913fee1a992da8cdf1ee433747b19ff61ec296dc16b25af0a54812d02520f119be56c909b16ce19bc331901f20ca19341ce8a0d14f235e48b58b890e5a052c5be85c3028919be337902ea5a7111c036466fa1362d9c56c866f16be0eac5c788dd11b62c6453c92d517124b5c969844701094b6630185e8a5af28341ad9272a5ab195c83552d394f219bc5af84e509aa2b6484d8b6721722e2429d844700da28cc7e481430342068c04581f68e9f198c3a752d19dba096476941d383a61f4c261854ea56b0fcc7ef8f808ee310343b84ed19d9a3b541b88ed0a49714d49254b79a56a124c5bc5273835613c493952cf810a29e2966c8e50da62382965d0cf14f14b2624d9200a5774aec46f4973803e008c0df90cc865f195c29f84bb24662db44b9832e970f44245c352c796c62d7a962d0d51419211629c8844a5872b743698ad8a583058c1e450ed8a7643b295fc53d16b14af6812885296c72d843698b62a577236c36988e2a57306ac4f5479587e61e548614f9b8a7e1a6c7cd52b78912412a95ac48709122df2959d03f10a54a3e29a854ea497492c78f47ef809e10cc03d87ef0b811e1602287848b1b16346964287813e119c947828680fb0624015807c8fe31fc47e752b1866e089a207c037081d4abe09c9138a55b3f5440252ab86660c7288fc5a100a6447a01fc03f16d94aa605e92aaa54b45b495492a4a55703044bb52a99b220ad4953c29f1cb536466ca829d1b214a968b68e591b260aa472f516d8532033a403c7690ea91ebe0768806887b1ebc396843c96ab45b45aa529fa53e05128d9c0e723652e161d2835317094a8e29d814b07420e4440a52398836110c91c8f94999f02840664ca199a2333c19b8ca0a5431a7433c50b1829642c294fc7b720fe3c7a466c663119948ee29d923aa0bf02ec926870b20bd4a7600b80caa53714ec0a581c6a3ff14f405d91fe88570f3421551b18a7e14ba740c17103d646c20d2c5030349366e20684951b36203474052858112068a4c1c17103d61e44942898296b306ac05d848b16b14a6615c8d6ca47b022c0d150b581ce42d2569c1ab15a500162d285dd0009447e114911f0b79464e2fa8816a0130f4480f4f738926430a56bcad5059601b2538ca5b205d034e7d785e101a60a5a4e7c13d07fd27367eb8084939703e40c640a38146032a4e4c3a507422e624dcc209040e0e32413c54b232505ce0b9882688ef081410382ea83bf077c23b49af9e3e13cc29a9008933326645ad8ad71de126667528ec305423a4a0bec4ff0a7e05f24b9c01106390ef61db83bd0639257e340867d1ee5211624a841d881a1072411c5f310451c7e0f5871e8c87190c18b8a709087199c1a543b98772416a3c0c7811372431c4e58843139e1e0422389b8908726bc42288430da627343268f8913821a2c4cc8973019e17441c980c112be025468e49c18a0642ba28ac1b90a291e063c089cb0dae1b644e789cd0cc6423484785f9139212244e084f31e3e402671b854e9f1317d48d54781939614dc4b94515879a3e420c7c667201104de0b5835b031d036652d908c816f0e84221853d0356151c3c585150f861c8c39a87810f5e072c8148f89200a0de478f8031016e04dc06c87eb0dd61d6283dcfe5242d193e32785890d1539d60bd81e383c641ec0f443df9cea40b41ef8e6ca2f30bec3b08747226944ee1da829694670e4491e498b89461294291852522f1103e2c1840e92bf257c4c5807700e227024afc95f14651e662ec913a881f12ac20787990c7d303e6088beb0db2303a94bc067047a01942735083a10626ea94ac017001e0242949c2c522cd27c672f82411ca927be4f886d313dd023600b800f011918ce3178633065d4a46316830aa51f036c3838758a51b003c1458220a2730cdc89c40058452001414146198a5a07a2271c3d90c3203cc271528b87522052429c35310a54a262c685d2a50f14d424b9084a10303a424d9080a50b04740da81e0a49b41fc7d581ab2499038e0b981eb01c60782941c139029d4a0622284829ccf080c102827290ef21e443b83ab10d539267338e48a2733f5437991390ab60c2a93fc27f1f9a089a933c3c107f942060b8879103c204c40da89829b5b041469742bf857e36b221dc4f10a7610ec840923aa27b092489e45e58bca0a5a931c485084d3ade33286610ae63fa49314e9b8c1e3a0a739c0310386030a728cea31d6e09347444e499c8e39241318e50857f0afc73982af056237ca739c2bf1bae0aec74d42bf857a0afc1598dcc9b5b36b47398d9f05823a6a739c2b724cd36b67568dad056a3b0a733ce6704b209547394e679cce097472e527d8cbe0d0293dd1830c4549e67cb9084887f41fc7d5843ea4ef150c29a8b6ea0d714fc34d86b08e97131423487c2897f1f4c25f40b388021d143a586df0df202cc03d41a5a0d606d40d252758cc63e9a939c14b13d543b60a588149f1306cc1d081d68a1305d433391bc897f07640eb84c30a11102e83f8fab0815) (ReplayFast.packedGroup 6 0x18dc0c341cd82c606341d9886507ae254c34c81cd03d6222c4248391035a150c221853d214a1c8c3c5849f120507361eb89530d3205c42a1888b072206b4221853d164a404c49e8143093e1e2c39181cd0f7523be0b188a690bf442c451416390be058c36b84b71159058e47783a103661b5c4948163096e24620b1c42702c605b4801919891df063442f885103660e84202892922161b5c4308869084e407c0b683d510ad217e36b80971232224449481ad21861f547f2922b0f773e2409f43d782e2400a0c6c9330a9a06340b184c302d60f5c47788f310be24f43dd892c91df24cc0c6816b07ae058c36b88ef052a3f943ea8929218523be2a689190cc646fc27f8b2111dd06360c688ed031a240c0d689291f12412c09f87d511733f94915418d926613c449b833307ae0e440d68813052a052c29d92d70c6e1c9c7f284af06ba40f43ea868b031a174445e88b90862430a1ebc88b0dae0f5c4484937876624dc44586d711223a0c49485f921861f4c83f8f1f110124de1c881ad10264b5c31b835306ba32044594933926624dc48192a3111524de80d8fab0fa624dc4768929209524de0d983a11dd524d6244928e92670ecc202910b114621ac14a8fe5114e1f5495b48db8dae222c46d890292331014885894292071014885893c91db101400a8023003e006488591ba87af0054011801f003221d41eb901e910b1a8456e485f89fe199c8df44b989fe194425c43b3910a0ecc48c8f4710be101449a84f70dae1b6429b8939126e442c4948933210a052c3ea87d71fca40f48148853120635d44764f47926a0ecc48c8f47126e1b5c832893894e719445394f4787661b6448c4add8a9a06e486643b3876624d2450c69b12e50ece1d98937088e2282539c50115b92286369893887673d1c53988a1110a0ecc48181ad232224cc58d91971272217c49a83af1dd7059c7754f4794e6228444283b3232224cc00a856f004623b418e864d0656050c0b0906512723c9449a4a738766464453980230ade0c7400a864d065629f40b04d9f83de46ca420c1ef07fd0ece442919112663fdc49c907d076624d44768d9f10be052c82988411e4a22845b4c1ef16d13c960d588951ffd367e4768935208e22840d58d9f02da3bae49484269bd3199c2a6817b237d06160d581851fe5367e49c83b111d935f62eb85810bda3ecc88c4d798726482a591c51f220918063508b228bff17fc2ac8600919f233c35b4b2396461ada259c53f209a12cc202857297173c8433e8f46970f37a43408e00970704940674b818d023c92386c70d02252df616c83f696f7176484547ab8f56116a592c15d16491e768c88b788ddf36c46e582431b3d10e6243841b093e14e420686ef0f8213343d3879d0f6610e23f2d0a7210d159e0fe85a50fc90b9e69c824b1d1506de0f7854d01ce42d480783c905ce149c0db84d709ca4a5c2b385b1052e0bb2173c1ef01ce42d480782e705de06dc84a4b69876e0fe2507c35306aa283a5b3c2431e412d8e32392a08ac348ec85885830ac119ae31b923a863719ac18d834a95bb057425c4adb82b6068253cc17103d63dfa4f5c48b20bd273e3d2845e933f05c407381e0933b1bc488c499b808245d221cc43900d648e2399c17b0cce1cca465c50d0f3511ce29e81ab0a8a110c24588cb206211cc262872d0d7e1f0a4b4c9cf00d9236e29d814b07524a2c1f6927291ab02ec6be48c7881a104c6e8444b8a7a02ec0d5844b1ef9199693983ed21d9061e276840d090e106c0c3464986a63fd20c8c1ab102504fe46d8649118e19944cd813f118e0ffc0f68665032205b446d88d50c924b2c0d581f112d2125c864842691ab199409f90b911b619248694665827e231c1ff81f12172236c8cb864d23563e94856864f0cca19847eb85ef0c42165c46a857311b3082485348d5915e006446c883511aa455424b840d1dd5231e46388da9337435c5b148db93d6431c46d8b8f13d619245c8899f16be197c09f8b67075a2b6c56c816d0366237c4cd90b9171229e47ff872d0e5e3f942e19041133a0c145be833d0cfa483256dc9eb027e29f60f6926691b7237446d89c1027d27ae32488dd11b604fc0368fdb259e27367d385d11d6e17bc3038622933f192409f90d700da3f6c82c85d1259d26761a48143065618dc9068b7c897f035c9369261097d238e13e91cc91931994837413f8c9204fc0368fdb1192273453c48c9827e231e03686490dae3f6c4e68a7c827f431c09f41918c924b0c56d413f933a0f741ff813d118e19244648a1109ee2dac47188e520ce1a7432b83331046478c5bc8179028604fc5c990870cba0d6c2e3903703222b7494381ef133d23261ee83ff027a419c34e8657133a231c19986490da6208c8f18143027e057c194822119022da496588c909ee4b12464c6d307ba0ffc09e8649035a232456d81ef170225a24cec3dd07fe04f446386491722283453c8b67035a0eb40b588dd11b62de48f18b8f028613f41ad90d913d61c7456c8fe503de0d244cd4969933a267a463d0d7118d232632492c5259a4aec3698d311f561f4c867904b090a208c833852902f212245c348c78c924b1c46388c916f225a45ae4b798a7e13fc325904892d30f7425489ce91bf07c41ff48d783e225a2324d2d30c221922337c16d0912109a324c66f0db2)) (q (ReplayFast.packedGroup 6 0x21941b5837d12a60ebc45383c9075a367c47943c983de2194445801500460f240b0893d02960f0471643c989f6135c1e443af82c60dac0c6834910ca0df44a9865b0d32222c29e83b3088606b42a1856d003e059c698843b075e1cb439787310e6a24f43e190410f66209426286c7125a17e4243865708e2353406a829712650df6445854b20ba416c58d869b114e0e74479897306b614fc939893c82c70d240c6836b076613d422a816306fa10f42a5905d20b61a6c1ce89730a7e11bc247d16b1f5611a2237c4f5091e40fc49a443d86fa13d436989350fa63eac21e8841115910f6864916a86fb111c1be4163831a058c22383be82c7115429b84f5069206341d984910a9e1f4c7d586d308de058c434905d1636215c42841638a6e13d4248854f0fae40f43ea85c30fa63eac0b1843d091e23944a1866b1a99123e00a8023003e006482e8b1b114638bc44b446f8a6e13d4248854f0fa63eac1b5846f02c610f429f84fb09a2123c82e88e5096b195c6a6448f914222b2237c36b10d2152c29f905d114111560c686d3088e22421a4c34911be063221fc6d312610ff60f883fc878b1b4c44843bf8da621321a4c18d0766007c00c849d069207b447780f5077e21ac418889f114e02ec3d483c511450efe00a801f0196110c20283bf0916035c21f8d831c521f4c22a80bb11021fd444543bf8886212441f84f50da624d442687d31f5641fc4ca846f106e17e41df4349893a0ecc202801f00320d2424781d101ea1404424883f0912413a247c349095212740c6848f096a21ac44f80bb1b3512d6933818c891f20c442486d320ba21321a4c49d0766123c25a83b3003e00640e880f50a0220bc424853709ea1224369854f109a1f4c1a48fab132a20da280c48b16e112d61d9849d078a123e00a801f019624f444487810912123a1e2c3b3080a140429f84b5028624dc418848b078924de53e818c878b23bc43588a701760f12499c2eb05da088c1dd88f306b649f242bc99510ae10f441b48eb9e223bec1578e9e91673c2c77a82af1d3121867f290a490571b544a9467383d605c433948278176466a27dc56f0ae215ac2b284fa8e97103449e467387b2400232cc1eb236512f62fa813e8693128c2038501104d06360c681110692063408883b3097a0ecc0c685430ade15c42b585650db21b5449688a712a613e420d81b30efe40bc47984d50cb205b47be872f0f36127c49e84fb8cae12ca25ec94b115224bc8d184f3036624d43e98fab0efe3df447b43498692252c1dec7b923450d2636c86d50f72254a191c4f5249d063608889230766247c27a8917091a468c29a8b730d36245c20d8fab20fe281c2fc91f711d226543dc889c822312f40884163835a14dc82580b9072619ca088c3b306460634248816302220d2434c8543080a110c29a83bd10ba42143ea910b1236292c0d6887c877b0ecc191818d0922058c08880f706d60a9620280150ada007c2b2910b235619347c480cd19021a2c1ff829704421884152813c831b0ecc0b1811106460d242b780230aca247c43289030c9a063445383f71f1232041de87e4831b1a6407b818c869321a44a984910692224221ec1b323b10d260d6904b0faa3f9425c8348864704441d98323087a12f4434884d12a6224427d904b0fa63eac4208ad3115912e62028143029612e44a144fb891a24c225ec447087b04440b1885d123e0ecc43e8917080a1234885843c864704440b184050646247c42e887d1252442c21e891688d31f4c49a443d9236052c1a38d7a86470c8c21e80150046007c00c83f707820eec44b4323864611a421e84bd106212fe1e083f6897b12f4420886a897b0ecc34c84f70cbe0eb4299816b0a8606b449490850fa61f5440f86c70e961f0424f885f03de0f0463f4469887a212442088a6887b0c8c1d990d7097a10f4299865f02ce0ebc0d986990a86240c24f84f11a621cb439787350f861e6c41284690d8d10f61d781b3087912f61d781b311e610f627b84fb1f5614cc3e989290a9d0c8e088882b0222435c42b832310822142191c3ad022221940d9816d080a24a4885842710c10446088836b004615bc199831d0aca3e247eb864d0fc9073608291148223073428181630766007c00c8111107a23a48ca8de9113a03d40fb8c50822304440e683b3002a008c00f8019232e23cc41b849124ea29f447d88eb112e0ebc25f4111839a140c00a8019087a29f408881750cce2c741a580910646068a088c56b003222cc11e883711e60ecc00a8023003e006407a889702220ebc86e88fa8223035c2488e1b1c1e49841278249022110f60e683b3002a008c00f8019073a0eec4798837092210f40b88897097e23aa21ec1cd077620dc479839d07660054011801f0032400c47d8699087a0f0444b443d8a6a110c24885430366035c21e924f097a1f0a476cf991fe5217e202885e839b0ecc0b188df039914ce299888b0a76240a299c5370a6623b2477c1b3035a21aa0e6c917123e1014885891b093e21f40d688d520fe49dc0e68f1e91ab247c246912712351a5606b88d4839b1a5434c85f91ce2249a0c6c4430366150c29c8a4b031a1cb4698884c831b059c8fa4163839a23bc0b1818d0766219449984b712a524ce4818699088606cc2a1853914961cb47be88f30cce416485685b9125a) (ReplayFast.packedGroup 6 0x19d41de81490da604440eb905d1225075e0a486d3208e4174448886916d22214426853f21e6250a0eac1111136075444e81490daa426c45641d58222431c44d418f8916121c41f41858356075a0a4c2a5031e0524088890b114e06144a98ff7123e07541e588f31206222c5c2906510c907560c78111121605240c288cd12a5069e1d8865f034e3ffa0c2c18f0692247c15288a70222242c0a483b31206222c0ea85030c9a465c8548fb511e605b41d8837d0286061446f884886fb06840d181f100d627ac42441d5914e222c0d58533095221940b3919d06fa075439685c321621d2c496437d914e0ec443888f28693063c15288a70292222c1be834911e50df60c782a5114e05241be88db10c90df66699194869306ac7ff872d1fca48ac7c488dc854b063c0a481110766005400f854d054a0d24485884906fa21941eb919512a623cc1d3888b0196122c05d83cd093a37e21bec18f054a0d241ee8149030207e4445818110920054011801f120612a40a58161019636121a4c18f123e063c08883b712150a960c78111054a242c5b4891e854b0a94088818f216a242a152c149031e07ac432888b054a23cc1a9816b1206418449642a5831e04447e3890a831f05241d982a5031e14d4244834906fa0ebc804893109e629e47e3886911f6224484284b925650ebe1be900916d2249a1bec1110766244c4808489135e17e4741434987660524152818f02220d242a184050dae23fc0f7910b1202241c27983470d824b0421c434982920a940c783490dae06e42028015004629e41e6900f10ba21f48858f911236058403690ff029603043618d8c86931b5c1d98b69080a442c48b8f1f20fe23520c7c14902220ebc0c7889b24de22b4863837c831f0ecc0888149054a24a41d7854307920d24937818f07fa245c49388e9083613cc0b683b10cbe24d43e98fab0f82143484443fd92521b5c49888fb0a6a13cc2a787d31f563e04448418fa4de063c27b816707fa102c36b8931126a106c3e98fab20fe206c06a90bc8817059c36b8931118a14d403b835d1aed0ff60b384f7030200542b28019122e106c29a89350fa61f5c7d5907f0e56206c06a90bd23a222dc049822100ee1e1c6bb826304ba34da0c7c3fd10ba05d41e3818e87fb49bc36b919710d10d2647f84b706910f261e490c712010f2627990c7126a1f4c7d583c910b22b4c43c43c987fa0eec1ce88e7247e21e21d7c111076617e41d789290766431c202910b0bf20f24205907f0fa624d486184f31255102e2fc8f1f0c221b5c49843c9922e246c78f8e3721850ebe480834789e63c7c83f8468854b05241528019003e03d41d7811107661274202910b09220d1c06b8e291c0a0f24483840d12010f2686381f6868f101400a801f10be227c20680cb1c9e21aa152c149068e431c152434782920ecc1d78491080a0f2429a910b123621f4275854f0faa1e9c8ff8347122d0f260a4840522160ebc1e483b309221b5c48c889121861f543d3823523fd05a62bc816887934024152c09702220ecc1d784910792102c15288fe881704441a443c98222244c53e86d711fd0ebe0888839075e0f241dbc3b707ed0f261d98489080a0f247d587d32186442c3c043c9875e044441c8ff7109a20c443888371ffe20ba1d7c3b3022220e441e83af10621224202910b0f02430c3e987d51f563f9441781ab1f0248ac41b901110690ebe08888392012213436b883c86fb1b5c44e43498dae244a0e9c39d1fe5058e0a5885282930524088890f02c629e4454892f0766058c0a48111121e426c4a581d303e2468a0e9c95709e6106c2218543126a1f4c3eb8fab20fe443c78f80d50bf2074c47b816d0cbe232c84b41d3802a15ac2b290bd23a223042e982211c91058e1d981490222243c433894b02c61224447904b0faa1e9c7f287d31f5614d422190b5115206ac1a488f71f02074c4914349911e00542b291f92022088447090ff0182485c22f82bd1b1d058e43383b30292252c244888f20961f4c7d5816303de2b4c45441d38912412c3e98fab1ffe0ee44ab4163876604444878149129612240fa81b91246219c4a5888f1f8e039c1e688f703d205ac1a984d703b613ec49f41498222243c0a488a90372074c06a884b079a07a426b894b02c6219c27d888f21e624fa0e9c1491152212c0b1886712960ecc2488111121e221428a888f0a7e238482580bb20e624fc3ea814b10aa3f9415b81c4831b142c3e041499096058c433894b0766124406b8167111e06ac0a4904a82c7044448783b3003e00640b180f51152212c4a5849101ae223c0d581d30bf206340fb83491296074c2fc8f8d08e6255a1a4c4c3099205b487588f703ae480c361895683a714dc0d5849101ae11d420581d2831b223c4258015003e0eba0b1c94b0222243c0b1909b12ad058e088890f208e1b5c491411182c6063408883b307920d24433837d12ae34c47d587d3129613dc49a437d8692219c1be894a8693252c1a4843b11ee2c6c4ab8699069206cc85c893f093e430c93b87d28877252c0d983ab02da109c85c893e8793058c08888a9097e06321d7c0cb0d290df627b89350fa63eac3bf899511ed0d26246892e82c7058c1be884911160d241d98015003e02ec24580cb1092219400a8019011e127449680731a3d0df60c6834902c6))) (q (q (ReplayFast.packedGroup 6 0x331401b8455047e13742678c290346062450d83930c9a053c51787110d024abc663826d193d00ae65f8cb7197a0fac0f884a1230a33143a98c8708aa0b240008c6309ba133c666802b0956160c5158183034500063a98c870a4a14648a58000830708fc0f88753190e080c335916704d631546638c9f0cfe44ac956863e805732f429285190d721d4c64381f1031230a463d812103020b240c1400198c632ec1e48001047e32f41ee81f10ea6321c1018189185219ac135827118aa327c663833722561d243bb868106cd00061e4823f0cb6318c65d8139197a0f740158c9f066e0d943b987751faa1bcc389830b2506156c000822a80570f2411f865b1976318c65e8cb70ea6321c135826d1852331c01592830dda1de4360463d866a0db431e83068cb70f243a98c87042e318c65f85250a4e0e2c65d8cbd03e21374267813f0726196c19b8c9f04d609b461481a3198e062439a8a1c8cb71d4c6438217047e32f41ee8cbf196e0c1c379877306ce3e8c3408189198e459c61443c98ea6321c0f885250a32115435b41f190561d4c64381f1196e32fc61f82b5040612942518cbd10620b3c34a83c9049220921e4c1f109421a548838cc5197a20ac4068c3f197e1d4c64385270a4a136c26e865b18c6070c53284ab199a0c8465d838b14be0db41e48cc28cb71d4c64381f1007a196a1e4c3c9193e0d348a446958ea6321c0f8803d0942129c34a8cb7197a331c131882b187e32fc26d84cf18c6070c348868114d120c665b8753190e459c4578263198d20ae0f88cb7197e30fc15a8753190e136c267821704d609c465e8cc71056318c0e1883106423334347867f14f520c664f8cbd09b6137465d834d066e29b2415ccc7193e32f43a98c8709b613742678325063e33343478cbb069a19fc19b8b6083e332dc65f8c3f056a1d4c64381f11037085c09f41f1987e30a465b8105101a0f7465f82b50ea6321c25084a709b6133c41582cf043a32f41308831064a333440d8cc70d1e19fc63d898f03e2058240dccb704c2206a418cc29196e32f41308cbf187e0ad43a98c8709ba133c63181a303860624907481b996e1d4c64382030c36206c6658c9f1fba48b240dc4a50946206a415ccb7115e098465e480d997e30fc4068c63038632dc15a8753190e080c25284a3197a0fac03682cf042e29841318249198e209664f881b8b5e17da406c753190e200e29283250a321ad23ecc5250a321ae23d1c57b048e16842df47878b521e1a39ac4a10e691e66607848918311d4e65e820f997e32dc1578255041e1ce43af87528f0f1294251858920ed1d4e65b8cbf07d60bea107ccb704aa32fc157820d041e1d4c2c08cc88ea7128401c8033198a461461f474b859604fa39ac433101a3312360c68107e20da234ac161032e31ea32dc65b18f519ae01d84a3094e028490f465b8942129c0cb81608c7331b40c48c328bcf31ac0c48c308a67309c0c48c608a1731940c48c2a8a03133c8eb44f98e9a17f2264c29d1be50ab626482ad1b6a0aac6e642ad85820ab477844c99bae3be41548f2e898b087c19444b98bee205a248c4ed162d123624a849313a109760fd825d1ec911de2ee913f1f9a0a0a1c0c381234d05be0b78dd0830f14e40c344758d4a4b62034c08300d111ce27890b088e30a843cc446f8232439a234c4f12475115616490f8887f02b42f3443da17e044221dd1a5022110e63539224881711dc84943fd8a6a1f62095c53902550f2e7dd90a487930eec8a843c58a6e23b21dfc239069d0ef61ca920a876f00ec69143b38d52395a1bec2bf06930b4409f432387d20bea152c04516d90a062ee8753050109762c08f7683af075c12e8f8b04c609846a3425d83ae350476982651db9075e0eb825d049609346b1425d83ae353c1298f2083af0924128824f1aad07560eb81d51ca209241288eaa83af075c968825504ba3b5a0ebce891d0e098c74641d58482091c5b3418f8b0244620a4c2630b7904de36b86d9176e2ed474185f90c1e2eac24489af1745044609b81d502221a840a4818f054a075c46e42a5822205240ea8137031e0ee415286d311c90a9635081d78bea2c8c3d1418f923e426c8d0413783aa044409b81490766075c15281ab01820c8c1dc8349031e21221a4c1ab09ea493c1df4323923e0c8c41e41d783ae0a9643e83b9078a222a0ebc1d70912121c49641d781820a6487f81ab080a075c1dc82a50a7e474c1a4837d127a1d2c4018d99029607c4432437d81821ea43698942869310fc49642a5818214f422186a120721adc31b85eb08be1e9c3ea82a5125a13d449a42a589f2037449a90671279075e48f89170f5246d448d418f81ae110c29e818f249a2d6438587a5245e043a0eac14903aa1b6441541d5a1360446088890b0222075447f86d9029107560a4811112161b4c2238912826f04440eb890b03ae0df40ea81490692247c108888b10ca0a9449e814b09fa23cc09b871d1fca145446e8395231d0d260a481d706fa21940ea82a5111624f40a5821111e60d6c0dc88850a6213f41d981371fea1c7431b87a7201e21242458348875f005400c808f003e032c42e887d107a345448b437d875e07541be904703ae0524415891e875f1ee40ea437d83ae044448541d783ae07521a4c3b3088602ec31c845e854b14fc44241d78292) (ReplayFast.packedGroup 6 0x203c63c809106110856190829f013a09f42508ca71a0634146738249042a11dc67f8c31029e441c67d436f86d64632185c29f04fa08ae058874a8307001c0c18cdb045609fc14f809d1a06339c64791370ece0a0213fc3211a0908ae0c1827d094208ac13f8cff029e1c6467d427f8c6e0cc2115c29f013a08562bb8d0319ce44dc4038214839b167c2bb81cc842b167c0e6c2630cfe16f20c1c00703060fac6348cd907d633d40e1803107c20fac14f809d04fa128489b87550eb23ec43808e730736042408282f7223a07341908719185e33dc676826b007a0d9a0e6cc9305be314a0c1c007053e02740e685af030631dc63991371f821d742998c6883070a7c04e86bb101e0dac10a913703063f04670875d0a66336210ac4a5094e08aa0e6c007039a08541b5880e845733948ed8d08842b070c35d8031053e02740c18ce519ba44dc3ac870107360b7c62b41838d760a7c04e84a5094e0c741a18ceb1a1244dc3aa87591f823ec4380875d050239cc2998c93020a341c1908c330306342a0e6c007053e027425284a718ce31dc89b8fc10eba085418e81cd06860dbc636421584fa149c2928389076a001c633830f04fa149c2928389053e02c40368ad7042e08f463482df00be313c61082611fc5073604e829f18ee44dc7e0875d0eaa3ec40038c6704fa128463482810a66317c639832104da31e4115814f220e31ba003c29f013a09f42938525094a128c182800706e20e2c0e68c69064e0cac8d783eb0b32085463b91370eaa3f043a3875d060e14cc6308c730b5e09b44c5822b0bee459a10ac00706e2149c058852504fa0c141c581cd18d246bc195829f013a08542ce85a90b6231cc6308263066e49fa10ac15104170b3c09f41cd853e09f405881c314de0b2c10b8a5f053e027413f880f0eb20bdc8a24007800e082c8ea4151894a128c2c84007991e08541b98151000e33e41708d02800f339c18284db09ba0d340a88ca704920cdc1858375039a1ba494880070272089463a87451f962dea0e6c7490eae07342ac908a86eb0c2c19b8249040608541b98375053e09f405885270a46128c25084a709b2340c67c82cf14da22bc5ae881304320b9450180af00d301a4012430b866e080c25284a30b2a340c2ef85730b3a07343a28fbd1f96422c2ae830b027231aa0a8cce7053e027489b87550e8e05441838ca686c71c64656430784920cdc141c5a5044d073612492b082a3027414f91370eb217e410a8373039a087c10e81510b5e159a0a8c203013a09f40ff80b10a4e148c25184a1094e262c0a88c6b19f233ec018813908021bac0268283004907360e6829f115e098c1308cff22ce30c20e6c23f04d6073461842858e3233b210acce7053e027413e81ff0162149c29184a3094e08541e48737050231ac018813906c60c34183855f0aba0ccc19b8335050a1d54371804d194e08142d882e3047a02bc17080250432324a1e4cfc104fd085610a8d0286c71ba43ab827e842b0a7c04e91370eaa3f043ae83f10ace0854635428180660954106421586c63ec414f809d03fe00c409c8307061a0ccc19b83350aaa157c10a86e3009a0f2411f828087933f8c1e48c53190a0b7c6494567853e027489b8fc10eba0fc467f853384c60bea1e4c28104da329a140d155194d08ae1f584dd099e068c115880f184108ae14f810504c227dc140818918ed053e0c1814f04560f2422b8c36879302c4015829f059e22bc130845719e508ae015821703e30a7c09f414f80560a7c0c185830802027410184a109ba133c3c381f1047e09b410b822b029e050c25581a3141606242998c391846169489b813d0eaa0d4c3a38226829f09b411f802b053e02740a785dd226e1d6c1e48c21184e0c7c2b3862d18590f2614f809d020a0f220a7c21704da00ac293852509b6137463b8d03196641c418f838b19ca0dc40a743c988ee44b41f58ca6845730bc67a8477194907c6101878700560a7c0c18583080202742c781ff094a128c1e4822b18d233d4023831f0bba44dc11081f119b108ae0c1802b053e080c3c383c9013a179c184810504560c7c6358c7707d644b2115c18304061e1c01583c9053e179c1848105115e02742938525071618e41f5822a8c73163c10184a50946136c26e912d1a0633941b891130baa15cc2d7834d19660cdc593430980560a7c04e8c39184230c42ee9137063e0fac8898755185a03ec1b183710c5a307c1848fe118660b7c61345e78406163c25284a304c209246108c27008e16bc2fb8220879318dc25584cf09ba050c0d1829f013a128419583c903861aec53289e30bce30bc67a8105226e3f0c73945e78942098431c824906ae309c1a18a868793133c26e81a30942339c61885e704c227ea1b3c4ab006a00ac04e81c306ce39cc37f86fb0e2a3f040a991370302343c7f78c8286cf03dc8a9809085070b7c0574183830617d48b3422b84061e1c14c8583080207fc25284a318d6340c18f85dd19b60a0c0f8c62d0eaa1f8c2ce85f6830718dc3ec402b8ea6321c401802a829f0cdc5ab402b8a4a146435b81f10ea6321c22a82c9000232fc65b84db09ba32f41f5802b064232ec0a7916704d6331c64f834d066e19343408ba0829f318c3a98c8700560c8465d81390a4a149c1c5800103e20b2465f8cb7197a0fac03684a1230a)) (q (ReplayFast.packedGroup 6 0x136c0618031029208040c14149903600c6026809b01860524003802b006222bc16286228063136426d8299056a060c7db8c6b19fe165410a8cfb006208842db803d05aa30c462d81050fdd0526061809b009a001c01585270a4a128426c84db0292053c14c82b503063edc6358cff0b2a085467d82210b6e003c01e850718620b4c2198387168a12ac13f414f800e00ac04d8149115e0b1428c814e8293085c0a48183027d082e1cd8fd905f9060e15a82b91a01052610b80c3009a001c01584d909b6137426782150b6e234413581a30306052467341838942060c15a868119fd060e33a818312d1080610a82310b6d060e1b08a0f1405030e28c80c3029f149435b40c38136001c0158215058a171c31088af1f6e0ad467d845119f9026e003802b0186053c09c809b04820924646414f813609041248c8d01360924679814f0305030e04d8249057233cc14c809b04960904124823f191a43ec617409b8136030c15a8ca68187030c2508719013608046588457195908060618007005604e6162813e8187026c64282551949026e003802b0136030c2d781510272095412b8c2f19e61284883818388ae33b209cc4a103063254883813882a3081c25284a302a1060e2288457192e188464d40c38136060c0618c988307095412c8cf0827330941308c8c813708fc003802b040e082c10a809b030604e41458fb71a02115c67d4183813630c404d826119cd026e003802b0416060c11f8207056a070c04d8201064216649468139185a30bc1f5863d05a630ca100c2150fb104e625184a7007a44ca04dc21504c21f640e182b500620c8466c820102720b540a78c5919da026c027839b080234ea10ac207094a128c2f085950ae5082e2d7820b04c20994678420b8b5e082c61a8263185d082e11f80070056158c01e82210946129c103805f051600920c1c0070056060c11f820b18420984634420b840e128c253803d00be0094145928d1f6e16541054183840e129425184a118be096412b8c73184216bc883820b02a3178484f404d809a001c16e802a82930ad409f404d829200cc0268151042a060a10dc0fb05f9085614c8c8d18b2090407d8d550419060e026800700560b5c6524151830605260268ce7009a05246758c69000e00ac25082b503860f840a882dd00da31641fa80fb11ae04f20a8c207094a128c10f91828293001c16d802a809b001c01582db000e00ac103804d094a128c0a485992305052626d84dd000e00ac0268149056a0ae40a88223069e133c1f8868d1a0a33e41fb867d03ab0ce45d04151840e129425182d7196216548c14149800e00ac16b804d000e00ac2f18207094a128c0a485730436087c2c78151115d05260a4813f000e0a240154149800e00ac16d800700560b742d4859d0ac601341038527094a128c25384db09ba0d3c0f4831d0292085c80a81d51946329c655833506da2d5a0eac4a5094e0c740ea833915a1075666e8cf918da0cdc0e18a6c8293129425384db09ba0d3c18e832b0c6e0544003802b115e08740ea88af040e128c25381490516105a0eac4a5094e136c26e834f063a328c6538cab066a0db459341518492098c657414989ba149c0f484a104521d143a48fd50dfa1ddc3ae814907ca0ce417c8a5d165a0d943948ac4829333e463686e118b90136003802b0bc6081c05884a703060a6419882d1029205442ce85b104ea075410a804d11310856193800700560dac187837b042a0a046478c5f190a324c0e1833914b9085639b873d1faa1e24113913d19f208546364227994e318410ac3eb03860e5a026c4db09ba0132105cc7508ae31ba0c1c0070056178c103833105ae05240c181f185620ad46474149894a128c848404d85ae0b6c1a740078162001c026827d029207c20c1c27503aa22ba0a4c61d059d00ce019803118bd030e1318c8c800f001c0618c71094211442c98c6e818702c414f827d0415001e14f827d0162082c0038209009a0a7c13e84db099e1e1c0618cfd1a1a070c115832119de1a3c68882630cfe29ec10b8a688187001c02680b1053e09f408480c303861d2c104878719fe177c25284a30b2a09fc2b98ce70aee19fc2ce82630b7a1f3c92e40c3821208243c385df00620a7c04e84a50946030c37f8fb10ed2060c67f9211191e165413f857319ce15dc33f859d0291060e04e803102120a7c06187010ec602c409f82090f0e177c13e84a509460b2c10f85730b62060c6788caf07d6092417c4183830609341318ca483070fbc1814007809a001c14f809d04fa02c425284a318ce336c0c18cdf021239cc3808763042a177c09f82cb043e080c2b987870b623384651824d05f9085666f845319c5060e026829f04fa02c430e820a829f128438c404d8306001c14f809d009a339466d8ca3226e3f043ae8cd907d6092417d404d8616060c14f809d04fa128419081f1042e087410a804d18d233d46528cf7226e1d543ac87470e0248b47398c2f02120d9c142404d83060c2c10a81f1042e129425383eb009a31dc65986bb03860924684880f06de2982026c183061608541f58321053e027413e84a1226e3f043ae8533009a32d4657814f06c5013614f8183061608541f5809d226e1d543a381f1043a085c190827d094a129c2d28249245a089c896912f066603dc026831d06d6) (ReplayFast.packedGroup 6 0x1e74070849111121c42070c4f70a822aa4557849f0cbe1f0420c83f701c244ea388c4f70a6a153c3ea85c30be620a42488a650df6320432085668dd3111c1038a57155a2b04447899509220ec454b8ab903b2191406a83b50dd11c0680584f70a82118c08885351bb624d4221813f0fa61f547d587a708be1c04388912514ae2ab49358ac08e233cfc15a8f6a8e033d1415a8f6e8dfb081c27b814907fe14c4242849b0dea188422390d703de402c2a089350fa63eac37e86ff08361c043ce90c714ae265454b47019f56294c9348aba8dff2ab43ce8aa88dfb061c7d28aac8deb2ad4553879d0a6a2ac42a78f9f092114c61ff814909ee0d5c86b85570c6e185c242849b024a04fc08882bf0c72188c2dc86470c5e1a7c35b85310a7e153c3ea87d70b861f1437691110df6495c20686f5154d1bee5548ab91052174453246f5830e46ac55646ed95062a140c38a868c5f155c2cc82070ae6171c11083f7001e44ea30bc357040e0f7431286290dc2178c16e858b09a204b48b382bf027a21cc2d5c6450ae513462f180a50943431c14b41d78a6e030422f85110886485c1c98aec8293185c1ab90c70a0e02ac807844707ee0ffc1ce82d3099e05242428621024e0cd40eb82790941052630b90c7099e0d5c1fb82db07fe141c00d801721ae02ac807817f0152007c00782c71f5e111c1ee812d2402189c8b381490b5619143178161066105268b38207012605242e38269084a191409e8505187a139a267c3570a0e02a400f800f002e0b1c2f785f3040e40ec26786210ba2024c09644cf8d221a2c26784d10d5a1abc06945018d5e1402375c6a1062e191c31986348dd315cc33f82ef0b5e189a372cdeb1b9e0abc6d246178aae185c4118647095a189424290c90669185e30b86570aad185e2ab853709ee435c31b86170bc6189431184850b72153c3ea87d70b861f14234884115c644448d58b0c8c2f1b945918447040e403c30b46e58c6e052c5b284850c4a18e616d83f686af0a241ab4617961e228c3698b0d224a18a4311849b0bf22bf41a38b0483a7059c23487b707ee3eac0e945e78a721242256c2070cfd0f263698af486eb281450b43578bea155c86b83f707fe07bc16d8625024a049c24d8657040e17d42ab828d07ee0b6c3118111224a2dfc2dc8625090a111c1ce863704fa085c10a86e506ae0dd429a854f16ca1f4c3ea87d71f56170c3e284ad0792185c88891e914390f264ca89ef2222052c52b437586ea0f240c38a38879318e42f34375968e28d4555915715fd0d5e10a83c90dd22fec10a86e9182a28f45858ab7169a1a641ab92b900ee0dd40e18d1a8dd314d42a787d31f56265434a46e58dd21b945d9901917691b960c386e48dd32a0c5d28a13066a2b82372cbad17621b4c5d746e38dc63acc77f829b1e351b8e3718eef055e3a42371c2a3053a3a8a370c6250b5218a2368c125249216a431246458a7e1a7432286b48d773a14743829d1d151ae635c8ecf05363b5235cc2af05463b3223fc3cb0936206423f43cb880e0f2c0884695961e1b4c586468f94ae1b4c52c467f8c2604448c1466b8bea434232dc1ab02ce409494d463d803a45da31cc4690f6e3eac6ce8b07030e2bfa2f3ca950bce2ada30bcbd1152e11a451145e79566295455f81b31a621a64396854323e5164624983c48acf126c458455f8c9a224a142c67d0cf63c84142829d1ea1157653b855d1bee0a7c789455d856a0a746e345558b8e05e2299c12d05ba1892292cdb91b7e371c68b8d8707c236f226ec29f053a377c6c58df71bde34746f683e18cfa0f82264c529221205e225dc4bb19820ad462044bb853e0a7462642ad855a12ec26e829f0991137625d8f0f056a370a25dc2b705720a846dd44a78036004406844a1959e1b4c5664465894246c21e5c49b08f90a9e1e582a6882f140c4648fe91d6e42b2153c2a71d450fd601d80d087d70bcc69543e58a7e12ea0d1c175034613541a543e18862103a1e5cf031d220a8475c43c997a640cc5e843bd9326174a1cdd2171f2e24d21cbc17510850dd60d987a113290dce3698a94854f0a9c777436f93620db636989b486d7110c0954367821603fc70b4363851204fa1a4c6170cda1b4219ac16709ee0f12199c6a105250c2e18b863486130f2c7ff42f982da0f12168d21d07e50a2e83183bc85032724573839f15e5094e12989f505010a16782867b1e010a061ae8351142d09fe0bd83d31f39094e12989f913ea27fa129c25316520d6c59f425386a627d4598422b8d021fba113c6410c69087e01486f484370a8407f847108ca0bf210ac95b132e13ac2788a42841b14dc3fa420b8596080656a813e83070b344cc813e829f0bdc78d40c39aa2094c796409b82f6039c0f4404d8a062c72019c1dd023e07da018c09b006200cc061804d041a1ce43af80070056053c1f783e919f20b6410d8c5a829f026c061803100660134372820c8293171c0a8404d818600c4026814918be00cc04d80070056323c0e1818318a608040a782d51909080616a8274830703ec10541498062030c0a4818283e30fc4530418381620d220a4c0310186026c00381490055053e64e852509b61b2453583ef0d8645e464982d918a505260a8813f191e16bc642859d094e0fbc898828906662262061c1f100630134003802b09b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4852143ccd705523112015c02b1972264a107c20f050e0aa477a84511de50a1e6e98d891b9637441f08d18841f3c6c6a88e3f1e560f84794415f8406162c83391e302be05e42e382208007002c001820081b716bc913409f8cfe0ba2001c12f0016435c1ee80f707fe045c090813f21fe162c37181490bde186c31e82c1041e000c15182af11d622cc7088d4908ce013c016825b06ae003c00d809906ea108c2c28b4b1dfa171c8ae40038556000c7478eaf1c1234dc2ee809f08ce013c14380db07261c2454489e50fbe0d6c36d42c185823a947628e931d7e34e47058261009e027c233830101b61c1c3b142c1842a0b0414d8f311aa23854027802d04b6027c233832f01b50b067788d4b1c260954027802d06021d8437b807b086234b4784420f8292322416082a3041e0abc47588b31c223524233804f005a096c1ab809906ea16142c38efd1de61ab4357878486eb084c39b870301b50d5e12d802d1ac2034471d804503123bcc03c858722c50cbe38287091f621f4410985510aa617f2160c63d0556000c7478eaf1c1234dc2ee809f08ce013c14380db06e21c143848ea110121f442ff85fd0da616742a8855b0ae618ec3188eb080070a7474f8d351c0e0984027846706021d843ae86f70e06036c04c80031ac201e40c48e32855722cc14e8ea8842b3c2c14d8f2a83b30e4c59941d79c96396c14d8e5e83a7101c204847b022104be09781b1824a0ffa0c6c13f029326640a4818d053a0adc74e418d9d5a0aac747414993322d6c15e91c2825f188400580e1855a04fa005c3dd06ae06c41ff85570016205c29f813d01c20afc19083b50c01002e0d8812f001603860d883ff06ae2e0c268862480170ffc2dc835707ba038409e81b10aae18dc0f7800b21ae0afc8b385330936074c0eb818d235605220ebca3d1472061c51a41d383a6075c6e582b71bc9075e16082b51e45074e78d8ddf05723d4a0d8c3ff06ae17bc2f98055040e435c1fb91892276003c00d90c701c2058416d82d31132088405f862104e249920c6ca891766074c572414986b6304c55e81d31621015620384090222126c02a40e18a7e0d5c32282071f5e435c1fb83ff05b20b6c16983cb1046195c8338677203a05e40af82210b8e02fe313812704f1002e86380bf0a7e05248d582150aae191c4118637001603841ab84ad0c4a12141ff853707ba04f42a787d51fca170c0c681af835a48d20c6ca1f092228720a4c0bf0a7e146c28c851706ae435c1ff86af03de431c1638507002e003c00d80a902fe05841fb84cf0656141418e834509ce15a49648424817f02fc35b8c8b218e02fc35b83ff03de0d5c22385eb0d6a002c07090d707ba0634242849b0a6e193432b813d042a153c3e987d51f563f943d381d702920dd20c6c3570d6e141c00b801b003e003c35a820724ca024c86d85ef22b902fe1ab82070d421a742f28017001e006c00f80a5017e09a40c686210b8e024c932418d817e0ffc1ab86a10bca1a742f984ad0d5a435c00d831d0c4e049c1fb82d304f21f920a4c9951ffe289205fc3570d421794052801f0d3e1a7434d80e1017e04be31c8622817f155c103862f224a0afc86a400b81c2002c34f85ef0bc604bc311849b0b72277c4f085570d6e18dc29f818713c5002e1ff81490be617ac86b80e113ba0d5c22389e90cbe213c4ed820703de275c0b683b10da6279c3ce89e309d602fc0058641224a12242b389e0829303841ab884f13b604bc24d89df13c205241a38557057e17e431186470c5d05265c180a50263462c14b412f86ae189416e8617025e04c405283f481c3435c1ab814907fe07bc29880e1031a18dc223900b09ee0f7429a832f027a10a40d7837f0a9e1f4c7d58995218e2a620d7c5eb09ee0ec432f86d3035e2ae40058493155906be369853509ee081c05f86ff09261bec34540bf8cbe0ec42f785f30bd6081c00584850926376c440903b09921ad428d805509a61a3202ac61308f5002e24f85350a82153c21387d30faa144428981af03623eac40f87c10f4e117c0ec86c70832100c22c80bf01aa01542fc85a308da10343fe8883001510a629a8637088e29643698a5714a2124c4148c8114910cbe86b835702920ffc0f7853101c2063431b84470be6081c29f879d0c8a40e47d78507015211fc19781430d1e10a456090fd153110a627b83b10da62a5c2478ab4831b111c1038a8d149a10a4369818d15161e745434429888e2a343e98fab1a62431c53f40e1888e052410390d701c214d48b08a8b0f3a2a1c0c687d50b861244541418d9ee62a0a070c531088e17ac86b83ff029207bc80580e1200e1b4c0c6837f89262aba0c6c35b09ee150429a86d30a9e35dc55787d30faa1f5c3d387c5222210cc216818d08b1038629884470bd6435c1ff814903de402c27b854101c20dfc52b8aad158214d4249865f0a9e1f4c3ea8fab0f4e425c28685110f8210a422c437f8a6203842dc85ef0be6081c374849b022210fc81d83f7099e1a44345837f0d421402374c53101c216e434586270be6081c320867e81c31bf41ab85310bde111c2f583ff03de052410390d70e020d5c29885ef0be6435c1ff814903de402c10380e11bb6124c4408aad099240ec326855f099e0c2c13440e18a6a17bc22385f309ee081c37a854f0fa61f547d585c30dd2) (ReplayFast.packedGroup 6 0x1b5c55d40839f8a47bc188808901061eba197c6d7161d0c6624181108597207434542a385961b5c15142cb97de1b4c5f842c18a2a2e32156d03b0a3614748848fe9061615ca155d03b09cd0a8e5f886d9182d0a1e001828583e60ffa11ec43f070108ae1208eda842b2b5416588ae83fb182c92341cf8936138a0dbc14b16e9057e7f4855681b303645aa4149916a230c36b88ba827b1b6448640dd827a1b4c5f080dd17dd04f65f18bf101bb124c06e4135a4622cfa06cc6d90daa2d4a01ac6b90482091401a40b38a3e0e2a04ed03501b100ae459802b05460852015c2ab1d7d002e504813e8007237c000c00b000217d41678a090aae080c1ff81250da2045c31281ef0c0e4572000c001000600ac021882304420ffc09281210c4e014e8be83f68057014c04e90d70002000c01580b30292189c09e8135039d05260928e468167000c0d8809d00a60004001802b027e04f469b800b029217cc2f58dab0162189c05990ff0c7a184c8c18645168e2d0c42a8b44827b0484723409d80a600040058003027e36ac1ee80f7013a04f40908123022a0fec3138e0705c21aec12681fc827b02740058001027e36ac02983dd01ee34d411580010016435c001802b027e36ac04e80531a6a09940a485f3027a1aec0d8862705c2416c0db815f1d29027600580010006435c015813f1b5605242f98053027a0f7407b829d013a34e4132822b0d7608f4123c1251c9508f631382e120b606dc75d815f9692057c595422b84ca1db43cb41fd8eda44aa09ecd2d027a0a7475e842f08663afc0918d38827b3a5c21784331166048c69a405380160004001813f029217cc6d58053055e0a6c09e8d2d1e1210bc21988b30246352a09ec0010016435c001802b027e36ac029825905360abc2bd81490be603dc6968f09007204f431381fd0d7202bc3d18d4b0fce04547ea912b1c2507f659582e120b606dc7838b4902bf0ec4564413d824a396a029c0030362002c86b8001000600ac09f809d006a00b46d580530af605242f980f70c4e02cc05786b9026b16c411e80bf801a005c06840b3886a10cc6968f38815f01442d09050813b04841ff4053848e097c35c80350242048c1fd82e10c4d00d66a882a31a9100ae00083ff00560fda001c00b00060802015c27504f60b848a740299b1234640c48dca8007000c2cc802b0406000400583dd07ee195c32383ff027a0ab42f780290cfe02fa014c1fd046215ca001c5570006012c5b640038aae17cc015823f0406000400583dd01ee02bc18f804707fe00a413c80bf0236000c322867e8007155c2f98161027a04d42ae867f0c56000c0df8583006a0a1431d40358802201440580b303fe057c04e803505521b9c76a80531c29057e3798fd51b6237546e48fa11b9502ce3798fd51d9a3bdc7768fa11ddd000e001815f01660c0210cc6a10715057e2c185771ec60ad46fe40298aae0ffc000802b07ee17cc11f820300160f7407b826b03fa0b84313811f046205e413490670c5604f42ae802902be0c04001855101671d443b040298aba06fc05980291a3237546bf8285041f00bc3f74029806a0aa477b80291ddd02ce2ae8dcd1aa23cb470a8035050a1fba057c02b07ee02cc0fe800b0aae17cc101823105be08bc0bc82690d6a02bc101821906560c6401241fd880e1024088849b11a502ce1ff802b0406000413c80bf02360cac05981ef88120f2a059c3ff0236155c2f9800b21ae02cc86080af0d6a40e434e831c815f146c28f80ae81670c6433f402b9f6e208c1108015007a011c01580b30406002c15685ef0c3a18348ae82c1041e15720dfcf291ba20aa4779402b90460884023803d0022003c0068fb70002002c86b83dd01ee188c31385ef09361124015823d0b3a02cc0af81ef1b12374468c8dd5188a310c0df41ef801607f414382a91aa238fc7948cd51e5a06fe219822b0aba1ab435783ff218e14bc0f781be845719ec20741fd9de235247798e3b1dee10cc0e189df03123bba0afc1fd053e0ad47868d4b02be3c220fec1fd053a370468b815f1b7907f668e8ded1be2057e219857904ca16fc097c783060102ce1ee83ff23c604f2015c0010c4e002c1ff811f05d500a66a48ef304563842001c67b00060a7c15a8f0c800743a414e8dc0800304fc097800322ce080c2c5800b21ae0f7407b8001064a0c7c02385570fca186c11f85c704da166c0e9817902be1ad40b0851f003604d41c58d61005600a40598dd31b9236c46e58dcd1ba2346419b837108622e52059c2a9014f3cac2288f2880533bd46a48ecd1de636d477d8051086200a40fe80b3227d00ae18087610eba1d1c01580a7056a05fe6a58f11245a3b3a053cdb71a2e36bc89c8db880570a7c14e80079a3a37d49168db28003000c1ff858b001600048b88043022e43fc2e3826d01a2029c00385570c360baa003c20302f2457432385ef0cfe17a2000c12f00060ffc09f81ef22ce080c2c5800b21ae04b415685ef0c36478c0e9871901b600ac25d82c1224a45742e382210a0a0034008817f13260004003829d18910b062ae84dd0a4a0ad477f8d4b1e1238f41f08f0a81b709b406d402b855a478c38c861b03a617bc8b382030b1616e4107855d224a0c848ae85050582171c110800d002205fc015828713250b062918ca119a2310c88486ed0a16)) (q (ReplayFast.packedGroup 6 0x304168433f83d60b32165c34f136108d603a842a82c706b41684113892a01d4089413b8a8a13c424f864902d6058c1a9865f074e11cc38d871d207a1f0420085830ede207c2e1927d067e04ec19e41c5870207141cd86d7046a0f9c326886310ca0f745b182cb0a3e15a21f3c64d046a0e6c51083a3072206b429d8f8919022834196829513f90e6e11a8a25148a06b41c88a3709263e248cd80c114210ab67c48c81142228042d182958182143a11ac2ad0dae0ab41f3817b046a0e441ca8f8916d508d633384f1029614ec25483dd0c9a3e248558c8116c6134c042855f237a1a2c2e585bf035a0a542578fe5046a1f542b9854f090a17245ba839b17f116fe5ba8bcc87cf1eec278853b072a16fc7fd83e7095d16fe0a581db17350ab6156814b0a760f743268f8919023e0c042918f0e4e3ff4060814517962d1c0d683a306ba143e17882d0855b2f5c0d68391102618dc28741c587020ab40e286d710c621941ee864d0b3a155c13489f309ae15320e2c381055a0f743268f890422320404286d7072a052c06081c50e4e40f47fe8163028a2e920edc16b02c60d4c23981db0e3a114487745539f6a1532156c1b90d4212a41ee864d1f1208442ce8c8120fa155c8bd80850a3617ac1ca82ad148a21a413480c110aa28ec2cb91dd221237b45c18e76855b0f747c4864d190202141ca85570bde17ac411907d0a76052c27885530b7e153c24280c110aa0714393903d02c623ec1568bb08b7f052c1ca87d51fca463a2a9cbbb0aa6300a287cc810a1d16ee5c882f116a5168e1a98351140103a60748e8087c33a041f081a48277169c09d43e7881a2ea21f1c66507c607260d5853b03921c9c81e84f1102a0f9c84e423782e208da1a7c9091216069211bc3d306960d3c18882370f5d16861d383a31341167635086428103022c733808081e3100c079811101e21a841e681b9137205c40a0864d0666056c198803d1a4d087e219821e8ac31f24193430d842e486a09dc62d09e2151429d849f0ac218ec34b88050d8e1bcc2ed830d02761f1a2c2c1b9079a3e3a2bdc0f3080515a61e98e748a1f2f5c5228c030a1e2d4a2b3cff10289156e32f85451ffe05b47d4416389e2058a2a9c16b06a641822a6c1b9079a078a2a0c41b090e41fc34943818efe0e0225cc4ed24310e062a084b7070223d447b91c90bea208c28d8a71051a11d21c0c7b9096e15041c084eb0a7635342fa86110c6e1894242854f0fa61f547d585c31f02495c2068b008703150425b87b90a762ee45888f810e5a3f9425c8bd507ea02c44a589470bea40bc4118381059d12e625b894b128e150428c834920da12e22a0c4b70f7204fc1ca909b0a8215340d5855309d60e6c2898baf0fb626a22a9c4b70f7204fc1ca909b0a8214c42a641a18a4a068223dc2f108f5153657981ad09d60e6c2898b090fb625fa2a0c7b9096e04fc5dc8b110a6306ac7c0852b91721cb2292c4d509ca48f228cc6470a55144e24b88268a0b141423fc47f098d14363f085ec80df106c243806e8a17056c94245018a022ee2284cd4d027d14163538fe68a032e1458844e38bee488a239c53b20f23fe423944dd9c5639dc2558e7e89a3146c2f444cf8d9e1b342728618871b0f440dc838c885b122c21644c980764a5406544bb8af2447a166c4bb1cd90636166818c89770fc472f432d865a2852247c68b0b8a172c7f686a30cf111fe3078110865b0d444fe40218412004c010820302c20cb223dc35107e511b678d8f2706723b52224d2171f763e0220fc53d035e0fd409f80b123d90c4e116841f1f8a171c2e683130ae60a3404f442b835e125438643578bea353485b8622825300040948357025200048c041298f72000409483fba3020d5e14086d505463052140cc130dae305a094c00102521e041fd909b0efe0d5c2158c13161a0a0424b833488571b645858bcf0e8601cc5fd435786ae28f21fdc1290f0200045158bed15f2125c8348334825300040fa842b21361dfc0948a3f18262c3414083fb066904a684d877f026e1b6451e8b0b179e3e043a187db0e5a1cc40358c071fca1ecc29e844907ea02c45fd841b025110ae0008a2b17da2be484d877f0fb648dc5f284890669100e0b8842a87eb06b41c881ca86eb0a240a08080834f37840e24137826e2eca000c1a70002221c444837513822ae21bfc4450bd10dd60d38ab70da60fd2184c5030c9a46ac7d291af0e4a41d431081d2834f431c25f8001034e24144838bcf088e2f4c36989c117a1069e00187810176069c5858497088e100c34a41a780061e040008447034e125c86b80bb0806000c3c0853d06ea3eac3e987f506fd069e86b80030f02106449d893d1766305418489950d320e4c39781a7027e1f142fc85f5138235343118c130c6e2fec2dd8b4d042e171c5048459851a4572224c4410886301c24d91ce887f003494e442d817614f4221924d139d10a62c58628883306ac0d68aee881f145409f4081842e020491044038c9a46ac7c4868b027e033c31083931bdd00060008285897e0a121fdc49317f90fd62238aba87c303a408841e78a9a14248ca81a482ef05dc07681e6879708745bf4381851a296a0d0c1f703410dfe5fe86d317fd0dd634a8375132a40621bacbb5132a2c321b8c1ad1af10d5e51f86d9145504de09b8b9e8113) (ReplayFast.packedGroup 6 0x81c5b682a683cf0f741ba813706a21b5c0f38a3c86a31b5c1a88bcf07220f741ba813706bb0e8c1e98733169a0d747a643758dae0dd449e893b034a28f21bac6d702d60d4c1d3865f06a22f3c0d683910d3219346a68fd7027e2d3423d878d0ede1df440f927d06f21b1c111827d0bf2039c17543518d4206e48bd83e10c9a0f742a9433f80fe025c48c833f06a242cc85c82ad9f5a050c32584ff0a6e42ac1ba81ad072240a4393903d07020e7c15684f710a50e06325853f09fe23e482443758c9614fc27f891120910d4648c894106a22f4c1ba81a514810dd629b8f89027e2ffc0d7849324f10d4653c853714820c4e1088fd7176e2d3c1898bfe867f30548598bd72172062e29e8fad028640a47f2878f0e4e40f4391876f0722442c024864b09fe29148558bbb10a60e7c1a984c107e6062c12585cf16a5055e0b881eb02ad0c4e2498828852311f4088428f86a60d74597423b83d6267a10cc53b0acd02061448141010107260458e30813f150c5b7407f80fe1b5c04f41858a3e41120b4c561065104ee148828f0ae60094338823a82271954262409f813e044c1ca8b8f07222f541ee8515027607dc1f683ef1cb904ee089809f07222f541ca8b8f20222ee428a8b111f021cbc8208501148605b403f865f02d20a244a3894b06ea2d441a8833d060a086405bc51f2325027e03f86d7013e0f7405b80d383ee0b3205bc13b022601fc04f8b11075243b45218b63128e252c4a28949093e06f45ea869901a62e3c6a685f50caa19fc312849b180202dc60640d380fe1a641d481ab0a8a044c29d849f073606bc3918fab103e1e2c7f981850882132c06a92010d8e11ac606409f8226027c4e8807f027608445ea83a307a63c9c17a81c9171d027e08983dd0276334c1088bd5035a2d8c4a3894b0cb20f4c52185691026147c293852d0c6e1ac46a685f304d2034c11c809e8393251c4a582f706262d4209dc07f0dae01fc08981c917aa06b45dc813b13a20cfc6a68637022614ec85287271ffa1244600433f835a044c4e883a70a7612a45c780b905ea0a2c1a88b51019e231c60041c982262ee403f813b13a20e9c350844b01762c442c280cf079a37aa09dc07f02262ee41d38545070214ec24f83dd03922f540d6869902762c441ed8f810e5a3f943e181cb035e11345c785f51eb904ee03f8113177204ec19f8a428737126c60690e1035d07260898bb900fe04ec521853b14f22c440d58f810e5a3f940e5921701620d3c5c7413b9ff604ea03fc113070201fc0e48391072a2f648088b9283930e040898c1903922f640d6839b0702044c0e48bd9035a01fc5b183cb183110461f88f4c87970f2c5c980c1233610062498c04879725544ab85f51a9a208c31b867f24f618942dc849b1822061c60241c980fe0e040898c1904222c540d581c90737144c4ea41c98702044c1088b1512aa255c0e481bd148d076e24d85f51a9a1894370839a8393052c0e4407f8702044c60c84eb0a762ef403f89d503b60e441ca8bd91726125c2a787d31f563e0428a8b1483b7044c1c0807f13aa30642758113070214ec28980bb092e14442a787d50f4e116c2068c0480ff0e040898bbd183213ac4aa895707ba01fc1c8839517b22e4c2fa81db148e038c58a83a502da0f142428d4d0dc218943cc839b8c0a4572071c14103d606e40b8879101c63cf41e5802483b7192431b8d4c80ff0e040898bbd1832076c03f8b151f023eac3e98401183101fe0898381177a2f647fd8a47035a25544ab81eb00fe039c24289832056466a0edc38102262ef460c81db148e0e6c200cf7318090e6e08983810fa63eac7c08a791629076e1c081131832052c0ed434f8bea415a178c0b91b99044e1a7919708561004089838109520f741ed8adf07363f5c7c48fa5010a172c208853109320bc436b8f351749126636b8b2e8737044c1c0842b15be0f741ed840107360f747eb8f89010a448c1a882f11e3911ce0ad821d064d10ae1f3834e81cb03948658f3d043a486a200c38102260d3c1f3850321562b7c1ee8fd71f1202141ca90ab080206ac90b87231fca3eac3ea8f8117763dcc5d4440187ba3f5c7c48085072a42ac5898b0315d22b3c1a882f109261e521f3c6a10c9a3fac7d2907d0b961c942ab851f0bde18848bd81d320750f8e7c08fdf08f50e6e36b8ae4869f044c1ee81f507ba3e247eb8085072a0b3214ac64d1f120c3c41187e4838b052c1f14169874e0ea457241138702044c0e241498b3e10040b44113852a03c429d834f0dae3e947f5866107ba3f5c7c4808524aa140c855864d0736044c0a48b97165e08d45d24149872a172c28188c907ba0d4445e81491666105c40e826902f219fc0d6869906e2146c2f488e30e450e6e1d383a3172d044e1ee8fd71f12021405c839524aa0b441f981ad0f262ccc5e5870f02250d3e14a83dd1fae3e2404280b9072a49540788503215614ec0b183e7069e0d4459a839b16910d3e14a83dd1fae3e2404280b924aa03dc1a743e797362ea41cdc1ad0932466a1a7cf89019e372a0b1cb5317762f5c1cf835102c50b2e33f840914ea044214ac53b069e03c41ee8fd71f1202141ca8503215614ec19f85a10dae0e544d382cb131a06b41a88294869f03c41ee8fd71f1202141ca850321560cfc4c889ab136a0d44178839f035a))) (q (q (ReplayFast.packedGroup 6 0x55e03481d121722c2c02484ef162602dc4be88a7114a00840ab8af1035a184481787db16322ddc58386250b72121457f87dd081a106c32a84371a9a1e7c83d8ad8816f01a40e8804907ba03dc0fb80b702b6058c1c88f8317ae42e45e784ef02ee2e5c1ea902c82ef012432e83551f021cbc3e2861106ad058e03483dd01ee034a0adc0b700d20f7407b81f703a201245788b1302b62b948dc8acb06be0bdc72e415b872201a41ee80f703ee01241aa8e6c816f01a41ee80f703ee07440a080b702ea0c3c6f383c7201a0d2c4a986a115b60a4a05bc15702b60e5484d86a100922eec41991f117220d5413e8289060a02dc1c5415ba136112c5dd415780d203b20a7d193027d03b684d8b1280d3012436a80688107354407c8e1480d30cb40e880830f72253c4a980ed13a6053c11d81b501ce07ac0b88791039206742698068829f03b44e9894f12a60a641ca8157182a14ec32c8a790b7603040b140ed92a6253c0b88049029e0f4c108920917ae14ec1b887270e5603b460187ff16a642ec7e284d50622142c92c87ae81db0f4c0b8815b02aa08dc0bb80ed0f5e13840cb9244829f0bd41ca804917760d54904853b029e2f5c0d6839f0515053e0dc8403079a1a841c482d508d9020e19681d1081e04fc1d18b2107461964024894f12a62f5c4e9839101062d4c1af814e87471ee4024894f12a62f5c4198bbb072206b42fa83551a9a48244118b230c6e191c277927b047616e44e9868510c22042041c3d302e2020a1d0c5dd00a20e6e2d282290e9a17ea1c6d0f71be1094e8f587b11e3d074602486d5065a094c0e88a45141a27b41ca81ab0efe112450a425380921b54196838c83a3012436a804907360e841d186d90d36218c4328a2103a247dc304860322ba35320e8c39107ba07440fa8021142a3e043968fe5083e094a1d1c0490db229121d0c32d213629121cdc0490db227b41c6c7b91489094e1298e6c846b01241aa8234870313841854379a2ba09a4358428b85ea0a2a1bac3d10a0905de0b883d302ed0d762d285fc86a7074c21141c983d60722129c3dd04a50d46245924c8583101c160433f8d4e0e32185c6a90615089e3308226866b04541db409b87a6026a197c001153d0cb636c8048804319d401043138c12180c30781110ae50b4674186030c123a6c0888fe882fb192c0be429387060a4a165c69b1fcd077e2a481de855b093c95742818daa012213ec16d20863e0209bc669205d01fe95e9028809309f4140802100fe0f7429b813700922f443c08391035a125c85282a30e463f947d587d50a9e130c80287b91619012685c8048826f012485c8137004201fc36b877f182d04de02490b90092008403f83dd026e0ab458686d71f02305c7d587db0fa6302449a84f317f90ab633982a28503012485c82ad0d7a008403f8280855b012485c802100fe426c60b427d8042012403f90b91825012601082ad22e60b2c36b8021009209f403f812916222f5480d872d1fca195c6a681af027d0b2e13e8049055a008460c8b1517b20e84200833484fb008403f91b502510126156802122e601fc0108129055a46d432b8d4d027e012436b8bd90a6e06bc7f287d508024212024c021055a306403f812907ba46d45ea83a3035a195c6a6813f072a01240fc89d101720bd413e8bb907a6033c6cb427d86a614f4168404980420ab460c807f02520f748da8bd50d320e8c0d689470cae353409f839501ce06bc391877d06f209f40248bb916c60f4c2b482ed0a5a194c33f404987460d4c0b5865f0d321dbc3be881f06820de402486c6858315942b782ca855b1a6c03f802120ce04a2153c3d90c22039c267428f896a04fa0d3c40708120c62024c22304fa4902010c049004213fc855828f034e14dc88584051f5a050c1ee8f891fae12dc04283951f921b5c1c0428f834e3de43ce86d71155069e85c828f07ba07d47eb91b5096e069c8f283db1cdd0a3e8858405114a2de2010c07f00920f743268f891fae021414790ab232e0a5401084e9083214f491587231fca3eac3ea82a7055a153c36b91ca855b2c2c51e901b179d0a9e3268e9b0222123a147c3dd1f123f5c042828f096e0cbc0d5922b0e463eac7c08136851f0e545858bb3169a0e941f14235874a4ad20f3c1110936074a0c5c6510315069e147832c83173ed416040f19fd23202024c04900fe062c07886d703ce069c85c8bcf21723e942e88f89169a2fec5c492550469069e48181a7054e49c44788b78854f0f745e78a3d026e0e441ae41a783ce240c1d382ad054e0d4c18983911f5a050c7eb8f89027e495405c81a707e50c4e29f84ff0c9a242482442ad874e2f3c51e81ad07220d4c7c48fd71712495429e828a83cf240c3c0884716f103c60c5804900fe03c485981e707ba07e458f86d71765079e85983dd03f21b5c51e8353074e0f34737418b809201fc0f383132172062c7bc910b080a0ab20c5cf7903162f5a189c781012e30545e9853d01760fd47f287d50fea2ffa160c6510581079e024807f2166079a160c15d14e6349c69f868a83cf1e048048c152012079c520857b08060b0460580d505ea41ca0f3c53d20120c4a024c33f00fe079c02486d7054f42e4885840510c62de2024c07f067e1b5c0f384ff09f649c47eb828f1f5a442c024864b0a7e353409f8fb72092) (ReplayFast.packedGroup 6 0x9c01d80451a7235b412e85d70b021cea064c13f019200ec0e5cd39056635b20e4c59f0b4a3b8a0e2c5d70e7506e62038318809f188c1be804f0c4901ee7b68ec3021600b403d84310b1a3d920dac10b01fe38820d7c1171ca9056e08b83fe82a7163403e815a809f013c0a9815b043106a62d284f9227d068610386ab0bc9056e111813f056608d20a9c0510b1a0a6403e8ea51e6200b412e87371faa44ba03ec29902a601f40d08e271d8a056c0168d4504b9068691687451faa1ce43ae818f02b6382a0a9cf751d8648b401686f104b901f614c807d1d7a3b142bf85d7245a14343a2407d8532060c016825d0e6e1ce47ea875f245a0c8c16c8f5e809f013c2c681cb043201e60c180a500fa3af47058eb3005e01e203ec13f0422074202dc1c91d15013e14c805b035216340c180a503721634052802d04ba1cf439f87170df206847948e151e36013c0da80cb008238fc0c4807d081a054a0d0c1a1035e0b4c0e241bb83124a0a02dc18300b60b54745405b853216340c1802d04ba1ce43af805b03763b5211ac247019d01e602780ff07e20c043b086f700f206246b08e348447033c0928e7c84332e0c72f4211805a04fc07f82b31ea63d941f8858706021d847d8821283a338541598e248397046406741c99daa0acc77241a99daa3a2c7728e0d0352063a0e2ce1f1c2a38740fd8d45064506f6871818283770c8c16c8ede83733a9475e8eb31c1603fc017815b009e1d8437b8079031238d47258041024a032a0dac1251c0606bc72f41a1805a3d947a78f291c3e16041f881a0835f07ec0d4c7390ebe056a0d0c0ff0ff1016e16a8182804b016c05480250a0e06ec18a86a105b20e1a0cec5990cfd051e02d814682ef017c13781768327419c38c417b8b2a080c2d541778076048c048416b823211e20b4d22d0e9a0d720adc0ff05f9051e08e809080e7259c4ec807314c501662d38059045103b65f6840d17bd039607291b715320e9c53f40e5951e2a941d68a80816f2574513807513f102166ca80818562392a03fc4571ec501a66d68d94809301244c38077136d01260398071166d008619680210efe03940d5808100d2012436a813f00fe2f5c295901a80ff01a40728167016d0086034818101ca008403f81c50252195c04288f102b50216072807f1f020e94397903d20820212072c32d01ca1a6c3658147114a0394034818100422b940768af11ff604a40b1c65702b71a6c817865309aa19b433484b281db051c07286bd01d9039619680e5028f02040348181009200841ee86d90daa04fc1ca814702f60f4c2b4851f035214b46b8894f12a62d8c0b18129102618dc826815b06f1058e5b186570ca641342b9815b8ce20efa0a3c7b900ff020409f80490daa1b6403484fd06c206040108833177605ac05b8bd71ff60e7c094853f0cae14f40d7807f0e46050c3b7923324260cf205bc0490042020409f839500d20d840c091b50252052c83c80c121e1027678d82b11d65021634d8069009213f41b08181004219740b58e2f10a60cf40948143060a14fc329865707ca4134202841500260272040c32d00d206040108081038a0212040c08116c602dc02488a50daa2c4c05ac8230d3602d2072c281162502de040806903020f742fa8b230ad102d618991f681030124034818100420a0436c808117761ee42fa8ae5038a02d2040c069030200840408ffb010b12d40944081809201a40c080210db202040428b970f7217d45788b85016b4b540944085a136020601080490db21b54034836103022f5c1a791930a2a02c429f8b130cb604a2034c32d00921b540e880b7016a01a4040877f072a0e44024808501ca2e5c7c1865d06aa3e041d290b9042e09f4396853d179e0c142e184ef02d1039609f8519079e0e0c1a484e3061a0f7c2038111109204942404085872a00841ee80850a9640bc2fa882309aa139426d83bd16ed020603480b5072a0e4405b81d10092253c4a989d317ae2e443508141010203940de8289177620cc8f89207028e09f4111830505d60e2c0c281578caa0536323867e828f01245dd883306aa05b48508f8080d302d41c880691626426c57840b5816a1dfc0ab80b5016e07444e98147011608b413c827312a6253c0d58175180642e460a814d0a4a050c10c414d8b8e2d8c134822d069a0c842ab414793a601245a9835f12a6253c0a38b631e3616ec2fa82cd104619fc93d8625024a3e148d641478952482205ac0b703a2055c0d580b5028e05344d390b9176640bc292814304322e920a6c1d100d20f74817853d1f92050c0d0414783a242e40d580490042481c0a389a711e623c45d984ef0c2240bc3ed8b19175a2ddc31285b9090a1f745d28655083610346a6843716be22e43cf414782da012432e83a51f021cbc82083410f8a1cb47f2823503a242e40d5902f0cda14f40e580b1028e10ec0a6813f1a9a17d4167846108b105360d5922a828f01243c0898d018213bc126815b027d02d60ab81ab0a8e02dc0e88049129a25444e98bbb106647c41aa816d1f0208d4396872f1fca1f1482083410446482424f84ef0a761e6c7e481cb0b4e01640a3814d02c608fc04591c1045204fc3a280b50dbd058e5a985bb049a056e0c98d4c82af02dc03481d1162625f40ab80ed15e206b485c8b0b205e14940a1821915fd)) (q (ReplayFast.packedGroup 6 0x18a40938e5484a3090c03080c904a200f477282571b663ad422b8ee084af048472a425186fa3a2c09089f08487032411bced504ae350a064c25500c200dc0108243019209341248f511d663d4c8b38251235608da128c29901ee0b0c08a8eff1c320bfc2384237874e049c736418b85b61892064d1ab01920e9c0938e5e80c308dc12883b71a8600f46548ca71daa3b941968edb04c63b8c2c791670532018433a809501220a240c580190d0e40ec8838ee90baa15f42f687f710123f3c31f862d04c20c7c76c4061846e09441db8d431db63b541318ee30b1e00f46548ca7012a02443ee8e5500c206521dbc25104ae3b521d6ce431eae12ac7a74251a35608dc12a8251049a09247a8803d0b1e459c290809501221f740308ce7032a39b2128c25504a2335466b803d0b1e025404887dd00c20ea60ca8e5e874f1b84314928906b90e967978f2b089e3ca212ecf2f1e56114c6e6425584aa092c12e42559aa2093c78d4237846e3b5474582551db508de12182371d49090e12182411e3509160e882451d490e8e2cc8556874336cc6ef824f1a390e7e32680d8872b35b42298d1c87233b3c77f824f1a950e26305815e870f26f44df86d313750dc6846858b0fb90d861b083708557172c28182aa86f30d847b18371886a359a1b0c42f086235aa1afc417012904d62c5855481b3036409a435d86ba3db46f984511ec90d768fe8453089e37b20cdc01503350d5630686130c0e0d521abc1f51cbd0d56088815e848b09146a8408381063732128cf2d04a23c6a1a7c1011c290d368a18a6086970df409182768693224436b887c806f155c1968157006d066e00f80ca832b066c0ca84e6868333a419ec33d0db21b5c560433d957a1b5455f432d8406081c0c143238c26044430385a9063345742ab431594d2453453543118622032a049c017001e024a182c27f06090c4601d8272861b0c34120824d1d810c3674582591dc50676101819c85fb39ec72a8fd11c050b3e6f680fb1c3d09fe08581051bdd06d60da8d690206349213ec27d1c0500de8d5803680bb39140f9404f803e079c065403780ba3cbc0278037037737342cd817388ae3ca201bc05d1e3605cc3118f2f1e62013c69991710b1a3bc414c8f290afe155c7c3832506421fcc3fb8e3f1e323f0438a80370fd606ec70a910d1aa105ce02786230c4a01747978f31047e09c4136859b1aa23b54794817307fe09fc092809882e70174027862304da3b541388d51047e189479881731e5d02660218d33019e032c7788299013211da0b9c59b1e52175c0b9827f88ae37320b9cd331de20e8435e81a919d2118c16681250939028e8d18953123e1b544a5405d8c46013c05191670a4209c401e858f0406189413f805d024e0ffa02ec147034e024404a83ff00c201740cd849d2502120c291817320760ef213fc04f014609c4312803d04fe049c8d5804f04e2163c3ee908d059a33a213fc1470122018424e848303e3146c29486b6814707c400180a2806300c462440a3809e07c4312859b09360b3c2dc80a305fa155c3258637235a0fc413f42fd809e163c3ee908d062233a2167c1f10006028c027859b235a0fc431285c703e2126c0f3804f0b1e16e4101855702f21adc31b853f04ff2a6c54e8187065d07c6027859b0146038416781f107ee0bf41698967061a09fa183c98f13221b4c4c642619dd23b842558e3883e3013c2cd82cf01460384130859b05ee0b540f8830684c30984183431187e246b2130d1ad04c20fc44c341f1820a36cc6ef824b03e10c3613091ac860f34746b684571acd0b3e2e882ce860b34740848008859f013c05180e10c4a166c8d682cf07ee121417e897712ea1a0c29a86d30a9e25e43e983b9163641747d5896d12d626544b242fd85b20bde1498d1d01f63492167c0a3009e166c8d683f10b8e163c2dc8203153621f44b78aa30cfa05e435b853f065e103442281051bd9038616780e085cf4a6468e429381fe04146c0428b87d21042051c0a30c4508ae7f4903b0d22134c2db40a3814608ac051804f04e21322144c091012a140c0b940a38c46028c0278d33009e189408c828922e20bac027858f0b5e3e242e9428984da0baa051c04f00864814051828181960284175426584ca092c771427f9a8609761248d5e84af098476d40059a9635bc6a182fb0ec21d743a38fc10009034e6b78d5f1a860c1c6ad40a3809e010c12b80cf0196028c00b801b003e028412d823f009e080c8aa827f08160eec069896f04ba07dc697427d81fe34ba12ec26124a1096e12d8d6b04c23d4212dc26504c6357a12bc04f0086481406780cb002e028412b862305da45541dd81f10469095e10b804e848f352c6b684711a4908d66af8e191ea6086c77f42119e1a35ac7b8821b1c45013e027821106fa03241be81bd009f0844752804f1aa2096c78d422b82461892108c04f06fa084411a822b1d1608de1248eb28457095411542358c4605dc3124223844634e41328ec08447096412b8d6a8423013c1088d3904c23aca108c04f04ae09546af41d185ce095c1208d428193048472f404f8c4a0df402780c91aa200ec0c180a503a103260648624837b00ec0de40c9809e060c1be80a5019235bc01d81d18246032a064c04f06fa032409281231a5d0326027818306fa029406482990196) (ReplayFast.packedGroup 6 0x60c136858f008618940bb85af006e008410281a705da00c404c81f707a600e694e9154806326ec4df8027005f1b4c4de4027919e05e4268815e800b00bc7728083005e3b9476a80370042001411f80271dc615d40a38d331d9e0a842ec8984804f00c401d802f1dca3b5401b8021000a08fc13885cd1d16016c2c0802701ee1fe420a80391dc1009e002803104e2009a018c02f1dca00c4041c37d1b66115c2cd8ee0806300140178d4304e6010c01880a1035e032a018c02f1dca3b54002823f1c1a086c6998ece805f00c4001802e80a30f040f9402f80a2188c01780e10c7200c202ac2f70105014601780e100a22df40184051800a00c4017837d07ee09c40708037004208fc2cd805505ee032418187610e8e00bc002837d00620fdc07080370042062c30f827100a1032617b83010ec21d1c16d80c880ab3cbc6a883a50c3e127402a8f30818f13cc2c840c5a38a1b2203ec5790b7900c601880f7005e0df401b8005047e03141388629024e04742cd807d018e030417e40c5800a031413c407b8eda01ea062c005005e00c41be859b0486187c03e80f7006e008411f83010ec21d1c0648051847e155c19080d300a248b40628f74819301ec17382b9245a3dd203dcd1d245a37d2018c02f000a00c403d407f804226ec4ae878102962d9203dc37d047e01fc64085990c46038416e85e3006e008419680c700f640ec05d883c80f73e9c03d407f8c46038416e807e818f37c46f98d8121ee15d488f407f86fa00dc010859b00fa01fc16780bb015f37c46c090f7097501fe4de91ad0d023dc403f8df080fb3cbc0b98dcc80f707e407086230bc618a401b8021065a12741d78388806300bc002837d042e0014017837d04e200dc11f813f0062187c060849d1be634746fa805588c6175c0d4403186fa09c401b8021065a0974182883d026a064c1ae402f806e0084002823f01fe03dc02a829900620b0c2cd807b0c5205ac091802f042203247e88d2480f7001407f80550062166c161829901ee00dc010823f04e201ec30f807d022e397c18187610e8e02bc73e8051018b44a411440af9ada359c227800880fb03fc02a80310586001403d861f04e2166c14c80f7006e008411f855706420e9411a83030ec21d743a38fc1048e014411482250aa2156419b89851e9501ee312811905d500c607f800502ae03fc02a8299000a03dc01b8021047e163403d8115023200c203dc0ff00aa00140c180c7018a0a6419681ef00f6048c31285e30b8e0c6203dc58d01ee00dc010823f00fa187c018c3a506061d847d886f70062014403d818f1d7e113c75e4031806234e203ec62500fa054c6b680af1a7101f6752807d1aa1015607f80550c52048c0a6405580aa34cc02a804301a200142e3832d003e028417586070631015607f800500aa055e1a5862880ab03fc0c18055014a0cb400285c70b9a129c0ce90c1027e08fc030815302ad067605281a10bc60a5c2b982db0aae2c8c862415784321892064c0c90421053613c8004828f09d400240ff81fe001410b80ce81ff009c07f4105869e3caa07fc273000902be2c0861f0b1a35bc6b381c503f5026613e8e5e80c3072c6a8403183f6359a002d1ab000a188c2ab832d02ad009e0de837c800b0cb41918371000a189403080d90006155c2c59295012a174c3ee85ad004e026401e9167064a051c29083ff05d6065416180308133000c811837c804f335c66a83a8800b0014013832d06a900be7978d511e5a3ca42ba8433005e02ba013c027000a155c323819c804f00dc1968061000a155c04c802681933f4c3cb40998c72060a013c021116e3dec06c40058c4646ac00285a90b16174a002d1ab004e000c0028ee70c4a3b9476a8d4300c200dc010809901920dc418340c98bae03fc0828e0d1b6611bc8b88ee1053215fc4c240999dca016c6be8e8a804f46ac03080c8800b46ac0028061004d004684680d8800b0014008858f065a00b60a68556800b001401680610132038410983f705b20a4c1e1830684270dc406c4099802245c4161804305010016016801100c200dc0108d5f000a187c0048395006e0084021917105320b0c17d875d1f82439412340059ade169400280e105ce45e48988d2506720b646b24005a2e20a641618004805b00b400882130131090e29980e08427163c030832d000603642ab81bb8c8e0c4a04ccf2f0c4a06ec08c8d3305d500b66a8801100c200b404c83f70c3e3cac6a882e51c2a04043088306813316a41968037004222dc06c85570c064572016c0511e5e3cc42eb802d1e4e02640708dcd05b2385407c83070d7a0e6a0a9c37d02a6189203ecf2f0b023cc4312811901a2385414c899d226900b62eb86c3073500460308011004f000c064401180c200440138d6d005a0fdc1be8183019e084c871402d86fa060c05280370042261c08580cb019e3db430f807c804f018400880c907ee0184064818306fa000c8718027008a00b4067821385b601f61be804500f900b669c81cb1ace16047bb87410ff617b422785d71ad2187c6b7401183060df46a88f1b01920fdc1ff85571e5e3a942c08037004200448718125031500460168011008238fc0c482130e6e1cf415687771e320d94318837b2555032606c858b0d363ee42e940c3818609341258d6a80c30184064824304a2)))) (q (q (q (ReplayFast.packedGroup 6 0x30f410385890ae605441ff808f032e18cc0ca407f800a18840e98079006a001c2f08207010e105c002813f0bc21624001818f00fe30f400185d30fba4a542d681950261021e001809480f3021c01a800700f200142f082070b1218840e985c50ae6174404c8fe902f2089c28f80dd000a17d42f08207082e3ed4069811b03ea07a41bd8093052d037600285e1040e0d7a043c035000a001c10385eb014618842fa8d3f027e04142e382690c8a05dc045808703920d040b98021025237b46ef80ed081a037433e8be0839300142fa872082ef081c00280a304d219142fa813f031e0d040b980211bde37b41c3849701d9041600285f5027e00d406c8177020a05cc6e68db30482368a0bbc0d9000a17d40038177031f0294561407f991e33541588c48806b00142fa8007006a01fc002862100f217840de818f025a02a425041bd827e001c002807907ba06f207ac0f507ed06f631085d1019e060c0cec07b0182259a03cc0050c421744103879d01fe01e42c98b3b21322cda01ac2730069060e0c1819d1e5609fc6b4419d820e04246a8418f858e46248c5811705dd00d6002807f0c4200d400185f5060e04fc0a983150172060e6e6827f1a39054e00180c881eb17848c4913b0152015201ac07f04e60362019c5f5019e063a003c0331f4a001401a8033000e054c2ca820304e2459c2f883ff01ea046c17540f58c42074c81d8feb0129001e0a9800300663e94002803502a600cc8d484550c4207140e983dd040617bc3ce85f50186449438c8781027e011c799807d000e0a7c07a417f8ba20242061c5950bea3f5c11040578186015c76a4169818201ea0a9c0331f4a00cc7418005006a17442fa862108aa04fc8b381c500b203fc03c80071e55043613c845480af030c02b40f59d9e092477f405784ca350a019c03302a600cc001805680fb362c6f684ab1bed001e18087610e8e001c14f817e80b3095411b4057806603d401a818300d605a43138485047e06f41ee80050bea166c09f819d05d6035403e87e70fda1f3c7ea87770f9a1d9418080bd189637d46d98c47021a37c46ef912f00b20a0c38790f70d82015c19d86db09ee133203ec07d053e3c447848f0d1dfe07242bc8d2880fb37d46f68df1039243dc03e419d9b9a3cb478d86812551060e0b4827901e905a607a823f037a00cc1ee8005006a09c431081c50bea166c09f80a706021d843a3915b0182001a053c0a71b9903d60ce8005006a0bac0de80330b2a17d409f8221001a003c01e8183060e0c5417483c1017203d46e6846302d1060e06187ad03063b3a0b4cdf51b6636ec68e85dd02d107161828d511b9a041c795419d800a188401a81bd0bea04fc8b3819d060e0c5418282f0833b067409f41bd800a00d4079c2c9019d00ce0028035040600cc07981e7029903ce002803500660bac10185f5211a04fc58c811101e607dc9524033806a0014175803301ee06a411f81af036a09c408e8626836b17d409f834102e6008403dcdcd00f636ca0d7c5f5008605920d4c0050bea04fc2ca84550442036401e81a182e60e820cec25507220e840c1c29f1da900ce002803505d6060c2fa813f05d2067413880330c4d06761748005006a0bac2fa813f033a00ce01992a4833b00140c5818f8bea04fc1a081730042373468e827f070d062e0218cce8307001422a80d902ef17d409f834102e600846e682f3070d05ce060834082d70e1c0108340826b048c3134035826a082c01a82eb022a09ca0afcbdf090e2f9a0adc11703ad055e00282a504d219141a0802117be2f9c8cf8bec82a70f0c17440c594b6031209ac03504160bac0508310806b04d4105803502b60baa0a6cb192119051e2fa8004826b0014064820a820b0484069c9f11c9501e607f8b3d09262cda01ac00505d600d410a80d303ce03ac08c86270b1217bc2fa813f0056448407f8e8300f229c207fc0210699034e01a8215000a03262fa80ce81331714892905481070c3476a91011e5901fe12281d11da900d600282eb0bea04fc56a80a1006a04545614035848a00d4745407991761b6445f40699fd24152030c497092a2d1a02dc1f9009f01a472f403984b63cb478d82671aa1009e1118ea51aa2097c7964005800a00e401382e107ed00e601380030071010616f83f680730014013915f004e0104311800504da038402190d700710106002818322be009a01bcd511c2a3c6c7948f2d0d02083a016d03b2235009e002802705ae060c1d18005004e08140164031836a04146a840278c46009c002837d04da16bc2c78030805f00f48e34027804e18940178119024a079c002862302ee16342d780370aae2c8c69980a5040a0b4c0f28459047e04fc6b080611e9201e41ab4037800a188c2c585af006346ac2e9402f805e009c00286230b160b540d3820505a61852017c027014a0014311862502ee12142d78037040a00bc2e880a30aae233c06586370a3614fc24e804105aa120c72281f9013201fa017c6230b16009c00280370042188c31282d5034e02940bb85af040a033c21f80cb051a45540208573005e02640fc81751a4e174a017c9bb137e155c320802e804f001431185af040a060c136858f0062079c01385d28063188c002818304da010c2c78031009e16bc10286a323ee10fc8aa40318306010c8728623000a) (ReplayFast.packedGroup 6 0x3d6423383010d861d743e585fe814f04fc00385af0b1a029c01f40af82be124c2448bda814f001c1028005029a09a4322808b010f008419e40859a960a6c69c403f9d7a021c7944035828e016c0f78007000a000c042826b04de189c093803f059a001409f8ad50bc2001c01a8231011f00142f98007040a15cc0128645011d0216002805b028e000c09f81ef047e03dc096862104f6166c01b807b006a0212047c08b02e637b2042c0050bc2166c003820504620b4c0bd80250516022c7b38f631e9e3d6434080838d862fda03dc037011e01ec041868107e204bc042408b81da022c046cbe30da62f82042c5790b8216f4219859f1add01ee03d8dec81073d546ef91151dfd01ee7b391151e11016e308800705ae001430d807b00b609ea03dc005000e08142d881ef04d2191430e82d70bea04fc03d918501620b841fb85df0c360094309822f047e03dc2f5826b1f7e010c01b801b06660a2c1a0815722fe06b4151885523360de45ed407b95aa09ac096407983ea075a02bc26d1f4900967f4868a800f009430880068097165401e85f50441009600285f5004900b6016807900950096012800707ee0b94012800707ee0b6c00280070c3a01ec0418057007a030c0128003011a1654110813f0c36177c30683f707820ffc11f8005040605ec8ae871903e60004042925b1e660a7c954895f1dfd020e0028007027e023456a861b0106015c0128275000600142f9861d05ba01ec103813f0c36177c053903b22360252053c307062a02e4016408f9e1a0a7c6f84057811e0014003861d0c36009408681c500ae09e40018fa5060d023e00380050c3609dc02b813f004a1874001808d15aa36a40c18207060e1e743c0859713120d8484c408d804a000c0674061966e2d2436b8b46804b00142fa80070c260444306802505ba0b94002861d0c36177c09f8061011a080c2ca803d0cfe0884078864522ba2d8c38c8165068205cc05780211b66377c87481d4811b0cd41054061827e001c30981110c1a00142ef8061011a080c047408d800a04fc0308595000e080c30d80570c260444306802505ca1874046817901ee037c0c98fbf015e029c1f4830102e61d846d98df11a3a1d1c3cb40af9eb637ac2288f588117103415180ec80c30014003861b00ae009416e861d041600ac13b806102b64502012c0050bea009400280070bbe187403d860d0406022c047cfe90e49022e0128005000e177c30e807b0c1a05ec38c8203027e186c0d4823f011e00f48ae834102e6021407984a7011604840b084dd0251023e0128005000e06a430d8278811b00140b580f30389009600280070c3609d4012408785363c2203dc40708120a42016c02d1b01016e00285f5027e082c067804f8242075a012c007000a186c04180250c26044400285f30bbe081c06c903b0c3a186c16d86130c1a3fa403486890a3e135c281834d03c607d401091211cf1009600280070c36020c2fa813f0c3a00ac30980ff2241001e0028007006a0092025ce1501fa3caa01ac207029a131c20482d9037100b66e681031bdd009601a8fa5000a001c01a802d004a03dc31382c50006012c11f859b027e013c091811d02e60212027c005000e00d4016802501ee000c025823f1a6606d2025c2c50b2a04fc22a8221007a015c047834c804b00d4016805b004a001c00282c50b2a178410383f72276007c03d8007000a0b1411f925f0c4e166c1fb82d9010a04fc14280050bc20fdc89d801f07fe0b64103925b2172127400092a91f2610848ae895f0759009602d823f000e00140168035040e497c01280c3002a00f402589cd03f2013c6ca8d2f1cf6395410f8e76804b00b4003800524be016c11f8035058a04fc103816b014609e401e859b004a02f4042cdb3015e37b202dc007000a00b416285950442003c28390c7006a00b40038005058a1654110803d00ae005402d402d806a09d4016407f810a0d5a016c035010600142fa813f0be6001c2f0820700fe000c04380d30942007c016808c81a700140a9800307ba17d407a819c810f01fc00180050bea021c8638005000e178494a8296810f00d40418307000a03d4003407f806a020c31380050bea04fc003820701b21e7403f80f70936021c1a680210a7a023c59e8b3716762ce403580c109e61dc2047c02102d1021e2f082070be6079c81d862709360b1c08c86a105de0dec11382690b6e134c26c84df0d121abc11e407f806a020c00285f300fe021c00c80150121021e00380d9006a00142f0820700f501fe01a808300b622dc010886e80b70014003803501b2081c06491410be6178481d839f0d12140c02d407b84561a2a02cc2c50b12178410385d10b8a40ec11085731fd2003c1858506806b001c0028035252618840e9805901ee000c699812d0266039c03d823f0ba206d203dc2c5027e081c0fa89c10342036202cc005006a001c162929300f601640de407b800a001c01a82c50c42074c92f807f07ba4a4c0c1813f010e08fc03d80c122b5021e02c830680ff4a4c310818300fe17440b5407f8c424a4c16285890bc2081c110800f0a0e00cc2e2859d0ae500d600285f5006901e608480fb1c4100d6002862103a601e401a80070bc2081c03f85c716fa0fdc89d8017001e006c1a98425000600142f083f72276003c00b813f2312)) (q (ReplayFast.packedGroup 6 0x21404c807f097e00846a68657012604a204cc07f097e008442d885d010a023c0e78a290bea35344118f9b0c6e191c1898a2b0c4616e40c38a26810b3e2403fc7b9097e008403f8085236a04a4047809382962dd4046408f945e1b4c518408580fe12fc03c83cd0a9a0e0c26b90ae80ff008425f806d00fe00141c9917e80ff01fc01084bf00da00141c988fd0f3a2f0c0a58b75177d01fe01084bf00fe01b2041c69b20cd01fe0318a1a80f714e420e4041890e010201ac487006901e62b882c080e3081c09d406783d64202032cfd70529018e1c9800480c314dc027854f1c82017e24989b680b72fac3698be880af1ee48bf40559116008448f405391fa23fc0d2404f89d6451a026c209040e0cfc47e404b88d20002020c40d09da106c1294035881a14e401a403f9f5e0b64241403d8c421a2a01dc7bd0a221eaa01bc03700e601d44ef40398c6e179a01bc18100e201ca01ac41b104100ce0d98a8e8023064433e801080632f842f38bee805f26b4010896c805b25ec010896480572bdc0108a50804f26dc0108970804b06ac575401182ce06ac29d814b204e41e2006c1030212344a003c1071afd00160088007001a001416a8025041600ec050811501990096015800500960046003800d05c600449218239000a00b41028025014600ba012c00700220014015802508aa003416a802d0bea04fc067811701ce0e1403c4011800a00ac0128455000e003416f82d5005a0b8c0318205244e45542b1856b0b66009c30a80110f3a17d48c2813f00620182012c007001a0b54171820b004a08e49218005005a00cc00a80c3014500ce0038205000a00be5b18268804b0014006800705aa082c2ca820505be00ac913856b0c2a018c8aa802d005600142fa802480570034003800505aa00ac017826b041600ec667402f801a001c17182df005a00bc015823105aa0814002803504f6162431081d30c2a00ca01ac23f000e09b40028595001a001c10284c70bea17bc0c580a302d604fc2b9817b017a18ac38c8dbb1be237b46fa90f703fe17740a4402f805e174413d402f80ae001a016c00700820032015c007001a0b5401580eb02220b7c1028005005a18542ca91e6805b001c00682d500560104075811104620b7c1718205000a17cc2fa85ef02f204fc016827b0c4e06bc0c9811f07be023a016c007001a010416a8fd701d6044400285f5045a0b8c06d80a7041500ae08a826b041500360028037000a001c102803500560034017802d0bea00f409f80d905e602f46e6402f807a05aa006c035000a0324003800d005a00d40178066801b00140068037806a0322006c02d0056003401a8055088e00e4183402d800e00ac0068035040a001401b826b0bea00f409f803f07ee05ac05e80cf07ee00b46d486e51b9a187487b82f5010637d201fc5f505a6033c1054037800e00ac0068035040a00142fa8037007a05ac0678054807b18440d3814c806f00dc079827a806f17bc2fa8055027e08c411f827b00a60fdc0d382d302f6104c03d4031809e36ac219803e80573e94006c007000a16bc2c4802b0ba6001430d81a70056162400385af006a0814006805f012a45440bf804d007a00ec10585e105a615cc3188396801b00143108031000a186c0d380070b5e08141348b63000e0814002861b034e16242f780990a3e17d409f802b01a600dc01a9155001a019402d841701860b4c0fc81e900fd019e8af820a806f00140158007006a186c0d385890b5e17bc1028269094a174c10290d70132019c8aa851700ca0aac142402b806a001c102800504de00ac30d86210ba2069c018814d02d500ae003826f04da00d400283f705a60f0c10586210ba200c42fa82a5027e00fc0158037009e10c44e386d31385013e0428d50806f12344e24035809e07bc0028035006e11540038205018a024c3138123004e05340344093800a00d400385af03de00dc10285f504d22d8c04940c5809e07bc0028007040a05340278005006a00dc22a8007040a03743138123054a009c06f85f50f3a04fc1a680c500423d9c01f8b410d860b4c7ac40df806e013c0d8862681bb013c0f78005006a00dc00380d38b1216bc10285f50bde3fa41348179207618d405f915507660d0c8c3406980060362027c069000e0b5c30880050c3600d401b84550bea000c09f804f01b101a600382e105ae001430d85b10bbe07bc01a803708aa08142f985f500060ddc034813f09ae140c28f81e900f1013e0278026812702fc8aa4037806e069c0038205000a053404940c5869a008459b840d1675024e0018037034e00d40a38093004a04fc6d48fa501b205cc0624025800e08140028595044200f401c80d90abe17bc0124093828e00dc0d38035000e081400285af0c4204b48b39151041616242f085730ba6178420b912501260ecc28340c59b9a09646d1405b841604fc1108fb7001a00f48aa803900f500de01a8007000a187409682d70096082a01ac05b000e00d401b826f026900de00281ef00b600d4062827b0c4e010c09283ff018608fc07b8595222e00dc16683010ec21da40038205000a17bc0a6823102f645740458f691ece3d8c0e68f4e818b00d40a3805b03de08fc07b8007040a00142d7826d0b12174431080030b1a029c2f080c50ae60b4c322808701163d9c70f8f611e52) (ReplayFast.packedGroup 6 0x38ea00ec013020a16648b28325097e000c1ff81f31c8a001486383f70442003c3268647017a0074283829705b212b43129281093900760018013020a16648b791650cae19341908647064a080c070801d01cd02f6009813f0186076418a401d802604fc00e85af017a0424067826724a5033e6ea82a91ded02f615a829d1b72098c6e0401d802604fc067810d05e6004c09f8111003a3b44084824f017a372a084c1091a310446009813f009a0e4c0608bd5172e0d646e5410d802604fc050915b07260dba084c2a91a91041e050915b009a26341ac89a6820b004c7db813f0aae165422a82210fca003c02383e507ee000403e837b0a0d032e5ea83931579030e0f980db062901f62ae80c31e6601f414f8e3d09563c22061c0c3019605ba034c069060d03fe7b68ebf05663caa04cc0991cfa392c1598e5e80e3178c00f4015802a01c202cc01500b103ee00a814c81eb00540ed40f3802a105a078c015207503be00a861481d3005416540e7802a09a2071c01522b9037e00a89c081bb00540be40c9802a49ea063c0150871028e00a91c880f700541194079802a1b72036c01520e9018600a8a5a80ab00543514023802a206200fc0150ae50066103820308c2080200ac015022215242b784a30ae2159429f8019003e1a6c189847f0192426c4b940198222184c0d38003002a42e41ff83f703ba07ca00ac56f0ae2159400c83130d36131c8fb839d088e015400a8021006223a448b889d02da031a00ac015111e1b6443e4019802a007c03d8019111e1b4c4454019803e01348638013003204fa00fc0a3002b101c0889229003e015400a801f02223a6c49380211121005636b8015003e2274018887c802b005427b801f080a1b5c41e910b12363904036887c802b007c00a885d0042213a00fc013003e04fc00a856d00f207cc09892a4802b008c00a83fe8047101488581110a92465402a802301ba008444e88e901be249c7ff8fab0fa6018206fce9b0221037602a811110fa1b5c74d8890804701541eb8022802b00541eb81ed00aa008e0188348802b0f9c0fb8013027e0054445801980c6242a00ac405221600040888549232a0054011801f00320134417887510d621e443b816d0366125c21340dba172013206acbc700422a5a069c8b5004221b2067d1e10ed5033606782be81970a746c384ab1b79030e15a82a91c7612ac779409981320abc15e8e688133391c15b8e52812f364c6ca82af1b1d004e00180128127006c881889880273e246a680130c8e025c41183f70bea19fc04c862301261892050c977009a274204cc5f50026353432388230cfe188c10b91df0b8e28240cd8d5c8127174c2d6849d0026353432388230cfe03bc24182d90125025e28d8529202d024e2fa8a0901c20874065408b971619ec5c040859e361a04796407b912201344a9407182ea0c6c18790210282044c2398070809718dc32b804a80eb25e402689d280cf01d403d401d95320dcc54b4013803a004c0658460809b111c0268067000213ac01890d7218e0fdc1ce808500c604fc6a686370116024c369849700a60f140b68ba8812713ac24b8053078a05b45d3408b81161b4c0298b028117014c58040858062021404986d301162e6a049cb990117125c17c408587922bca026d0c7009901fe302862480db1f5c81e87d51fca1f4c7d581ab0296059c0ac89cb2535019e863844700ce013400180a080cf0004275853700ce000c411806d1636416c1ce8063027e35342fa86370c8e01fc4ca816d0e5a0f142e18485096218940a191af062501fe02989a480db208c0018067009a0004275853700c604fc6a685f507ee18dc323839d21ae02644ca816d0e5a0f142e18485096218940a191af0cfd019e0268031000625fc36984471301015e31b850880a7030c7b9404d809a013e184864d232e46ac7f58f891fae0554330831d01090136143803180fe42e402b909b0062024c010805700fe014c018802101262fc402680bb009e2fdc3d48be280af019c0498021009e015a026c03100ce024c03f802101160134066806c809b01341ba406d8222008403f80930062013c0458097124a2fc45f589bf01c62f8c8b4806c812f2fdc38f89bc8117013c033809300fe00848bf86731359013e03f83e7009d014e2bd8bea809f019c04980310042025c5e4403180fe42e402986d30d7a024c010804f017639043ea85c301a62fbc045803121be0ff2069c0d307ce01fa069c6bd00ce024c03f802111fa23fc4e0917e80a7024c03f80670d7a014c0698a7902d5034e03f809300ce1af41f38053804245fc029802e819b2f2407489be80cf019c0498021019a248436987b912490336033864d11b10326088843d03be069a033c07f2172019a062c50305a2428a037d29f192201ba053ca330009019e3dc8093000a28cc03380a71a9a18dc369867500420a8c5f1820d01871f542e185e6814f01fc04980051466019c2fa8b230f7219d411d816a80cf024c0028a3300ce00847c48d4d0c6e2f8410687d50b8600c2033c093000a28cc010807f012605c47c485f51a9a248c4de8be1164618dc0f581e10062019c06a87b70a822fa2050c36d136502664d486d31355024e1e0807f03da0fe2042d01d0b2a1f9203fc4bf00fe02143dc80211f12023c0b58d4d0cae43cc0944085854e))) (q (q (ReplayFast.packedGroup 6 0x1ae00f81090dd5017e3088624805f00bc01089750e9e017a017c3dd005e00141c787bb004225d402fc6d912ed015e5f483470091015606a8393071e2a8a028c0af0042376a027c45d08be110c5f2840d17b50136026804f056a0aa472c404fa54e397a026cd911b2500ce018832e804b00cc0d68024806700cc527404b811e28b201dcab900422fba01bcb3d0042299a013c0bb0a7a12e40a2840d0075006e07f80f9056e0abc7654011803626b44b7883b1376040c4bd86d3137e009c3c08011072600dc1ad89a316c602d201bc14b00ae2862013c9bb0da6020c4df4009801202a2006c037001a006c013802100ee01ca01fc05508ea0184364400f801e034201ec13b1679005e00b89be8073178c2ef818c8053008400b89788037006c00b844712c5006e4ae802112b1005e00b80210dae25d200bc01710761af40b580df0c9a3f5c3ce855700be025400681010b2e00f46b94017800e005c8d585570036195c0268781002625844e88063009626c43df88710d6638bc4d3401ba2b225da00bd0b9009e0284369804f00261af44ba80631362411c4388007002e155c009916d000e0df41908038800300045e14009837e0a7c15a8f08800f00a400d823f02a6001c105859500320ffc00985ef00063f5c1fb92a9010a0014310810f0b8e0ad4154801f0b3606fc7778645001100a60038153002600fc014861b07ee02740678051064a0c7c2ae857700d618b47e788051faa1bcc7d082e1011501ae0828ddc80a3004c01485df007e054c003820323c6000438c807d0c1a038a014c01302a6001c03a83ff007e0244067823f07ba0fdc00280ab0c42021404e859f0052030c2cd8127015215e42de87ed0eee0da40c080508053004c06783dd00d602b408280b70aba0c9401483690ef61f3c2e084330b3602a205bc5770b6a18b43f887e8815b004c1ee83210aba16d43f68777063e00a41b440ab807e024410186270b8e02ac32280e68117022c6d740ab8026054c00383f7000a00fc1ff80910b3602a431385c7021e1744067823f0013004c10185ef0006039c31580ab0aba160c33e83dd014200240ee81f3030218ec1cc83688157080c07140a9837e0a746de407580ea371204ecdc1028e37c2048c01d007d022e6d8829d1b6501d66ec829d1be900fe0a9820b000f12fc00340398002456c03a853d009a269c4be8fff03561cb47f285c3038e050c19580390291001e00280070bc2004c00e83ff000607cc85c83f701fa02a410380f3088e054c2f582db076a0b4c086809d021e189c24e803f0842038c04892a9056a022a048c0132172000410380f30122032c06d812b1559027613c862100110246103810f0c4e050424e80e3084200fa00bc0c10025001e22380bd0cea054c009809d187a000c1fb80b70d020eec07e8da9002e003c05480ad0156188435686af08ca14bc0a885c70122006c0838007026102f60a98013187a0ffc00181f30bc2081c1fb800501fa02b405580b701e61ab435792a90a5e310c1578c3a816f0fdc07e80ad01520eec0098153000a02741ff800303e60cc40cb8199065205741bd82d3068a09cc346801b020e02dc05e409d829a027415d82b51d4505366e58ddf055e36820a4c9c3009a25c2023c595008e03420a0c1411c0219f46f141418cf62e1a067cdb91b960a746ef4085810a050415a82a9019e1a047774085810a0e3414f90f51e1905060a08dcb053a36e20a0c1410d02051e14e8dd482831a046e040fd8bc203f209fc60f01f501b646c806c8227121c1b5404f87ce013a038c20700e103f6089801281cb41a407240b38a3a02ca01bc0f7001a008401b40b785e61bba024cbe100422ab2006c049016d00260038009001a03f469040f9827e3d02003c0f9000d025e0a08147012e34da0a3c2b3056e34e20a0cd591a7a0abc6b6413f857a3aa204bc2bd1aa1020609f8097056a020209fc0971cbe0aec7234119823204e209dc03114c101e603c838a801b00341b38008826b2a8c0188bf28263306c60e852e801b0d9c00640718b5201c2085c02114ce1b645344103937600c44b741018f0210344db40fd820603f468c40f9820203e2003ce170216001a02fd083092e017a095c40d07f901be221812b0bd601ba07cc3671c2e03e46e9408981ae2f14550407b81120cba00ac30f064e068c00a807b0261033614c80cc802b005409f40a78532029a009c013027d00fe14c803e82670a64561413185324592097c29922dd04a614c899a81eb03d409f41238532059208ec299094d02fe14c80be823719ac09f41198532141a08ac2991705044e14c913a8223474409f410f8532459a084c2991ac103c614c8fae81bb0a3409f40d785323e0a068c299044102e614c80d081630a6414b406986a210b495f80d70e160adc087401b80360424009813f088e0c5405c8068803702c400c801d002604fc15f8ad50bc2193c0788feb003a004c09f80b1057e193c00c80dd15aa17841fb913b0036003c0b0864d06610426009813f003a02c456a915f002604fc00282bb003a0ad47438013027e001415d82b5003a02c415f8ad50bc2000c1fb8ea32276093c94a8d36820b04146e4829d1b6d041615a82a91dd900a601480c382120ad414e8d16805300a415a82a9018500a6014829d1b7206246c3401d888e0072061ceef0312) (ReplayFast.packedGroup 6 0xac003801b0022009400180f5000e000400580250006121400d8011010e00140248013016a165c00a802b016e030400b8dd100120abc15b8da71bfe03ac2f781fd025a038c9498140802f121400b8e630242045c6a981fd086a3cec00f861b0bde039c3fe80e30701005e41186a1055e0a7415b8023002e3a5c72685ef014a045c0fe806a8047047405f8d3300863c5c091805300460d4a012c01b0022002c04380050092004c05a8597000e015406180b70a7a005401e80c1004a009c045849b1e720abc14e8ec71a663c52013c49f00823e5403786bf0f4a070404f40258182001c2a2849f000a37ec6e8849b056e022c02780350226110c3d286bf03821e2a00dc0070016125400d800b0092030c05b8001000e12540438027009602ec07b8013016a165c8b68d991bf602ac2bd849c803f208c350855716461894323801f00e2013401c40138016001402480c3016e001c24980128017426c000c001002200b40058005002a022436c8823004a0e4c018802f00ae03bc034802900750096002882301121b6405480ef004a00a6847860f027e00a40304025800a208c04486d9015203bc1ce8083065e004404687b50f720172000c02d0106002c00287db002a022436c877f0f7200940008393065e023405e80790cde0172000c02d002a001400580890db21f6c0418085007600048b48006805f242409e8080805b00b4005c00b010e002c01e8485097a10a424284bd03e2155c00a802b0c8e00bc884807f003d002e01e800b090a208c01f403d808a00f4005c203040e002a022c015097a155c043802b00360044017849b0dc2189430280e2805f12f42ab8647104601240618015010e00ac31b80c90b72001c0c3805b0115006e25e8557002a021c01588230c8e032400d80ad0092030c31b802e803712f440d85c70036038a017c5b900ce001a015c0730da6028a014c6a506fe111436482d9033d003e08c800f0271006e0c680dd002f0df40c68017012e02940148132802f0df4015800506fa063405280b9008a005c00d8431000d00b605b808700c602ba014c1210131005e75382b71d4e0abc76440038006121c0458021156500460088029002d0046017909b00ea00b4048801100ca0052016c051014e031400a8051011e13d403a80a70f7200b43bf809d02da017a028c021105a25d406286d9002900fe25e803f0c49000e0018050809f000c027402580060092025c00300950036001800c802f000c00b401180060042061c00307f50226001808880b7000c02d40bd80060392016c003005902de0018340816b000c07640b380061532057c00322fd02b600180d88157000c0fb40a9800621ea053c0031075028e001891c8143000c0fc409d8006268a048c0031359023e00189ba811b000c54e408b80062f9a042c003151d020600188fc80f3000c5404075800625ba039c003124901760018a4e80af000c575405580062fd2013c495004d014e18b80788067000c01980068093000c0438341236a45fc053828e807f06ec284403b80062a4c0108bc08027430c3ea87a716ea014c20681c30c6e004a00ac003002a00ec02a8004807b12f401e403b800601cc25e803b007b184484680a316ee04dc336851b0b16007c06e803e8077000c2ab8637010e2fcc32b8bef00a6001a00ac085000600ec01e8bf3213646d45f784eb17ee2a8c09a8afb0356001415a882300ea430c40087d30286052c7d58a2f1ffe2e841e380148077000c0458049004204d457d8bf30102017484d8bf7011a07d401d8ba1011e015a01dc003004204d457d81ab17e62fdc1d8816d084e00ea02bc0031e86126c02b408f8d860f1c79b8125023e373c0608110811b000c0d58537004239947358c7d09362fa400384f30836153c2ad87d3174249dc1e386c51cc1022e0018049004204d44de81f70176364c8b6808586c6053c284811b064202ca040c003009200845f980758926001a02ec0030092008402e861317d10176001804900422fcc2fc8347000d00ee85c803a8093000c551803da136021a019c0ed081a00ca015c1150131001e01e80031536245400380750056017402484f501022e740b686d317c6017e308905b01f60e7402f848507890206001800700ba0124369877f17c50176001891501be000c5138a9b000e01d4015805d177e019402486d317c61a6c3bf8b9d07560d6c939906717b9019600180a70f75017600180750056001c5138a9b21362f8c04690b300ca2f745ce814b1e4900f600386d90dae001401e8003004221fc557804915220e3c02e403d8006001c36c86d7004221fc557804905a2198c41180c6800f000c0038bde806f000c01b8021069a00dc25b810a806f000c04089f914c200f456381ab006e034c001808501be0362042c0030efe058c308905b16522cec07d839d02da498c02f4081800600f45638a61006e034c0408003035603640b18b3b029622546ce839d01d102060018a61006e034c3ce8b3b036e2cda013c14b004d01d6001807480ef000c0fa808080bb12f41688556809b0c841c5401d800607d40264013a3f6155a003c0211555000e1fb83b500ba007400980070006033202ec3f7000e155c009800310460ffc323916d019a038419280f1095a0b64311862504e2127424183c100b901d65ef8031153501ce49080211119)) (q (ReplayFast.packedGroup 2 0x6147eb80070be617bc25e850309fe135c001809b016602c40078092800b135481780010c9a3f5c00384ff0b2612f428184d7000a007410580090166011c01980d700fa008403d400b825204bc1984007a3560002001c0010f7645b400087bb1fae006406f8095002200dc050800d07d5000600a800b010e) (ReplayFast.packedGroup 1 0x4326800300da0002001c007000213fc2f984bd0a063f5c326800b0002193400384bd0a060014001807700b21a2a001c0010c9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30135 : (runProg 6 (evenMask 217) (s30135,get4 s30135 0) p30135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h38 h64 h78 h87 h88 h90 h92 h94 h100 h102 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30135 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4951,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5808 u100 100) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2812 u23 23) u56 56),Z7029,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z173,(R (R Z4156 u78 78) u100 100),Z173,Z173⟩,⟨(R Z1064 u23 23),(R Z5128 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2047,(R Z6269 u16 16),Z2047,Z2047⟩,⟨(R u64 Z3070 64),(R Z7377 u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z360,(R Z4520 u100 100),Z360,Z360⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5282 u100 100),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u107 Z2272 107),(R Z6586 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3378,(R Z7592 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z565,Z4783,Z565,Z565⟩,⟨Z1507,(R Z5480 u100 100),Z1507,Z1507⟩,⟨(R u49 Z2529 49),(R Z6892 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R Z5007 u112 112),Z932,Z932⟩,⟨(R u107 Z1827 107),Z5962,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2878 120),(R Z7139 u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4228,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1099,(R (R Z5152 u78 78) u112 112),Z1099,Z1099⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6354 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7423 u88 88),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z390,Z4578,Z390,Z390⟩,⟨(R u90 Z1342 90),(R Z5322 u112 112),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 Z2320 109),(R Z6736 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3439,(R (R Z7647 u88 88) u92 92),Z3439,Z3439⟩⟩,⟨⟨(R Z614 u92 92),Z4838,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1575,Z5669,Z1575,Z1575⟩,⟨(R u49 Z2579 49),(R Z6936 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4024,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,Z5046,Z990,Z990⟩,⟨Z1890,Z6052,Z1890,Z1890⟩,⟨(R u126 Z2973 126),(R Z7232 u88 88),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u38 Z267 38),Z4304,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1115,(R Z5191 u78 78),Z1115,Z1115⟩,⟨(R u43 Z2213 43),(R Z6416 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u64 Z3216 64),(R Z7456 u94 94),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z455,Z4690,Z455,Z455⟩,⟨Z1385,Z5381,Z1385,Z1385⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6796 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3496,(R Z7674 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z677,(R Z4870 u100 100),Z677,Z677⟩,⟨(R u87 Z1606 87),Z5710,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2653 u56 56),Z6966,(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1006,(R Z5078 u78 78),Z1006,Z1006⟩,⟨(R u38 Z1969 38),Z6178,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u107 Z3028 107),(R (R Z7335 u16 16) u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z330,Z4360,Z330,Z330⟩,⟨(R u87 Z1192 87),(R Z5249 u100 100),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2238 107),Z6514,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3320,(R Z7532 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z507 u78 78),(R Z4746 u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1432,Z5451,Z1432,Z1432⟩,⟨(R u49 Z2505 49),(R Z6842 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3547,(R Z7776 u94 94),Z3547,Z3547⟩⟩,⟨⟨Z772,(R Z4914 u78 78),Z772,Z772⟩,⟨Z1627,(R Z5758 u100 100),Z1627,Z1627⟩,⟨(R u113 Z2714 113),(R Z6993 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3845,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4957 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5840,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u120 Z2818 120),(R Z7070 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z181,(R Z4168 u78 78),Z181,Z181⟩,⟨(R u87 Z1070 87),(R (R Z5133 u78 78) u112 112),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u38 Z2051 38),Z6300,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R Z3099 u128 128),(R Z7401 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z369,(R Z4534 u112 112),Z369,Z369⟩,⟨(R Z1276 u26 26),Z5295,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u45 Z2301 45),Z6618,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3390,(R Z7598 u94 94),Z3390,Z3390⟩⟩,⟨⟨Z579,(R Z4790 u100 100),Z579,Z579⟩,⟨(R Z1516 u94 94),(R Z5494 u112 112),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2549 113),(R Z6905 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3892,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z959 u23 23),Z5014,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1840,Z5978,Z1840,Z1840⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7152,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z4244,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1103,(R (R Z5159 u78 78) u100 100),Z1103,Z1103⟩,⟨Z2155,(R Z6368 u94 94),Z2155,Z2155⟩,⟨(R u109 Z3150 109),(R Z7428 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4596 u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5353,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u109 Z2325 109),Z6758,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3458,(R (R Z7653 u88 88) u94 94),Z3458,Z3458⟩⟩,⟨⟨Z618,Z4846,Z618,Z618⟩,⟨Z1582,(R Z5679 u100 100),Z1582,Z1582⟩,⟨(R u113 Z2602 113),Z6940,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4032 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z994,(R Z5057 u78 78),Z994,Z994⟩,⟨(R Z1939 u102 102),(R Z6066 u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u126 Z2983 126),(R (R Z7297 u16 16) u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z294 u78 78),Z4324,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1140,(R Z5199 u100 100),Z1140,Z1140⟩,⟨(R u43 Z2223 43),Z6434,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3258 u128 128),Z7470,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z470,(R Z4699 u112 112),Z470,Z470⟩,⟨(R Z1408 u92 92),(R Z5389 u100 100),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6806 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3503,(R Z7691 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R Z694 u16 16),Z4883,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1610,Z5716,Z1610,Z1610⟩,⟨Z2663,(R Z6971 u88 88),Z2663,Z2663⟩,Z3733⟩⟩,⟨⟨⟨Z139,Z4120,Z139,Z139⟩,⟨Z1015,(R Z5085 u78 78),Z1015,Z1015⟩,⟨Z2008,(R Z6194 u92 92),Z2008,Z2008⟩,⟨(R u107 Z3037 107),(R (R Z7339 u16 16) u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z335,Z4476,Z335,Z335⟩,⟨(R (R u87 Z1196 87) u88 88),Z5257,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2242,(R (R Z6536 u92 92) u94 94),Z2242,Z2242⟩,⟨Z3324,(R Z7537 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u43 Z521 43),(R Z4753 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1439 u26 26),Z5461,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u113 Z2512 113),(R Z6850 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3555,(R Z7780 u94 94),Z3555,Z3555⟩⟩,⟨⟨Z776,(R Z4920 u78 78),Z776,Z776⟩,⟨(R u64 Z1634 64),Z5771,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2731,(R Z6999 u92 92),Z2731,Z2731⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,Z4965,Z906,Z906⟩,⟨(R (R Z1778 u100 100) u102 102),Z5851,(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7095 u88 88),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4188 u78 78),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1077,(R (R Z5139 u78 78) u100 100),Z1077,Z1077⟩,⟨Z2058,(R Z6316 u94 94),Z2058,Z2058⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7413 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z378 u16 16),Z4550,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1283 90),(R Z5304 u112 112),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u45 Z2310 45),Z6666,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3412,(R Z7602 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R Z590 u16 16),Z4798,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1522,(R Z5502 u112 112),Z1522,Z1522⟩,⟨(R u113 Z2553 113),(R Z6919 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3984,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z969 87),Z5020,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1850,(R Z5994 u94 94),Z1850,Z1850⟩,⟨(R u113 Z2928 113),(R Z7186 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z247,Z4256,Z247,Z247⟩,⟨Z1107,(R Z5172 u78 78),Z1107,Z1107⟩,⟨Z2178,Z6386,Z2178,Z2178⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z7432 u88 88),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4620 u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5360,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨Z2329,(R Z6773 u16 16),Z2329,Z2329⟩,⟨Z3464,(R (R Z7657 u88 88) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u45 Z633 45),(R Z4854 u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1591,Z5692,Z1591,Z1591⟩,⟨(R u113 Z2614 113),(R Z6947 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4056,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z998,(R (R Z5064 u78 78) u100 100),Z998,Z998⟩,⟨(R u38 Z1956 38),(R Z6108 u16 16),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u90 Z2988 90),(R Z7302 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4332,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5210,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u107 Z2227 107),(R (R Z6454 u88 88) u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3263,(R Z7501 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R Z483 u26 26),(R Z4707 u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1418,(R Z5409 u112 112),Z1418,Z1418⟩,⟨(R u49 Z2490 49),(R (R Z6820 u88 88) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3517,(R (R Z7736 u92 92) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z724,(R Z4895 u112 112),Z724,Z724⟩,⟨Z1614,Z5740,Z1614,Z1614⟩,⟨(R u120 Z2672 120),(R Z6975 u88 88),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3756⟩⟩,⟨⟨⟨Z158,(R Z4130 u78 78),Z158,Z158⟩,⟨Z1031,(R Z5092 u78 78),Z1031,Z1031⟩,⟨Z2018,Z6210,Z2018,Z2018⟩,⟨(R u107 Z3045 107),(R (R Z7356 u16 16) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4494 u112 112),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1212,(R Z5263 u112 112),Z1212,Z1212⟩,⟨(R u43 Z2246 43),(R Z6550 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3328,(R (R Z7569 u88 88) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4759 u78 78) u100 100),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1471,Z5467,Z1471,Z1471⟩,⟨(R u113 Z2520 113),Z6857,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3575,(R Z7787 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z820,Z4936,Z820,Z820⟩,⟨(R u64 Z1643 64),Z5778,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u126 Z2769 126),(R Z7004 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z923 90),Z5001,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1784,(R Z5867 u112 112),Z1784,Z1784⟩,⟨(R u87 Z2833 87),(R (R Z7128 u92 92) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z194,Z4208,Z194,Z194⟩,⟨Z1095,(R Z5147 u78 78),Z1095,Z1095⟩,⟨Z2067,Z6330,Z2067,Z2067⟩,⟨(R u45 Z3121 45),Z7417,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z383,Z4564,Z383,Z383⟩,⟨(R u90 Z1290 90),Z5316,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u109 Z2314 109),(R Z6719 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3418,(R (R Z7634 u88 88) u94 94),Z3418,Z3418⟩⟩,⟨⟨Z604,Z4807,Z604,Z604⟩,⟨(R (R Z1541 u26 26) u62 62),Z5660,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u113 Z2557 113),(R Z6925 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z980 87),(R Z5037 u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1859,Z6018,Z1859,Z1859⟩,⟨Z2949,(R Z7206 u94 94),Z2949,Z2949⟩⟩,⟨⟨Z261,(R Z4280 u100 100),Z261,Z261⟩,⟨Z1111,(R Z5180 u78 78),Z1111,Z1111⟩,⟨Z2205,(R Z6404 u88 88),Z2205,Z2205⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z7449 u92 92),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4672,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1365,Z5375,Z1365,Z1365⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z6784 u94 94),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3489,(R Z7667 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u109 Z660 109),Z4862,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1602,(R Z5699 u112 112),Z1602,Z1602⟩,⟨Z2628,(R Z6961 u92 92),Z2628,Z2628⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4080,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1002,(R Z5072 u78 78),Z1002,Z1002⟩,⟨(R u38 Z1964 38),(R Z6130 u92 92),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨Z2999,(R (R Z7320 u16 16) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z318,Z4348,Z318,Z318⟩,⟨(R u87 Z1188 87),(R Z5217 u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2232 107),(R Z6494 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3283 64),(R Z7513 u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4733 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1422,Z5444,Z1422,Z1422⟩,⟨(R u49 Z2495 49),(R Z6825 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3524,(R Z7769 u94 94),Z3524,Z3524⟩⟩,⟨⟨(R Z749 u16 16),(R Z4905 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1618 87),Z5751,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2688 49),(R Z6979 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3761⟩⟩,⟨⟨⟨Z162,(R Z4148 u78 78),Z162,Z162⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5097 u78 78) u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2032,Z6226,Z2032,Z2032⟩,⟨Z3061,(R (R Z7364 u16 16) u94 94),Z3061,Z3061⟩⟩,⟨⟨Z354,Z4510,Z354,Z354⟩,⟨(R Z1222 u23 23),Z5271,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2250 43),(R Z6570 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3357,(R Z7574 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u107 Z556 107),(R Z4767 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1490,(R Z5474 u100 100),Z1490,Z1490⟩,⟨(R u49 Z2525 49),Z6871,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3586⟩,⟨⟨(R (R Z829 u78 78) u112 112),Z4942,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z5801 u100 100),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨Z2787,Z7010,Z2787,Z2787⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4954,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5810 u100 100) u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u120 Z2815 120),(R (R Z7059 u16 16) u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z175,(R Z4161 u78 78),Z175,Z175⟩,⟨(R Z1065 u23 23),(R (R Z5129 u78 78) u100 100),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2048,(R Z6282 u16 16),Z2048,Z2048⟩,⟨(R u64 Z3071 64),(R Z7383 u16 16),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z363,Z4528,Z363,Z363⟩,⟨(R Z1227 u56 56),(R Z5284 u100 100),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2278 107),(R Z6590 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3382,(R Z7593 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z567,Z4784,Z567,Z567⟩,⟨(R Z1513 u94 94),Z5488,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2530 49),Z6895,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,Z5009,Z936,Z936⟩,⟨(R u107 Z1828 107),(R Z5966 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7140 u94 94),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z225 65),Z4232,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1100,(R Z5154 u78 78),Z1100,Z1100⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6358,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3143 109),(R (R Z7424 u88 88) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z392,Z4580,Z392,Z392⟩,⟨(R u90 Z1343 90),Z5324,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 Z2322 109),(R Z6738 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,(R (R Z7648 u88 88) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R Z615 u92 92),Z4839,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1576,(R Z5674 u100 100),Z1576,Z1576⟩,⟨(R u49 Z2587 49),(R Z6937 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z991,(R Z5048 u112 112),Z991,Z991⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z6054 u88 88),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u90 Z2976 90),(R (R Z7248 u92 92) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z268,Z4310,Z268,Z268⟩,⟨Z1127,Z5193,Z1127,Z1127⟩,⟨(R u43 Z2214 43),Z6418,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3220 64),(R Z7457 u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z459,Z4692,Z459,Z459⟩,⟨Z1397,(R Z5383 u100 100),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6797 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3498,(R Z7675 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z688,(R (R Z4871 u100 100) u112 112),Z688,Z688⟩,⟨(R u87 Z1607 87),Z5711,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2654 u56 56),Z6967,(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4102 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1007,(R (R Z5079 u78 78) u100 100),Z1007,Z1007⟩,⟨Z1996,Z6182,Z1996,Z1996⟩,⟨(R u107 Z3031 107),(R (R Z7336 u16 16) u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z331,Z4366,Z331,Z331⟩,⟨(R u87 Z1193 87),Z5252,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2239 107),Z6518,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3321,(R Z7534 u94 94),Z3321,Z3321⟩⟩,⟨⟨Z512,Z4750,Z512,Z512⟩,⟨Z1433,Z5453,Z1433,Z1433⟩,⟨(R u113 Z2506 113),(R Z6843 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3550,(R Z7777 u94 94),Z3550,Z3550⟩⟩,⟨⟨Z773,(R Z4915 u78 78),Z773,Z773⟩,⟨(R u64 Z1629 64),(R Z5760 u100 100),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2720 113),(R Z6996 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z4960,Z883,Z883⟩,⟨Z1731,Z5842,Z1731,Z1731⟩,⟨(R u120 Z2819 120),(R Z7073 u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z184,(R (R Z4172 u78 78) u112 112),Z184,Z184⟩,⟨(R u87 Z1071 87),(R Z5135 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u38 Z2053 38),(R Z6304 u88 88),(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7402 u94 94),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z372,(R Z4536 u112 112),Z372,Z372⟩,⟨(R Z1278 u26 26),(R Z5298 u112 112),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 Z2306 45),Z6622,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3392,(R Z7599 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z586 u16 16),Z4793,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1517 u94 94),Z5496,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2550 113),(R Z6908 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3976,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,Z5015,Z960,Z960⟩,⟨Z1841,(R Z5982 u88 88),Z1841,Z1841⟩,⟨Z2893,(R (R Z7179 u16 16) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z237 65),Z4250,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1104,(R (R (R Z5160 u78 78) u100 100) u112 112),Z1104,Z1104⟩,⟨Z2175,Z6370,Z2175,Z2175⟩,⟨(R u109 Z3151 109),(R Z7429 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z401,(R Z4600 u100 100),Z401,Z401⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z5354 u100 100),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u109 Z2326 109),(R (R Z6767 u16 16) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,(R (R Z7654 u88 88) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u45 Z622 45),Z4848,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1584,Z5687,Z1584,Z1584⟩,⟨(R u113 Z2603 113),Z6941,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z995,(R Z5058 u78 78),Z995,Z995⟩,⟨(R u38 Z1950 38),(R Z6067 u94 94),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u126 Z2984 126),(R (R Z7298 u16 16) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4329,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5203 u112 112),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u43 Z2224 43),Z6438,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3260 u128 128),Z7475,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z472,(R Z4700 u112 112),Z472,Z472⟩,⟨(R Z1409 u92 92),(R Z5398 u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6809 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3505,(R Z7701 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R Z695 u16 16),(R Z4889 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1611,(R (R Z5720 u100 100) u112 112),Z1611,Z1611⟩,⟨(R u120 Z2665 120),(R (R Z6972 u88 88) u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3735⟩⟩,⟨⟨⟨Z141,(R Z4124 u78 78),Z141,Z141⟩,⟨Z1018,(R Z5087 u78 78),Z1018,Z1018⟩,⟨Z2012,(R Z6198 u94 94),Z2012,Z2012⟩,⟨(R u107 Z3041 107),(R (R Z7340 u16 16) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4480 u100 100),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5258,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2243 43),(R Z6538 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3325,Z7546,Z3325,Z3325⟩⟩,⟨⟨(R u43 Z522 43),(R Z4756 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1466,Z5463,Z1466,Z1466⟩,⟨(R u113 Z2513 113),(R Z6851 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3557,(R Z7782 u94 94),Z3557,Z3557⟩⟩,⟨⟨Z808,Z4922,Z808,Z808⟩,⟨Z1636,Z5773,Z1636,Z1636⟩,⟨Z2734,(R Z7001 u94 94),Z2734,Z2734⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z907 u26 26),(R Z4993 u100 100),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1779 u100 100) u102 102),(R Z5854 u112 112),(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7098 u94 94),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R Z191 u100 100),Z4194,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u87 Z1082 87),(R Z5141 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u38 Z2060 38),Z6318,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7414 u94 94),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z379 u16 16),Z4552,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1284 90),(R Z5306 u112 112),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 Z2311 45),Z6713,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3413,(R Z7603 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R Z591 u16 16),Z4801,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1527,Z5507,Z1527,Z1527⟩,⟨(R u113 Z2554 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3990,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,(R Z5023 u100 100),Z970,Z970⟩,⟨Z1853,Z5998,Z1853,Z1853⟩,⟨(R u113 Z2934 113),Z7189,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u38 Z251 38),Z4268,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1108,(R (R Z5173 u78 78) u112 112),Z1108,Z1108⟩,⟨Z2202,Z6390,Z2202,Z2202⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R Z7444 u92 92) u94 94),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z405 u88 88),Z4652,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1360,(R Z5368 u112 112),Z1360,Z1360⟩,⟨(R u45 Z2330 45),Z6779,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3465,(R (R Z7658 u88 88) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u45 Z634 45),Z4856,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1599,(R Z5693 u112 112),Z1599,Z1599⟩,⟨(R u113 Z2616 113),(R Z6950 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4062,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z999,(R Z5067 u78 78),Z999,Z999⟩,⟨(R u38 Z1959 38),Z6110,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u126 Z2989 126),(R Z7303 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4334 u100 100),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u87 Z1185 87),Z5212,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u107 Z2228 107),(R (R Z6456 u88 88) u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3270 64),(R (R Z7502 u88 88) u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4708 u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1419,(R Z5411 u112 112),Z1419,Z1419⟩,⟨(R u49 Z2491 49),(R Z6822 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3519,(R (R Z7737 u92 92) u94 94),Z3519,Z3519⟩⟩,⟨⟨(R Z746 u16 16),(R Z4897 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1615 87),Z5742,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2678 u100 100),(R Z6976 u88 88),(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3758⟩⟩,⟨⟨⟨Z159,(R Z4132 u78 78),Z159,Z159⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5093 u78 78) u100 100),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2020,Z6214,Z2020,Z2020⟩,⟨Z3047,(R (R Z7357 u16 16) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R u87 Z346 87),(R Z4496 u112 112),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1213,Z5265,Z1213,Z1213⟩,⟨(R u43 Z2247 43),(R Z6554 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3339,(R Z7571 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u107 Z547 107),(R Z4762 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1477,(R Z5468 u112 112),Z1477,Z1477⟩,⟨(R u113 Z2521 113),Z6863,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,(R Z7789 u94 94),Z3581,Z3581⟩⟩,⟨⟨(R (R Z825 u78 78) u112 112),Z4937,(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R Z1646 u16 16),(R Z5780 u112 112),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z7005 u94 94),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z924 90),Z5002,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u43 Z1789 43),Z5954,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2867 120),(R Z7129 u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4212,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,(R (R Z5148 u78 78) u100 100),Z1096,Z1096⟩,⟨(R u120 Z2085 120),Z6334,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7418,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z384,Z4568,Z384,Z384⟩,⟨Z1293,Z5317,Z1293,Z1293⟩,⟨(R u109 Z2315 109),(R Z6721 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3432,(R (R (R Z7643 u88 88) u92 92) u94 94),Z3432,Z3432⟩⟩,⟨⟨Z609,(R Z4808 u112 112),Z609,Z609⟩,⟨(R (R Z1545 u26 26) u62 62),Z5662,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u113 Z2558 113),(R Z6926 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4010,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,Z5041,Z982,Z982⟩,⟨Z1861,Z6042,Z1861,Z1861⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7215 u88 88),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4294 u112 112),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1112,(R Z5182 u78 78),Z1112,Z1112⟩,⟨Z2206,Z6406,Z2206,Z2206⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7453 u94 94),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4674 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1369,Z5376,Z1369,Z1369⟩,⟨(R u45 Z2336 45),Z6788,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3491,(R Z7668 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u109 Z663 109),(R Z4863 u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1603 87),(R Z5701 u112 112),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2648,(R Z6962 u94 94),Z2648,Z2648⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4082,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1003,(R Z5073 u78 78),Z1003,Z1003⟩,⟨(R u38 Z1965 38),(R Z6134 u94 94),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u43 Z3005 43),(R (R Z7323 u16 16) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4350 u112 112),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1189 87),Z5219,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2233 107),(R Z6498 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R (R Z7522 u92 92) u94 94),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨(R u90 Z499 90),Z4736,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1423,(R Z5445 u100 100),Z1423,Z1423⟩,⟨(R u49 Z2496 49),(R Z6830 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3525,(R Z7770 u94 94),Z3525,Z3525⟩⟩,⟨⟨Z755,(R Z4906 u78 78),Z755,Z755⟩,⟨Z1621,(R Z5754 u100 100),Z1621,Z1621⟩,⟨(R u49 Z2693 49),(R Z6980 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3762⟩⟩,⟨⟨⟨Z164,(R Z4150 u78 78),Z164,Z164⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5099 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2043,(R Z6242 u16 16),Z2043,Z2043⟩,⟨(R u64 Z3063 64),(R (R Z7365 u16 16) u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z356,Z4512,Z356,Z356⟩,⟨(R (R Z1223 u23 23) u56 56),Z5274,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u43 Z2251 43),(R Z6574 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3372,(R Z7575 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u107 Z557 107),Z4774,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1503,(R Z5475 u100 100),Z1503,Z1503⟩,⟨(R u49 Z2526 49),Z6872,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3587⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4946,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R Z5802 u100 100) u112 112),(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨(R (R Z2809 u23 23) u56 56),Z7016,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3842,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4955,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5815 u100 100),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u120 Z2816 120),(R Z7062 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z178,(R Z4164 u78 78),Z178,Z178⟩,⟨Z1067,(R Z5131 u78 78),Z1067,Z1067⟩,⟨Z2049,Z6294,Z2049,Z2049⟩,⟨Z3076,Z7398,Z3076,Z3076⟩⟩,⟨⟨Z365,Z4530,Z365,Z365⟩,⟨Z1254,Z5292,Z1254,Z1254⟩,⟨(R (R Z2294 u100 100) u112 112),(R Z6594 u94 94),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3385,(R Z7595 u92 92),Z3385,Z3385⟩⟩,⟨⟨Z568,Z4787,Z568,Z568⟩,⟨(R Z1514 u94 94),(R Z5489 u112 112),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2531 49),(R Z6901 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z957 u23 23),Z5011,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1833 u100 100),Z5970,(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7141 u94 94),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4234 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1101,(R Z5156 u78 78),Z1101,Z1101⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6362 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3145 109),(R (R Z7425 u88 88) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z394,Z4586,Z394,Z394⟩,⟨(R u90 Z1353 90),Z5326,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2323 109),(R Z6739 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,(R (R Z7650 u88 88) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R Z616 u92 92),(R Z4840 u100 100),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1578,(R (R Z5675 u100 100) u112 112),Z1578,Z1578⟩,⟨(R u49 Z2588 49),Z6938,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4028,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z992,(R Z5050 u112 112),Z992,Z992⟩,⟨(R u109 Z1930 109),(R Z6056 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 Z2978 126),(R Z7251 u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z276,Z4312,Z276,Z276⟩,⟨Z1128,Z5196,Z1128,Z1128⟩,⟨(R u43 Z2216 43),Z6422,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3226,(R Z7458 u94 94),Z3226,Z3226⟩⟩,⟨⟨Z460,(R Z4697 u112 112),Z460,Z460⟩,⟨Z1399,(R Z5384 u100 100),Z1399,Z1399⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6800,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3500,(R Z7676 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R Z692 u16 16),(R Z4873 u100 100),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1608,(R Z5712 u112 112),Z1608,Z1608⟩,⟨(R u120 Z2659 120),Z6968,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4104 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1008,(R Z5082 u78 78),Z1008,Z1008⟩,⟨Z1997,(R Z6186 u88 88),Z1997,Z1997⟩,⟨(R u107 Z3033 107),(R (R Z7337 u16 16) u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u87 Z332 87),Z4368,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1194 87),(R Z5253 u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2240 107),Z6522,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3322,(R Z7535 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u43 Z516 43),(R Z4751 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1434 u26 26),Z5454,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u113 Z2509 113),(R Z6848 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3551,(R Z7778 u94 94),Z3551,Z3551⟩⟩,⟨⟨Z774,(R (R Z4916 u78 78) u112 112),Z774,Z774⟩,⟨Z1630,Z5768,Z1630,Z1630⟩,⟨(R u113 Z2725 113),(R Z6997 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3849,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z904 u26 26),(R Z4961 u112 112),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u38 Z1742 38),(R Z5844 u112 112),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7086 u94 94),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z188,(R Z4178 u78 78),Z188,Z188⟩,⟨(R u87 Z1072 87),(R Z5137 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2054,(R Z6310 u92 92),Z2054,Z2054⟩,⟨(R (R Z3101 u92 92) u128 128),Z7406,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z375 u16 16),Z4542,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1279 u26 26),Z5300,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 Z2308 45),Z6654,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3393,(R Z7600 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R Z587 u16 16),(R Z4794 u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1518,Z5498,Z1518,Z1518⟩,⟨(R u113 Z2551 113),Z6909,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3978 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z967 87),(R Z5016 u112 112),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1847,Z5986,Z1847,Z1847⟩,⟨(R u49 Z2902 49),(R Z7180 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4252,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1105,(R (R Z5162 u78 78) u100 100),Z1105,Z1105⟩,⟨Z2176,Z6374,Z2176,Z2176⟩,⟨(R u126 Z3189 126),(R Z7430 u88 88),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4604 u100 100) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R u90 Z1357 90) u92 92),Z5357,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u109 Z2327 109),(R (R Z6769 u16 16) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3462,(R (R Z7655 u88 88) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u45 Z628 45),Z4849,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1585,(R Z5688 u112 112),Z1585,Z1585⟩,⟨(R u113 Z2604 113),Z6942,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3680⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,⟨Z996,(R Z5061 u78 78),Z996,Z996⟩,⟨(R u38 Z1953 38),(R Z6068 u94 94),(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7300 u16 16),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4330,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5205,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u43 Z2225 43),Z6442,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3261 u128 128),(R Z7489 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z477,(R Z4705 u112 112),Z477,Z477⟩,⟨(R Z1410 u92 92),(R Z5403 u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6812,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3506,(R (R Z7733 u92 92) u94 94),Z3506,Z3506⟩⟩,⟨⟨Z696,Z4891,Z696,Z696⟩,⟨(R u87 Z1612 87),(R Z5724 u100 100),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u120 Z2667 120),(R (R Z6973 u88 88) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3737⟩⟩,⟨⟨⟨Z150,(R Z4126 u78 78),Z150,Z150⟩,⟨Z1019,(R Z5090 u78 78),Z1019,Z1019⟩,⟨Z2015,Z6202,Z2015,Z2015⟩,⟨(R u107 Z3042 107),(R (R (R Z7353 u16 16) u92 92) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u87 Z340 87),Z4488,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5261,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2244 43),(R Z6542 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3326,(R Z7567 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u43 Z531 43),(R Z4757 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1467,(R Z5464 u100 100),Z1467,Z1467⟩,⟨(R u113 Z2516 113),(R Z6852 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3559,(R Z7783 u94 94),Z3559,Z3559⟩⟩,⟨⟨Z809,(R Z4932 u112 112),Z809,Z809⟩,⟨(R u64 Z1638 64),(R Z5774 u112 112),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7002 u94 94),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z908 u26 26),(R Z4997 u112 112),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1780 u100 100) u102 102),(R Z5856 u112 112),(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,⟨(R u87 Z2828 87),(R (R Z7109 u88 88) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z192 u100 100),Z4196,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u87 Z1083 87),(R (R Z5143 u78 78) u112 112),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u38 Z2062 38),Z6322,(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z3105,Z7415,Z3105,Z3105⟩⟩,⟨⟨Z380,(R Z4554 u100 100),Z380,Z380⟩,⟨(R u90 Z1286 90),Z5311,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 Z2312 45),(R Z6715 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3415,Z7612,Z3415,Z3415⟩⟩,⟨⟨Z596,Z4803,Z596,Z596⟩,⟨Z1533,(R Z5654 u100 100),Z1533,Z1533⟩,⟨(R u113 Z2555 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3992,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,(R (R Z5024 u100 100) u112 112),Z971,Z971⟩,⟨Z1856,Z6010,Z1856,Z1856⟩,⟨Z2942,(R Z7193 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z255,Z4274,Z255,Z255⟩,⟨Z1109,(R Z5175 u78 78),Z1109,Z1109⟩,⟨Z2203,Z6394,Z2203,Z2203⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R Z7447 u92 92),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨Z406,(R Z4656 u112 112),Z406,Z406⟩,⟨Z1361,Z5372,Z1361,Z1361⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6780,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3467,(R Z7660 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u109 Z657 109),Z4858,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1600 87),Z5695,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2617 113),(R Z6959 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4064,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1000,(R (R Z5068 u78 78) u112 112),Z1000,Z1000⟩,⟨(R u38 Z1961 38),Z6118,(R u38 Z1961 38),(R u38 Z1961 38)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R Z7311 u16 16) u94 94),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z300,(R Z4336 u100 100),Z300,Z300⟩,⟨(R u87 Z1186 87),(R Z5213 u100 100),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2229 107),(R (R Z6458 u88 88) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3271 64),(R (R Z7503 u88 88) u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u90 Z488 90),Z4726,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1420,Z5416,Z1420,Z1420⟩,⟨(R u49 Z2492 49),(R Z6823 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3521,(R (R Z7738 u92 92) u94 94),Z3521,Z3521⟩⟩,⟨⟨(R Z747 u16 16),Z4902,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1616 87),(R Z5744 u112 112),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2681,(R Z6977 u88 88),Z2681,Z2681⟩,Z3759⟩⟩,⟨⟨⟨Z160,(R Z4142 u78 78),Z160,Z160⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5095 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2021,Z6218,Z2021,Z2021⟩,⟨Z3052,(R (R Z7362 u16 16) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z348,Z4502,Z348,Z348⟩,⟨Z1215,Z5267,Z1215,Z1215⟩,⟨(R u43 Z2248 43),(R Z6558 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3351,(R Z7572 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4763 u78 78) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1483,Z5470,Z1483,Z1483⟩,⟨(R u49 Z2523 49),Z6869,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3582,(R Z7791 u94 94),Z3582,Z3582⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),Z4940,(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R Z5782 u112 112),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z7006 u94 94),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z926 90),(R Z5003 u100 100),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u43 Z1793 43),Z5956,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u120 Z2869 120),(R Z7137 u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4216,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1097,(R Z5150 u78 78),Z1097,Z1097⟩,⟨(R (R (R Z2097 u100 100) u102 102) u112 112),Z6338,(R (R (R Z2097 u100 100) u102 102) u112 112),(R (R (R Z2097 u100 100) u102 102) u112 112)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7419,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z386,(R Z4570 u112 112),Z386,Z386⟩,⟨Z1306,(R Z5318 u100 100),Z1306,Z1306⟩,⟨(R u109 Z2316 109),(R Z6722 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3433,(R (R Z7644 u88 88) u92 92),Z3433,Z3433⟩⟩,⟨⟨(R Z612 u92 92),Z4810,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1572,(R Z5663 u100 100),Z1572,Z1572⟩,⟨Z2575,Z6933,Z2575,Z2575⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4012,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,(R Z5042 u112 112),Z986,Z986⟩,⟨Z1862,Z6044,Z1862,Z1862⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7218 u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4296 u112 112),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1113,(R (R Z5184 u78 78) u112 112),Z1113,Z1113⟩,⟨(R u43 Z2210 43),(R Z6410 u92 92),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3211,(R Z7454 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z437 65),(R Z4676 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1383,(R Z5377 u112 112),Z1383,Z1383⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6789,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3493,(R Z7669 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u109 Z664 109),Z4865,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1604,Z5706,Z1604,Z1604⟩,⟨(R Z2650 u56 56),Z6964,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4084,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1004,(R Z5076 u78 78),Z1004,Z1004⟩,⟨(R u38 Z1966 38),Z6138,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u43 Z3009 43),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z328,(R Z4352 u112 112),Z328,Z328⟩,⟨(R u87 Z1190 87),Z5221,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2234 107),Z6502,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3318,(R Z7526 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z501 90),Z4741,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1430,Z5448,Z1430,Z1430⟩,⟨(R u49 Z2499 49),Z6833,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3545,(R Z7772 u94 94),Z3545,Z3545⟩⟩,⟨⟨Z758,(R Z4909 u78 78),Z758,Z758⟩,⟨Z1625,(R Z5755 u100 100),Z1625,Z1625⟩,⟨(R u49 Z2694 49),(R Z6983 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3763⟩⟩,⟨⟨⟨Z165,(R Z4152 u78 78),Z165,Z165⟩,⟨Z1042,(R Z5101 u78 78),Z1042,Z1042⟩,⟨Z2044,(R (R Z6245 u16 16) u88 88),Z2044,Z2044⟩,⟨(R u64 Z3065 64),(R (R Z7366 u16 16) u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z357,Z4514,Z357,Z357⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5279 u100 100),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u43 Z2252 43),(R Z6578 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3373,(R Z7576 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u107 Z558 107),(R Z4779 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1504,(R (R Z5476 u100 100) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2527 49),(R Z6885 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4947 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z5804 u100 100),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R (R Z2810 u23 23) u56 56),Z7017,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3843,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4956,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5838 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u120 (R u87 Z2817 87) 120),Z7069,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z179,(R Z4166 u78 78),Z179,Z179⟩,⟨(R Z1068 u23 23),(R Z5132 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u38 Z2050 38),Z6298,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z3080,(R Z7399 u88 88),Z3080,Z3080⟩⟩,⟨⟨Z366,Z4532,Z366,Z366⟩,⟨(R Z1275 u26 26),(R Z5293 u112 112),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u45 Z2299 45),Z6610,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3388,(R Z7597 u94 94),Z3388,Z3388⟩⟩,⟨⟨Z573,Z4789,Z573,Z573⟩,⟨(R Z1515 u94 94),Z5491,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2532 49),Z6904,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3601⟩⟩,⟨⟨⟨Z35,Z3890,Z35,Z35⟩,⟨(R Z958 u23 23),(R Z5012 u100 100),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1838,Z5974,Z1838,Z1838⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7142 u94 94),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4236 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1102,(R (R Z5158 u78 78) u100 100),Z1102,Z1102⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6366 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3147 109),(R Z7427 u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z397,Z4588,Z397,Z397⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z5352,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u109 Z2324 109),Z6742,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,(R (R Z7652 u88 88) u94 94),Z3454,Z3454⟩⟩,⟨⟨(R Z617 u92 92),(R Z4844 u112 112),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1579,(R Z5677 u100 100),Z1579,Z1579⟩,⟨(R u49 Z2591 49),Z6939,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4030 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z993,Z5055,Z993,Z993⟩,⟨(R u109 Z1931 109),(R Z6065 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R Z7295 u16 16) u88 88),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z285,Z4322,Z285,Z285⟩,⟨Z1131,Z5198,Z1131,Z1131⟩,⟨(R u43 Z2218 43),Z6430,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3237,Z7468,Z3237,Z3237⟩⟩,⟨⟨Z466,(R Z4698 u112 112),Z466,Z466⟩,⟨(R Z1407 u92 92),(R (R Z5385 u100 100) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6801,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3501,(R Z7680 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z693 u16 16),(R Z4875 u100 100),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u87 Z1609 87),Z5714,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u120 Z2661 120),Z6969,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4112,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1009,(R (R Z5083 u78 78) u112 112),Z1009,Z1009⟩,⟨Z2006,Z6190,Z2006,Z2006⟩,⟨(R u107 Z3035 107),(R (R Z7338 u16 16) u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u87 Z334 87),Z4472,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5255,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u107 Z2241 107),(R (R Z6534 u92 92) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3323,(R Z7536 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u43 Z519 43),(R Z4752 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1435 u26 26),(R Z5459 u112 112),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u113 Z2511 113),(R Z6849 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3553,(R Z7779 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z775,(R Z4918 u78 78),Z775,Z775⟩,⟨(R u64 Z1632 64),(R Z5769 u112 112),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2726 113),(R Z6998 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z905 u26 26),Z4963,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1755,(R Z5846 u112 112),Z1755,Z1755⟩,⟨(R u120 Z2821 120),Z7087,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4180 u78 78),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1076,(R Z5138 u78 78),Z1076,Z1076⟩,⟨Z2056,(R Z6314 u94 94),Z2056,Z2056⟩,⟨(R Z3102 u92 92),(R Z7411 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z377 u16 16),Z4544,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1281 90),Z5302,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u45 Z2309 45),Z6662,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3395,(R Z7601 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R Z588 u16 16),Z4796,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1521,(R Z5500 u112 112),Z1521,Z1521⟩,⟨(R u113 Z2552 113),(R Z6917 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3980 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z968 87),Z5018,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1849,(R Z5990 u92 92),Z1849,Z1849⟩,⟨(R u113 Z2921 113),(R Z7182 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z244,Z4254,Z244,Z244⟩,⟨Z1106,(R (R Z5164 u78 78) u100 100),Z1106,Z1106⟩,⟨Z2177,Z6382,Z2177,Z2177⟩,⟨(R u126 Z3201 126),(R Z7431 u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4612 u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5358 u112 112),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 Z2328 109),(R (R Z6770 u16 16) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3463,(R (R Z7656 u88 88) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u45 Z631 45),Z4853,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1588,Z5690,Z1588,Z1588⟩,⟨(R u113 Z2605 113),Z6946,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4052 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z997,(R Z5063 u78 78),Z997,Z997⟩,⟨(R u38 Z1955 38),Z6102,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u90 Z2987 90),(R Z7301 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4331,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5207,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u107 Z2226 107),(R Z6450 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3262 u128 128),(R Z7492 u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4706 u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1411 u92 92),Z5407,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2457 u16 16),(R (R Z6819 u88 88) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3510,(R (R Z7734 u92 92) u94 94),Z3510,Z3510⟩⟩,⟨⟨(R Z697 u16 16),Z4893,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u87 Z1613 87),(R Z5738 u112 112),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2669,(R Z6974 u88 88),Z2669,Z2669⟩,Z3741⟩⟩,⟨⟨⟨Z156,(R Z4128 u78 78),Z156,Z156⟩,⟨Z1025,(R Z5091 u78 78),Z1025,Z1025⟩,⟨Z2017,Z6206,Z2017,Z2017⟩,⟨(R u107 Z3044 107),(R (R Z7354 u16 16) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u87 Z342 87),Z4492,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5262,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2245 43),(R Z6546 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3327,(R (R Z7568 u88 88) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u107 Z542 107),(R Z4758 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1468,Z5466,Z1468,Z1468⟩,⟨(R u113 Z2518 113),(R Z6853 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,(R Z7785 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z811,Z4934,Z811,Z811⟩,⟨(R u64 Z1640 64),Z5776,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z7003 u94 94),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z920 90),Z4999,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R Z1782 u102 102),Z5861,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u87 Z2831 87),(R Z7112 u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z193 u100 100),Z4206,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1093,(R Z5145 u78 78),Z1093,Z1093⟩,⟨(R u38 Z2064 38),Z6326,(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨(R u45 Z3119 45),Z7416,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z381,(R Z4556 u100 100),Z381,Z381⟩,⟨(R u90 Z1287 90),Z5315,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 Z2313 109),Z6718,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3417,Z7614,Z3417,Z3417⟩⟩,⟨⟨Z602,(R Z4804 u100 100),Z602,Z602⟩,⟨(R Z1540 u26 26),(R Z5658 u112 112),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u113 Z2556 113),(R Z6924 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z979 87),(R Z5028 u100 100),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1858,Z6014,Z1858,Z1858⟩,⟨Z2946,Z7196,Z2946,Z2946⟩⟩,⟨⟨(R u38 Z256 38),Z4276,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1110,(R (R Z5178 u78 78) u112 112),Z1110,Z1110⟩,⟨Z2204,(R Z6402 u88 88),Z2204,Z2204⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R Z7448 u92 92),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z4664,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1362,(R Z5373 u100 100),Z1362,Z1362⟩,⟨(R u45 Z2333 45),(R Z6781 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3488,(R Z7661 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u109 Z659 109),(R Z4859 u100 100),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1601,Z5697,Z1601,Z1601⟩,⟨Z2626,Z6960,Z2626,Z2626⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4076,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1001,(R Z5070 u78 78),Z1001,Z1001⟩,⟨(R u38 Z1962 38),Z6126,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7314 u16 16),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z309,Z4346,Z309,Z309⟩,⟨(R u87 Z1187 87),Z5216,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2230 107),(R (R Z6460 u88 88) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3274 64),(R Z7507 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z489,Z4728,Z489,Z489⟩,⟨Z1421,Z5443,Z1421,Z1421⟩,⟨(R u49 Z2494 49),(R Z6824 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3522,(R (R Z7739 u92 92) u94 94),Z3522,Z3522⟩⟩,⟨⟨(R Z748 u16 16),(R Z4904 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1617,(R Z5746 u112 112),Z1617,Z1617⟩,⟨(R u49 Z2682 49),(R Z6978 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3760⟩⟩,⟨⟨⟨Z161,(R Z4144 u78 78),Z161,Z161⟩,⟨(R Z1038 u88 88),(R Z5096 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2026,Z6222,Z2026,Z2026⟩,⟨Z3056,(R (R Z7363 u16 16) u94 94),Z3056,Z3056⟩⟩,⟨⟨Z353,Z4504,Z353,Z353⟩,⟨Z1218,(R Z5268 u100 100),Z1218,Z1218⟩,⟨(R u43 Z2249 43),(R Z6562 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3353,(R Z7573 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u107 Z551 107),(R Z4765 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1489,Z5472,Z1489,Z1489⟩,⟨(R u49 Z2524 49),Z6870,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3585⟩,⟨⟨(R (R Z827 u78 78) u112 112),Z4941,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),Z5787,(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2778 126),(R Z7007 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z927 90),Z5006,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1807,Z5958,Z1807,Z1807⟩,⟨(R u120 Z2872 120),(R Z7138 u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4220 u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1098,(R Z5151 u78 78),Z1098,Z1098⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6350,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7420,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z388,(R Z4572 u112 112),Z388,Z388⟩,⟨(R u90 Z1341 90),Z5321,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 Z2317 109),Z6725,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3434,(R (R Z7646 u88 88) u92 92),Z3434,Z3434⟩⟩,⟨⟨Z613,Z4812,Z613,Z613⟩,⟨Z1573,Z5666,Z1573,Z1573⟩,⟨(R u49 Z2576 49),(R Z6934 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4016 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z5044,Z989,Z989⟩,⟨Z1863,Z6050,Z1863,Z1863⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z7229 u88 88) u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u38 Z266 38),Z4302,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1114,(R (R Z5186 u78 78) u112 112),Z1114,Z1114⟩,⟨(R u43 Z2212 43),(R Z6414 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 Z3213 64),(R Z7455 u94 94),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4684,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,Z5379,Z1384,Z1384⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6794 u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3495,(R Z7673 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R Z665 u78 78),Z4867,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1605,(R Z5708 u100 100),Z1605,Z1605⟩,⟨(R Z2651 u56 56),Z6965,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,(R Z5077 u78 78),Z1005,Z1005⟩,⟨(R u38 Z1967 38),Z6174,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u43 Z3018 43),(R (R (R Z7334 u16 16) u88 88) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u87 Z329 87),Z4358,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1191 87),Z5247,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2235 107),Z6510,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3319,(R Z7531 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u90 Z505 90),Z4745,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1431,(R Z5449 u112 112),Z1431,Z1431⟩,⟨(R u49 Z2502 49),(R (R Z6839 u92 92) u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3546,(R Z7773 u94 94),Z3546,Z3546⟩⟩,⟨⟨Z764,(R (R Z4912 u78 78) u100 100),Z764,Z764⟩,⟨Z1626,(R (R Z5756 u100 100) u112 112),Z1626,Z1626⟩,⟨(R u113 Z2708 113),(R (R Z6992 u92 92) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3765⟩⟩,⟨⟨⟨Z172,(R (R Z4154 u78 78) u100 100),Z172,Z172⟩,⟨(R Z1063 u23 23),(R Z5127 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2046,(R Z6261 u16 16),Z2046,Z2046⟩,⟨Z3067,(R (R Z7368 u16 16) u94 94),Z3067,Z3067⟩⟩,⟨⟨Z359,Z4516,Z359,Z359⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R Z5280 u100 100) u112 112),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u107 Z2271 107),(R Z6582 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3375,(R (R Z7588 u92 92) u94 94),Z3375,Z3375⟩⟩,⟨⟨Z559,Z4781,Z559,Z559⟩,⟨Z1506,(R Z5478 u100 100),Z1506,Z1506⟩,⟨(R u49 Z2528 49),(R Z6889 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4949,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R Z5806 u100 100),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2811 u23 23) u56 56),Z7018,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30135 ok30135)
