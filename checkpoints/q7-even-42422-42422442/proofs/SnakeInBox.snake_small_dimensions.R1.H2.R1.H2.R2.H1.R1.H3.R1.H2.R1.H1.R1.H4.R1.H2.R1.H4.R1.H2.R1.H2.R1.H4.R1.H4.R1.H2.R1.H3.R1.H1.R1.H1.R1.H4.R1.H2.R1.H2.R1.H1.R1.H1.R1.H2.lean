import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s40832 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16577880247) (lf 129754184122416) (lf 90117)) (node (lf 10478164998020038557708) (lf 11543085091) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 94905178124558541550665770) (lf 123155906297886) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 974937) (lf 116010826203184) (lf 974937) (lf 974937))) (node (node (lf 10268778631) (lf 3522833) (lf 1098979475154960420) (lf 10268778631)) (node (lf 828759099600830600) (lf 6715299469142098378768) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 175926223011888) (lf 9298059833138968330294) (lf 175926223011888) (lf 175926223011888)) (node (lf 2056347) (lf 666607515668217864) (lf 2056347) (lf 2056347))) (node (node (lf 87420906365063) (lf 3547567) (lf 855780690384879664) (lf 87420906365063)) (node (lf 7449485351) (lf 86871619387416) (lf 7449485351) (lf 7449485351)) (node (lf 128106595131529) (lf 123159530176596) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 8707628891700623392780) (lf 15906709733) (lf 15906709733))) (node (node (lf 117110136283283) (lf 3424633) (lf 8707908145663846449220) (lf 117110136283283)) (node (lf 11363716799950764785684) (lf 1135007169977434140) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8781650092566125297862) (lf 14161313828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135037413930401964) (lf 828752501322055700) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 7158066364012550996100) (lf 16980598971) (lf 16376070260) (lf 7158066364012550996100)) (node (lf 352291) (lf 954870335600754742) (lf 352291) (lf 352291)) (node (lf 35738222026797) (lf 113261241024556) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023647) (lf 116011631575108) (lf 2023647) (lf 2023647))) (node (node (lf 2885787659) (lf 3490077) (lf 801731997163995174) (lf 2885787659)) (node (lf 1053936882281627786) (lf 8264916043329066860560) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 97926681115943859833552900) (lf 109963645616186) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14832804045) (lf 882780298319200264) (lf 14832804045) (lf 14832804045))) (node (node (lf 44531361898505) (lf 3490125) (lf 8707908134668730171440) (lf 44531361898505)) (node (lf 4362477613) (lf 100065759117336) (lf 4362477613) (lf 4362477613)) (node (lf 13758980235) (lf 950349690724188172) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 1062926485121630220) (lf 16040927463) (lf 16040927463))) (node (node (lf 3691241495) (lf 107212047613968) (lf 3691241495) (lf 3691241495)) (node (lf 1098977826827436180) (lf 1135017065582231580) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53331750395977) (lf 1826876) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449976881) (lf 9002812830075578630164) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 10000375941) (lf 1139548161054703836) (lf 129756331606096) (lf 10000375941)) (node (lf 15369412773) (lf 954868679756505152) (lf 15369412773) (lf 15369412773)) (node (lf 95507501207548606221221916) (lf 7379562419573154644020) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 729113) (lf 129757338239036) (lf 729113) (lf 729113))) (node (node (lf 42333143965709) (lf 3375405) (lf 101166478753834) (lf 42333143965709)) (node (lf 59926672416805) (lf 7600923328666862616592) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217785703672605851654) (lf 9298077853035035983936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101305041) (lf 666609714691473420) (lf 15101305041) (lf 15101305041))) (node (node (lf 97316510998665) (lf 3359067) (lf 104465953177660) (lf 97316510998665)) (node (lf 32439284441139) (lf 9298167903037351002136) (lf 32439284441139) (lf 32439284441139)) (node (lf 130306155323595) (lf 1098994316951322636) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638241481) (lf 9529950222) (lf 15638241481) (lf 15638241481))) (node (node (lf 1261056275853262856) (lf 1135014318682636312) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 135802102669479) (lf 16912449564) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556937) (lf 950356289404665892) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846332147) (lf 104464611000356) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 828759099465662500) (lf 11208351879)) (node (lf 12416589991) (lf 1135019269370642508) (lf 12416589991) (lf 12416589991)) (node (lf 106115691405471) (lf 9298086853637220974644) (lf 106115691405471) (lf 106115691405471)) (node (lf 614427) (lf 1071979320820219984) (lf 614427) (lf 614427))) (node (node (lf 112711552835717) (lf 3506487) (lf 8781587021274110623786) (lf 112711552835717)) (node (lf 97318390243469) (lf 138548129792016) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485877828) (lf 9298113886230101524552) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990891) (lf 6493992581253686394892) (lf 1990891) (lf 1990891))) (node (node (lf 12013707411) (lf 3309933) (lf 1062953972912341052) (lf 12013707411)) (node (lf 8929061901273753084066) (lf 11543085084) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8707800064226900869260) (lf 1071972719321268238) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 8781505941087655018510) (lf 1941613) (lf 1941613))) (node (node (lf 3959660571) (lf 116561319460892) (lf 3959660571) (lf 3959660571)) (node (lf 106115288719513) (lf 8264961087021922041886) (lf 106115288719513) (lf 106115288719513)) (node (lf 1744981) (lf 1004399485067329574) (lf 1744981) (lf 1744981)) (node (lf 112434676543674628493180980) (lf 12349423658) (lf 112434676543674628493180980) (lf 112434676543674628493180980))))) (node (node (node (node (lf 1204357) (lf 206716105818216) (lf 104465550524466) (lf 1204357)) (node (lf 10551960982613777399822) (lf 819754092724666420) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94905178124557991190806554) (lf 98967589650476) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 581655) (lf 950373882396278832) (lf 581655) (lf 581655))) (node (node (lf 9731907717) (lf 3277077) (lf 1044925280483246116) (lf 9731907717)) (node (lf 1044936280432230536) (lf 774698303697944592) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12953526449) (lf 112162400469046) (lf 12953526449) (lf 12953526449)) (node (lf 6510321741) (lf 9127297032) (lf 6510321741) (lf 6510321741))) (node (node (lf 113810124955783) (lf 3293509) (lf 1062946276330930224) (lf 113810124955783)) (node (lf 4228210727) (lf 7084360455804573614104) (lf 4228210727) (lf 4228210727)) (node (lf 8560226109437932765320) (lf 14161084424) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 792710504258076684) (lf 16443613413) (lf 16443613413))) (node (node (lf 117110136283269) (lf 3539321) (lf 8781713156148537688168) (lf 117110136283269)) (node (lf 101716973740181) (lf 954865381221548060) (lf 101716973740181) (lf 101716973740181)) (node (lf 8781650092016033906830) (lf 11409186858) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960527) (lf 9002749779680795328532) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 2483101701) (lf 2072701) (lf 15570108476) (lf 2483101701)) (node (lf 1400995) (lf 12214362166) (lf 1400995) (lf 1400995)) (node (lf 68723570860085) (lf 6863008549512073887796) (lf 68723570860085) (lf 68723570860085)) (node (lf 2023575) (lf 129756533555308) (lf 2023575) (lf 2023575))) (node (node (lf 13624254603) (lf 3440927) (lf 855775192826740774) (lf 13624254603)) (node (lf 26941055131685) (lf 7379508356586416799760) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111478853765) (lf 113262180548666) (lf 117111478853765) (lf 117111478853765)) (node (lf 794719) (lf 8707745983091911983112) (lf 794719) (lf 794719))) (node (node (lf 44533509398541) (lf 3490127) (lf 9003074054247129382960) (lf 44533509398541)) (node (lf 532529) (lf 7600923333064909127704) (lf 532529) (lf 532529)) (node (lf 8634004080183119200394) (lf 950356287794053132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577847527) (lf 8560145011103226118156) (lf 16577847527) (lf 16577847527))) (node (node (lf 12282175639) (lf 878300893047848976) (lf 12282175639) (lf 12282175639)) (node (lf 11437260579116744491030) (lf 1008918473160097820) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53331750395921) (lf 13959323728) (lf 53331750395921) (lf 53331750395921)) (node (lf 7315726417) (lf 855765297222090772) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 13221666949) (lf 16913268928) (lf 130857453863016) (lf 13221666949)) (node (lf 1368103) (lf 1135014321366990912) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 8265006135112823734324) (lf 1564735) (lf 1564735)) (node (lf 15101272265) (lf 950373883335802942) (lf 15101272265) (lf 15101272265))) (node (node (lf 80999653353768227677749252) (lf 3359023) (lf 855777391849996330) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 7600959357463881646096) (lf 33538124849165) (lf 33538124849165)) (node (lf 15503843527) (lf 113262583201856) (lf 15503843527) (lf 15503843527)) (node (lf 942181) (lf 93467883945996) (lf 942181) (lf 942181))) (node (node (lf 792713258540826760) (lf 3375457) (lf 130854232637500) (lf 792713258540826760)) (node (lf 92487031319406406334308386) (lf 819741997224149020) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130305886871693) (lf 950349690858405902) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742795) (lf 738668408241160206) (lf 7315742795) (lf 7315742795))) (node (node (lf 101715094446217) (lf 13087473688) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642742935) (lf 6715425577628246376478) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229322191048) (lf 116009483075620) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9224480056519836713138) (lf 129753378816036) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 7305658333200028598407) (lf 3293449) (lf 8707655926492527198244) (lf 7305658333200028598407)) (node (lf 15637880999) (lf 13691805772) (lf 15637880999) (lf 15637880999)) (node (lf 105565935583414) (lf 9298167918430513791028) (lf 105565935583414) (lf 105565935583414)) (node (lf 1810643) (lf 1099005866588143720) (lf 1810643) (lf 1810643))) (node (node (lf 918828891648401546) (lf 3522875) (lf 8781713122063677227050) (lf 918828891648401546)) (node (lf 792728653582860428) (lf 864774695634042904) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99135754527527676485877768) (lf 138551887888456) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990819) (lf 7674584201973245181964) (lf 1990819) (lf 1990819))) (node (node (lf 1220629) (lf 3441009) (lf 1071964470836232252) (lf 1220629)) (node (lf 1482805) (lf 900818886352863260) (lf 1482805) (lf 1482805)) (node (lf 1695823) (lf 950349691261059092) (lf 1695823) (lf 1695823)) (node (lf 8389500973) (lf 93468420816916) (lf 8389500973) (lf 8389500973))) (node (node (lf 10671579283) (lf 286748) (lf 10671579283) (lf 10671579283)) (node (lf 12416622745) (lf 7822257243650597011486) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726248130400632852) (lf 1004407181648838694) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461525) (lf 114360618450986) (lf 139104664461525) (lf 139104664461525))))) (node (node (node (node (lf 1204359) (lf 206715971502168) (lf 134152364916786) (lf 1204359)) (node (lf 105014031999119) (lf 954870335466537012) (lf 105014031999119) (lf 105014031999119)) (node (lf 102816351084699) (lf 105564659515436) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827033) (lf 1062965522348212272) (lf 1827033) (lf 1827033))) (node (node (lf 13490004101) (lf 3424537) (lf 8560226089090658467876) (lf 13490004101)) (node (lf 3959775243) (lf 1008885487810871312) (lf 3959775243) (lf 3959775243)) (node (lf 614467) (lf 116560447045686) (lf 614467) (lf 614467)) (node (lf 8389369941) (lf 130851011411976) (lf 8389369941) (lf 8389369941))) (node (node (lf 927828394321764490) (lf 3408201) (lf 8707718983484380266544) (lf 927828394321764490)) (node (lf 7449600043) (lf 9297969744653746339864) (lf 7449600043) (lf 7449600043)) (node (lf 1663051) (lf 950373879711924232) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 8781442889593360089100) (lf 16443547813) (lf 16443547813))) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573461) (lf 918839882200645660) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465229) (lf 14161412144) (lf 5436465229) (lf 5436465229)) (node (lf 909391) (lf 792714902304587796) (lf 909391) (lf 909391)))) (node (node (node (lf 4630618117) (lf 14020088513050675216444) (lf 114361960628286) (lf 4630618117)) (node (lf 10773348927599370608674) (lf 1135009371618508858) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 35738221977629) (lf 8264961099116549947444) (lf 35738221977629) (lf 35738221977629)) (node (lf 5973385289) (lf 122608297689148) (lf 5973385289) (lf 5973385289))) (node (node (lf 11476885643) (lf 3178789) (lf 792726996932493354) (lf 11476885643)) (node (lf 33538124898341) (lf 98965710602256) (lf 33538124898341) (lf 33538124898341)) (node (lf 7822338331541218279556) (lf 123157785346106) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827023) (lf 6051171644292049518604) (lf 1827023) (lf 1827023))) (node (node (lf 10035389090457605750792) (lf 3424597) (lf 1071957878330212402) (lf 10035389090457605750792)) (node (lf 3288702993) (lf 8265042148516679974936) (lf 3288702993) (lf 3288702993)) (node (lf 59928820162573) (lf 122604942229516) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 8707800028486463782924) (lf 15503777959) (lf 15503777959))) (node (node (lf 12282224791) (lf 1135014318145765392) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503480342) (lf 1008919572671741980) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5436416017) (lf 15570985064) (lf 5436416017) (lf 5436416017)) (node (lf 1657385143260479568) (lf 8560226080294565445652) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 1006706695) (lf 3195139) (lf 6494019616045590200356) (lf 1006706695)) (node (lf 15503646887) (lf 927851487487967304) (lf 15503646887) (lf 15503646887)) (node (lf 4362592311) (lf 8265042163909842763828) (lf 4362592311) (lf 4362592311)) (node (lf 778333) (lf 950373883738456132) (lf 778333) (lf 778333))) (node (node (lf 81000834017453136196747268) (lf 3309875) (lf 1062942977796046890) (lf 81000834017453136196747268)) (node (lf 90673421238059478307651596) (lf 8265060158517142978576) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 123158187999296) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 104463000387596) (lf 1925349) (lf 1925349))) (node (node (lf 936845489248256136) (lf 3490145) (lf 1044949475108126800) (lf 936845489248256136)) (node (lf 133602945179827) (lf 927828389891653660) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510062301325) (lf 1004399483456716814) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726091) (lf 7674638246268285353998) (lf 15906726091) (lf 15906726091))) (node (node (lf 972861642219094152) (lf 98960543219740) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651925142) (lf 7527082316872943042590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008921229187940496) (lf 950373881590972452) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7852679221) (lf 96768163708966) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 13745036271621) (lf 3260685) (lf 801730897652367396) (lf 13745036271621)) (node (lf 15637815461) (lf 1135023667417153620) (lf 15637815461) (lf 15637815461)) (node (lf 105015844192414) (lf 7822257256844736544822) (lf 105015844192414) (lf 105015844192414)) (node (lf 1827019) (lf 5239505895649074839560) (lf 1827019) (lf 1827019))) (node (node (lf 1140973579) (lf 3309885) (lf 7674647272159237783600) (lf 1140973579)) (node (lf 1062944631225090188) (lf 1134990677302804504) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 110514274869385) (lf 9298167931624653324364) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852597349) (lf 747674507984289804) (lf 7852597349) (lf 7852597349))) (node (node (lf 29139004497941) (lf 3539313) (lf 1062977062656868412) (lf 29139004497941)) (node (lf 29140480991253) (lf 1008905279020367900) (lf 29140480991253) (lf 29140480991253)) (node (lf 100948774286038799349235726) (lf 116008409333780) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639757) (lf 9932603412) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12550627467) (lf 1008913529518686238) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399027) (lf 7600923336363444011038) (lf 34638710399027) (lf 34638710399027)) (node (lf 9003002018649834406084) (lf 1004399485335765034) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980628) (lf 134151828045866) (lf 1135041812513980628) (lf 1135041812513980628))))) (node (node (node (node (lf 1335435) (lf 8255332411) (lf 13960151120) (lf 1335435)) (node (lf 999903581552427150) (lf 12080144436) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1126004372998013082) (lf 7822338316140471222316) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728711) (lf 1098994319367241776) (lf 1728711) (lf 1728711))) (node (node (lf 13490135177) (lf 3375389) (lf 8781713118765142343716) (lf 13490135177)) (node (lf 129205167038635) (lf 7084261372214724771856) (lf 129205167038635) (lf 129205167038635)) (node (lf 1613893) (lf 7600923351756606799930) (lf 1613893) (lf 1613893)) (node (lf 8389369885) (lf 7010528434717234380808) (lf 8389369885) (lf 8389369885))) (node (node (lf 9346855575561) (lf 3293515) (lf 8560226095687728234544) (lf 9346855575561)) (node (lf 7449403407) (lf 7600878297068635340824) (lf 7449403407) (lf 7449403407)) (node (lf 7181262859) (lf 950340894631034892) (lf 7181262859) (lf 7181262859)) (node (lf 7986815079) (lf 855760899175579660) (lf 7986815079) (lf 7986815079))) (node (node (lf 1677910035) (lf 3506557) (lf 1677910035) (lf 1677910035)) (node (lf 134702322458773) (lf 12885426204) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535523123217) (lf 1728696) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040935630) (lf 828760197903564820) (lf 16040935630) (lf 16040935630)))) (node (node (node (lf 9463472261) (lf 16980599021) (lf 114362363281476) (lf 9463472261)) (node (lf 12148121765) (lf 13087752250) (lf 12148121765) (lf 12148121765)) (node (lf 33538661785629) (lf 7379535397975390371892) (lf 33538661785629) (lf 33538661785629)) (node (lf 794713) (lf 122609505796156) (lf 794713) (lf 794713))) (node (node (lf 15944059559947) (lf 3326245) (lf 8707655929791062081578) (lf 15944059559947)) (node (lf 59927477723179) (lf 8264979093723850162192) (lf 59927477723179) (lf 59927477723179)) (node (lf 1630279) (lf 8265042170506912530496) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 7674485122781442850828) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114908697059469) (lf 3359063) (lf 1062947375842558002) (lf 114908697059469)) (node (lf 106114751766673) (lf 113259898847256) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827885064449117683724) (lf 1044951121422778380) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047274569) (lf 91268994875406) (lf 7047274569) (lf 7047274569))) (node (node (lf 1261021641035644936) (lf 878301993096364056) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 135802102669491) (lf 1135023662652096540) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912858316945) (lf 15973638254) (lf 114912858316945) (lf 114912858316945)) (node (lf 1990771) (lf 96768029491236) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10134560903) (lf 3326211) (lf 7674611236765148987428) (lf 10134560903)) (node (lf 11879637157) (lf 13423370312) (lf 11879637157) (lf 11879637157)) (node (lf 34638576148511) (lf 8265060178308352278580) (lf 34638576148511) (lf 34638576148511)) (node (lf 761883) (lf 1044951125986181200) (lf 761883) (lf 761883))) (node (node (lf 112711552835723) (lf 3522869) (lf 8560145027595900534826) (lf 112711552835723)) (node (lf 130304007577771) (lf 113259361976336) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874309) (lf 9298077857433082495048) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925351) (lf 129751768203276) (lf 1925351) (lf 1925351))) (node (node (lf 3422724115) (lf 3309923) (lf 1099005864776204392) (lf 3422724115)) (node (lf 102816619585683) (lf 837764092583575580) (lf 102816619585683) (lf 102816619585683)) (node (lf 130305886822541) (lf 950363984509779982) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 882783596854083598) (lf 16040943787) (lf 16040943787))) (node (node (lf 972878684850651272) (lf 109964249595932) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719541) (lf 98966650126366) (lf 106115288719541) (lf 106115288719541)) (node (lf 1745107) (lf 1062972118612672548) (lf 1745107) (lf 1745107)) (node (lf 7852564565) (lf 114360350015526) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 9740205143286557491204) (lf 3408145) (lf 101166076100644) (lf 9740205143286557491204)) (node (lf 12416589961) (lf 15033720928) (lf 12416589961) (lf 12416589961)) (node (lf 1441187619047702576) (lf 7822284278442500816950) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2056403) (lf 7010393326728413020168) (lf 2056403) (lf 2056403))) (node (node (lf 5301739535) (lf 3440961) (lf 1044936280431722544) (lf 5301739535)) (node (lf 3288686607) (lf 6862900447727854010392) (lf 3288686607) (lf 3288686607)) (node (lf 128107132035269) (lf 116562057658446) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693605) (lf 7010528436916257636364) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801187861) (lf 3342709) (lf 8781532989073698357310) (lf 46732801187861)) (node (lf 64325524299813) (lf 864791188308672540) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858300559) (lf 1062965520469164052) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127393965) (lf 134150351650836) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10478164980977407000588) (lf 13087522846) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 67624059232307) (lf 112160789856286) (lf 67624059232307) (lf 67624059232307)) (node (lf 9003002017000365523092) (lf 1044957720505810986) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041811574325428) (lf 104465416306736) (lf 1135041811574325428) (lf 1135041811574325428)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16577781943) (lf 130853695766576) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 11543273516) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 138549069316126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 729111) (lf 116010288382000) (lf 729111) (lf 729111))) (node (node (lf 110511187370119) (lf 3358995) (lf 855774093315112996) (lf 110511187370119)) (node (lf 1044936280432230564) (lf 6862873421732043227152) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 106115691389105) (lf 109963377180726) (lf 106115691389105) (lf 106115691389105)) (node (lf 9224371956932425629850) (lf 93467615510536) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 113809185431687) (lf 3178821) (lf 882802288551755824) (lf 113809185431687)) (node (lf 4228259855) (lf 6715389545532692463640) (lf 4228259855) (lf 4228259855)) (node (lf 128107132035209) (lf 138552693194836) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 8781415867995595816972) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516071190661) (lf 3449251) (lf 8707908152260916215888) (lf 99516071190661)) (node (lf 93091568025196665124454420) (lf 12214255644) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191291231262545068174) (lf 14966620196) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298226494919463764140) (lf 738671706776043540) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 1089541) (lf 16846315707) (lf 12751192124) (lf 1089541)) (node (lf 417827) (lf 1135014320695902262) (lf 417827) (lf 417827)) (node (lf 35738222026781) (lf 116559775957036) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826967) (lf 116012436881488) (lf 1826967) (lf 1826967))) (node (node (lf 9597722763) (lf 3522845) (lf 101166210318374) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 94567664025616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 117111747322053) (lf 8265060181606887161914) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 936823494652952584) (lf 16980353237) (lf 16980353237))) (node (node (lf 44533509398543) (lf 3359055) (lf 8781695110963702595632) (lf 44533509398543)) (node (lf 3288702993) (lf 8264979098121896673304) (lf 3288702993) (lf 3288702993)) (node (lf 15772278987) (lf 1004392886252634124) (lf 15772278987) (lf 15772278987)) (node (lf 16577798375) (lf 1071933684510588940) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268893331) (lf 810727101253836816) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296204436) (lf 13422362652) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5436448841) (lf 12751364158) (lf 5436448841) (lf 5436448841)) (node (lf 7449944145) (lf 101165002358804) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 11074117765) (lf 16980385985) (lf 130855843250256) (lf 11074117765)) (node (lf 99517413499013) (lf 954870336271843392) (lf 99517413499013) (lf 99517413499013)) (node (lf 95509714830349899919687724) (lf 7527136372163099492404) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15101272277) (lf 130856044576828) (lf 15101272277) (lf 15101272277))) (node (node (lf 42334217707533) (lf 3391789) (lf 936849888971980842) (lf 42334217707533)) (node (lf 33538393350157) (lf 8265006115321614434320) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893181639) (lf 112163071557696) (lf 13893181639) (lf 13893181639)) (node (lf 15101272273) (lf 7674512144379207122956) (lf 15101272273) (lf 15101272273))) (node (node (lf 114908697043081) (lf 3391835) (lf 107764488110140) (lf 114908697043081)) (node (lf 63225610018867) (lf 123155503644696) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912724082829) (lf 950340894765252622) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108541542600) (lf 104463134605326) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1261056275853246472) (lf 10200834072) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015642841255) (lf 7379472335485979164702) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912724066449) (lf 1004399484933111844) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662515) (lf 107763145932836) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13355835527) (lf 3178761) (lf 792723698397610020) (lf 13355835527)) (node (lf 11879637129) (lf 13690830883) (lf 11879637129) (lf 11879637129)) (node (lf 106115691372703) (lf 113261777895476) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007643) (lf 1098994321514725456) (lf 1007643) (lf 1007643))) (node (node (lf 774698310208405636) (lf 3359035) (lf 8707908131370195288106) (lf 774698310208405636)) (node (lf 130304007577765) (lf 810731499300290584) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135164195684672269221896) (lf 116561655005256) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925315) (lf 828752500785184780) (lf 1925315) (lf 1925315))) (node (node (lf 12013723795) (lf 3285391) (lf 936856480001851452) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 819754091852234780) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132620) (lf 1071979316391034894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501035) (lf 8781587005880947834894) (lf 8389501035) (lf 8389501035))) (node (node (lf 2080595987) (lf 123156241842204) (lf 2080595987) (lf 2080595987)) (node (lf 12416639129) (lf 9297978755151535980574) (lf 12416639129) (lf 12416639129)) (node (lf 64327135043605) (lf 950357389050527782) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 11408998442) (lf 139104664576213) (lf 139104664576213))))) (node (node (node (node (lf 1335429) (lf 206716105818200) (lf 114361155321906) (lf 1335429)) (node (lf 10551960982613777367054) (lf 878307492533633076) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911276715) (lf 100067101294636) (lf 105015911276715) (lf 105015911276715)) (node (lf 974871) (lf 1004417077924724784) (lf 974871) (lf 974871))) (node (node (lf 110510650499205) (lf 3293461) (lf 1062939679261163556) (lf 110510650499205)) (node (lf 1044936280432214152) (lf 810727101253779472) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 106115624272048) (lf 7822347328837284118582) (lf 106115624272048) (lf 106115624272048)) (node (lf 8389402717) (lf 104462731952136) (lf 8389402717) (lf 8389402717))) (node (node (lf 711647915559436422) (lf 3342661) (lf 1071953475719888944) (lf 711647915559436422)) (node (lf 2886000655) (lf 7527082313574408159256) (lf 2886000655) (lf 2886000655)) (node (lf 8560262138234951729288) (lf 950356287525617672) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 7231916387398939181068) (lf 15906676933) (lf 15906676933))) (node (node (lf 810731505810817156) (lf 3187075) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025331) (lf 1008908577555300380) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 14161362986) (lf 1712209) (lf 1712209)) (node (lf 909419) (lf 6494019607249497178132) (lf 909419) (lf 909419)))) (node (node (node (lf 4630585349) (lf 68727329366077) (lf 15838576700) (lf 4630585349)) (node (lf 1466531) (lf 13087719478) (lf 1466531) (lf 1466531)) (node (lf 33539064438813) (lf 7084369478396991160372) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076798002143725928598) (lf 130856045183086) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 10403045515) (lf 3473695) (lf 936839987327369254) (lf 10403045515)) (node (lf 33538393350187) (lf 7527082309176361648144) (lf 33538393350187) (lf 33538393350187)) (node (lf 125908377247941) (lf 8265096210403906191418) (lf 125908377247941) (lf 125908377247941)) (node (lf 778319) (lf 8560226073697495678984) (lf 778319) (lf 778319))) (node (node (lf 44533509398537) (lf 3539279) (lf 9003083061446384140336) (lf 44533509398537)) (node (lf 401425) (lf 7822284261949826400280) (lf 401425) (lf 401425)) (node (lf 1679437) (lf 1004399483322499084) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 7674728317161321299980) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671546515) (lf 878301992559493136) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503578662) (lf 1135019264605519900) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5436448785) (lf 14161674320) (lf 5436448785) (lf 5436448785)) (node (lf 7315726385) (lf 936830091722719252) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 13221798021) (lf 1835200) (lf 130857722298476) (lf 13221798021)) (node (lf 3691307015) (lf 12886237248) (lf 3691307015) (lf 3691307015)) (node (lf 35738356244535) (lf 9298023803242437673012) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272217) (lf 1044951124778221630) (lf 15101272217) (lf 15101272217))) (node (node (lf 81000833945388945089052676) (lf 3457327) (lf 882798990016872490) (lf 81000833945388945089052676)) (node (lf 59927477723173) (lf 8265042144118633463824) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893165191) (lf 8265096213702441074752) (lf 13893165191) (lf 13893165191)) (node (lf 942187) (lf 96766418878476) (lf 942187) (lf 942187))) (node (node (lf 936828446616682632) (lf 3408225) (lf 134152767569980) (lf 936828446616682632)) (node (lf 92487031319405306755432466) (lf 864777994168942620) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130306155323589) (lf 950350790370050062) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 747675607495917582) (lf 7315742763) (lf 7315742763))) (node (node (lf 119307280490633) (lf 107212987154460) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322663) (lf 6862999530218191224862) (lf 135802505322663) (lf 135802505322663)) (node (lf 941365585509941392) (lf 122606552842276) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007157) (lf 130852890460196) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1122313) (lf 3326217) (lf 8781442902787499622436) (lf 1122313)) (node (lf 15637733513) (lf 1008919579315667022) (lf 15637733513) (lf 15637733513)) (node (lf 864796144299327646) (lf 123157382692916) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810635) (lf 1071986467847127148) (lf 1810635) (lf 1810635))) (node (node (lf 918828891447050372) (lf 3178813) (lf 9003074050948594499626) (lf 918828891447050372)) (node (lf 1062946280693907620) (lf 900803493189877784) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99135754527527676485861384) (lf 8265069198701746569292) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8929278100447367282850) (lf 8560027917512914272268) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944596496403) (lf 3457393) (lf 1044949469739221052) (lf 15944596496403)) (node (lf 33538661834789) (lf 918833285130780700) (lf 33538661834789) (lf 33538661834789)) (node (lf 61028331806735) (lf 950350790772703252) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315497005) (lf 96766955749396) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671579275) (lf 1335324) (lf 10671579275) (lf 10671579275)) (node (lf 12953526425) (lf 8264979101420431556638) (lf 12953526425) (lf 12953526425)) (node (lf 102762974708232082422267924) (lf 1004417077253636134) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664461493) (lf 127554758180906) (lf 139104664461493) (lf 139104664461493))))) (node (node (node (node (lf 1335431) (lf 2056315) (lf 1507388) (lf 1335431)) (node (lf 999886538786652302) (lf 1135014320561684532) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 855786745484361882) (lf 7600959372857044434988) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777863) (lf 1062972119417978928) (lf 1777863) (lf 1777863))) (node (node (lf 10268844169) (lf 3473689) (lf 8707800041680603316260) (lf 10268844169)) (node (lf 7181131819) (lf 1134986279256293392) (lf 7181131819) (lf 7181131819)) (node (lf 1614019) (lf 9298167919530025418806) (lf 1614019) (lf 1614019)) (node (lf 6241820701) (lf 738665109706276872) (lf 6241820701) (lf 6241820701))) (node (node (lf 927828394321764486) (lf 3424585) (lf 8781505959779352690736) (lf 927828394321764486)) (node (lf 7449436175) (lf 98966247473176) (lf 7449436175) (lf 7449436175)) (node (lf 5302231115) (lf 1062965519663857672) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 9002803818478277361676) (lf 15369543845) (lf 15369543845))) (node (node (lf 954862087049461892) (lf 3416479) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 927847081589604380) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523155985) (lf 14966718512) (lf 44535523155985) (lf 44535523155985)) (node (lf 131407344877774) (lf 7674638249566820237332) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 2483200005) (lf 14020088513050138345532) (lf 127556100358206) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 12482723875) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738221912093) (lf 9297978767246163886132) (lf 35738221912093) (lf 35738221912093)) (node (lf 729173) (lf 116011630624828) (lf 729173) (lf 729173))) (node (node (lf 13624500363) (lf 3227941) (lf 7010555475006696325162) (lf 13624500363)) (node (lf 24741897609229) (lf 7379517363785671557136) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412634141899923931268) (lf 138550948364346) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826975) (lf 6272532573176966791180) (lf 1826975) (lf 1826975))) (node (node (lf 10035389090457605734408) (lf 3473749) (lf 1098979476094484530) (lf 10035389090457605734408)) (node (lf 4362477585) (lf 109961363914776) (lf 4362477585) (lf 4362477585)) (node (lf 59928551661581) (lf 950363984375562252) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 8707908114877520871436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12282159239) (lf 10939924496) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730988573316399126) (lf 1135020364117164060) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510223377) (lf 15839420524) (lf 6510223377) (lf 6510223377)) (node (lf 1657385143260282928) (lf 8781587009179482718228) (lf 1657385143260282928) (lf 1657385143260282928)))) (node (node (node (lf 2617319431) (lf 3227907) (lf 828755800930730020) (lf 2617319431)) (node (lf 15503515783) (lf 1008916280780783688) (lf 15503515783) (lf 15503515783)) (node (lf 35738356211743) (lf 9298059832039456702516) (lf 35738356211743) (lf 35738356211743)) (node (lf 761939) (lf 1062965523690389572) (lf 761939) (lf 761939))) (node (node (lf 81000834017453136398098436) (lf 3326259) (lf 1071950177185005610) (lf 81000834017453136398098436)) (node (lf 90673421238059478307602444) (lf 112159850332176) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 138551351017536) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 107761535320076) (lf 1990885) (lf 1990885))) (node (node (lf 936845489248239752) (lf 3514795) (lf 1062963873617641552) (lf 936845489248239752)) (node (lf 102816485367955) (lf 1008893184392282140) (lf 102816485367955) (lf 102816485367955)) (node (lf 130306155323533) (lf 116010825924622) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 8707655914397899292686) (lf 15906726059) (lf 15906726059))) (node (node (lf 972878684850667668) (lf 100066497314844) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076626847213796245654) (lf 7822230222052832739358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 696403) (lf 1044951123033391140) (lf 696403) (lf 696403)) (node (lf 8389566565) (lf 12349390886) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 40133852209157) (lf 3293453) (lf 7010564478907416199204) (lf 40133852209157)) (node (lf 12416491657) (lf 14228414548) (lf 12416491657) (lf 12416491657)) (node (lf 1581121) (lf 8264979114614571089974) (lf 1581121) (lf 1581121)) (node (lf 2056415) (lf 76974940848136) (lf 2056415) (lf 2056415))) (node (node (lf 1140973575) (lf 3350935) (lf 101166881407024) (lf 1140973575)) (node (lf 1062946280693858444) (lf 10200776728) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912455614601) (lf 123158993305676) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258181) (lf 6494019602851450667020) (lf 7047258181) (lf 7047258181))) (node (node (lf 46731190542357) (lf 3359091) (lf 1071984262045827132) (lf 46731190542357)) (node (lf 64324987412517) (lf 1135006070465789980) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929465358) (lf 950363984912433172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 104463537258516) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 837756402512576650) (lf 10603487262) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638710399019) (lf 7822284265248361283614) (lf 34638710399019) (lf 34638710399019)) (node (lf 8117540287063797563540) (lf 122606955495466) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980596) (lf 97868346441776) (lf 1135041812513980596) (lf 1135041812513980596))))) (node (node (node (node (lf 1597579) (lf 8255266875) (lf 15570763880) (lf 1597579)) (node (lf 8191210140077751713934) (lf 13087703092) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126002723126591642) (lf 8265060173910305767468) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2023635) (lf 116010422599730) (lf 2023635) (lf 2023635))) (node (node (lf 7379382255801213173892) (lf 3391773) (lf 6494019617145101828134) (lf 7379382255801213173892)) (node (lf 129205167022219) (lf 86871082516496) (lf 129205167022219) (lf 129205167022219)) (node (lf 46734412161093) (lf 8265006138411358617658) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305045) (lf 828759097586614280) (lf 15101305045) (lf 15101305045))) (node (node (lf 26939175854093) (lf 3391821) (lf 8707800048277673082928) (lf 26939175854093)) (node (lf 7449600015) (lf 7822239225953552613400) (lf 7449600015) (lf 7449600015)) (node (lf 99740291179273090748661770) (lf 9395920908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274567) (lf 882782497342455820) (lf 7047274567) (lf 7047274567))) (node (node (lf 2080579607) (lf 3539325) (lf 2080579607) (lf 2080579607)) (node (lf 828761849185206420) (lf 918844280247222300) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510223439) (lf 1827000) (lf 6510223439) (lf 6510223439)) (node (lf 16040902862) (lf 801722101559345172) (lf 16040902862) (lf 16040902862)))) (node (node (node (lf 10000343173) (lf 16980549869) (lf 129755526299716) (lf 10000343173)) (node (lf 11611185285) (lf 900827140743299136) (lf 11611185285) (lf 11611185285)) (node (lf 68723570810925) (lf 8264979113515059462196) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288921) (lf 127557509644348) (lf 6510288921) (lf 6510288921))) (node (node (lf 42333143932939) (lf 3162407) (lf 9002803834970951778346) (lf 42333143932939)) (node (lf 59926403964941) (lf 102264245534736) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302198343) (lf 109964048269376) (lf 5302198343) (lf 5302198343)) (node (lf 1585320401457348696) (lf 81373255860236) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 97316511015049) (lf 3424599) (lf 1098976173398392882) (lf 97316511015049)) (node (lf 12953460881) (lf 8265096191712208519192) (lf 12953460881) (lf 12953460881)) (node (lf 100344827939109294114947084) (lf 1062965519932293132) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 860261) (lf 93468018163726) (lf 860261) (lf 860261))) (node (node (lf 10330573011789929414664) (lf 878307490654584856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015777091751) (lf 14227767324) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573321) (lf 15973736558) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679219) (lf 97867541135396) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 8560054952304818077732) (lf 11208302727)) (node (lf 12416508069) (lf 927853686511222860) (lf 12416508069) (lf 12416508069)) (node (lf 4228341791) (lf 9298077846437966217268) (lf 4228341791) (lf 4228341791)) (node (lf 680011) (lf 1062965524495695952) (lf 680011) (lf 680011))) (node (node (lf 95117487743109) (lf 3359031) (lf 8707718980185845383210) (lf 95117487743109)) (node (lf 95119232770189) (lf 116557896908816) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120437257) (lf 112163608428616) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990887) (lf 130851279847436) (lf 1990887) (lf 1990887))) (node (node (lf 82814444134824463330082835) (lf 3342691) (lf 1071986466035187820) (lf 82814444134824463330082835)) (node (lf 133603213631667) (lf 918828887084204060) (lf 133603213631667) (lf 133603213631667)) (node (lf 130306960629901) (lf 1004407180038225934) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846250155) (lf 936826793187835918) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269787) (lf 112163272884252) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 6863008537417445982238) (lf 12416639157) (lf 12416639157)) (node (lf 1728707) (lf 1071972720797663268) (lf 1728707) (lf 1728707)) (node (lf 7852564533) (lf 130853024677926) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 84122371432583) (lf 3440913) (lf 936849888569327652) (lf 84122371432583)) (node (lf 15637881009) (lf 15033983072) (lf 15637881009) (lf 15637881009)) (node (lf 175926223028284) (lf 105565330604086) (lf 175926223028284) (lf 175926223028284)) (node (lf 1728667) (lf 7674476113383164837896) (lf 1728667) (lf 1728667))) (node (node (lf 5301854223) (lf 3473729) (lf 1062950678941237296) (lf 5301854223)) (node (lf 7449485355) (lf 7379409281792660979736) (lf 7449485355) (lf 7449485355)) (node (lf 114912455598217) (lf 123159127523406) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564549) (lf 7231889365801174908940) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980840616371454885892) (lf 3252619) (lf 8707908142365311565886) (lf 83418980840616371454885892)) (node (lf 64325524299797) (lf 927841584031383580) (lf 64325524299797) (lf 64325524299797)) (node (lf 131405666967695) (lf 1071972719723921428) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135037413930598604) (lf 6272631656766815633428) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10478164998020038606868) (lf 918841537910636588) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 67624059232299) (lf 113260301500446) (lf 67624059232299) (lf 67624059232299)) (node (lf 729171) (lf 1062972119015325738) (lf 729171) (lf 729171)) (node (lf 2023543) (lf 107763951239216) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 1106053) (lf 135805928259766) (lf 134152230699056) (lf 1106053)) (node (lf 10551960965571011592206) (lf 13087637548) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94905178124558541550600218) (lf 6715425585324827770924) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 680007) (lf 122607358148656) (lf 680007) (lf 680007))) (node (node (lf 13490004103) (lf 3391763) (lf 882795691481989156) (lf 13490004103)) (node (lf 1044931881714614408) (lf 8264825971336519286800) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12953575609) (lf 8265060179407863906358) (lf 12953575609) (lf 12953575609)) (node (lf 1810525) (lf 96766150443016) (lf 1810525) (lf 1810525))) (node (node (lf 113810124972175) (lf 3227973) (lf 936845484885508144) (lf 113810124972175)) (node (lf 7449600049) (lf 94568200896536) (lf 7449600049) (lf 7449600049)) (node (lf 8560262142083443769540) (lf 138553498501216) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 9002776796880513089548) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108257235077) (lf 3473785) (lf 8781695128555888640080) (lf 117108257235077)) (node (lf 11363716799950764670996) (lf 864793387331960860) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8781650092566125297806) (lf 11140751398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413527748780) (lf 7010501419716539875348) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 872488965) (lf 16846250171) (lf 13153894460) (lf 872488965)) (node (lf 1351843) (lf 12214255651) (lf 1351843) (lf 1351843)) (node (lf 33539064504365) (lf 123156845821996) (lf 33539064504365) (lf 33539064504365)) (node (lf 2023623) (lf 127555697705043) (lf 2023623) (lf 2023623))) (node (node (lf 10403029131) (lf 3359007) (lf 936849888703545382) (lf 10403029131)) (node (lf 1053944578863022218) (lf 6715425569931664982032) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 112713432342661) (lf 9298077849736501100602) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353229) (lf 1044909887320457224) (lf 16980353229) (lf 16980353229))) (node (node (lf 26939175837705) (lf 3440975) (lf 9003056039848619868208) (lf 26939175837705)) (node (lf 401453) (lf 9297996766251510611992) (lf 401453) (lf 401453)) (node (lf 13893197963) (lf 1004393985764278284) (lf 13893197963) (lf 13893197963)) (node (lf 15638257863) (lf 1098955282677465100) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671562903) (lf 810737552788455440) (lf 10671562903) (lf 10671562903)) (node (lf 1499191) (lf 927853678659469340) (lf 1499191) (lf 1499191)) (node (lf 44535388905489) (lf 14966833214) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449944113) (lf 936849887495585812) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 13221601413) (lf 2064608) (lf 134154378182736) (lf 13221601413)) (node (lf 125906229502117) (lf 1008911880586788928) (lf 125906229502117) (lf 125906229502117)) (node (lf 95509714816837451367415836) (lf 7600923348458071916596) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 14564368585) (lf 130856849883196) (lf 14564368585) (lf 14564368585))) (node (node (lf 42333143932933) (lf 3457325) (lf 1062950678538584106) (lf 42333143932933)) (node (lf 59927477755949) (lf 105562780467216) (lf 59927477755949) (lf 59927477755949)) (node (lf 15503794375) (lf 8265069192104676802624) (lf 15503794375) (lf 15503794375)) (node (lf 1013431976714764496) (lf 90169349013516) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 114910844559501) (lf 3490139) (lf 114361557975100) (lf 114910844559501)) (node (lf 63225878470707) (lf 138548666662936) (lf 63225878470707) (lf 63225878470707)) (node (lf 130305886871749) (lf 14161133582) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 114358739402766) (lf 1925227) (lf 1925227))) (node (node (lf 84122774184073) (lf 10939990040) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 8264916051025648255006) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556881) (lf 101166076289060) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880243) (lf 114360215797796) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11208417415) (lf 3211529) (lf 7010555471708161441828) (lf 11208417415)) (node (lf 15637815463) (lf 13691543628) (lf 15637815463) (lf 15637815463)) (node (lf 105015911309471) (lf 8265096207105371308084) (lf 105015911309471) (lf 105015911309471)) (node (lf 104576584825608356753915930) (lf 1062977069569114216) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 918813498284261508) (lf 3391803) (lf 8781695107665167712298) (lf 918813498284261508)) (node (lf 130304007577741) (lf 819738698689249304) (lf 130304007577741) (lf 130304007577741)) (node (lf 99135754491495030974873608) (lf 9298167929425630068808) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1925283) (lf 738667308729532428) (lf 1925283) (lf 1925283))) (node (node (lf 12013756563) (lf 3375473) (lf 1044942872669356092) (lf 12013756563)) (node (lf 8929061900174174208146) (lf 837768490630152220) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8707854107422429315212) (lf 1098994317085540366) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478797) (lf 90169885884436) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2080595979) (lf 123158389325852) (lf 2080595979) (lf 2080595979)) (node (lf 12953526453) (lf 100066161770526) (lf 12953526453) (lf 12953526453)) (node (lf 102762974726248130400632900) (lf 116010826121254) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576181) (lf 104465013653546) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 1597573) (lf 1693418338862825560) (lf 129754318340146) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 900818886352863267) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911211163) (lf 8264979109117012951084) (lf 105015911211163) (lf 105015911211163)) (node (lf 103367511432038938879508502) (lf 1044951123838697520) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 10268778629) (lf 3375385) (lf 1071946878650122276) (lf 10268778629)) (node (lf 1400875) (lf 837748699420655632) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 113261912113206) (lf 565315) (lf 565315)) (node (lf 6510321693) (lf 114358336749576) (lf 6510321693) (lf 6510321693))) (node (node (lf 7600770206283894702214) (lf 3293511) (lf 1098975073886765104) (lf 7600770206283894702214)) (node (lf 7449436199) (lf 7822230218754297856024) (lf 7449436199) (lf 7449436199)) (node (lf 8560262142083443769480) (lf 116007604027400) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 7674638245168773726220) (lf 15906676901) (lf 15906676901))) (node (node (lf 954846693886673028) (lf 3219847) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99517816152213) (lf 1135009369000722460) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523156041) (lf 14966669354) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449927759) (lf 765693304540315668) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1409392645) (lf 14020088513050675347548) (lf 15972810812) (lf 1409392645)) (node (lf 1351717) (lf 878307492936286266) (lf 1351717) (lf 1351717)) (node (lf 68723570860061) (lf 7379517383576880857140) (lf 68723570860061) (lf 68723570860061)) (node (lf 1777753) (lf 134154580066420) (lf 1777753) (lf 1777753))) (node (node (lf 11476787339) (lf 3490079) (lf 1098969576328626214) (lf 11476787339)) (node (lf 26941055131661) (lf 7600869285471334072336) (lf 26941055131661) (lf 26941055131661)) (node (lf 117111747289221) (lf 116560715481146) (lf 117111747289221) (lf 117111747289221)) (node (lf 778271) (lf 8707908112678497615880) (lf 778271) (lf 778271))) (node (node (lf 10035389073414974177288) (lf 3375445) (lf 101167015624754) (lf 10035389073414974177288)) (node (lf 35737416605713) (lf 105563317338136) (lf 35737416605713) (lf 35737416605713)) (node (lf 42336231399437) (lf 116010825908236) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911015) (lf 8707745985290935238668) (lf 16040911015) (lf 16040911015))) (node (node (lf 12282159251) (lf 878307490117713936) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578646) (lf 13690830876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510223433) (lf 14966980688) (lf 6510223433) (lf 6510223433)) (node (lf 7315529777) (lf 1062930883168141332) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 7231862348606289805445) (lf 16913268928) (lf 134156257230956) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 13087801408) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592315) (lf 105565196386356) (lf 4362592315) (lf 4362592315)) (node (lf 14564270233) (lf 1071972722542493758) (lf 14564270233) (lf 14564270233))) (node (node (lf 81000834017446539126980612) (lf 3162419) (lf 936842186350624810) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 109960827043856) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503777927) (lf 9298113881832055013440) (lf 15503777927) (lf 15503777927)) (node (lf 106994141370981130044981282) (lf 12349177868) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7674638247921714299016) (lf 3440993) (lf 1062953978012991550) (lf 7674638247921714299016)) (node (lf 102816619602099) (lf 900806791724777500) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912724033677) (lf 1004396184921784334) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 765690006005432334) (lf 16040960235) (lf 16040960235))) (node (node (lf 119309428007061) (lf 98959536447516) (lf 119309428007061) (lf 119309428007061)) (node (lf 7010591510958326464662) (lf 7084360459103108497438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008921229322190992) (lf 950363985986175012) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8389566579) (lf 134151425392676) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 13745036271623) (lf 3195149) (lf 9002803831672416895012) (lf 13745036271623)) (node (lf 12416589989) (lf 13825761358) (lf 12416589989) (lf 12416589989)) (node (lf 105565935583390) (lf 138550545711156) (lf 105565935583390) (lf 105565935583390)) (node (lf 2056413) (lf 1099008065611399276) (lf 2056413) (lf 2056413))) (node (node (lf 918828891648401540) (lf 3244349) (lf 828760199782613040) (lf 918828891648401540)) (node (lf 8707655931444491223180) (lf 927825091356753944) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614661) (lf 113263388508236) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 8707601870102859120652) (lf 1876069) (lf 1876069))) (node (node (lf 46731190509587) (lf 3482023) (lf 1062963868517138492) (lf 46731190509587)) (node (lf 33538661834773) (lf 927840484519739420) (lf 33538661834773) (lf 33538661834773)) (node (lf 43435743043599) (lf 950356288330924052) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792233005) (lf 97866467393556) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12550660251) (lf 1597468) (lf 12550660251) (lf 12550660251)) (node (lf 864792845495992472) (lf 102265185058846) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 134704738771093) (lf 1062965521677123622) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664330421) (lf 129753781469226) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 1597575) (lf 8389615723) (lf 12752191550) (lf 1597575)) (node (lf 999903581552459926) (lf 12080021539) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1126004372998078634) (lf 8265042159511796252716) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023641) (lf 1071972721602969648) (lf 2023641) (lf 2023641))) (node (node (lf 110511187435657) (lf 3490073) (lf 8707908128071660404772) (lf 110511187435657)) (node (lf 90068884532266470469812234) (lf 9663905808) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630403) (lf 123157516910646) (lf 1630403) (lf 1630403)) (node (lf 8389369933) (lf 7231862342004387381256) (lf 8389369933) (lf 8389369933))) (node (node (lf 927828394254614662) (lf 3457353) (lf 8560172052492199690288) (lf 927828394254614662)) (node (lf 4228177935) (lf 7379517368183718068248) (lf 4228177935) (lf 4228177935)) (node (lf 7181279307) (lf 1071972718918615048) (lf 7181279307) (lf 7181279307)) (node (lf 9003074085041038983332) (lf 101164465487884) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 954862087250813060) (lf 3441021) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702591025317) (lf 954868679756480540) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750412361) (lf 11946057778) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040935654) (lf 8560081965106489327636) (lf 16040935654) (lf 16040935654)))) (node (node (node (lf 4630683653) (lf 14020088509751603462204) (lf 129755123646526) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 12483584058) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 68723839311917) (lf 100067638165556) (lf 68723839311917) (lf 68723839311917)) (node (lf 5973385241) (lf 122608700391484) (lf 5973385241) (lf 5973385241))) (node (node (lf 7453250302387237781643) (lf 3260709) (lf 7231916403891613597738) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 7822239221555506102288) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670170696942895236) (lf 7527172407557188288576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 6493893502061884063756) (lf 1843297) (lf 1843297))) (node (node (lf 79724190736521) (lf 3490133) (lf 855781789896507442) (lf 79724190736521)) (node (lf 12953460909) (lf 112160387203096) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939109294114947140) (lf 1004407179904008204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 8781713105571002810380) (lf 1908841) (lf 1908841))) (node (node (lf 6715326495144419672198) (lf 13087408144) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091763) (lf 13825064988) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858317001) (lf 15839518828) (lf 114912858317001) (lf 114912858317001)) (node (lf 1657385142991847472) (lf 91270471270436) (lf 1657385142991847472) (lf 1657385142991847472)))) (node (node (node (lf 4764803079) (lf 3293443) (lf 765702100633337892) (lf 4764803079)) (node (lf 127005875298439) (lf 1135017070347386952) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592287) (lf 109963242962996) (lf 4362592287) (lf 4362592287)) (node (lf 761931) (lf 1071972722945146948) (lf 761931) (lf 761931))) (node (node (lf 95117487743115) (lf 3391797) (lf 1098971775351881770) (lf 95117487743115)) (node (lf 97318390292645) (lf 8265069165716397735952) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 7600977402648716738632) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 114358605185036) (lf 1876163) (lf 1876163))) (node (node (lf 1204243) (lf 3539297) (lf 1071971072872398928) (lf 1204243)) (node (lf 133603213615283) (lf 1134993975837704220) (lf 133603213615283) (lf 133603213615283)) (node (lf 130306960629957) (lf 122607895691278) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846282987) (lf 8781442890692871716878) (lf 16846282987) (lf 16846282987))) (node (node (lf 7969822186296669536392) (lf 107214597963804) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651826838) (lf 8264952079822667284510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942163) (lf 1044957720103157796) (lf 942163) (lf 942163)) (node (lf 8389566549) (lf 11140562982) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 40133852274697) (lf 3326221) (lf 7674647265562168016932) (lf 40133852274697)) (node (lf 15637880997) (lf 14228676692) (lf 15637880997) (lf 15637880997)) (node (lf 35738356260913) (lf 102266795671606) (lf 35738356260913) (lf 35738356260913)) (node (lf 1826971) (lf 6493884492663606050824) (lf 1826971) (lf 1826971))) (node (node (lf 2080514063) (lf 3375425) (lf 882806693846089776) (lf 2080514063)) (node (lf 3288686631) (lf 6346391613663047041048) (lf 3288686631) (lf 3288686631)) (node (lf 128106595147913) (lf 138552156323916) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258149) (lf 828755799320117260) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801155093) (lf 3178869) (lf 1071986461069115452) (lf 46732801155093)) (node (lf 64324987412501) (lf 12080021532) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644900102929432590) (lf 950373880517230612) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 114359142055956) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 33537050976269) (lf 10940039198) (lf 33537050976269) (lf 33537050976269)) (node (lf 67624193466427) (lf 105563719991326) (lf 67624193466427) (lf 67624193466427)) (node (lf 9003002018649834406036) (lf 1004407181917274154) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513849524) (lf 12349472816) (lf 1135041812513849524) (lf 1135041812513849524))))) (node (node (node (node (lf 1335443) (lf 16980599027) (lf 15839199340) (lf 1335443)) (node (lf 303139) (lf 837769597188259894) (lf 303139) (lf 303139)) (node (lf 9224227823600260169882) (lf 112161729380396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728663) (lf 14161477692) (lf 1728663) (lf 1728663))) (node (node (lf 1138699) (lf 3440925) (lf 765703200144965670) (lf 1138699)) (node (lf 837764100167843978) (lf 7379472327789397770256) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 97926681079912863791333380) (lf 105565599039546) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305037) (lf 792708305234821128) (lf 15101305037) (lf 15101305037))) (node (node (lf 44531361898509) (lf 3440973) (lf 8781587024572645507120) (lf 44531361898509)) (node (lf 11142328850567661961230) (lf 8264961083723387158552) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 13893214411) (lf 14161117196) (lf 13893214411) (lf 13893214411)) (node (lf 7047274535) (lf 936825693676208140) (lf 7047274535) (lf 7047274535))) (node (node (lf 1677910023) (lf 3383707) (lf 1677910023) (lf 1677910023)) (node (lf 1098979476296319140) (lf 927851479636181020) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53331750412305) (lf 679996) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449976937) (lf 7010564470111323176980) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 11074084997) (lf 16980549853) (lf 130855037943876) (lf 11074084997)) (node (lf 15369347237) (lf 918841539252813888) (lf 15369347237) (lf 15369347237)) (node (lf 68723570810909) (lf 9297996781644673400884) (lf 68723570810909) (lf 68723570810909)) (node (lf 729161) (lf 127558314950716) (lf 729161) (lf 729161))) (node (node (lf 15944059559941) (lf 3162411) (lf 828760199379959850) (lf 15944059559941)) (node (lf 33538393350181) (lf 7379562399781945344016) (lf 33538393350181) (lf 33538393350181)) (node (lf 6912811079) (lf 7600977398250670227520) (lf 6912811079) (lf 6912811079)) (node (lf 1585320401457348688) (lf 6272559594774731063308) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 114908697059465) (lf 3490135) (lf 8707718984583891894322) (lf 114908697059465)) (node (lf 105564995944592) (lf 9298113859841822457880) (lf 105564995944592) (lf 105564995944592)) (node (lf 100344827939109294114897932) (lf 1071972719187050508) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 860233) (lf 96766553096206) (lf 860233) (lf 860233))) (node (node (lf 1261056275853262868) (lf 918841536568459288) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 135802505339063) (lf 1135030259721961500) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912858284177) (lf 16376291444) (lf 114912858284177) (lf 114912858284177)) (node (lf 111830139851395719213236274) (lf 12349374500) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 8707628904894762926116) (lf 13355786375)) (node (lf 11208532105) (lf 954875284275494988) (lf 11208532105) (lf 11208532105)) (node (lf 4228309023) (lf 112162266251316) (lf 4228309023) (lf 4228309023)) (node (lf 679963) (lf 1062972121565462608) (lf 679963) (lf 679963))) (node (node (lf 112709673787525) (lf 3408183) (lf 8560226092389193351210) (lf 112709673787525)) (node (lf 130303739125925) (lf 9298167898639304491024) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 8265069196502723313736) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892547) (lf 134149814779916) (lf 1892547) (lf 1892547))) (node (node (lf 10134659219) (lf 3178861) (lf 1099008063799459948) (lf 10134659219)) (node (lf 133602945163411) (lf 954857684640038940) (lf 133602945163411) (lf 133602945163411)) (node (lf 8707854109071898132676) (lf 950367283044712462) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 1044913185855340558) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080612379) (lf 113262784528412) (lf 2080612379) (lf 2080612379)) (node (lf 101717107974297) (lf 7084369466302363254814) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990867) (lf 1071979317867429924) (lf 1990867) (lf 1990867)) (node (lf 7852433461) (lf 96768432144426) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 9731907719) (lf 3457297) (lf 1062950678135930916) (lf 9731907719)) (node (lf 15637815433) (lf 16913031292) (lf 15637815433) (lf 15637815433)) (node (lf 1441187619047702576) (lf 7822320307239519846454) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2056395) (lf 78074452492296) (lf 2056395) (lf 2056395))) (node (node (lf 87420906365067) (lf 3506497) (lf 1071957878195994672) (lf 87420906365067)) (node (lf 4228259879) (lf 7822131139562495524888) (lf 4228259879) (lf 4228259879)) (node (lf 128107668906181) (lf 138552290541646) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564517) (lf 7674611223571009454092) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516071190675) (lf 3375481) (lf 8781695118660283990078) (lf 99516071190675)) (node (lf 64324987297813) (lf 954863182198259740) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405532717255) (lf 1098994317488193556) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135037413930598572) (lf 6493992585651732906004) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10478164998020038606860) (lf 954870334929666092) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 34638576115755) (lf 9298113863140357341214) (lf 34638576115755) (lf 34638576115755)) (node (lf 778329) (lf 1071979318270083114) (lf 778329) (lf 778329)) (node (lf 974963) (lf 114361021104176) (lf 974963) (lf 974963)))))) (node (node (node (node (node (lf 1138821) (lf 1693418338862825560) (lf 11945869362) (lf 1138821)) (node (lf 10551960982613777399830) (lf 819754091852234787) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178115550791936065562) (lf 7527082324569524437036) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 974919) (lf 950367285326413872) (lf 974919) (lf 974919))) (node (node (lf 84122371432581) (lf 3178773) (lf 936838887815741476) (lf 84122371432581)) (node (lf 1044936279761125512) (lf 83572547584016) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12953575601) (lf 9298077847537477845046) (lf 12953575601) (lf 12953575601)) (node (lf 6510321749) (lf 12349145096) (lf 6510321749) (lf 6510321749))) (node (node (lf 113810124955787) (lf 3260741) (lf 1044931877553012784) (lf 113810124955787)) (node (lf 7449485327) (lf 6862999526919656341528) (lf 7449485327) (lf 7449485327)) (node (lf 7969930299079227113608) (lf 950337595827666952) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 828759097855049740) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136316053) (lf 3506553) (lf 8781713142954398154832) (lf 117110136316053)) (node (lf 101716973740197) (lf 927843783054671900) (lf 101716973740197) (lf 101716973740197)) (node (lf 8781650092566125265038) (lf 14161330214) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 7674584206371291693076) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1409359877) (lf 1135045111048913082) (lf 13959299132) (lf 1409359877)) (node (lf 1368227) (lf 12215148598) (lf 1368227) (lf 1368227)) (node (lf 33539064504349) (lf 138550008840236) (lf 33539064504349) (lf 33539064504349)) (node (lf 1630359) (lf 127557510299752) (lf 1630359) (lf 1630359))) (node (node (lf 11476770955) (lf 3408159) (lf 1062950678270148646) (lf 11476770955)) (node (lf 1417261) (lf 7084360451406527102992) (lf 1417261) (lf 1417261)) (node (lf 125908377215173) (lf 112162668904506) (lf 125908377215173) (lf 125908377215173)) (node (lf 1135030266232471756) (lf 8781505937789120135176) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 44531361882121) (lf 3457359) (lf 8781713125362212110384) (lf 44531361882121)) (node (lf 4362477585) (lf 102264782405656) (lf 4362477585) (lf 4362477585)) (node (lf 15772246155) (lf 1004396184787566604) (lf 15772246155) (lf 15772246155)) (node (lf 15638257831) (lf 7231979437793722482700) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268893319) (lf 810727102260609040) (lf 10268893319) (lf 10268893319)) (node (lf 34638307680295) (lf 954875276826345500) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510223437) (lf 14161576004) (lf 6510223437) (lf 6510223437)) (node (lf 7449747505) (lf 1098979474081218580) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 11074183301) (lf 2064576) (lf 129757942218856) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 1008913531800387648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 95509714830349899516968988) (lf 7822284277342989189172) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 14564368537) (lf 134154579509308) (lf 14564368537) (lf 14564368537))) (node (node (lf 42334217805837) (lf 3506477) (lf 1071957877793341482) (lf 42334217805837)) (node (lf 59926672416781) (lf 7527172381168909221904) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512007) (lf 9298086860234290741312) (lf 13490512007) (lf 13490512007)) (node (lf 876645) (lf 91268860657676) (lf 876645) (lf 876645))) (node (node (lf 114910844559497) (lf 3318163) (lf 129754720993340) (lf 114910844559497)) (node (lf 92484965266054652776169490) (lf 810734797835190300) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 112713566560397) (lf 14966439950) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 130851414065166) (lf 7449976939) (lf 7449976939))) (node (node (lf 101715094462613) (lf 10201096216) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322675) (lf 94568603549726) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085524113) (lf 116010826104868) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846315699) (lf 127554355527716) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13356032135) (lf 3227913) (lf 7674638258362913259556) (lf 13356032135)) (node (lf 12416508041) (lf 13690830915) (lf 12416508041) (lf 12416508041)) (node (lf 864796144299327646) (lf 116560312827956) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1827037) (lf 1071984268823871592) (lf 1827037) (lf 1827037))) (node (node (lf 7527046280383705464964) (lf 3440955) (lf 9003056036550084984874) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 837753097467166744) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527523827993837576) (lf 123158724870216) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990851) (lf 7010501415318493364236) (lf 1990851) (lf 1990851))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 1062957271447273532) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 864790088797028380) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8707854109071898083468) (lf 14161182740) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501005) (lf 91269397528596) (lf 8389501005) (lf 8389501005))) (node (node (lf 3959676955) (lf 138551552344092) (lf 3959676955) (lf 3959676955)) (node (lf 106115288703129) (lf 7084387480700872769566) (lf 106115288703129) (lf 106115288703129)) (node (lf 102762089264516544363790356) (lf 116009617293350) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706483601589) (lf 107763548586026) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1138823) (lf 206716105719896) (lf 130853829984306) (lf 1138823)) (node (lf 105014032031887) (lf 900818886352986164) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001528610987) (lf 102266124582956) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777875) (lf 1044957720908464176) (lf 1777875) (lf 1777875))) (node (node (lf 110511187370117) (lf 3408153) (lf 1098968476816998436) (lf 110511187370117)) (node (lf 3959791659) (lf 918813493921284112) (lf 3959791659) (lf 3959791659)) (node (lf 581699) (lf 8265096208204882935862) (lf 581699) (lf 581699)) (node (lf 6241820749) (lf 129751499767816) (lf 6241820749) (lf 6241820749))) (node (node (lf 927820697673220230) (lf 3375433) (lf 8560145030894435418160) (lf 927820697673220230)) (node (lf 4228210703) (lf 8264952076524132401176) (lf 4228210703) (lf 4228210703)) (node (lf 8560262142083443753096) (lf 122604673794056) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 8707655913298387664908) (lf 16443547845) (lf 16443547845))) (node (node (lf 954862087250813074) (lf 3375485) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322573477) (lf 12482723868) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412365) (lf 11811840048) (lf 53331750412365) (lf 53331750412365)) (node (lf 909415) (lf 828759098391920660) (lf 909415) (lf 909415)))) (node (node (node (lf 2483134469) (lf 14020088513050675347516) (lf 16375513148) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 900827140340645946) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738221977645) (lf 7527091336166825705524) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510288981) (lf 116011227922492) (lf 6510288981) (lf 6510288981))) (node (node (lf 13624270987) (lf 3522847) (lf 8781587019075087368230) (lf 13624270987)) (node (lf 59926672416811) (lf 9297969740255699828752) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412670172896167502018) (lf 9298167921729048674362) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843423) (lf 78074720927756) (lf 1843423) (lf 1843423))) (node (node (lf 10035389090457605750796) (lf 3391829) (lf 1062950679075455026) (lf 10035389090457605750796)) (node (lf 4362477613) (lf 7822320290746845429784) (lf 4362477613) (lf 4362477613)) (node (lf 44535388872717) (lf 116007872462860) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 8560226075896518934540) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671546503) (lf 918841536031588368) (lf 10671546503) (lf 10671546503)) (node (lf 11437512780695877238806) (lf 954876376337989660) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53331750363153) (lf 15570108499) (lf 53331750363153) (lf 53331750363153)) (node (lf 7047094321) (lf 1098959680723976212) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 1105927) (lf 3162371) (lf 134156391448686) (lf 1105927)) (node (lf 12282290311) (lf 918844288233209928) (lf 12282290311) (lf 12282290311)) (node (lf 35738356244511) (lf 7527172400960118521908) (lf 35738356244511) (lf 35738356244511)) (node (lf 1008925627771322520) (lf 1071979319612260414) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 81000834017453136398098442) (lf 3227955) (lf 1044928579018129450) (lf 81000834017453136398098442)) (node (lf 59927477723149) (lf 7600977371862391160848) (lf 59927477723149) (lf 59927477723149)) (node (lf 8486430125394151096454) (lf 116561118134336) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892581) (lf 9395732492) (lf 1892581) (lf 1892581))) (node (node (lf 936845489248256140) (lf 3473761) (lf 936856486981271620) (lf 936845489248256140)) (node (lf 100617462112403) (lf 918821190502694940) (lf 100617462112403) (lf 100617462112403)) (node (lf 130306960662733) (lf 950356287928270862) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846266603) (lf 792711603769704462) (lf 16846266603) (lf 16846266603))) (node (node (lf 828746454143238280) (lf 98966985670684) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 7379508364282998194206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008921229322158224) (lf 1004407181514620964) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7852679253) (lf 93469628776486) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 40133852209159) (lf 3244301) (lf 828760198977306660) (lf 40133852209159)) (node (lf 11879620745) (lf 13826023502) (lf 11879620745) (lf 11879620745)) (node (lf 105565935550622) (lf 7084387493895012302902) (lf 105565935550622) (lf 105565935550622)) (node (lf 1810587) (lf 1099009165123027054) (lf 1810587) (lf 1810587))) (node (node (lf 1171471) (lf 3277117) (lf 801737494722134064) (lf 1171471)) (node (lf 1062946280693907596) (lf 1008889885857382424) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 128106595147973) (lf 116561923440716) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726437) (lf 8781388846397831544844) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944596496389) (lf 3506545) (lf 1071971067906097212) (lf 15944596496389)) (node (lf 64325524299827) (lf 954862082686615580) (lf 64325524299827) (lf 64325524299827)) (node (lf 100949364644900102929465414) (lf 116010825973780) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824868412175078228012) (lf 12349243412) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12550627475) (lf 878307491057238046) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 7527136360068471586846) (lf 1531963) (lf 1531963)) (node (lf 134704470204565) (lf 1098994318696153126) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 130853293113386) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 1204363) (lf 8389615675) (lf 13154844740) (lf 1204363)) (node (lf 999903581552459918) (lf 12080930868) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1126004372998078618) (lf 109962706092076) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777815) (lf 1071979318672736304) (lf 1777815) (lf 1777815))) (node (node (lf 13490069641) (lf 3522841) (lf 8781695104366632828964) (lf 13490069641)) (node (lf 102815948431499) (lf 6641539514444890226704) (lf 102815948431499) (lf 102815948431499)) (node (lf 1663171) (lf 138550679928886) (lf 1663171) (lf 1663171)) (node (lf 6241755165) (lf 765686707470549000) (lf 6241755165) (lf 6241755165))) (node (node (lf 1187857) (lf 3490121) (lf 8707746005082144538672) (lf 1187857)) (node (lf 7449600039) (lf 7527091320773662916632) (lf 7449600039) (lf 7449600039)) (node (lf 5167996939) (lf 1004380791624548364) (lf 5167996939) (lf 5167996939)) (node (lf 1892455) (lf 1062950676525318156) (lf 1892455) (lf 1892455))) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 1008911876090232860) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436465225) (lf 14161428530) (lf 5436465225) (lf 5436465225)) (node (lf 131407344877774) (lf 8707655917696434176020) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 4630814725) (lf 16980599029) (lf 130854635290686) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 12482797626) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723839311901) (lf 7084387492795500675124) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510288969) (lf 116012436029500) (lf 6510288969) (lf 6510288969))) (node (node (lf 1155085) (lf 3309861) (lf 7674638261661448142890) (lf 1155085)) (node (lf 33538124898317) (lf 100065222246416) (lf 33538124898317) (lf 33538124898317)) (node (lf 8412670172895966150788) (lf 7600959383852160712768) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517712) (lf 639588116927201292) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 97316511015053) (lf 3539285) (lf 936846584397135922) (lf 97316511015053)) (node (lf 11879686289) (lf 7822347312344609701912) (lf 11879686289) (lf 11879686289)) (node (lf 100344237589254090412032012) (lf 950367282910494732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 860263) (lf 9003074034455920082956) (lf 860263) (lf 860263))) (node (node (lf 1253401) (lf 107212584484888) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 1008922871206674460) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573325) (lf 15972810835) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657384043480219696) (lf 93469494558756) (lf 1657384043480219696) (lf 1657384043480219696)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 7010528450110397169700) (lf 9597689991)) (node (lf 1035927981061849222) (lf 13423108168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228341815) (lf 7600977391653600460852) (lf 4228341815) (lf 4228341815)) (node (lf 1007709) (lf 1098994320709419076) (lf 1007709) (lf 1007709))) (node (node (lf 112709673787531) (lf 3506485) (lf 7231979454286396899370) (lf 112709673787531)) (node (lf 97318390292621) (lf 9298086833846011674640) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259986953) (lf 8265060189303468556360) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876131) (lf 127552744914956) (lf 1876131) (lf 1876131))) (node (node (lf 1812111379) (lf 3162467) (lf 1062977067757174888) (lf 1812111379)) (node (lf 133602810945683) (lf 10603446300) (lf 133602810945683) (lf 133602810945683)) (node (lf 121509793800333) (lf 116008006680590) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 855761998687207438) (lf 16040943819) (lf 16040943819))) (node (node (lf 972878684850667656) (lf 107215269134364) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653868811560468630) (lf 9297969747952281223198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679955) (lf 1062965521542905892) (lf 679955) (lf 679955)) (node (lf 8389566517) (lf 104464745218086) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 9740205138888510980100) (lf 3375377) (lf 9002812838871671652388) (lf 9740205138888510980100)) (node (lf 15637717129) (lf 1135030264486920288) (lf 15637717129) (lf 15637717129)) (node (lf 1441187619047702576) (lf 7600923349557583544374) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1728715) (lf 630578718649188360) (lf 1728715) (lf 1728715))) (node (node (lf 43432789811215) (lf 3408193) (lf 936849889374634032) (lf 43432789811215)) (node (lf 4228259883) (lf 6715326495137909162008) (lf 4228259883) (lf 4228259883)) (node (lf 119311039013061) (lf 9298113889528636407886) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693637) (lf 765688906493804556) (lf 7315693637) (lf 7315693637))) (node (node (lf 46731190509573) (lf 3277173) (lf 1099008059235991612) (lf 46731190509573)) (node (lf 33538661720085) (lf 837769590141796380) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858300615) (lf 1044951121959649300) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127590573) (lf 129752305074196) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10478020865789331144716) (lf 10603749406) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 33539064487979) (lf 109961766567966) (lf 33539064487979) (lf 33539064487979)) (node (lf 9002984002601856041108) (lf 1004417077522071594) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1103514964915290292) (lf 11811651632) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1597587) (lf 16980599019) (lf 15973417070) (lf 1597587)) (node (lf 319523) (lf 918841538581725238) (lf 319523) (lf 319523)) (node (lf 35738222026805) (lf 8265069181109560524844) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827015) (lf 116011228921918) (lf 1827015) (lf 1827015))) (node (node (lf 1006739467) (lf 3473693) (lf 792724797909237798) (lf 1006739467)) (node (lf 1053944578930204834) (lf 7600833256674315042832) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 97926681115941660810297348) (lf 8265042167208377647162) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980386013) (lf 8781442887394336833544) (lf 16980386013) (lf 16980386013))) (node (node (lf 26939175854089) (lf 3457357) (lf 9002947953457562779696) (lf 26939175854089)) (node (lf 1450033) (lf 9297978751853001097240) (lf 1450033) (lf 1450033)) (node (lf 15772262603) (lf 14966423564) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 1044912086343712780) (lf 7449927719) (lf 7449927719))) (node (node (lf 3691192343) (lf 878285499884830736) (lf 3691192343) (lf 3691192343)) (node (lf 1098979476296319124) (lf 1008916274136809500) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5436465169) (lf 1728572) (lf 5436465169) (lf 5436465169)) (node (lf 7449976913) (lf 7674647256766074994708) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 13221568645) (lf 16980484317) (lf 127557308317776) (lf 13221568645)) (node (lf 12148056197) (lf 954868679756480547) (lf 12148056197) (lf 12148056197)) (node (lf 68723570745373) (lf 102266661453876) (lf 68723570745373) (lf 68723570745373)) (node (lf 5973286937) (lf 129756532932668) (lf 5973286937) (lf 5973286937))) (node (node (lf 24740957921293) (lf 3244331) (lf 8707664936990316838954) (lf 24740957921293)) (node (lf 26941055082509) (lf 7527136352371890192400) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528711) (lf 8265060184905422045248) (lf 4899528711) (lf 4899528711)) (node (lf 1585320401457315920) (lf 6493920523659648335884) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 114910844559503) (lf 3539287) (lf 8781505960878864318514) (lf 114910844559503)) (node (lf 1466419) (lf 116558433779736) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 1071979316256817164) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257865) (lf 12349194254) (lf 15638257865) (lf 15638257865))) (node (node (lf 10330573011789929414664) (lf 954870333587488792) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107859607) (lf 15033171996) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085573265) (lf 950350791846445092) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577896691) (lf 11006345252) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 8781415881189735350308) (lf 10134610055)) (node (lf 15637733541) (lf 1008918479804039244) (lf 15637733541) (lf 15637733541)) (node (lf 106115691405495) (lf 7822347327737772490804) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007691) (lf 1071972723750453328) (lf 1007691) (lf 1007691))) (node (node (lf 112711552868493) (lf 3424567) (lf 8707800044979138199594) (lf 112711552868493)) (node (lf 130303739125901) (lf 123154966773776) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874249) (lf 113263120072776) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892515) (lf 6272631652368769122316) (lf 1892515) (lf 1892515))) (node (node (lf 10403094675) (lf 3244397) (lf 1044939574134423612) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 1008900880973791260) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8117504253868195217548) (lf 1062972117136277518) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 1071934784022216718) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1946378251) (lf 116559171977244) (lf 1946378251) (lf 1946378251)) (node (lf 12953526455) (lf 7822239229252087496734) (lf 12953526455) (lf 12953526455)) (node (lf 1728659) (lf 1004396186532397094) (lf 1728659) (lf 1728659)) (node (lf 68727329169461) (lf 97867943788586) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 110510650499207) (lf 3490065) (lf 1071957877390688292) (lf 110510650499207)) (node (lf 15637880969) (lf 5829855753602429288464) (lf 15637880969) (lf 15637880969)) (node (lf 175926223028272) (lf 8265042165009354391606) (lf 175926223028272) (lf 175926223028272)) (node (lf 1663131) (lf 6493893499862860808200) (lf 1663131) (lf 1663131))) (node (node (lf 113809185431691) (lf 3522881) (lf 1098979475960266800) (lf 113809185431691)) (node (lf 3288653839) (lf 9297870665461944008728) (lf 3288653839) (lf 3288653839)) (node (lf 119310502109321) (lf 9298167936022699835476) (lf 119310502109321) (lf 119310502109321)) (node (lf 6778560549) (lf 8560054939110678544396) (lf 6778560549) (lf 6778560549))) (node (node (lf 117108257235091) (lf 3408249) (lf 8781713133058793504830) (lf 117108257235091)) (node (lf 11363464594523139899412) (lf 1008906378532012060) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 113813078204559) (lf 1098959680724262932) (lf 113813078204559) (lf 113813078204559)) (node (lf 1067481769849749676) (lf 6567779561946705330196) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 85837127663780156267462668) (lf 1135014320024813612) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94902964506261946789871642) (lf 116558836432926) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 729159) (lf 950357389721616432) (lf 729159) (lf 729159)) (node (lf 974903) (lf 127555160834096) (lf 974903) (lf 974903)))))))
set_option maxRecDepth 524288 in
private def p40832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ba997c69d0b8a1b12996c8a9075a237e4c188dea6571a3431d92cf037a4ca64a6889193062242951d2a3040d4c9e47a88fd133a254c4528951040e196435d52e78d52079c35c8949133a066c22d92e6a5d34ba445253258af61e5a991c04103164b6e00b80ea915b22b496d847ca6430c4c885531f820a160a98ec5d90d4217d298dc5d90be94c6625185f0a62f16e428e855ea62b400c989cfdd061a3f42988c8fd255a0822987c7010ef94c362888564a61702dc0a4530986521202983c5d90be14c164a98950a60705841af530183c2108c0fd52ff83f64bf644d888ea53b07740cd929d040d4bee8de81bca5f30c9c23e52f78d5a03d410552f58f0e1ed2979c6030d754bc6194847ea5df05cc95ac5d325694bb61a68412a5d70d3420b52e9933a2522973c8a5040d4b96359846325c706c410a52e183d603f410952b98c6a174c95c52df88f64b764a892db92a623f296cc75720754b5e1a683d0a5ab04640fc52d383da1acc8d48417035606c41b152d188ca06c48d452cf8c761aea472c8170d5a06841a08459080623944c988a7040d4b36194847ca597130c28652c993262642963c6ad089e079c10352c5932a24c42f452c392964672960c0c10ece3b6295fc4eb125f24bc95ec993122124c64c18930a577174c31785e923be467295cc5e9037a4ade4978993111d4ad62f48931130622740fd52b390621aec8e8d1d113214ac60d481d2a55f1f2c41852ad92a622b244dc99311354aae0358130a553202c953c95112a6261a952c453233e4a8e23d92a1914a267447a529f88a6405294ec1fb114a267444c529b834a46a2293c1f10a4e1a0a3c2c6af0f094a660f58214846700dc11952978d42128c2f952958a4a470a949c0a7241d4a46398872f0c554a3e3ac8794a51b0104075528b930e22564a98894a513225c45852878e021dfa942c13701c54a0e3a980a705be0a8a920c72724814a0693082e8a4731cb43ca40ed81621a0a074c0e9000e03b2459d2391165487e3968759243e095a93fc753053d49c63829270a4eb08ac93a527d8e1e1fca93dc74d05e149e602f862aa4ef22d422188ef92c623ba93ac16107224862939c69b0be949c62778742a4df02b4150526d83ea1112935c6832322151c075526984560e2c3e183629213251c4845267917622c2932c6d30dc21dfa931c0eb24c315242ad8682a4bf1314286525d82c2496e020818aa4b31d2c3b75257898e008292ac0a101a1494e24685e3093d494611586d90dc2095c0088366a49b08ac926524f83ea4922926c00f002e095c36d8366a497087437e83790461492604f811b0191491e322862a92f301242f781928eaf01243ab485b90b625e2922c74d0ef9490e0f881ef00414906030825690db2634436523f8dc21e52427c84f000548f60f7841690a32144001523b8e1a1df291cc97b11d948de3ad868292bf25ec4af44b78926156425b52358c8a17d2466c5550a8a1a0a44bc98b119921864308896a46719f42b15231892612da917c0670c5525de4b18976a41b089490648bb931622ea4adc6cd10b6256a916c77b0e9f1d3c3a88682a4571bac01082550dd60084401922983660f52913c017052e0d92912c7530541488e249804b0e2612ca445c49300961c4c25a485790ae222a45ec98b117948863a9877ea43f003c15045678c2e0f522b0c5670cd61582439c94710e54876437921b92f6241290cc7c306c9485e4af921592f622ca909c6f9006608da908c75d01660a8a907c759054148361af836100121b4c12347858d36190c36247818f021b443c2520b90ee48264ce88a4a40f1c843a141138e0a1d0a088c111001e044a902c7c3071e1fda901c38b076a0fb266cccd90fae313a900c5a30e7a460a8ffc28905021c1c3a151fd81661a0a8fdc7c30e061fc28fcc0ad0ea60a928fbc47f10bf26044c188f890bb26144c3885d10be245444a84e90c1206fa8fac96d122947ce35786490b8e1b128f8c6af0bb2190c31551ef8d5e16dc28e8582a38b1ac48e244fd814e0b5c07144ef89fa13bc31551ed8eb21e5a699cd331a6a18aa8f5c75b054143e687c87af0f5a455a87cd0f90f5243ea8f4c41b23cf209441186eaa3cb46e410d850f83d60082284c50f0c2614223abc4930bde1c3c25b47558eae1d5434151e38c9a07528f0c64d03ad477e4a591dd932624ba8edc6930bce47660fc91d79262260c44e51d58d1a07e435c91d3913647464c9894aa39f144c29b51cd8a4a16228e5c225044e0a1a494c85f125147263908794a38f1ac4261851d0b6a160a8e2c4c30b0d470e26186af0b76160a8e0c82110811e6e3ac82a48f331e6c36c8798a37f07048dec8a5133a22328ddc62b10061baa20ac1e1084e100a0ecc75d0d05073e0ec8617039d104e20a8681082546e60d581e9043546de11e8741050546d63818742a367107c23d51b18ee21dd437551afa35e2e2c2108b5ea35f108c2198c0ca35b0ccc2d580c1025d467e35681dd233d46ae3b987770dd546a60f68214a34f112c8d2c3410759468e1a0841f07014686320880aa33f114c8cd46518f461e7c8b845fd8ba617f432885e8a33b1aa431786870d75466e0d08206a3331a242d48536a32f1aa42d9863b0d7d465634486a90b52464e31d86b6a32302940548682a31f05841b1518d843a08ca8c5c04101c9) (q (ReplayFast.packedGroup 6 0x516e3ff91a0a76f1a8c9db532f8d5e4cbaa05c64d28154a663599298a60708ac9815241844e4902937c22924dd4a4e1149292a3f308a48fc52058e22481290cc22b2431516639691eca3d708a48f551cd8d6247323cdc2290f35091e1128246895f124c25744b5892612d23e4c5dd0f91059e2ef816684af089c12b429d84520a72362c6af0d8917e62ec85f88be717642f945f78bb217da294c4970a5112c624984b08967124c25945838d62160a267c495099d0a9611482a4853f08a414f42a384520a8a150c2290541161635885848b031ac42c045878d62161a2c4c6b10b110d96115836486cf08ac1b3436384560d8a1afc22b06bd0d861158360a31f08ac8c742198d660862109c6b3042546a635991a8842b1acc10a42178d66085a4afc64912bd4e9e23293a6a50708a49415211845248428dcc6b32371515e0d181d084371acc10d5455898a18aaa29c2050cc215c2a28c4c30b7a14328c9c63b0d5207049949192a89f14742b1544da5c20082a25c5c30a0d51260cf83b0a76f17643f493b6a7eb05d49fa54478d62130c315544586fa41e2a21c1d303ae05fc9b652e18d664b82a1cc5e31c314b163ef92c492bf1abca1c490592be2412a20c69903c210b40fd53e58fbe4f92a1fc9991243254c49052c58ba61a6421e92c4a87b24d44cc52bda57a246a962c83102f24b12497c92f09c14b3e35492ce922b25b4303891509d150ee9b7880c81fb03f40808020a6fb190434c937ca8731a742e086c4914b2674452919aa7cb1a6421e93e48d771aa435d543783ba466aa1ac6270a1950ce3ff880aa86310b440b92b2a85f4bfc0dc542d83824a2c407542b8a3a50a634e85b70ab94a6e357929aa84f25fc40354258d6a2122a11c3dd030e4e12a10c6ad0336081aa0fc69302e64c02a0ec59527d9506e2118480a83316b43da541782d24c6aa0ac81f103a1baaa09c5b90ab9504633786811081244e4c189128bcf174c0b9930123ae179aa07d329037111de9f7847691472404451540d8d2605cc0dc92fd2601502e0d2809503a15026228847e919f25ec4675407a54e203aa02c0c11da94c363d8856f0ec24c32a01c4e10c0e203a98fc6b3098616f498f54018ffe203a9a5c64726954ffe05b853aa7fb037401053fb8ba6179a2f8c0c103f9129e2f89319094e1dfa9fcc43102e24f169e28480a7ef05c434993f58fba4ae29bcc6ad26f14fce356847f11ea23e44ce8983114a260410393f18c16203a9f7c89b11ed4fb625d84e8a7d7248c43b539d8d2e4e729f4c97d101d4ad634992b4a7cf20ec2b053e582f24ad29f1c49b09c14f86023818c90ab000c4a38854a6631a340ee86ad26614d2e3f6934aa41f08a490753df8e021baa9eec19b037917d62ec86a30be94f6e0b881bca7b307c42908682a7af174c0b485e8a3371ab48cd53d58c9a02540a98151014603ac02280410a0e189c0e853d3913621e29e8d1f5112524d64a989349103240444053cf912221ea491c99d12454f363908792a797208497552258072038a0e1c229244906e60e1860303714f2646d88f4a78f198c32b81faa78b06f49e1c89111f14f062e9863302f21f7434985e8a633176498c53bf8182164c09752978bb24a5a9dec8ff09014eee2288476a7731aa49a792dd272925ae4b6896aa6cb1aa49b253b7894e17c291ac5d90d461fb491a53578c6a4d5a9a5c5d90d464d2a9dac1a50d66084c0eb81d301fa05f49b65365a6ca4d3a465c96d11954a8e0b981fa93231ab495143cf879e2642963c44f033611ec95092c6a6231ab419380f5262211f29d9c69902e24cfc9d8d2fd03794ebe0b887d7272719049c953ad8c821a642e981730faa17a49d5d36f10154df62e9817326f94ea60c4818100414e9e35981b103da086a9d2c43d0fae4aca9d1c1e1084e05c40fd53a18c4e18941e8539f8d4621029cec0c103f14e6e28e8682a73310c4984539790160dec0de52a98c7246743ee92a8a72b10c423d5393837a4a2c40553919322264c9b4538f82f21a4c3ee92b4879f264c4bf43cd879a18a41e7538d9142254c4cc538b8d2605cc0cd92b8a713205c3eb9387885220c29a0d341100d4e160d493838c8e074a9c0c66d0cde105a9bfc5d326fb1f542f452d18d664b429bdc6990c821f549775379840e4dde950847ea6eb15ec088537388464c2e226847aa5c703bc98546678cde199c9715371812a47829b7d1dd12fd4db6043807b00414dae1f081d703a600ec99d52b38d5218e434592b291b7267446d536992fe202a9b3c4bb1273267449c860c91d723ac2225365a5ba11fa2fac6470be94d8e3e5880a91ff240447f5361864e11fa493c96d124d4d7e8cc853d0cc220ac0fe535d80ea07029adc8f926b30ccc240535782e606f29aac1dd0d5a18e434686bb12922674452919b88ba466a9a9c0c11db14d463eb880aa34b1ffc8d2534f8c721a3435d534d8846112c23d4415868210529a5c1870be94d2631e93478e7a203a35bc6370b5a1ada9a2c105238d4d0e8c88020a683181c274533f82e210f40fd533d80ea06ea979c6b325e54cee35984632672015c10c53398d66118c972929903d2008299bc6370b5e1ae2979c46123514b3e34692ce92a323d447e899d12a622944a892f3040d4cd61948ff4a66705f401052738bb249ca998d2cf0336255410388af9202) (ReplayFast.packedGroup 6 0x55f638191b511d31b6c3f94403880623a44cd557b915e2622abcd1d30d7555de3e087f2aaeb028c07155738c4a1432ab8d02106f23ef2ab7c5bd2adb130c2c0556b8352075aab4c081034e0742a47c89b2592523aa01c6a1263a17cc3e584992805559e32f853aaacb246c4899402aac707740fd55618a26242aaafc6150c520742aaec62903a5556e33f8562aab31c3c25a555789764ceaaaac6870c5e168424d9498aaa7040c010549da93a17a2aa8c4b50e16158aaa7c06104ad543ea878840aa9b145c28a9470aa974ba435c55498126073aaa3c09303ad55161ad87c8aa87184c31381d4a5eb03bc08f92f50b111fe625d87f8aa831c4c91852a98ffe4aa28fdc39b23f60e8aa9fc62903ad54f6493894eaa7706940eb55398c1215c2a9bc58f267554d62e18507029a1294a99c0d7004154c622c81e728c154be3308204aa5b1d343bf552b80b60a0aa94c4990f964c1aa93c88f2a4b0304a765523833e4d5aa90c67d10814afe24d868f257e4fea9d5d3ab0bd1547e3e585e8aa3b0114259551b899a47c2a8cc7c7231d20b6a1e882caa2f4a7414555158c16464a8eac4bb01ee54548ea5467a8ce17a2a8ac91309d1544e34881750fbe17a2a88c49902d217caa61c63f0f9617e424c84e3a986138aa87c67d0ac9543612888030e65542e05b8564a6c74d8c98d55098a76541e48f889eaa0b015c04d550381365406008818aa9ff249c45554fda82a1a0aa7dc55301cd4f5e3e593d6a9f318ec0ba947aa9ef06f4a7ac60b101553ce24c855ca9e3157402284b4a9db1a5c44d891929d953be34b8641033e4e4c0de87cb111e4c1c44d8919093253b60fc94eb8cc214daa74c04101c5539e28f86eaa9cb4f043ee93aaa9c746c4a70c51f0ab9537e40083510f9153762548506a9b71f740ba9392a9b31f2c98d54d783da0d349d394d5882e104c412926ea9a752dc9459400a9a307b410d54cf8076026aa66c0170315532e01c855ea9931c0c8da94c78db61fc2a42c1ad29095316056920ea3ab22a449291d4a98718240e054c18c12138aa5fc5e3100d52f63b087b2a82f1f2ca0b54bb8986160aa5cc5210abd52de0cf81c0a96b12ec2b854b3807e12c29a0c73d268152c61958130a95f1c243be54ad8a3e1a0aa55c0a301d547960d991e4a93f527c49653e7a632128c9f354a98d3205cc8ec937ca94f066c0ee8204a94b48244a486baa947477c2f254a18d1a1aec0ee8949293f4824102549da3ba252c35d549b89364fec29a891f126551ee34387dd28f552669fd91dd12961ae2497c68f093624bc9fd54978ade1ec4494c92912dd4b8e2b892e30a754af627092bd0a6952560d58020a9270864a48c21303da11a2a47d3c7106152363b387b2a917265441854898e7a40faa43d1dd110a13549fd5485869e059aa41c70f09654dbe9b785e4a90314742c047f98f2215d23fac7f90da61fd2a3fc6350faa1a449b4c5e9257247743059368a8fb19842b8547b8d72477c2f454798356059aa3bc72d04ad51d62fc9223074551ce8ee93faa8e3215449d546f8e0a12caa36c79d0add4fc6448891b0c824fc49ab546b8d32205c2168830a8d319040b9937d28cf4adc0dd5229849e48a2a32c0a701d5500ea018806a8a71cf4275534f92364cfc9a784990f9617e2a22c04b0e26091aa21d2a70d7d500e30384e0a69f1cf4408533f9226246c39e9402a677144c2b75339871a097c1e95337869a0f32995d307263606242595327809212ca986c51d0b054bbe3b08562a5cf150434152bb8e0a12ba428c85110c94a7601d803f0be549fe02e862aa44f1e443d9521f8ece4102909c7cb02d217da8f2c1ad0041476e355930ca3ab1aaca29499d8c8e510a253c5d9094d264e0d89338931b06c499d498b8d524caa4c1c6a9264d2606356929c92f71a4c97749518d52254242ec63f10b925ce35991e492db174c8ed49638d5247524acc63b25cd255e34392ba92a71a6499f494786f651124a2c6a9266d08ce37f823292871aa49a74941845249fa49fc229243d24f600c92269203087490942098d5a082235fc6a90d7d0d2611183488697088c1a5434784460d1a14ac22105291276246849c893f123424f44a1891a12822f5c5d30bd508c610e8230846f087411b45718d5615c22f4c5d30bd117962e985e48d7b1aa435e420d8d5a0832102c6ad0409082e356820a8aeb1aac2ba456f8d5615ba2b9c6ab0ae508d610e8234845f087411748e9920223a246cc90111b119964a986649107254c441487f92a621fa450c9531141245e4a9891690a725ec429486792f6219a428c98d10a1247e4b6891e918b25b4462487d92da21f2442c9831109246e4c18980921b264c48648599326216248cc993123523564c988d49187264c46147bd933a1ef2485c99d1231056e4ce815a91c7267447148c9933a2322479c8f31215146e4a3851a8983251c2604869928e21a2444c96311111b364c586cc909f262c42747bd92e61ef2366c9570d9924ee4ac86cc8ccb2514332491992821992486c9430cc9183649f860c910b24ec3064883927a183228dc9190a35130648684c082b7220c0ad4859910a056a001c8590005214e4298002a8c71c74126c21f04991ade35486b6a8c30684103c6ad040d1ae635486b8a8bf0e2c3e18163076e0d8a98cc6450d424c62a2ec1a50429))) (q (ReplayFast.packedGroup 6 0x1354589565784ae0a12b21c67d0ab9577e0f68216914b185c313850a89ab0f9445284d5101a31aaaded5bd28c14da6a2d92a7259d22961f2880d18ce20341f283df114a30d2954c19b2bbd229640683e51149323e26581030b0522960cf95df16e9203664783eb09aa2034b2b88a50fba1a1c0ba9368914b323cb2b83eb114a0f7c9548ae49f771b843fb4f6d9eda590c1b8836d1f7d3db67b6900706ee3eeab2bc8a517754e5e35d894d123622449cb564183d206ac10a55c18fbe255aa4ec687293951e60f4947891cb079c21488e4ab0b118410b54db83564bca647c8a509aa0fac57788a509aa0f7c5db8c8f033e2dfa647d60929b52296b35964109aa0fac1f283df101a0774647958516764f04452892cab0b0774b2b4c8f963a323cae0819b02e25612b35d66b2c821a341f584d5101a07741ef86bb1292252c90491dd2782466c58d566bac8259460cd95dcabb702f4aed564189aa59041f583df101a1214244966b07be0fac26a8b3f101a1f7434981792ca159ae0b8966b0fba1a4c9e093ab23ba252c9679608acd705c4b34966b1316065c0cf8bdf25e631c2b35c171191e1ffc0cf8f731ee23dac0de9393111a0dbc46d82fd075d59a60b884271ee1235e9e08179084e0d0446b5667833e5772b32c1e90d054ec69d893a2acc7067c4c5566180720392b2fc58f2cbb144c2b9565b8f964e4aa72c63329c959660bc8faeacaf05c422e92faa55b58fc9569530acab208420b564781ea0cac09755f3833e066c5e455858d264ae2a4dc7c706c552560d79494a8db168c289946d29352cf60b9863503ba4bea26ad58509aa591c1f583e52caa210c3fa95f3167a10f48175655ab0a1354b2383eb07be1f7434981790c665946b0593aa9f3b0dac7ce558587d62bcc26ad6472c820f941ef958509a935fe0cf819b1691135642187f517761f740ba8d7f09aa57de3ff8b8289ab19049d595f70d1e2e045d5819f12be13545d05585ac8e59041f281712ca2210c3fa8d030fae5612b29c79119f1560eac1880eaca3591cb2083e507be4f048ee897f0fba05c4421945b0fea561464b564f8c92171c28653678d564d9ab26c73d18a950ee319943b0bd1592e0ee9420ac931d9c40b8832ac8f0f9463383e507be30d442183eb07ca1ffc5898c6d275a2dd2b1fc1a12c7d59162948682a55b4ab447055cd81f6573410656439ee20dac7b2564187d60f940c752b38fae205c21492b2ac7f11648d2563d8d164e42332c66513314bee0d092fb28c1235e46b8380ac77485443755138c6a1a443ef9513126226549c3563985d247e41795637924615cab1ac7ff192d4e463eb9390ac671f5c3ea8c64ac6358c4b1a963321620b24779563585520afc15e8ef6ac670ac41598f08ac6358c48318ee1056e4142b18d6311dbe0b0c82a5631855a0aac77241b582ba06d2b17c6db0fed42ee8868f13056e42eab16c0472c571c44123562988ba115c5f65627812e1422ae0cc8f0fba30c2406c6392c4d13562e984d5125a24dc8ee893910c225fc0df84d7101917f60cd92fb284117ae024923089ab174c2fe85eb09aa06fc446886112722624ae044d589aa137449c897d1019589e31986411675589639287230c55588e34385e8ac43168c95f5601923214ea459c231088f22cc2235011a02257feaff836f2c01587e38682e7048d58763ff8ab6ac37067c8d25603833e06f2808d02f2c064042b0cc4852045585e31996158fba1a3c9d5561389364feab08c73d2801583e3ff8c90ac1b202c95386b8ac171ffc59056098ffe3252b03c64112362244407860b0379581620b91eb0825580e1b58fccac030de47dd55ffa00e0dcc7df55fd85be070aafdc33505e557e614c86eaabef18ccafac7d50d224eaa4adc19f2725235e49a88d69173256c45c55f38fba1f5c59e55f18c2e08529c8d391271157be0bd80bb10a957b634c842d03f957ae7578e7d024a3cf2af4c5b30d79579e31c8962abcb02641f181a923c1571eae38504abc7117c1a69380a5ef068497b52c388b626028efd1df2781065644d92c2831f0654004818eabc316a40608962abbf05cc4c5549f8e4e095aa33c00701354b560cd81dd0c6a05cc34994670bd224b449b920911464b54102546983360774a54937d28d20464a4f55dd82e2262aaedc0c101721274001c8f30005576602180e2abaf02b401055d58382256c0368002a9af118ca6b547f82e651faae9c6cd120557464528948a4771d4c91d55cfa3a64b3aae6d4ff0ae9572e3e5891b28b5572605382a0ab8f00fc91855c5892e1a0aae1c0fb04095706269880cab7f1a1c35c55bda5d24672addc32b01ea04c2adcc0750e7a534a97bc45d25ed56de22c81e712924824a3055b58eba02cc15052d78c2e185422f92d6ab67079cad8c45b04114f2e0f693caab5f1c34ad6c043048d56ae39f87410dd556a638495a78e9a1baa9c3c817270d569649d8909093954be07b952f0ae5568e330853aab4303dc102559f929a22444a488db033e06f40e0816900d60e7c144833f04920ebaacec1e708b65082acdc8f31171566638584b2ab2f0084acac1eb020e084aac9c1dd040d5646267862aab1f50ec2f2558d8182126c769558b9236203aac4c3e903ad561e3fa87df02f2561621e8faeab07220c4c35539aa720812ac0d3bf0f4214eaabfc0f50411) (q (ReplayFast.packedGroup 6 0x77e08481070041000e63096110c764b3c4a688910006067c0e08075131605a44a5889b044613541f293690f961c740ef8a070bee185c38c471da6d218ec967894d1122067c0e08075131605a44a5891911362f3c32292971a362f4435185a90e3a2f5a503cc612c22000c9b487cb033e262c0b4863b259e253444881c109aa0f945038617263a2f2405f81f50182049460383351fed2f26630961100064da43e584d5033e262c0b48a070c2e4c6c337931d035606bc1f2863b259e253444881c100ea077c249891b28021cd4035894b1232226c02a84850912085c50c8a091da23b2c0958c2d09522f240104c2d8f964c74629871d189d2f2605682f71d91282602287fc940f0f9426a8c612c22000c31d92cf129a22440cf81c100ea077c9b487cb131605a44a5889b0e324c6c337848504291ff605180e48e334bcc3228c531872078421695ed024a145e2448ff683bf067c967894d0d463654096c64518a9000e6309611259e2534448891b1296246444d868d0c76088c26a85e107ca0f7c5038a09179216cc3fe8c2f0182000c0b4816b02de04b424c91990a7a19843a485170ec217c438c87cb105630cc24286a310824c6c34095f0825b178434692cf129625345038a090ffa30bc001816912aa220448d81df0cde1a8c6198da3185a01d4096919301de065c1094da3a59e2534448891b0c7619142fb87cb1022202ca1887350c1630a40e092f300d62292001c0c11136000ca9247fda59e2534448891312361a3431d86a10ffa077c0b494170372182c03a880b185a1f2c98c47fd8c7612642518c2d00ea53048c941df8c7617cc2fc86450f9630b440580752a29000e448941703f2581c0dc8199033a077c379807100ea000a38cc81110161bbc30587190ffa57526cec0a701c91c76060868d0f9617dc24c935e82af1bc438e81569b1f18ec2d780750d7e4ca4a5b4d1b833e191494b8d9517a225348ca4cd987ca015454540038006127a62dc63b259e1aec35f8a8b0d1216bc5b5929716d1286611382250509283e02385f8941b011c02585f292b31b743718796910b501c35c47d38dae002c374818b0fe64c6a26bc6d10f2d01561f283df186a1ffc0cf833b18c2584431d82230d5213541f28bd91436285c5ba868d26d2262c967816b0f9605a40b7894b129a246448d8891101e070402a88851b1e12146d180fd1b3a07d417b83051a3636246db80db252501560358735142a286408b84b900aa135c62a80770c8a4a5ca2888630bee143462e8c63109e12642c580bb239d13062d3895884470f941ef8c350912121463096110c721aa426a83e50ffe0684b4594432cfe5a24b4787d30c8a4a5c50686bb1292252c4a688db1232246c448822328b65004a0b81c10f961cec39b87af0f5605a403585f70932283c29e8535016e04943308491098208143e680ef02922aba507d43716d52836345868918b51f4e3ff96892886068431c85e1141e2834629868b0d7625244a5894d12362244a2d9401282e07043e587d30f9a1cdc0b4806b02ae33645b486a103ba17e410280ef023e2aa40a8854d02915a3e3518c55034218e432292971b2a253435d868918b959fe22e8ff89b2b246c4488d94a88718e42d69443268d4a5e3229319252e1f2c0b4967e8447087c11183aead1b25ac3d9568b87d60f9458956898c7222a4904891b1292203c3d786bead0710fc0fe55b98e721d92a77c413082e07c4150465b9156249c45486ad0cb55356320873d00ea07049e884ea8cb703dc25d88850cb615c2a0bc641037931861f28c6116e936be32095b89b2b1904a0b945a98c30f941ef8c611869361648d934898c30f941f584d50d361e1424283df108659f463087ff16262ac40cf864123e616fc62a964d18c612ec35595831b4636546d783a704d23612a0bd4170379318626a86430d361e142c5884307d60f943ff94d516221904adc8c5312be16ec62d8c6101821a5c28994ef02d217cc98d84990f9614dca2d891b123953561f2848529aa30fc2168457204553561ef83e507d6135424484852d065352b3ec6430d3659ec3e1918f2cf959fe3ff895aa9ab5a24b2081ed2cfe535410b5683891212141f296832d130cac7fc845d17b15a1e3e196858e121fcab41c4d50c861a6c244848510860fac1f283df2c824bcc0f681af2cfe104c20b8229052e5a04abb86cf0daa08f4387870304ae00842f9803b05095a06321869b2cf34c1cb3c931aacff190c34d92692cf559f63f9870f0be559ee98d930702c259e6024818aa6c719b43378418a5f71ffc320953103ce22a497d891b02d24d8ab3bd4152aed59d6261857b0a1959ce9488256825b03042d2812cace3189c0d785832cdf1494010566d8c8a4a5ab35c5ab01823c32b0fc7510a5158461f28c6aabdf0bfc7ed55d38db21d0aa8cc041008a17ca49cc6412c2103f6b2080fc920f1064a8c841281fb03f4287d6410432085c0d7850e9113022403e8020902b010cb0f45158146043a0abc0272592246434586a90ece169cae984c10a6a127c48189070d9a222440a883303ea05ec2eb81571219130632d85130a2a24e449d80550981574e29d853d0a2a574c24f48578c761aea406c82b0a751d962d0868b0c761aa48c981bd004e135c03784dd1272196c2eb85370a6a1d9449d88572bdd13561f283eb101a) (ReplayFast.packedGroup 6 0x5aeeb6696c72d960c5cb518753053e19cca7783550542006c30f80a72d75187e138861ead9b377cb638da11b4a36d4b658d83059e347c021833b09f95b2e18b86b3178e0c5c22d845d181e345c60556c988b62f1a30fc7530452187c31082590e1a1ccc37556c7890e377a6c1cda11b6a0b2c6c156c5845608a420d55fd814e57f2b61c75f0dd5351e6c98d4705f23632b60cd931b420af46c15289a5120d2a4c1c98308fd390600580ea9b97390470282c11b955af6b5e8d82ad7f029c14e56bd9b260aa46c656bb9a3e360c1648da0ad731eec1a54d23ad7234ac69882bd1a455ae6b5c8dc30586372ab5cc2bf05923812b5bc1e728415ad61a6846ead6301dcb57c869116d5ab636c877ea85b11cc6ef524f805a493a70bce17046d0d1e0cd942c82ab055444b8346ad4b36946fac6b31bea37e46fa8c9c9a2f19d433992ea862f377c18b80b704720cd41f282e92d46345c6fecd471b260c1c6dd4d6380a201da68bd69f015a345c1404d4d87ca122a188c3111a9a0c6c6fe431186220c3c6b14e5d87b60f4270bd63b019137ee0888d4684ab09541e94df988b62fd26fac6b308aa11345f643178d621e6418b424d80a6093218bc3171b75377e357884a9aa31ac43598d509abf045c0884d178d621acc02b8114862f0c5c68b8ddf05be1ac435983071abe044409c8df49abf1e846af4df58f4e1e8472e4ddf862e345c35886b305f60c041838ddf1a9a018405181149a4b045c0724d17862e0c7c11c82e906020c1c692969f1a2d0c5e30f86210d5e188c30883171b2637d416b8d33090e212a6facd93062e1ac43598df91a6a37d4b518e4f06265ab46ad4df9890e378635996a508dd354609a8110862f08e433a867308920c5c20c8417069a364c16c82d71aa2378422a95fb18f537866a886b317c93546359845d08a2354218bc2391bf20c5c16c82d71bc237ec22a95fb193937ee6f086b317d9378622d86b3089a3546afd8bf4862f37e469580a70f36385c18b8de12d3e0c6c6a84df98d6237e46f883110f32385a6fcd6af1bf60c44b58879d1bf15ace4148844ad630c5c1328dde9bf70c4469382e51bf55abe35887990d621acc69f8dfd061e358cb56c13702215aae1ee81d6ad4b5a9423653cd8eb24f32b54c0ad0f355a9e0ee868d03f15a9633a86732d4956fe31795bead4b0d3420d56a38d621e62b50c02f045d5a7e35886b3015a0eae030811487530eac30583a8836b07140da569d8ea60b6493753258e9a1cb4992569b805e4632b4cd223096600fc145569789f6488a7ccd6971f320ddc837569786da0dac7c056958c964cbab49c4bb0b2a15c2b48c7910b3615cab47c64b03a55a363e183628ffb00e409a87fcad1741f41b8912e99ab169c66a56898b22165c66b4cd58b3616b466a56118e9a1deaa7ec6a529f957c63c385888a031404382803f096957b62f491d7273957560af80ab0041573e31b86beab7317fc30486b925d2081aaa7c1b108c60862a8ac63d0e7a5592a03c647010e06140e8538f8d1a108c96f86baa6bf3c2483182cd22114cfe14f82a5014e0bca98ec03f0e0a14042595199a2a643dc3d59150a32b1d4c38682dd0efd464e82590030f564122880c2db008603aa859c2a505d1415631c90550d7d41964b5894ea0ab5a344a74db78d461a949184da389a21d0a68dc00b0032038a66cc711072a1fda630c00901c9316e00b836298a7314c84382b31e39314e15b82b11dd130ce8668efd05924162617c3a3185b05841b349d1985a274477b82b51dc9274615d89d0985b3c8484582b321a1301e60382b705924172603cf0105623bb25e7c2bb22d92f26003801703192dae002801103192da631c85a72c192d8e00d800d01d52d1e12087eb0739294e39e8a52955f42cc83282b122012aa64408954951703040994a079d920ac476249d1859a41524e7d54b040927368c894e89353223c44d81f6934f474c0fe49a58eb20a7a4d1c08d010200824c5d5cf2745221e00b81928f9b4644a8c80e28ecb18cc9c747398082064a111c697018e07fa100c72d2a9d07de0fb8659040105ee391880482af141413f850680070f941f58003162501c62b986550d7101560b4966c80071ce4249800318c2584431d822309aa17841f283df00aa2d1c4e789d1139a2a2c5b18d8f0ffe067c62d8b691292252c4a68645252e12a446d891b112236545b5945b280252dc0de866f0d4601c40368b730f9a055c1d783b102b211240bd9641042e0854443805f109e0274010473980063184b08863b09aa0f941ef8739022e2d8c6c7819f18b62da44a6864512362244a2d921303791ce60018cd88e3b1a2435c4719906e1a0a083c6890b4e1ae2001cc612c2218ec26a85e107ca0f7c96780551292252c4a68919123622440018aa51346269c0cf87ff26d250044c587cb0de205a408385f70bf2191435086a315522aac55787390f9a1d92083cc612c224b3c4a6889100aa0f941ef8003154a18eca5b891b2802135424c81070c8a2aa426f933e820f3184b08805507ca0f7c0018aa5033e262c0b49369259e253448d863b28021bc43e588910ffe269c4d18223152e252c48c894909aa178498e8d95155619bc3518aaf0f9a56e455484a9259e2534448863b296e01ac48d94010e6a26a44d284852c82143c10a8627035e143401081070b99)))) (q (q (ReplayFast.packedGroup 6 0x4f72ba9c7090fe15d463ff891b11be516c1d687cb067e0e7aba7c6b109861652ba6c67f0b055d2e238848aaa5754ac14545678c2a159aba4cddd047254aea95809aae8f03d4191812eae8b1b3c12b57438c721aec4a6891b112253da203c8e3051e101aba0c70b0bd55cfe2618524ae7b098c1ea54a38b42126ca5186b8ae771c443f957398b0a162426185d0a8eb4c6c3229474ae6f016c12b4fbb8da23eeab9ac22507355cce3ee85e8ae631cd4284572f8c820704407806b0e6a0a22b96c28f0809129e32284a6ae571a2442b57298ec21f2c4205727a53a07421e7c3cf10115c96194844d0f2211e43da896b11f55c8e3ea936eae431f749b7571f88a6113c63a5199a3322fb2b89c7912e3a24a43d95615ac2a182cb894c158b561e44b8e892918295c763c8965cae370014003810aae3319242dd92caa6ef03d422a937704154f2623f93c907595a2611c819f0ffe246c46f968928b65c5e1d681690f960cfc1d057159066559e32b9566ae271a3c9fa57118fae1d9c417570f8c82203a1a3c641068d5c3680a901307e63f828b0d147218a0fdc897513d8ffe31ea625cc4b0fae1f546234c4b98961f7466650db9c22399673287a51cd542fe85f90db227a0fdc8b050bfae1a43441f890beae1b0ff41f99138ae170a8c3688246ae1312542ed862aae0f1dac3d9570581aa036c01054578c8e05fca2b570384ea13e4026570186a65bf2b7fc60f0c3a074275fcf130bc63afab7ec1a302cd557630a955cadf7069c03456f98456089c1e94a138352284c0eb56f7a20644342f18f90adeb131c0345199889e4662b79c50d0a0e5bc63829230addf193404c81d0addb35546a9862a95ab16ac2d3859115a9277e4ef89e10041274e4ea89d300415aae0d496aa901320243008810a57f168c39e92bea6df1a3c319873d09364dbc40856eb8352024cb74c3e303ad20b6319882cadcf0fa4aa456e584725b8e1d1839b0f860d9ab70c1a701060742a5dc5bd29755b7e3b3873d0b46144c25d9496adbb19242dd86c4ac2b19040ba9614adb7112c5c156d98c261b12b6bc5bf0d8a184c30b85830cfe084ab6ac68f2c255a260cf87ff0c82246c44888df10b206fc1d8873500d60924142828904720fb28ccc44b17c943e687c9198ac931a54b2445f18d2e17c29edc19f27b558863189620a68f18dc9a354d38c82534aa3dc63928f54afe31892be925f18c4497531188aa4c426f0c7531bc137761f28ddc95430fac55055638b365a22a5bc1ab0425216632094008f7b1904a5b45d78d1a558a2eac5d710b1056e2eb815a8a3717543de44918922146a200c70f080106d602c81b4a203029c88053cb815a0a7296bc3d925ad08ce23293ca843b087411954998c5e1a1ca4c56d3834a4bca609c643182558b61cc962ca76f19149db566f87c206a4b4752c58c664b129f2c8ad0411161e2c38585099659ba923c6b70b5a253c4b587b69aa30d34120823f1aa116562ec92468adf165425d856e9b4b36941d152c5a7ca198c96256d183da1acc41086a50d055b3e0f68212ad9b01d4a5856cb834a075c970936cad27144cb4956c78b7a37d2b60d01508ea3fd28a1d1471e2a14cc8a14a138c2a0f4a4ffc9fb13fe1dac5304a11ad8228443ea8a12ad831f743eb8a7093f71d9c3b489faa853124c24b9428ad77190c34d9306a4ef125c37184950dba16fc93b54ef8926125432485c7291b025c283546d8b8637d2a16c4930dce1b5432385f3260e061c3f9482d8faa20b297dc1c50c5546168c191190f42461293bc7950b0141fe3ca85889c9f01ac0a44b698d122da2629c493092e176c3518719260d30ce6298c329c2708b44e882cb180d37f620686829bf74cfc1754a5b90421a0a528ca5b0b1e16845284a5b94b616545274df58926125404a864d0a0d37a621381e103f5378616c877e9bbb08e419a828a9bb311dca0f4dcba26241fc1b591489b370cd41234d8d94d2296424d8a749aa30f3412782512486479c20b4c1f84720e72292c0ff0a4a160a496c4bb0d2e18fc24d817327f624bc496892328d920b6348882d0bd130562d5948c98271a6c2f944018bde12d21ffc4010cc60ffa4bdc005031520d631a897a905f20bc32b8834978b1ac435786b3178a03ec60f4aa18c46184404b81d6953f116497d43ab953e0eac18881170d621acc68f8d93023637ea54fca9f1b1a366c68b8311062e1acc2458449178e2a8418b8b0526622d82550c3170d5e309254fcd9b0c4618440eb83171b1a024c5514a9d8d621abc54e8a9f183e166460a4a9f8b3a16bc6094a9d8d621abc5508a9f0b2a2a726a3c6bd25d208221d5cd9b06221ac43598d471aa2028c1d582809a8f0c4418b8d47252637f26a3c3111a8d370e25a855c9b6b0e8c3848da587361f0c3f84d9b87ca345a6c6c3112d81356e6e58d5b057a0b2c7094d5b9b860b146ec44b7808a1c2c25b4d358dc60a8268bc317285a30441888d931b42187c15582c51b1a57f46da461f9b2636841618d1e890701ac09943118d6219d4339861f0906112420c8df51a2e1e641884d178d621acc19d81108907366c6d2861f0906378230fd42d062e0da433996c72d9a5a743a996a3053e53bc15083ef1a2e0d54007801b014e187cb5d8dcf1c62356c7278d3505920c646f482570d9e1df4b50882924ed34fe69f82c91bb9) (q (ReplayFast.packedGroup 6 0x4f462cb84bb01f661e20dfc1bf27a24fb2495c041031922be49588af040954a64089528b16b4bf49ee58b38e161df2c58c239066e0bcac57c6410ffe560ac56d66d072e4c62c55d38d10654c362dc930cb153052406383371821629e0d0820cb09b61344c358a58ffe5832c26d3053099628e3c8831ca37f066c8df8204b0e710ecc3958a18b86128c2af527980c649e2c4fc33b0915627619c848a8d1f168c347589b80ae0082c4cc47d27de07f2c4bc19b03422c7ac4ac0c1093625b2b80c1ef2e015546aa8855eb127024c19b81d731230a2c14081a7293d623e046988d8306073ac45c45303424de2469d6252369216e469885b0fc162262e28784b10f1a5c06381fca5774aec104588588aa4cc2c41c7ef095617e2c40c51d0b72158ac3fc6f5046d61f60b49606930718e422981a1130561ee3b48ed8a5630f7495846c9852e106a1a5c34b0d9208dac3cc791309161de05f81fcb0eb0cbc24058738ed220bac38c8f925e161be030810a915b546407244a989524a74a8c8a0d0099081e4568206ae2b1d9c34c80c10b5607f44cdc89f1146247c4cd9714aaaf1634aab586d88aa03ec19493e4b0d7144ca83d5070a6d613631c984ca6ff1a449bf58698c321a0ac33c0df0ac16196251864524ae01fc283586381be054ac30c95125995b6634e85b72db25202c2fc33301ee4f924c1c3291305617642f9348b0b716dc36258598b8e1e12c2bc64b0d89615625596bab0a710c495258518146054ac27c6590d75613634586bab0971a2cb06c6392c1960b60d0982cb0931ed44948574b08f11541949378aeab5d5440453bda77a2622c22c73d20515de62e29778a9eb180ca7a584390224d6ac20c1e7083e4c4293ec5f324fa4c6ac1fc455041160f647497770f2d4ece0ee819b0c824ecac1dc69701820ccc0fe9839a7de1202c1bc473108d204639e863d123620443039348b06b0774988583383ba115410358318c661f74c185509818254242f8583183ba05e421892b4a367113c8d9582f910224dac16c4bb2b0560ae1f497c0b05308e4145545590065152aa9c2db2aa5609e38584aeb04b06a41f181d4b04701ac0e75821835202641f191e2b03f1fac3f286eab027079c227841f3026180c4c85813889e079c20f91b31322604c47c4c41898616ec32495c70a0a1c3c6208840ab1f18ccac753e38b464f8ac0ec76b1db14ffe17582e90ec24ffac05d223301612ca8fbd1f71015606e3ae8528b033164c8e75817864e04bac0ac34d183d604e48d94f4b0231cf4823580f893201acc0643b7876e18aa939c64324e5603632484c30b76141a9bbc19b26ed495e24a9256b0130d34c04580b8e160baabeac7d72fa95c4e2d5832b2e2560261ed839eac270a5c177468f8d1e1cf4b09892f23ba181c4bf9348b00f0f6c91458058c865464bd655c78b76130c32495c72e31310638587010a0921b639e8c4090cb21b44325529924a5fa2408c91b12262044a9484e0b0070f6c80c580191f211fabffc73d0f6d5ff68209785207d5fee2d580c32ff31dac29d52bba41604ba48ad039257640fa1a3c347122a224abfbc5bf0f095fd604b97f38e021d0abd0c3db04720cdcbd056b588365ad420c5377864e4ddabf8c7e90eee2102bf7c7ff0c8223d447c88db123622441d6945b06ea06f2bf6c5bd23895fae39e85a30f695fa62c880fb2e395f9e2c880fb041a53fcb8e558b812e1432a4bc7b1292e25a4303958a8c0b144c491890b0c0a4ceabf2c6d70dd21fca474c6cf11d15f8e8a5837721013e667cc9079225a0dc47d1538788064e1abf0c6d50dce1fcabefc25709921cb42c457838d9e5e0ab84c6dd0dce2014b8457dd8dae1b7c3a157db8daa1b743a157d9ac4a1d0abebc28124820a2abeac7d518cd41fe36e84950dc6125c83f57d3834e095abe8c6d70dbe089c112874305054eae31993aaaf9f117464a57cd83520f52be5c05702155f261ea83cd10020d92aa0c04b2a815f1e04b8288af8b0ba48fc8148af87011cbad57c184720e8a617cc2f07395efe051810aaf7b05841b257bb900620048d557b98dae1b943bf57b7aa56021414557b5ac5a5ece91196baaf631efc3f986cf10095ebea37957d2d755eb632192732906304abd5c4fb253a12ca8aed15d21fe1eac8ac57a9a3ca18aabd3c7a122a95e9605982a4af47131c2ca57a180fa093c140453d844a08a417445398a72195429e579f9962116464a54758fda51d2bced0f306da43b2bcdc6150c2e0f4abccc28b05021c9c8da5797890e4052bcac40b05d55e4e39e8ce2af1308e4afd4825af121c2c34188250ef551be27c946eaeab5d544c3579182c20e241b1578f82c2105a9bfc63326fd5e3687d915b0f4e454abc5c5790d055e2638587510ef55e1e3a9877aaf0b1c043a197838db21deabc0c75305495dfe30a861707a15df626380850a155dee0cd9392aef316fc29457778da21b843f9577581ee15c2bb9d7612d0955de3e088270da255dabb8c6d10dc21fc2bb6d76d05d55dbe87d91570f4a456ab9bc2832e6e0a2abb6c6d1267d5daebb09752aed3066cad057678c221a0abb2c7c32e755d8e384870b0bf15d8636986e10ef55d7e1958ff4ac6f144c07c9636aebb163c38e532983425cac9949416aeb71c341235553814e039a07fc0ff2aa55d6614b8418aeaf116c6585755912a) (ReplayFast.packedGroup 6 0x1d84c16573584565cd2c91c08323c5648628e8584b23f1de4420591d8fba50cab99c6872e65646e2b085630bde5482c8cc6870bc961a628e98690b114e6e358939a895b12b42f94ad781f62b5ac8bd5b1187d6456b36931902d2596ac3ec6390e7a63dc2d6894d30fa4d3ac89c51f05414d0603a9340a97b14742da99070ac61e1ca5e552f81ea1e44a9799118c1215d2977c0b725dd643e07a96ccb21b1da4c85c3310f6d64263ea8806ab63079cad859078a3a16d4ab648cb80ea04c218ec209063a232c45558f98cb21ae2a9cc0f72a7101c64559209124e252403855b181ea56c2c47c7dd311d059e1ac8166b11f4f048ee897f10115746ae886b8993710ac64d582d8e7a491aabcc68d2af25a9aa94c59b196d24561f4988e80df24540379695109501be48a884b0c9663e4423869f0d8a16fc03799072a521cf489e863d0d5a333c63d8cc90ba660b2c83c915320b212cc7fc64b2dd55886b5592b100d605a4b1053438c3a069c9a1552980de330c48a864731fe211c351806f10961e142c585bf2a523322c81c4c90c55640621c8222b1ff211c03786a3109647cc65d51dfa3be4672c7ec6272de65be60248506aa7f54f435c551f8c2a54fa99ac42b18214b0e3e58b68922b24540378b2ca51762244254915922a4cd4037884b0b8a1e149458ccf27ee3132945c84b122a17143c288470d4a47cc99a806f1976333c9618c7b0e7a548c9458858a5874cd403781dd108e212c48a85c50f0a1a949618ccf0d26208499786170c2a19041a683db2df20f441e9844904a250844538a4d23ba547c94f52c380de4cd4423884b122a17143c28ccf310e30440b98693193a10ac96145e982e617a2c7dc0b703ed4fde0cd93f6aa3f05cca8f4c6f88b631bac70c0b731c1621e3bc80df31612a7e005801d031524560378b2d00de330c99a884b153e01bc423869f23e632ec667849b0b461cf448a892d0b7e332254fc06f198663e44258643266a211c34f91f3153e621c3f696bb23821c2c995588780de1e142df8cc900de1e1499a858b0e7a3134320819b310d2a7e3c285bf0c86211c34f806f199263ec64e8a9f18f563ee037884703361cf432087850b1663ec626988782e24f740df806b310d63ee3c298dd0fda0f6c0c496bb28de406ac7cc84b108e1a7c8f9806f197563468c880eab15305a491a58878d2e0774446888f2412226c10281f901de02dcc5458478856621aa71c6a50b86025c98c84a30fc6142439f94e32b55602698d85f90c8a488abaac68702ea1f74ba156898a3a323aa7cc5ad0b4e32d28e5d7dd2395534e3859230a66b01bc5cc4a13856a3f8a4f4c3e314260a040b088f1808e064a42bc06b09d1078e37c823080df215c39e806f03ba18f422a832927e501be42b884700de078c5df869f2d2a192cb7586c50b7e2e0c5d687ff269225f449197e91769197606f8148891f5c140a441e383c6215a200c049080101ce127806880df01bc42b884715e618f45ba873d00e62efc34f848f175a17143c28bbb31aa1f74baa448fac2a168c5dd864331cd01ce39e863d0b5a63dca7c894d1776581c3518169269d01be579807310ae115439e806f065e11fc47c891b2c0e2164404816917061f2cc04406f90ae211c039873d13d211541b483ef10522d8419b933517065a2445488f900de11ec478844480e72bcc0cd8073171d0796819827b1ff1078e2d698d12b9d01ce0f3984680df068435694d300de01cca10865d03ca078cc57848f10a94cd61ed9334b1ef16b435f58f58c26160a99cc28926720a02475c89711d555ee3ff919f2af64d22a0cc73d283163ce2f99483263563c635a884ab1cf2044c7358ef8d4a037c3bc9880b09312ec2cb9848b1cf23e4c67529fa9be46c44204857908e215c425869f0c9647ccb7598ef253e3154c298c82a53f211c42b884b0c961a7c8f980932dd663bc94f882103ba1abc1f4988f2e02075c30e81a714b2295c64192430042622c3419191063e639a94fc20308d663c41f4929f190563c66508c55255a320ac77c84b108e1a7c8f98ba2ae0305f4b8058eda33e63ae90488f5319d63061f498c0b1d305240a985bd0229639e0578148b1cb19340c284a8b1c708ac11383d6b1c305240a980ef0b1615c2c6fc8f711364f1ac18d2e91285215e42388570d3e47cc5998857108e1a7c8f99831108e190442b869f23e611545d181dd0bfa05a40b998dd19c560c63208c55174605c4c18843103ba4f74671888f0f0a226c2e281fb0d2e336ac6ec7ed24e52bae3e5927290af215c5758b42b1b70f6c10058d983ba05c42fe53798d2e07ea575c857033611541948aeb26f1635e3f1954495d707745df485795d6215c22a98cf11ea23f4c6c98d7260a03bc07d8943238e2bb2c6cc63911fa4c1435d86891669635e904820903ba2bcab60d6c120255bd612796f4b1ab2dd40ba8bbab1a708ac1148412b0eb2534b9558638b86618aa3ac43330e94e7e3f6939e96631a8ca3a4aeb95d62cc40cd8b9f310b0774c2348578336634442b8659308d2baec428aeb128663464aa88ff319f11549785885b10a2e8ac66c423258d632e2199886b067066cc1958c9829205a405b96a6b18f01ac0b481ceb18b246ca1958c3991e490ac60c239312562febb59046b17b02dc0ff58bba8ae0082c5cc70b0e124c1ac5bc7d72865))) (q (ReplayFast.packedGroup 6 0x5e5e05395d8ab4b4a74c7952898d364a74bd64fd381b203840104f3f891a569227ed01309fa3fd415582c505863cfa27ec4fd1f7a0b2c15882c91e7f40747f095fd1d9913f627e8ecd056e0b3c7f0901d2d3a3cfc944979689fb010c12c833b1fa655d427e8f3f06163f8299ac42326694a2618a82591fa51b2e36786d10f291b1e36386cb251208dabb1d7630bf24c6c2ac86452a395b0e2ed85dd0cee19e4b6159b7a0263dbc1bd9020abdf1c1425a549189f212ba467c2a70efd22fe83b902307e20ff47f1434b917e4854467834aa2771e1427c8c1292030b2c480507787e20fdc7f24fa1a92211ba7cdcf9b200657bc7a34f9b9f360c1c18c8fd09f373cf41808f389f13038c05282129eff3dfc89d8f9b06f20dac7d04f7f9efe3e24847837520e13e261b6837b20ed3dfe7bf8f8306de3e227cdd13b1f360dcc7d7513b86fa0ddc1b8913a980f047476549d193a2301c16782b91dbd00ce37e837d006608d29aec63f26b966d632692570042020c28359b38092157ab65c1a503ae5b2c09e81e9042561ae34b92732d7605a424c986b03ed5b5e2df96d6b353069c0808212a973025432686a1094659b42e198e50a0e05fc92b80d7297163a60e797ab0f09630615a9258b0c70ed41af57e78036003407356c78722463a3f9c7030fe5596629185889beb004400b810e98a7001400881932dc12e9e0af81f29397272c04a864d09aa5bac8f081cf03462e9c06d98c103252e9e04a8339139613548f081a7034666040e7864d2dd66304c74800703252a8634386890d1a2e9a535c7df2cb127c635a88449397025419c89cb13bb089411383eb0501272ec2c809528ae0ce4c31864d335237d4b63858b15420fac8f081cf3302065c0b488450926006c351848b260e1124629883b03b607cc20682ef016e272caf38a5f14d65f9c4f849cb9396276cbf389dcb3530254a2b99a92e0a069c1f59370b3630bac42091c1103e0a92c25c7d70ffe612acd7c68d2d4e226c4a586bc939f077431c868d139d66a6cd480950672054c2e38844b35b1f5cc2559ab8c725282442c6391109351e0ee8d46b353025419c81530b7a05242ec86a331ca0fac8f081cf3302122c31181a703520454aea80af14b611c2cd3c5a901866696ab099a3955204ba957d2af24e566863ff8c34a54f18e439e86b7254e201accfc1d703a6015c01d95d4b33b177c2ec8192b33710b4b2459998dce00341b281932aba0f42b93c647030a5c9accbc7c306c1665606e8152b3270144012811900ed664605682a4b31f4ea4939508b800e043a772d08b1dc96636301860909d112a632284a8a267117c6a8834d08260f341cd839d04a2093c9d487ef0fce0a6c3754d5188be3542151c75b05454206899914b06d64202cc5cdab1b5a1a0a575c16915d566262c085850996042acc3c02d03ea03229afc09f0199422e845935f057a0afc790535fa1163c3c164935ea1170b2c16682c11e113b968458ee51dc20b3c9af4ee5858a3b92845d0691dda0b0c84559859f9a3d942f18fc2ab234a44ac859838eb60a7acc0c1a523c154e649192092a71558634485a90d794fae35586892ac1164e289859301f215cc9dfd3eb277d65fe0af818ab2fb0694a489972ad9b16c4b66597b81325c62465c5af119565e6239806ea5e311449785977889a4e3acbac00307d95b5e08296d70cd619bc2c18627042556061f09370915f144c2c980f70d2e03040ee8205115e229c455891910fa5602cb9c1a5043165c626e849cb2df102c3cd596d87860802cb5c2dd2eb565a636d8256b2cf045c55e85b119713e067d18fa706f23e02cb2c17908723b029dad3b503d25b2acb1c75324dd58f631c963cb2c305cc2fe595f8faa50c2caec1d704c6122a047c1a907c24784047898cb2b71a3435d58f981d24d4a493c20b0412180cc7c4071915601c449385ff0ae951f634586bca5d31674a3e894925d1649e26a83ecae3b1644b8e5199ae3e4662b11c62f2c4564660f79926af4b18bcc8c554590025512b6ac6312da95b8632696e0a96f07a4a5b52518eba5e92926c3c30816493492882a4a72f18ec9cb54038c7a500a97ac12125e94d3e31e934e9aa308946a855ed8d2657b23e6c5d90f9953562d894d48fa700743e954f78c8253da32dc5990cb559c60d59670aacb18f4ab252d3b1a64b4a496c591125962cec59855eb2b3147c3af57758e5a4a3a974c0f70b3a4ba435f86590caa17fc10494ff2ee9573e056986e915f03dc4578572a5ef16bcae752e98b3a1af4a3e89489dcb0b1c7724e45a5ee4ba435e4d3f9a7e3912cabc70732ab011c1235953ac5a5f0c4204f51892e124c2b24eb99d7204947a8593d81f664f2ca8d53d0ae1653e2648582b29b166c07d879100e2082aa94c5ad2a51652e3b48832a8fb248c90480f704160824304947cae6718e4b99594181326502ca4d2092b61651e38682390efd6516288851329762ce2ca1c7291009605e07a9816ae7f16f4b9f54538936514aaa9c0432aa5650632688a503a964fe31c93dcb27b115410554a5a94a56c2c9dc239183964e6229847eb26f148405a5935a53e1f9437587eb253d57162ed95c4b26716cc35f5931816e120a55ec5ad0b662af23d8c73d0f6164be2b285610a3a173ac96d17721aa0abc886592b81026092c94c5dd0fed649e1ac96fcb24b) (q (ReplayFast.packedGroup 6 0x400ccf68ffc94275fbc15782b914261d84cf18ff7345309b48095253806a494abf7ca131f6e5fbcd145a2b80a6518ad14cfdd058a3f8ad13c09b3443003c0715a1f828a0cf2b5cc1592d714a160519284b42b23cc4358078ae2f5c5c7678ec905723b62cf1cfb71f920ae47df593bb276284e1658a12b2773fb4158902ab1d700fcacc588fb11e3edc1648fe2b11f0adc1598fbeb0e33fac15b9028b07309b480e57ef84da3f82b8bd7171fda0adc8155717859e0aec7f153b9a6ca4ee4abf82c32b2f0ab47f1557f9d9e0aac76453c7854e1e029dcd3651fba3b2c15b8ff6a6cb0a9c074535d85763f7296fc13f20050d1e0cd86410e7a16c403a834726b9489e5d6834388e60d0c5fc806f15a6299e0ee8a65b1d655fa4aec1dd08aa17f23edd83903ed0d0e1a18451344e32221a1c343166a2eb4cde8cf50fb62b4c5328cf30d3e47cc4ae8cdb0e7a581cc384a6586862cd45d6864112864ee496f8949129a31742198a6511b62244c9d8c89033e1ffc9b497172c0529962189a2918b925760b99a1e8fb72eb4193847f11ee226c1a18b350fb6329ca0f8cef08464d9467999bd19ea23e44489a210c16182448d88f5124619048fb970f0f961cd4939816903724c040fb806b00ea195408c812719b615c4b8c8cec8fb70d0c59a8bad064e4d9467999bd19ea11fc47c88913442067c64484650466317421890228f1b01d42d8873d08fe23e448988910f1366349ae4749833e5fba1a1cbad0f122b4c3a4834319e6250c4aa88ff26b11e263a4834319e6250c4a5889b0d1a29a4532878d0f1231723c6c34319e6250c4a591dd034a66f467a8a6914ca4ee49e0844919de03f435197268f13069497089152dce05a40be81fb0042076ccd44749868633cc0d28a6914ca10c42118c5d194e68a40f697011912685456992e1335215ce48a8020868766f467a8a6914ca1a7c32586c5311e0d0c28dc1a5122a0fa4cf181d703a6172c040817d2b2d0d0ecde8cf50c96623c5698333175a1a7c362858b034a298c5338c5d08624d6447a88f711f223ec44d91dd123625ac9e08cef1022336c2dd8ced0f1a1cdc39d834307c667821a1c099124631740d28a6314ce3224b77816903ee4f1c05f83430a361b344ae876f244d146e3c485730f650d0e3ff87d10686146a2b9c7490ae60464744478d90121ed43db87cb0fa21f6c3c6878924e61b340b4895d03ee02fc3b7588f975a66f467a869f0c961b142c581a514d229948f98cdb0e7a68ac62e8431311e33bcb93881101fa23e4966c449259968aecde8cf50c961a7c3628a6514d20fa4b655a29886e108c67a8233194d689e2268455194e4b445fc5a25a71a5102d11c32723ed68869ab9417343f33bc0b4817131ba31726cac19f1b29269e34681e1085602fc4d386bcab37566c10e58fb82d263ea507c04b141d2cf62298b3c93031a4c0b9844f08462602d0ed4950c5563862d895bb01ea21dc43d92091226663410551cf8976144cc7091ceb4370cec0498148b433005400d810eb42f1e843d58e66a9bf2074a6f59f1864667c2d0ac451064e4d92d09c17327f565de3209976b42301440ce81baa87f50fc41945e98d2617a2a45c9310cc6522ad07c171341e07dc44e889b112223dc0dc812b0901683e0948127278712049e181b8b14325fc4c389891136225447f817103ee62840dc5a0d887e3c52d05c1890951682601c809b340f003c0725a058d2605cc0fc5a038b3252d2cdfc69b0bb26154cdf939b23de1cac8f358198d2e0304c0c54c3a98605a40dc5a018d461a0ac34c6a530d167fe239884ab3fb1b14cfdc69f108d4a2632583e7030e4a240e759f9a71a07facfbc08d03a967d60b4939cb3e7668c35e5817aafe482cc0b52ef83fa4bbc4195683817e5a0acf8c0bf026555fe22a957eb1430494240580191226002c32d9f10cfe19bc2e1966d314252e40af997f01ae61949d459f18cfe19bc2e184a501ba157aa87c6a50ef2543acf7c54d141167b62bd8798b3d75c643cc59bb834a66eacf4c38d2605679e1158227079965c63799970a77f144c9df8570b3cb1c043bd55a38182568c4b159e387d2678604c91e0b3bf58c41748c10a81f503c35d59dd869a117c99b839d33b7096424552dfa5be4b3acecc1190375622e0ee988ab3af029407259cf802600640874bd3b39e2f4aceac22b04521072ce9c1d104f2074ac3cc5dd06c92f5e07c987897a72f4c5eb59d1815e043ace7c7d70fba2ff2888cecb02323a12887d10f22261e74888521da43a03425e9c7d517a5385e16686f91c2d414615d9050b39b5dc4a5744f389e6017426759cb83520694233534383464d0abc5c20f2f1567262d8873d223118362e9941f11461832328d9c90ca245ac3ce916cb39345bc8b987a922e91246082954e817307e49ce80b9092150f63ea946b287a4dfabf1c1eb04253e0607486a52321251e7c089472fc541be1bc906e86df0dbc84059c7a0f20dcc896518f82c2463c22f8364aeb300849219758a4cf00a412692672319671637c82cd2d35670e0d296ceb0b71a74c2d594b8d3210fcca555cd89765732ce0c615333d1c768e8871cae5b0784215972ca95b52b437559bf8b6e6482cdec829306d66ee3259973333e0852cdcc7ff2c79100e40b840310614e1e40b834108524e1a041c1a7010647829d8c1712761) (ReplayFast.packedGroup 6 0x6084b72546d8c9a124c24a80990a0d02561a1801b002a68dc326946d012a272c5b183eb343654ec08a5a3794b21994537868d07de18e42cd86b90e7a12ecbed8949129e25ac49186e30dba1e4c872c6e300360a943c887b50aea0be4872550ba59e542c4a5466594f627b41a18665350268dc4218a70b46f6a041a18665346e69fc53e5a818cca124c53a8c132d7669ee0b487cb20ed68de42199e314e9199633289c9346e528c4f65a3794fa210c1a146658686210c33286930d22279a332c343108629f41a18a6f13da1b9c421864b0ba61abc1f786e303c210b4a1e866502d259bc4138a692e121a740d29a36aa171a64249849711364b240fe950b1065297650f952314b93cee32286a30926003400f9a810be53ce679c8f3b061a3d1ad12ca750faa29f2c52c59b31494fae86690b7057a41621a1da7b27d60d0a9b8c1a526e10d0e1a189eca0ef6894a354343b4f62934d41800d0846006c53d89b5068641dc06080e51d9d0d0e53d907706856a0e52689ed136a67ee4a1895511fe67ead40da7d260d62be0cf98aeb4ff124c006801f18265aecd3ec7ed0315199640b86ab0a261992d3dca4d13da108c52c873d2fb640a2a16c075285d426e350942c8b1b163428984bb2aae426c2b8554b8faa290a84dc319060e0c4c84d54a382e650f2a13cc132c5a5aea9f5d4ef109520c641892c9284d41de249800d092e006c34e85c1108e157c2ae877901c5282e2138a0aa01318bca514e13a04641dc80449d19c262742837d08120de671a38ed54b2b2517ee2cd8a6914fa69dc4f681e1085a4facb2485fb0e3969e644d9300b4ef205c53e52ff83ba4bfc9ee5a759042571635981ed2b89678e34d942cb27764eccf15a7390761deaa0ec637283961decd186b8955310acc3b48cb9552232ad38c791199162d6c5a81f6b4df1a8c98351d583364752d36c0c7017e2b4ad35c7090dd51bc637884dd24a550d68f0864d286969a62d989a6b0e361c476b59098c621cf4c845a67823639ca845c193000a422ad32c91f0a6d698e0b495e0b4bf0f9c9c1c18727056976b0282a10dc20d8ad2ac7ff1109527e140949f051568fe01086dd30bb095c8ff4d4d8676353242fc6a527351836613885f347e5fbc5b096d730ba697432586430c5a3ddcd2a8c0f0ffe30846118b050d561832d2ec843265e3ddcd2e8c10b0bb3ddcb6b8843182261749979a5d984224a4913585d908630447bb96d70c2e5b3c0779a5eafdf68fc42f8c2716c2210cc2e88210d3e1abc6089a5d0c964a6cce186c5067a162c55183272fde36443c8978b184169765518f771b5e2c12c2ec8431eee303c3ff8c1130ba4d32d1fda5d181564e62d59a3e838360040e0485f984e217c5e3884300dd217e6139a5d1546302c5e3884318223ddc3ff83332692217cc9c5a5db4ba309ad30c73d2e49697e610984986521cf43c89848b4bb697442198ff07c630445518327067a3fd29e1c17108624f0ad2ec84318222c14d2e8aa3064e2d8419e9a5f1eed683e2189a0eb4bf1904d2c8ff50c160f6c9fc8c08b4bb210c6088b610d3e62145e391f32dae305c61092d10e7a165c60793352e49696e2868509094a495ad2cc0750e7a16c49a48985130e47d444a8788b4af204449254df8fca537ad2ac84318215fbe07797ef067a5b5c09f8799208562160cd9884b4a719fc2ae5a51800e091ad27c8f925e167ee193941ab3bb20041ad83d0aa171d84a855949b292226220ec41d2ac1474e060956123a607dac7ec3e12ad557d6cae9336a953068407a94a0925312ec2c683290f225fac494933aa7ab0304c0b499183ba10c44c852d98182591a7bbcf77182e4b645b0895f26a603a44218781154630740608ed90ece309a96ccc1725b267ec8f952d9982e30449ea869f2dba2a8c96c8c20a7ab305c551895f183a03a46088b61184e030421b8ecea77f0cf47fb48af81ee0ccc4578609277d4d4ec2c93528ccb1994b24535392be192c2e393d5012a12240eb98fd039d4b6e0b4943c9eef3ddc60b52d986661e6419e879120053dde4af8f7725b247cc0748c1d16c22a8c60880c106660cf476552d99eee67ea826c04125b606327bbcc171086309c5b0904d1eee2c14421895f0f02190496c91f330b219bc9728c23181605cc3ff95f4a5b31d9c4af80e926a62a8a826c95f18393dde5b08b05178e210c4af81dd349e67743c08c1d0ece2a8c2e398592082308c0b994a90faa3ddc29792d920996776d27884312be1e04cee8c1cb49f210c61359dd8ece63e2b66c3d933b94cf631f933c841b066c07a96cd04196936506962aa3ab18fc03a91d497871cf45e15591844e0894141522fa45e5642d25c17300ea5b54c17d82f151563e608b98f8b47f077407a9a3eb493077441a56658bbe599220ed1d30be107660ec841cad8f1f0cb6351a791b6469ad23c2710739691636d880306ca0f42a81c03b2a055b3690596cc91af1f7446b55d18d1a0774ae85a43a25a4c0c7d1460d8976067c3065a41a83e4bf49ab5971805665c2ae6c5972b995f1e19d97c6b47f0cac06092bab47b180c35c5a3b8b86158a0c8c03b032165860ee863532c168e631d93da839b07340e3862ab46f006c00f81f32b895cce0ba9732b46b4bf4b015a3383ba17f2d18c54d28dd49ae022926ab45f05142a680e8b45b191c98357ef9e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d3a8fdc6a33235474e31994528bfb19042fe51938b3e54ba347c6330d1d18163558604a29f0014bdb4c1581f230528a6c27f2e0544be3209350a0cb03e4b89504f8c6664727e7c63731ed370e40098d69b1b0214b7a44a18d36601201bc0370941351e3da90652b7d1c76346871c98fb16a4cd24bdf8d2e2f7c330865f315617c25efc697018214eca84891f0cc6265c4194b1b83ba2ad62d593d494fb030434a889b259217c40fb866302d24aba537c87710fa48244a7892694bb0774b414a5b834a501c07e4a4f807255d243acb1302e62dd23a5c8232a8903463a580a11206242447988bd12c221d414a876f085a0342256c6a10959288e89783a72299288635986830c3a085250fc229000e006c056850e842f4f2c10b4a11a32628443d087a5208d2846800879d1ffd085e10b81eb053927f62b185cf094a15924eac1b12f91274e4e98fdb05f63f3a4e9c30105ea3fba4e0d8890d3a257c6e149bfa06a40dc3cf9030937b1a346a349b988c20414aef49af865a10cc23e499fb2ee267ccfd8ab4935723f498295e8933f2c6c21181e10d1a267c5ef844f30c1267e22684230d1a11ec9c788f70c6e226c63e930102d2502a4acc1930042069c4ce40bd8d2602f40bb81f8909308e41f48280901b03ecc1f45fb8faa4e2a2fbc3e10352191caa34535847247ea04ac6e30dba1e4c04a820314de006c00a81150f2251b21a1c0bf025d0256424809513f24b444fc81ed003600541a1899f13f207b452d88468687203453789f9068614d430b81ed14b64cbca7789590f2217dc5248a3d2dbe28ea2fbc1ed0dce1b5423085fb0fe235342fb904e933f043cac2480d93f207b452d98368d7f304c1cb96ba8a6b27e435997090c860d0c0f68a5b14f90d0e4fc86b3034a212404a864b25a25c2204aca7b13f2025429a83432da628e21a1c095068628e2332d307073217ca1a1c46100360054aef810f06861184aef80ef0bf627c453784970bb65b445508791149d17ee0f692f30c2e4b4423084930dc6007c00d86a724d227821a1c84908c226e43e5834325e6185c3328d8d0bf5199623092d103da35342fbc6e7003e0d8cb2a8a10868726e4424846103da1b9c00f801b002a17dc2fd8a1110420d0a2fdc6a70c8a27822fbc66513721f2c424863914de124c006801f003600542fd86bf0d4e191498c85f7260e05a4342899f0d72252c4a68919123622444d5921313a6288c50f8513018220348e949ab8c72580c4d5499f8b3a163c4d746bf94de166c42486651372003400f801b002a267c4ef86390d7e253444885fb0d6a124c24b85db0faa27544f396032da2178c26a85cd229d267e42485fb0cca26e4967894d1122267c56d95231355267e967894d1122246c2fd86b5001a006c4cf89bd144229c442c87bd0e6a01ac26a8ddd13fa038c05f9a0c937b1f54a918a22933f17ec24b85db2da22974006801b01ca1734a0246659372212431c86b514de003424b85db003e006c4cf859d284a26fc3ea95bf1382252cb688919137a03940c689b7303203042f18664a84b16743e584930d4e191498c89c10bee26dc4de868b02d2144cbae80c123a6252c4159600937321244dc86a70c8a2784322846103da124c371801f00364b44aef9a1924d33634a1285f326c64e041509269313950961c88397313a58126c6c4930dc6006c2fb930726c64e04150838931392786249800d003e062cbf085f69373212453789e1137129a60b8974293c34b445348a2126d22782534d2d10c721a1c52898a513a926e64248493092a29a497986171372267c2e1948c937318e4537859d13721afa534c63914de26f4bae89b9929a246c31c92d1286626e2528c173293914d64fc85351093025451c45358d6a14d442486a78d4669d229ac53534ea509229ac6b510921a9c3428a6f092e176cb68863914ea29a44f685130b1e5d744a4894b129a248c48c91dd123622449e08a1b046628ac3ff9523101e27243268d8d14b214d43ce95568d4f18e435a86b314de294453a8a692eba252c4a691dd11221a9c4f693c1143608ccb848a2b034a548c4e44a7d94ea29f44f6947f1391294624b85db2da25092527c639149e2944a9f5213a8b6484cb014a4f94de2944b2e85750976293aae1c3eb2a8d542e07c8f46a8db03ec7a34a5b8d5e125c2ed869f14b550c60ee8208a83b284c80052a381863cc21a1c41706860d8a872c19b03ba570a761c1ed2b0919962e68ec28bf7006c00a8343821e4e9a04ac9ed14de0d0c3328639001a007c0f0868d0b361ae44a5894d1136477444880950bf627249d192a3085643940c68a752a4617a43e58a1b140a28ac1ec97c0a1cb19943468a6f07de18e42cd86b9129202542fd894f12d6248c37186dd1e765f6c3c98a5909761cf487252a393921a34249909b03f629d40b486a30bf21fb450d509b8d1a4a8a2fdca6f0cca025434686390b361ae44a481e1139229f4d3b85fb286210b4a8586a13449025653786650d1a18e42cd86b91292252c964809514fa17eca35909b3449025604a8a6f0686199434686390b361ae44a689130d6a26d44d38a0528da5f6c2e78a590e7a50748b5806b084e377450d546d868629bc1f786650d1a18e42cd86b9012a26d44d38a051296226c0f086b5003e51b42e686a50ef23d4405b95e703fa05a42138a1b07ce) (q (ReplayFast.packedGroup 6 0x23ac45a86eb05e60fbc477870908820e8423a924d1ab11bc617f8d44848b3444122802d16b203246c5831f016e1bc249fc007054923ae396879b001e5c0a378c2a70eb208a41b485dd0bb638746e48de705e61cb4ad386eb2b5238ec683870b1c8e22dc71989090de2099c68642458192362c6888e1d1bce05661ed893e805b03246c58159070e0e5412d82451c36391c6b88de71a2200b411487591aea38ec2ed85d90bbe02b4a6296a904860fbc0108375009e015c4688d0d121221a409286f100ee5d24719424582b203246c582290eb235d412288eb1aee0eeca6282dd1a8523ae161839504521d6418f85db0bb2177c30c860f03ea23ac6b2823916ba0a8417f85e3001e3574aa0888b065609cca9a8a889acb0bfc6b248eb84725312122c2c302b2096c0648d8b072a0e1c1b48def1ad6378c0fa8245298a5aa416e83ef1bda0dd441588ea848b07d4161824507de00b46f78de31a960dd4924887311a1091611c89a482b338746cb8e1f0192362c18f82c308ea056411487590bba176c12286eb0e5a0bf46f24d978192362c11487591aea389c6cb82dd3009365e3ac82290bba176ca6289a51aa6102c17f839f1bca1c44bf04d758bba176c39087070dd5350e3d58d789a230bfc6ab43bb85fe350a1a5ce2f1ae6493c6ac422183ea11020acc48b182103260ac83bb04565edc146831f016e17742ed80c905d2091417783870e9a1bac3968de533da0c2c6a940c9855a0564064822107765edc2ec834b1c3a371c0fa838f16ba67b41008d532a82222c08d85c315110d2e1c399ed1c5508866b483871add03261dd81592f6e0ab4050828d016e0da42ec822d005e0d2c6b7838b1aea35f437e8237116e21cc11080c8869734441a54d75863e0ccc26a99de9a2308b4146831f016e176426a832933bd341ec3f82370dfa39a21a5c2ad005e02841b48e1d03ea67b46a9811b2492385c4378e29242a61fc1a5422185ee0564bdb82f505f2341c0fa82211add341e7178de732da355a5acc02f005a35a2363c5d90c32183c68343bb82b25edc1dd8b590d8d341ea699827007e14325accd750456569c3d78d768d8f35d43d68d7887770eec36381f51c6e1eb471f46c78cd202dc33b83bb0ac60a3418f82ef055a2d6c3638e370a6238fa363c2ad016e19a4146831f07760bbc33b856316b605641b485d90d8e2d641c395411a0e5f2472c4d078a5e551a5acc02d055a02845ac81290a62661c6eb886f242a08ba5acc5d91cb2396c6e88e170a66049472885011a211b1e1b482ad016e19a4146831f07760bbc33b856316b6056433c86c716b20e2c4208c271a0e396c4158e629a0f00b415680a1025214c4cc38dd710de4854c3f4b599c5214c47114855878651da363c5d916ba0e1c1c7954104010eee6d5815904565edcad383bb03ea1ebc71d43bb814200b409482ad019221bc90a87af069708acad38369069608bc6e9434b870e389a0acc1591b2d080671685e31c4105660ac83f70cf619e4146833f083608046b342219ad60bec17c8d7b31b6350a100c2ad051a0c7c05b81f516b208e417441599ae20bec363834b07fa38bc0ac8201005e0ab41b48db92d420be445b8d9910d221cc15680a1044217641dd98db04ce51dc6838005009e049442a8077019a1234268852b09623572ad4c5dd0bb656a2715c2f91a911b1e17a8d8684031b1c10082270bba176c17d825b1c561cb4120825f0dd6389c3a698058f5638a2100c6c706960ff46e38dcd07760bec17c8ddb040235221a5c34b0d8f0bd46f3434b855a02841b498050d8e35bc6e3802d02b20d2a363d805055a02841b48d71005a05641a582f91a92636c17d8dda86971b1c1a58294b00b096c70e57e18e5a1baabe4cd8b04be0bd46f257b785f636e2bb3c2fb1b155d762ec85df03195d4e30e860f03ad5d462ec86190c1e142c286854d2a8123c62ec85df11e15d26268888aae8700fca6942ed828e050c17655a78e42569ab89c6690c1e0514362419183920642b81c3db04ad569e2ee85db0e02569a7d0c4871f415bd641d9752adcb19dc2ec86692aa212c2b5cc0390bb6177c051989aa6bb183cbb3505d85563c82776ceed26ba3bcc15c8f089ddb3c3c85c82b722113b7e76f82bf058e0ab482e4edf9dbe3bb41548f009dbf0abc1608edeacab0afc1638dd6ac0b0a9c19e5601848a0e72aedd93917f956169138cc2aa8f14c47295545aa5e1602a9fc0150036042a66bccd70b56169c5654cd7958e16cc66b552f8d6218642bf8682a10319dc2c0436f86de671c840506f8022005c085436f86de41ba93dc795251e49eaa84c71f24cd37f62078dfca93b00940938076a91b05840c64ebf9d7e3c2a56bc0f515ad0d0e1988342a8ff0ca419589ac893f137424f4447888e08da70bc02f1c2d474e2d191d2982b0cac60a4a518c5e2942a36c6412c05514e31a9a12a8531be4c605425857e5a6a804c689201100de37f8036a4770b7491d437586ea5ae2a05c13933dd17a631a85e892030ddc48052538df6494a3f9c7bf0fe5370e4118dc29b1b06cc6c6507fa0fe025293bd2770129501e059981aa7ab50a404a538b8d4a64d24f4c9e9031d4a7e352929ea68318f49a05351833e5d429a7c3352e9148aecf3922aa6730f6c99c52afadd6624a0dfc63f037d310634f8c40a4d31234aed52138b5a) (ReplayFast.packedGroup 6 0x2d66056810e95432a847468f45023e3ff2550caa1024604ac73e4aa19d0a048479e48679ffa3a340928ed48ddb00fcb72453188aa2fda297c26f0a961bb2066c62b1cbe14bc315813f026e04ec29880cd00925b94286975d04f6075a066c5d9027e04ec06686ed911609c428640cd8cd204dc09f86770ac65a746c5852b022e03341328b59014236c46c082b31bde1b1e37a918c819b04ec6848b590cd204dc09f86770ac65a746c580a10a56045c55086c72dca13446c38053027e045c6d5886701991b1e5ac969d1b160284295800b2b4e361c0298dab10ce36c426f80cd819a2194a4e45318a5e18ac09f813702762d6c00586ed1b5614c46d9969d0d8e362c13295a71543361c1868db88ddb18ac29785d92a821bb4433cd8105660b346c5969d1b651bb609b813f02762d6c0248023022e1bb443780d31ace07d46cf46ed954204dc09f813b16b6008c2ec8117242a219c68486ed095e1b4419b926e8ddb1764aa0850d04ca361c3768d8096b71764b7996e49543045c09d813f026e2a82376c05300ee463426886ed095d2a866c585d92a82126433486c51a2a0bc460d8c1916b62a8431786bb1b3e252c0fa94729a2b02842ec94d3304e1b1c005802309a20994ad380cd10de219c6c3830d1a2a014c03b452f827e18ac2978daa9cc71b3cb56452f8c56397c09b813f0cee19a42af813b0a0e34246d384db0a5e336a72fc1371a393976352856286af0d5c3e44e5b8d3e5b7272cc6a1289d059e92191e502cd3956352855e9ca71984331943f0a75394621681e12e29389671295829c933fe481b82fb060e3f94cc88f429c5f12248094e2b928e5ef41b74e278c8659e2711c3df2025388645f90068cb7196cad04e1f800a540270dc0df0ac5385e0f08764879f0f3ca354defac7603326f6c25107a9378e0ca909a9ba305e40b88b2a9b9b001ca664dc781260a1414581c7245d36feb9d97b29b2f66a4a264d7ba5220f5a6bcc7d70e7a45626bbc6390fae6134a194d75a5662dfa0bac175172935ce0ba87dd1f4d35ae3c8913e9acb36544a6498b8e0a1c0c98349458d1a262a465c8cb1289358622d99389abb06a4ac049458d1a25126acc63b08964e3a6a9c59734c126ae34689ab25f1352e0b88f709a93190c93e4a898c8e49f2438c69903c267e4a3546ff80c259ca378c473088d17f60b885fc8bb769e447b4475b1661e02223c3ed20250d2e47188f4860b177cc3c42218b6e1474a78944e84035b24607415987ba0752064c61b0c3a3972016c201005a03246c582290bba176c30c861b088e1d4c0ac8221060a493437f873334d60e8a182c5dd0bb25bd41d04221888e0da41008b5910e22a2411788b710e622d447780c91b160c141a58d731c5e47e41f786f1337a0882182c44706d208045ac8871151208bc45a88ef005a03246c58303060a35ec7218d6103ea11d46a54d4387de1102688c5dd0bb23442689c3a3107636d237fc5dd0bbe102c1da8366877717742ec87f082b3111c38085dd0bb234440648d8b0bba111c0ac872706d208045ac8871151208bc45a88ef005a17642ef83a307420f6c26a836707de102c42388290de20eec23a84428de338bc9368d72888f0da41008b5910e22a2411788b710e600b418f80b705e61bc422380b70cd219dc2ec87a10f5a35ec7218e5f03ea35245ad80d30aca04942808d14888f0c7c05b82f316b2176471f8d791cd607d43d38e5b088e14046a18d130a56049406944478bb22d742ee8e5311d61bfc38187f110520ca422346f1805a1bc47324d4b88820fbc8fc4d498bb214ac2998e551a871c14a484a89840200b46ed8a890f4a374a683c4fb29652a261008d07005a2a22683c201005a376c0648d8b02b21c9c1808dbe90e30afc10080c91b165954153802d1bb6658c4384201840200b46838d431cce1eac7354d439a0e0804016831f0f42436a683c239040200b40648d8b0c32186c122873304b6341a688c83b0fe1341e70e82c31ade07d45b048eb9af239b42f18e528de300b4d0b4201816e0804378802d1a0e23ac13a8e289a0f00b41008d07058602dc33482010cee1bc42b2802d1a2207d46bd87a11af1344611c8b5a9a0f38fc3d08e42840303246c5923b048a1c9c016883b04020eee6f383011c8508060648d8b048a1c9c16e8753045217742ed85d9058609d4ad5888b040235ac93783ba840317640fa820116b92a266ed87a11bad23ae29987a11ca921c61838d4882b308a42ee85db02b11bc633b85d90cd2550444584f90ac5091611485dd0bb61d4c38686ea82b31d4c9ef402d9ace367c0648d8b045200b40ac94c52d520c7c05b82f3048a0fbc1538b5903ea1bc417e802d0192362c18f94c5016e5aa417982a707de0da44388829088a23b490a96a11b9a102c41d83a090e360dc43886cf005a03246c594c52d520a9c1f783690bba176422088ed242a5a846e6840b0fe20e82438c0c91b1608a418f94c5005a02dc17995a7015a56a48f683a10af665bc72487af1c951bc61b48dbf045e22d44778441337a1112122c72d31b656a41d14159848a07d437882c3005a2d640648d8b0eb208a418f80b706d217742ed8a89249221bc438921511de5a846e38dbf0e5a056447586eb05e60fbc3848441074211d49268dcc95131d64114831f06d217742ed8d531a92352c117872d02b2))) (q (ReplayFast.packedGroup 6 0x33b61b998891086190cc2c928909420cec00196eb2b86024ca7881a722ad0f3e506951686e70dccc44985919da38943b38dc719b61cf41b987d731120da432196eb293a329c1e78bac9c4b33b41b987d730b2210cc44869b06d21284c3c87850b7e0cec1ef915d307a5dba6e3c7690ece3072676d8591086622434d836909420dccc3c87850b7e190c19d8dc719da3894ae18093034e0a2c8abc28932d236fa712cb3516661d9c39e915699db1f5c1b4864122ba5ddc47487932ede1d9c6768c8919b61aac3ff819f0e7a12ec7124dc786e60da43c285bf0b16622434d864330b20fac6e387690ece33b46448cdb166a3074355873d09762044a4e98af132a329c32993889b8f616442198890d360da425098791b8e60446414dc787d60dccc2c98890f0a16fc6e38b3516665b7c59c4dc787d60dcc3eb836928b625fc964882f30e610a421e8b8f293a2d82250c69b0c8655f44c58d1486e7210c1b98cb306d2371c2505379a80e1a0a250c84331124de434d985930f20ceca4e860d2c7e1284772563fa6463b92a4ec33b108662249bc869b30b261e43c285bf0c86176435795fb05d6036c2508143280e37f4bd7818b09160a14008815d07be59ca9bcc7850b7e1a6c32198590bb21abc9118a0d1b7e304c95ed6bb0dc21f04a4e4dc78d366164321884331121e142df837319660da4c3f92770bb21abcae1981906764af4314818503e25ebc6e392231b7e5ed4d1686d30db61f0c14b91e8a57b570c1f59819034606144ac437387de210c34d92bd06e62f0295ed88910866164321869b0f0a162c9bc8bc086e747cc4218ce923e6190c3c2884324ee62242c585bf19660da4c3f863d0e7a33f467a8b450d2e5b2c60183730f9620244be898511b647d4b1f93ed192e473e03598fc86e7144c25d83690f0a162cc4488430c8647cc93993071a2a126491186d3257a1384bde876b121e2444613892312320ce499d91cf0f4207241b9587f8dae5f9468a56cb94b61214b65537999d205c421381e1102222749bc8cf4b0f3190cbb998b91a2961865c18c83191a32244968c90adbf1e44b6f584d8c9606940e8559b8d3a4e6a6e8c0630c321a0ca9799d0806f566c01b4ae9845608947bf41759ba205d4574583f991e1474bf0540f8c76503aba4d7c9221a0aa486a4f7d9efa0dec83655a58c8e0724ad257318bb25464c6853eba7d65d241589730ae935d2484358278f7e2012c0dc64731f960661f59548b00b0f9440a57e1800a003c07557c985620af41bb8f8aaf6f184c30a8732af67434c1838f4caf3b490c20d575d9042106aba4d3eb0556419ab98d0cd05524412868d0d12de75bccb81c2b1057a3f72b79cfb905563eda868cfbf21773f8c1548ff6a0bb125424b8581012930361aa992696bf3034213842516bd3036606843917153e3e41099829e0b029cb794f0189325cc277bc64131b1390699197629c0b002c00e818d2e6937ce00c8e409be35d5c6004d31a17634c479282ad21a934c616182ab1e0934aebce8f8e9a4f349c7028d2b056e37c2693cd311be60b0c6934d31855a0aac6984eed9dda3bdc78082ad20b93c0677b90d105863c0277bc2c5058e0abc77b56f5802e002407556f3807203aab72c5d934010d76374880100420d743e456c9801600740c952fb82f24f048eb99008397072ccce92faad5b00440028192ad43679c248809501f959563239582ac8b168c24d85389f13284c7f68f8920013fb65098fec9f130aa47e44ee18072293c7c44edf9dbe3b82afac29d279656a60588212934f16bc4d355838d465114d269a6e8bf31a8c2fc5581853e0a743689a50a0d36934983505182ca07ca779c74d23913b868348ee1059a4142770cee1056a3bca931c00902ca498aab8c0170012038a254c6a30951221e0038886aa8f0b1c70055358e2256b2a80c1710c8262d2a78c003051553ae18f812b023e3ae2823d0472076136482054c78d9e531aa66c793142152766e6997f2c89526e19a848aa923074c0d196e29ecf3da41848f66a91f16cccd19196a8e71e7476b544da5ae06a4afa4f39a89a0c6479c544d9fde3f6c1858f46a87f07b420c541f8f321b2cae354138f22164a630c01718c148fe36d923ea7bf104ca4d84189fbf404c7de83771edd3886ab890129c2720844bcc6a5323d22fe33f81ef12f215921f9ce13117e38841f98fde8807078420153c985e60ba4384875334e54ef604381cea6a3069cc9152f98b861de42b0526d8ef21a94c97524f8fae105622b93868697112c20a834b272949263bc944ea11737d48454e538b561d9c7295215800a000c19d823f293d47e633f866f01ba16e4082855f007e052a8ccc33b293d463628e9412a2b31264bd249a387d6268c0e750ff8bc619840fc420590ee21f4904894f347a081285cd8c723a541a676f906921720acc78750ed8182228449094eb0be1436e193845127914186448935102d251b2482c73d0b621ed23b7c6f716b624143b74e6d834a5b3cb688521021e015ca9d4e6ba77a203a734c79f0f4e4002733c18f291a0e72637c2a12b6a0a7c0f8868297bb46645ee845708ba2f9a5eecc6f17b939968c8928c86e743fc830837321d9397e1f499f69bdf1a64a474d15ad764c9c9394c1bac062244d274c19a83e226c47b937289c718fc489889109c52d6e37b80310939) (q (ReplayFast.packedGroup 6 0x2ffc0f0819b12be33e43c895cd19c529d63b09788947f29044af8adb13560f645dd8b3f0a02338c2d8873d147e29ce231949a948314ac4ba8d00947f2cfc6718cf923aa2ffa4e7cbfd19c2475467b49ab831e14ac4ba8c67139e210c4d549cf967659a45db49ab831e1fd426a99b6933f116c5ff4975813a2eea4b9c63922b9215eadb99328ec716cc72246cd830605f4a99409d813a63c2300c68d2bd115ce05f832d3131027667789cf013a1a343b181a50c022b6c53a8a730b6669a431c89431846252c4a6889b1236244c42b83e108c64b9404796410432338cccf873d0c2a1b341ea8c6700c215ca42bc943129a244c48d894b113618e434683ef0d6a583c26a99e119c61cf495386cd0f96319c11c8c2f108a20744bc4601834a1a3430086392c1e215c35c894d12361354cf08951a68e338a42bc58b0b36215c67c460187c2118c300954f027e122a42bd2e10a3a0414647907f0426160cc9081e923f21cac3ca86e500411d8e6778bff128625249048e490cba250c4a5889b1292248c5ff868d0d6a357467185ad108a357467181e10ec6308c21581fb101f05a4c0c4763b1de52f467c46cd9bd2203c0b4860710ae073a32ecbff192260c4a98460187c2118c97296a10cce19fc9de80dd336514660928ff4868b01ac32e429383c22aa204ec9cf013a2cfc967895511fe4dcc667409d813a273c67786b5167e4b3c4a492092b3a2ffca65884508c64b3c4a6891312360fbc1498c2308560a3c10b8fe285270a4c34092e4852729d4352846307b2679c0d8877910821f2cc43978915b602dc07085b30656523c9a080ef19c60a466c6897282d7205c681409d939e07843468cef161a267c300836912a24b3c0cf89491296253446d88e32592246c4488d59147e290422b93690ffe21643de946d075a0ec439d8737004e05ac1a2824b013a1f8440b842d106610143b1829128e102760f0868d07de1aa44ba86cd109e1d14149881b013a14641528d89121525460f0868d1656115c211930b135623f44a88adb260a2bf47e78b2f0d792c36a658b3f12a73244967894d08ae254a300c601128a35646234601961a18045954c7988ae5cb24cfc99f18f1532e6338945167d273e5dd89cf195915ce0d292990ae552f607d87f8a93b0cc4cf953fd886212024e7c9cf31e12fce2c48094939f33bc5f989cf243f5b4c5ff49cfa43e273c4f853c9865602fccf949cf8d4a18e44a1938f129225344aa894f15b64824491891b110225ac2d99193065603d4b238cf9139e02dc30594bd2f26203a9c7c3e108be627a90fd6d317fe4d546484bf3977632b490f92d117e54b7647f939897e74b7459f92cf129248245f9983317fd2fce31d8bf30336528403780f515b54d164a5995aa5bb4b744f85311912264fa96ecb3f243e33bc96e92d119594b7696e8caca5df2ffcb288c66a5bb4b3c4a4920908be634c41086a517fe29d4a5390e501de03d467c8adb0a3a16e42c19921191e1864264923f273646c492180dd0ac5487e90f89f0a57b035c9fe5289833e1ffcb974b378a9a0bca597c59b165e4d1459b521fb1e232b46778b3f19222eec9b487cb1c26135427e8c22a41702fc0fb51a7817e10e40fe515db2664b749b051578e7a16b44424603887e40aa300c44b271e4d343018601234e23d276fc1dd08624c424c6c64b31fa263401d966e9c9356c456d4e258b6203d4c878dc7a416529a6dfcd0319c636bc648873d0b6214046768cef195a1d9c5ef843d18ce5b34a6498be8fcf140467796d70b7e2ffc3f396dd19c6168c037873d108640fc6819785243d1f9e34f88470b7e140434f8d030cd65b5c5ff8ced195a4ecc63395e319221f9c67194bb01de529c22e88a912a7135483045018d3a16dc362861323de03bc4af8ce30a3a1cf428096d717fe0774a53806f114e22a4421889b1236340c676895310b232b463392d7192133b60f08d03085a205c34c8ced19de257c34e851d0b6e338c362873d0c2647bc07785012dae2ffca5388a711364b249774501836e2b6c03a85b11d1a40fca828501299533b6681842d2c9239446768adb2dae2ffa676c42d0d3207744c78999241222840fd85f115b601bc0b49531192259bcace8b3e8fcf13446778d030e7a168c3b397fc8f271e4c3f39089059e3baa3f3c2cb059a3c7a3c9cf33212a0b248b8437385e60ba4c5c978685db1e647cd41bfa80e37f209ec3730d3649dc3c285bf3112190cc2c833b00065f441768dbf037e1f9c9398d1500921b3c368898b0f2653c40a1813d19da5b34c5c8dfb131a210c3c0829f1dbe371c1008e4899db0cecb9b47e79b7e1fbcbd59798837f6164321869b31120bb46df833b06e6000c67687850b7e162c42185d90d5e304cb5d81690fce5e64245806b028604f49e487811dca3ddc6e38e25032e1cf458281bf1841389671288d30505371e32185d90d5e1e647cd83c987920f2c9174dbfa4461992176d8590d360cec1b9800319da1e142df98891086190c2ec86af09420f3cbd68dc730b26224321869b06e6000c19d884309420f3cbd6987919da1e142df85d90d5e050c6df8dcd32fe455ca4e82ed280e48dc15251578d36210cc3c8ee5181138969179291100936fe3c298593112190c34d837300060cec42184a1079e5eb467685bf0bb21abc6df4dc7851636fe91192bd1b7d) (ReplayFast.packedGroup 6 0x20cc677460183fa14041d7816b2da633bc30083af271e05aa419cadb018216a4ab089551102591a300c6970b4e1af4611894883fb07f44218d0083fb135430081fd10662304681895115b60ebc0b596d30a0233bc245844932722ffa460cd0306760ebc63e864b0a022304bc180932b865f4c8ff48c18a0233bc3b383af1182192c04995492b86054c0d1873883fb18040fe8bfd1a0625462808cef0ece0cd44a84c23a41245725fecadb02d60ebcb69850119de122c22495db0ece254448a8239139e5e0cb9b978501062fa604c949e939f08e4bc489bd9b3a0baa4a8ccef15b61e04c7c41fd875e05ac422850118fa0cec681884503fa192cb80865d12a1263e0d381d692a333bc3c0876724ee192cbe880932b86069c01088c1124361440a848c18b7e594c3cc915a90671fd467f8c652c6610f48a54601875e05ac1f081a908be3564422864b2cde63f401d89ce83fb060c9de416b995a0ebc2808cef02d62b6c41988430b5603040f086971a0218044a58955113622049ce81fd02d2109c63383e7039e01ac195813290671404677816b15b63944681416b8a0233bc1d78833108605ac68085a70c72041c4a4894d1246246c4608c912c1e101461189cb12a1231e369874291833574aa7849119c603bcb498cf8906705ac1d781a51066192cae148338a0233bc68088331a05021e04383e731191ec60be97048cbb08e4957416b995a05ac56d850119de35845ff416b97fe0ebc0b588430a0233bc680845b0b4e1a5c32e86bd137a18e41f08d5d12962534077871d19c6226c489873d331a37140358c23039e0ce4c644405818e10ac3b5828f064a0b4446088c711c62484ab38c7882d7317c2808cef0d2e0ebc0b58adb018210145f485ab327203d4b23845d10f20814638889b195667d4b37440599de39445fe416b995a0ebc62f850119de2ffc681816b1066340463e8ce30b46116c3b3842d3336263c4cb88e312d610143d8873d05f61eda63ec9cb26a5031606294709067169c216947d23a259221d7c3af17751f9e0029a06875f2cfc2808cef19162b6c2d580c10fce20cc1d78461235206bc3138ec3108631f46768dbf0cd61b049b194050b020b5c94795fd0e4239f67fe90411b8f1eac81f4dbf90660ebc3f38ec308c246a40d78c8b0a0233bc56d80c1108633b4b6e8dbe99db594c3cc85151db531f656d8cef01821e0407492c118f9322e59f83af0a0220cc3f381ed2dae49dc23091a90c4e210c6778ced0cda675407e96531a06322c67c8767011619042898591292e1cd4b274ced875e14044218cef23e6322a3f3c3af10862cfc3f3850119de2ffc56d85ab018203d46e396468fcf0ebc2808ced19de1f9c3cc8ce319f2594c2e38591208533b61d784d10a0233bc645cd030fce322a419c3af10862cfc1d78d030a0233bc34b8cad0ece07844194c8b99f25b7c6714c7d8f0203a4c0e860c906710b440b8ced106633e44c785910f22181262fc1dd03c22fa25fecd6117f90ebe5dd83af167d254e0608c7c875f254c4228c8b08c220840f68417067e14046778d0125a2317c2808cef15b60304967894911b632440cf832b2c1e523c1d68315075d317e96892cf129a22444a4892308c2353462f45cdae721732645cd01259e2524904915d1a02254c977845f069a39241ec93a1266e4bb49678949241218ec5ff8e7d03365284077858904a24a3a62fc4612bbe26e40778c8b34725c7462f4c8bae3a322a5efc7670b562f7a8aecbff286e324273ed0e519f1392633e867f082d254e4a98cac933f031cbfc49539a02254ca658bba92a72eec59f8d0112a6140467792cf1296226c6e28c23133e06c42318da915b6169c0608689065667cc722c0ef0431267e4cf933117fd37160f098469b530ce46704b3b8606290618d87b292eb0a3c19290b08a0325d4280921f0a0229044af897516762ffc9798617265e2b6c6e28b3e967714044ba92d117fd140652088431482257c4ba869d0a025a5432586c50b6e2eec56d8b3b19c6077431e960f192233e40d0865a9677192cb3783e10352117cc7e803b1ab2273e0c9835932ba0f32280cbbb167e273c520895f0a02371456d450192be338c35685c50a02324467c8b3b0e7a12ec6d498ae967714042cb8cf8939f2cfc520895f12ea1a74722932f0d8a162c2db8ce315b6080c7248b3b0e7a273a724cadb00ea117c10183d9069a122c088933704b20e6c5b594cf01ea39f2722d2d71676340a6e2cc911b5e338a59dcb3b167d25d64ba8cac9b1303bcd0d4d5987ce117ca264cf782d262f2670c46307b2122a59dd3b318cd25d64ba8a410d3a2cecb4a864b10862b6c362816b12be162c5dd8c231a06338cca5873d132e25acc864bd783ee4f4c099498d87c2118ccf3898c96772eec4ba8a41184610ac4af8b3b15b6171459f8ce30a0233e42cb9026965f2cbc8114b3b83c2210c0b58b0d1a052cbe2438ff6935726ac2439022965758648094b0d8d32652c9c6968292eb25d4520869d2d2a192c362895f0b6e2b6c32586c50b16338c67c8afd8e7a2aa625d8a3f86562f5a4d5c32b1fed25d62958975135628fc5dd8b3f1922340426a86410ffe0a9c295895f0a02338c67c93490e7a1aac2cb84bb130a62bc8fa823909c200dc6e24a3f935614ac4ba83d9147e0ce4245844908c62eec59f8d010fce)))) (q (q (ReplayFast.packedGroup 6 0x666205cc66101714d3e29598f8a2670f6c89953418b624d024cdc3e5269d1a5634a899a938317144e048af8b2222ba9a1c623268557ae358978a89fb0a9c27e478d86661e322f3c6350bcd475635898688b3316648ea4a5d8d322972917c6af12be616c9175111abd6444408f9a66ae5f1a6c32182f305d6029c4564afbae122beab96d2570a1946863e18a88a29746444564aeb8866120447b88f91136246c8a58aeb2341546e401951a9af72c9c2278b008e9710c4c5041d98d36190c35785d92cf6389c3a5985503de06b40ec497b9b9a54f44bd810e83b307644018d7a82b306a40ac5715886223f2b84c69b0c86610aa01c73d0b62500a273c73d0c7a139a9a6c69b0c864d32b7ed1b3302623dc3e5889b24e65b7e0b48de8a69b365447c934cad97246cb038aeb1011055e2518156ad6b5114a1356939b2a693ab48c69b0c86165c4085683a8ea1832b34c5910d36190cd2b9556a65b05a4bd6519f83424cb48cf565f80d65e62b29da35260159262a596baac7f20842ec86af0fda4e7cb19c8cd2d751fbe3f79854ac330d4ca3c560f93161d0a256c189095943b62e090ecaa231a6c2ec86af094663942e093e7232266d2876d66d31f64f9a47ec0c10b561a5c9ac88f711fa226c876951103ed58060bf9918ab37566c2659242a5930784b0046c990421b249645603a82a4e7ab00c44d313157a632a8570abc71ac4401990286431a5c0638321313146ee6e8851f0fd246eaaedc2f51fa92fce24a849717e557363f697c0ab8346ac9cf448f866e123aadbd833164d100e34c840283b3479c0ec86eaab531a6c9398e272cf605741e954cdad7616fc2e385c51a2a5664a3786cf0da25332ab3cc1f12f208aca0a5561822203d47a04e4f816e393a38ecb1330a62c8231bc1a10c6e16b438e55258b565492a9ecdf5237154ce26491eeaa2f1a647298c5ca72b03042d594ed11ee4bc21a5c44b0696637c9ca54ad8be233ca35ed1e72959163e2c786bd2cbd394e0608e532e2954163c88ca8a9ff1764c5c922ca997532c01046bdaa7a1af2a65c17f2df952f60258508a14f160c04a4a239446429a42dc76710b54c8623984692642408aa4bccb1051e3092a45d66d34f64c62a3ec74f0ef951c630b8212a89b317c36251f9834a4e348fc542983520d341ee97011a060954b5a924301025aaa9c6c1a507d24e329f7c1170c1a452c9f789aea8271694d2553d787ba11a29e9c79920054eee1f480932a754e3e1ed9814a71b340c11c851b2a7620cc3bc80810a2a2d641785373a5a20fb47b751a9a3520e7212ac299052e1bac010880304a94d4e3f59600a2b345642b253478306090c1cd532188a2113463a5317987e112c61a530d859a3b3a985c451156d4bbe1938321154511de21184771bd14b7e02382f2a5af11542288be4a59351548d552c781be543a95bc089293d4abe01d949ea43f108c2188c3ea42f060c90b407b834e01ec0eb521784860e8a8ffc6a5262d47e604097e3004147d6c1a8bec84431a741104573886615ccbf751d18472307c8d4d3d7073545762db9480906b1a4c41a515bb002548a8a5c43324165fba41ac835291617a2896cab7233e2a6a7a7c17910e939b665396d51941397e2e298669ca3089c11282808d9306cc8f292430d911976325865c9b7f18c4c4a465d87d2197221bc997118a0b42219c433086e18326cec0b7302d354e05b950e9a07060c72f4d018b2e52f267fd1dd2da933e634e8ced8b6e513a671c69326ae4adca294cad9ee240942f1902e9957083c3a74c919e9e4c848584c8b8c3a464263cc79b2d5256a22a8c5430aa21a0a58ac6db162931c605b84990a3a3952241c483039d319e89690a3074e45022edc5db26e5319690b942898bf19bc109482fa71a20ba60dc1792b812ff62118431160d2f5eb01889111f24eea59fc0f92d212c56370879695b7471c58a4a65820a4c32468c63502e6306a2b7c7910add216e2d387b2906756540848020875b0eb40b5860111a2192c419885b14ca2b6c1998bff32fa03bc59f985b19de46b443e88fb25e2324259fc64b0d5e0694b84816b32fa1e64b2999cf200636e442399d30d3e422c36283e90a3666ec736846894cb192c53285bf33f9299642d864b0f32594c1948bff32fa211c34f92df0d89216e0378adb0666622c6484833875a2344325860102d606a441998ff15b6216c5ff92d130b633bc2d580c107c60ccca9d81d300d605a45eb84231959216ec7f8adb066606a432587992ca6400c1f195e503ae09f4bc99048906701bc0ee8a6515b51eee0ee8423089e62621d7c10100d10eb659f88330c02067c1d788290c821ffc5fe83ef25e20ca422888f511f21d248fb88db123622441d6970f282e0dd43dd873b10b520ce59f8bfd10664b44648483390661802611d47527de632a5fec60111a20ebc5fe8c2315b60ccc6568951089a33bc3c6895f19c5308eb6b869f23e632b46718cf90846354a5fec601195a108c9638bfe92a30784211983a91a305ac42548c18e6a0f6cc1443b18656504a0b7c7ff033e1904978832908a223d447c8e6b23ee236c448873d07620eb4a3687bd04960dd40b7807710d22342419d88517fd18060b58cce8a035fa4a7f90e4875f05ac423420586725d2a0b5c16b177507f6ba380f5040905ae1d7816b2da62ffc28081fd0c02) (q (ReplayFast.packedGroup 6 0x16c45548ca888f711ec0628c75156e320c253c423237511ee062816f0ffe4d3455d9a591941031605d983731ba062434d86430fda4c1c41485d90d5e470423d92272b32031430684a71846076c3a740c58a6202ecc1b98dd03121fb434d91c10c864c1c23d9599018a05bc320816934fe176435785fd29be0d34364895d13e917f6c428be48a631a6c321969302dd11ee0629837017605bcc6e81690fda20a498c8e1315f6183447c9474818b60dc05d87ed0d3647043b0816f0c864c1c24c98dd031205a40628233244e56648f983292d262adc06085ab29da23dc43c896726c229048d6447780ea1694a9381b8868f171406f91fa82df60dc05d98dd02d211dc913869702de176c593416f817660dcc6e818908ee1a6c32187ed260e4704acc8347244e2c040ee89c534fe20a42ec86af18461834c76816f164111dec1b80bb068e2c040ee89c50fda69fc4149319166618f439e957b164211dc23d8d7b310e183419793f288f7537cc6e81890fda190c34d85d90d5e4704b1f91b103e2490c40184cd2f5111dec1b80bb068e2c040ee869b0c861fb49838a870f0a616c2a58b39238235ec593842330bd0d1ec1b80bb31ba05a41a38b2708ee489c34b85da88ef60dc05d8347164e108c3f69319311211ea1a3d83701761a6c32187ed260e1264c6e818902d208cc8e080c51642566491391f3272a2a1a0b7d4df069a1b22062c1ed2c7d02ee062816f017617f20b7c0bb08ee0d1cc1b9a7f0c861a6c8f980c517fa1a6cc1b882103da47cc9db86430bb21abc50b8c5d156223f42199693186a06c42328dc328aa57e420c40c5962602ee23b834702de14c43ae80bb02e2190421892270d2e4bfc34b85c702e219043218bed26024ec404b8899113a226c30489232d9623dc39a93fd25961ebc3d2933b17f502ee23b875d0b8e14c40b88641306e1a6c0b78431276e0d1cd3f86430bb21abc38e922712362244b658d9529ee4f740dc94170e6a1cdc39d8be50f961f444fa89f313ee01ac0cb8199033a370c965945517f61bac2c8986b0e8a02ec062475d8a6205c4320869b02de10c41a386430e3a489c44888fd27ba2a6a3a5d7bb108105be0b785310d3611dc8f9874b0c861a6c21888fd0d2e05c43208abb03c24c049d8942f1132227444d860900d6248cb6588f70e6a4ff4b8c87af0f4a4cec56c474b868e489a0b7c53108ee60dc1a39a7f0d3617643579837104207b434191f308624edc321922711fa26cc0b78ab7036251542328dc30dd61d7420c416f87de05ba298c69b08ee47cc1a3869b0c8610c491388fd150d11de29884770bfa1d2a298c74b08ee14c498496d70f0a162c90f964d187e5c946315309868e1d2c23b85310c861a6c5fed21f18ba23f45584531ac9a5b2c47c92f125a230d223bc4770a621d2a57dc64111225b2c9ee86f18e7a2fda23bc7850b16190c218874b068e1a6c91386970de205c438e881119420ca423b46f1a5a21bc23a5c74b068e190c34d8b01244e2ccc2d198e68e972c4c1a3874b2dae489c4adcb3312522ce23a5c43108f72ccc8dd8a86868f60dcd3f86430d36176435783470b824edcb36931909464f9c6e68e1f153e1f8c41d855d2a32008428f815d08f517f6c428bd88a631d2c5fb81dd0a6217f23a5c73d2d961c7647c9398868f0d1cc448ab1068e62245668431068e622454381710e7a581c47c9308868f257c1a3447b8dd61314b128504868f11ec4ad871d18aa0d1c5ec471d8c86045c23d985b306e1e1438e9a7f0d361764357874b260e4c6cc2a8e272cf614fc2a68dcd1c3e540c54f81ad02be53f4086880325224444ad4826d2021256e5898431262d11ee38e895b08f6315490f91ba88f710c457d81710e3a256c32081b1306e69fc321869b0bb21abcd07874b260e4c6cc2a8e2709322a7c0f484e308f60ccc9ac93c3278a23d447b86091246226c0fb81191942337caf493a289c71474af194fc88f7045c03a84e311f211ec224953c8e971d2c32087cb26b52bee57d8bfd262f2ccc8ddc5b12e112bee38e895b8362045cc1b9a7f0c861a6c2ec86af03da20849d384651b865b44cea91bb03b11c7623983ed12b61c7498b98372f261e1470987cb20264fe4af999a1272605a40fa8c130a9a3b3238ecb130f0a162c218871d15f54fe6320874b26b753d419993f8a62f487cbd7935a92b760dc34d976f2f565e4c3bc895b0b6e513c05b921f262d256ebb797ab243e256c05b9317af5e23e444e847b03ee05c498b57af8c861a6c6ca96cb0e7a320a4add76f2f5611cc1f681170c861a6c234953d2cf21f2c90f895b1e295eaeb058bfd26b223e448d978ba6922ccabb7d83708e60fb4d3f86430d36176435781ed10425b44290976f2f26384c3bc87e30fd25e2cb6286bd0a8654642a394950be65894b63975d05ae43e2bc9c641306e045c414860d065a2bac30593f933415e2ec1b8ecd105202fc3068e130f96256e809843103ea66844ad8c34aedf11cc1f6901308622c4a97cc6430d364c1c68a92230e0a0a1223bc44d08ed35463c89668947f167c51f4d1187b635422c3d05d0b0d2d6e06f92f8893f1bcc24f45e78d26179a363c0290d8d293e2998b5a826b04d452747098e1234421ddc70307755d961c79764a8a71a4ca2954258dea50925cac16b17295d1e0229a308a374eec28d5739803e) (ReplayFast.packedGroup 6 0x4b5a0dcd837033a06e423d869f2e02192c54d89b5136623f223dc19d03725c04c1b864b05221a7c23d8be51456289c47ed9c3271a1b1223dd8370d2618cc410869f0ffe47dc23f87cb11ee47044bc889b12321d8491380c10b5614ec87f853883730674148863306962ac4c1b834b10422f6461a847b33864bc43e580ef11f625e443e91ad244d06761488633033a23f421981b902e62f5c512844b156d23f60ce82910d2660dc34f81b902e612043e591c1261660dc41081730d2612043e58979244e1ddc3b08449282611446418be520ca07b464684190b76378416f966a83731144590419d833a0a44543915b156d0676c1b82910d2618cc410869f10521abc239819d0c1a10cc2b993ef017e26bc0ed817311f2246c19e8b211c063c24a19926b0bc6440a0ced8370d2618cc410869f08fe067447b88f90cc224648ee891b112223f40b9848122b6514c0dc87cb093201ac03a91c112f2320c3b09227301a419464648fdb06e208434f8b2128661f2c8e089790ec2489c06085ab0a750676349847f11ee23e444d91dd112223f40b98481340a514c9ab81b90fb206640ce807524d2456c51248fd91f2246c47b8919113660dc31988210d3e2c84a1987cb238225e43b0922701824e742d585e30a7123069eb945c89cf18cc39e94bf09cd22be2cb97fe905f1cd4b1347d18ed220bc52e475d8a42554239dc44d1bb11c762cf8afc8bfb067c86d45db88a2456a253c17309034ae430593aa88f76684d11444b82e61a4c31993c50902182c0cc819d11ee23e49d5889b23ba22449f887d903ee514c0dc84dd24d10d2e05d83ad27824b7449b4291875a02eec1b80bb26960d2c225869b23e60a4461f81e10846257c558983b18b9112ec1b80bb26960a441a58c3f069660dc05d934b18aa129c55896952fee10c6913892918c50d2e239843100de0a44225834b15765bf4c0986970f964c64569444b88e610c4037829106962b3455d844f2366264447c860b1b0910c614880bb306e1a6c1a5843123e62a6c34d91f326965b74af28abb034a11ccb778ab726060d042258ad908d21e646b544318696176c218847b153510c621880bb0c861a6c0d287852e4e162cbd6817f0bfa5b5c4d98acd136a204441988f9259a65ca2fec0bb0f0a172cc7f80bb0f0a172c9138291012a11cc2348a5b14ae24a453645db869602ecb4a84310522190c3c2985b15762b64566858b34c10d2e321869b086223f48dd935911ea236c47c891b052202ec321869b0f0a489c2e085b719420d2c6418cdf0f321e441f1901e869710c4225834b234a05a4279d4d929e911de8a58ece868f172c3c24291b06e0a4405d934b08e611dc1a38ab100de2f621a3c0bb068e10c41f1901288f75fdc5fb922712522fea23bc0bb306e4d2c23b81dd08f613cc55a8c5c89e760dc05d934b068e11ec50d8a1708ee0774b0081a91b862084321869b0bb2544462a85b109e6318caf185b70a3a46c46ce856289e760dc05d934b08f60d1c50d88212c02285ca888c552c9a11dc19993d088f710c4c1a8476868f11cc05d834700de60dc9a5847b09e615c6c768aa489e711cc1a3806f08f6614c55b447b868e0cccc45983701764d2c61a8edf068f0a44c1b80bb26960d1c2188bd8868f11dc1a380bb05221a6c54d922717ca47ccbfb86970ffe2fdc5fd863d0e7a168c25d85132d2259a40498e6b124a247418f87a125c511dec1b80bb26960a4434d8643068e489cb8a8bd8868f02ec148969515360ccc148983701764d2c5ec843127fa46ec47b8bf7113643b2148d837104202ec321869b0bb21abc35381a503da4b4494d99c32e4e1a0c3c2844901de67b4af580af0a22162c0b797790a5237444af853f0a8218acd3787cb0fc605ec3fd8a11063e11fc8fb88f50bfe18f4491857119bd05be2ec86d90dca1b84402862b00c613ccc5d40c5a82a570205dc16f0c8260dc05d98dd02d220a40628291068e489c34b847708f6176c21181e12ca66334980942f18462f9444e806b0c1a5b2c19b88c08bb760dc0b780c5052202ec32098dd02d225745f6447b9cb611ecc668951153511ee55d8bed115e32a223bd83701760a441a392270d2e03140b798dd02d22bec454889d260256dc5f64347b06e02ec14880c502de63740b487ed1052190c98c8afb11f251d43068779068e616c23b8a9b319a2aea23bc8f911524d642118bed19520774bb44291818a02ecc1b98dd031205a43f69a7f0c861a6c23d92270d2e0a448f9932b0f0a1b5c2c594cd01fa0c7c224847f11ee23e444d881126023282148d837017611ec9138697018a05bc34d86430fda4c1c24c98dd031205a4d3f84770522176c55d4291818216ac4a894ed146a23dc447887926c2505ca3691ad0892065c63a80ef052111dec1b80bb08f6489c34b80c502de1a6c32187ed260e1264c6e816908ee2aec56693010e7a5b2c44e447792a211dc650447bb06e02ec0b7864131ba05a43f688292632622423d860d08660cbca3a93c511f2182c48d8aeb26922b3223dd83701761fb498c988908f606c43f780c534fe190c2ec86af0ef24e7c340881d103e17f44d98abb159a1bac27184230e7a589456c87990f2245ca2fec0bb306e1de49cf86810fda4c64c44847b0fde0314d3f86430bb21abc2fe842307b6404a2fec1b1146a328427185318e7a))) (q (q (ReplayFast.packedGroup 6 0x11ec20ac1e1082911ee23d8aba8d5715cc5a28b21164e2c4c34c81e1249d1a3e3eb93868bcf257cc2d8bf70e3a2fea2edc04d227a3134a728cce8ae715cc423813d0fea05ac81787dd17a61f54b698b108ae7211c2b98a9b0b270cac28bc517202515ce23081ed2da63b0c97996410c2e06bc9ef8b5930b615c65a28a8717be2cd2298c8031bd913ce1a694df273e682c32286c889cf4794ba744a78f961fb452883ac864f08e4193447d869a4742229c23d05e501b63f2806c889f191c35184f28897168c4084433805201e4b5786c688630254082907e869f05f41a7947888470a9c15482ad1f7e56bc767434b81d21a843e64321ab320bca148c0070eb9081e2d88810833b1a649c441998b6204ba0acc0c70ed60b42026c04d33fd02ee6bb8af6809b11cc026806f033a02ec1d68199009a0d2c5588abb0846113c4c08a870c960ca49528ab70d26077423e820711ee23e4304860b1136246c48981fb02d20564c10806b09ce2b320cec04d033a2c6c913419d83320a442db85c1033a108c2254291852202ec1d68633033201340ee8203306e1a7c19084530a3a10c421184330ef233b42ae80b701b212644b6816902e62c9c32581592f9666248e384818d960882218c453066602ec1d68693033201340ee8203306e20a424084310ae51206349804d040660dc34f877919da02dc3dd91f488a706640268203033a108c65480f70b3e04443cc95051ec510c622791f486430ccc05d83ad0d26066402681dd306e1a7c414834b187e487c22787bb30be15cc05b924918c50a4602683333116066410184732e3e11ac63a842320450676c1a804c833360dc0ce819906962ac4a6f834d136a26cc05d83ad104201340ee8203105211cc194845532c22a1c32581a907ba2d1c68194290c1a10cc19e832130da4f947018ad315b203bcacd91ee833b06740cc80bb075a18cc02682032c3a44b455b88a908a6467c59e92a512360cfc543843328661f2c1f48c1e833b0664026834b0ae10666533804c80db0d5460f404db06e1a7c1a580bb00da0eb4026864b23e65a54362858b0b7e489c0cc8bd917ee2fec39e84bb125e05a4b734199b06e1a7c32591f3069606649dd8c54833360dc34f834b0c961b142df93bb2d2a10c2026c04d01760eb4580819918322fb20ccc0bb075a06643e5834b17b201b40ce8bf70b8e0a44240938f17c91206a91819f10c2338c4c48499105e2162148c06d0b8e02ec1d68173306e20a4306947511ee23e48ee9607012e3c04a29419d83321f2c0b9983710521cf434793f1244e23e47099682809b01b4026819d244e5b5cc1b869f23e602ec1d68c1912b50676b6b98370d3e47cc05d83ad0b8a1e6460c8b331672165c3c89042809b01b4b6b98370d3e47cc05d83ad0ba606740268b27194232a439e892d0d56165c25d8ca7315e1714c018c74809b60dc119806d2dae1a7c8f980bb075a0134913895b11a26182026d83700da5b5c34f91f301760eb499786172d9e03bc1488199009a1f2c709843285232cccc248b38809b4cbc30b96cf0202208434f81ed26ba147c970860f2d8a5b5c04a88290d5e404cc43860d18de284cbae902b06a60e241c388cd24c20084444804c833b0d2c05d8473187e063c43a937280db0674c1b882908e601b41948291067a1834219848115762a6c0d2828f2bea42c2240c291306e20a43068473067a01b405d83ad0d26067424081e1089a15ca240c64b17da0694afa847b27710a46c1b806d0c96067434f834b05222aec54d89b3156226d421186c50b16146c325895f30b62b34d308ad8852360dc036864b033a1a7c1488423243e28d451c8bed0d8a146c23dc95f30b6112e2988ca0852360dc0ce806d06520a4423d8a39089511ee0ce806d06520a4405d83ad0d26192ca0d88f711364c040b492b12641112e325869f146a2fb4362932125625aac0c1817d23f10a4605d9837075a1a4c325869f069630fc0f0844d0d8a62642c580c118ba06e64af985b2c9a31545548c6280db067405d83ad00da10cc97781b915761cec54341b9a5de10ccc1b88290c1a02ec1d680bf052101b60ce80bb075a01b455d8c19150d01b60ce834b01760eb40368329306e1a7c35781b9244e03041488423146a2c9c51c8bed0332504c2ed87cb194231d432494df0362112c2dd847b108231048d5872128aa19dcab6447b8cf219f440f94550f2a55b2225cca92a0a164a148c693052205cc3ed4291a5922c9a0dcc19d01760eb419498370ef206e42118b2717da06642ed87cb18ea25e40d8867d0d020a442248214864f399cbe04291b06e1a7c9b0878d11ee32848ee85c129e6514a0dcc0bb075a06e42258c19146506e605d83ad0d2660dc34f8b27089a0784c4c80b719da2ce43cc87912059066634984a680db1a4c3198c3f243e2c4c50a8ab110ea0784a0685e7285a69042268327256a01b437d819924d262620cec329306e208434f882906961abc239819d03724b445ec8a9b069a0f74148860d086602fc19e8e031e123e04aec89cd07350a46a6f83dd069a4b444fa89f90c9620842399353285106e6c1b819d05220d2c0dc843308f608cc5808a9b13e6112a23dcb13142a112c55841b9b06e06741488693069606e41198b0102e612043e5938e83734b445ec419d833a10cc23993be833b06740dc84492536) (ReplayFast.packedGroup 6 0x15c47098cbb0e7a164e46990288753013463d81a10c96313434f86af03ba01bc89e85db158a17649568c9d10420ea423bd585018211da1d4c64b149a292c2b8985b19760ea46644571aa2205fcb3641d988be122a0dcc84703b22c4c636844703722ac2223d695027a31f462e816b2e4631520dccc6d03721fd4bea902e8373045c3258c6d0f0a162c0dc41d9837a211c0ec84470ae205ac0bc87f50c96164c1f0966f31fa00ec0c981610cb65bac570943d1575196e22f836f091609641e6459382d61f6c2c9969502d605e49bf863323ba24c44bf8995316e5c446444593ac3a53922b8c13d15c21f5c551857107c259bc0b490771576117ca4d4571827a2adc809848508ba408a223c1bd03ba1d7422381bc8943616c38e8c20888f15c43c284470b76128481485930e7a33a22c9c6991ca61cf466d45718c96616c223c117040655821d4c63d0cb507664238b4503b22a1c09e816b0fea063c53541d987522d143eb8117258a05ac321857103b22c9c0ce948b20ee26644ca8b3302d2245c48d940283b3190c4e289c908be0764c2d811704062ce407b859f088e59b42e08dcd1c3e04347ad4447966655f4c2243a983ba582c59081a129ca05ac321813d0ae20ea4c2d8b38875304f454386430d36167cad088a90f0a20442e08b32837b06f4223884318d606f4223884318020ea40de8447108630942c983df14e5164e0b881b70b26063cc938fa28b27325453d8a7902e2164c65881e106821cec56f83393486121407e80db04760224be295fa8e7751b43f9888f252e226ca5645938d4606dc410846103da105c2c98adf313a17c697994db0c2e517cb3c4447809a111c626447b89462d6a223c3a9037a212c0268bf5088e11ec96888d088f7013434f847b2dae47ccc44873a88f7111c968804d08f62b1432181b10d5e1764a2a93b7036e69fc34f8171009a292c64e941503c221d43e587e310761bac48e95850be2227448d889129ed247625185c129c111ee0268ac502e211ea47ec64330b511ee0db804d08f632ea468c3ad009a385c64e48758d5e06dc34f8e2703d25b94d3f8011002e49ccb5d804906ba00740d8804d193a078428896bb093249cc32185d90d5e06dc0268ac511a2330c98c88750a7e32eca8196250e7a16c403a8eaa8e77332439d8cba91a31a5c06085f10b56541a43ad85529cd111e0db844690c3001411d92b6906b530499e47f3822e06dc673847b80ea11ea0dec3a9108e21140de8bd9037a0f3c60141bd837a31b40de87f310c205ac3ea883490c3257c09e951715611fce3f992e503b621849bd816a90c306f43c2858b027a190c0dccab10372545a3f9c1bd186a3154cd093ad02d604f46d78ab0837b06dc1e787f3037a4b940ed875d08c6199cb6e91f303624a6410c86af021e25ecbd188011a9106f63f9895f02e2325c3ed8cf50c82067c06089a9037920be230989c8fb72b84b1a94e50fb51fce7118171192e33a4a368861131224e23edc13d02d51eee0ae967888f73a24a818f70879f1f5c0b88def12fe223ca7b43a9879e11ec3dd87db18020ea41f08a7318490ea61d4816b2da6112a1d4c1a52da6191c1d4846307c25904cae89d48753309463596d32c1232c464a845706820ea44be934919ce272c4d58ade8753325422b88db11c60ea41ff82f5066a0fac87947db879e11ec42547bb879e11ec5a1475d8eca05aa23dc47b108601345fa816f0d1d1a5639e943a8d1f210c325804d189a32740f0868f075a176c3498179278224dc45181ff31fe57945628cbb0e3a0304664985b2b091a3e421804d193a0784325869f0d8a0694b93868f0d2a579465d4695809a1a5456296d72d2a332439dcd512b091a56268804d149a292c0d2864b06561c74664985b2b2a5614bd68697018205a40bf81ff004220cc44f84cb042625ac33f95f12fd51a3e64e8a4d149631340d2997d08d231eccf6964108ae0d041af883334e244fa0b7d2d1338607b4410869f2b8a4a6c32586c5034a210c357804d0bb61764b9396e52bd602bc664816f0a525de42e08ac50e3a32ea23dc8430d1d0f3e1e78c25079e11ec5828bc7009a30443558415181511ee0268c11160a5b4c5e3444b996231ac46b8c94879f112c422847b079e1a5442386ab17b11b260608aa68d2b211cb3781690d56300c5f6864b0fae50f4438816b027a2a6c06086948d570f840d48463131a678cb9c43cf962611ec3478b0125ca19bc0d88463043207a45a289c9138a2c9c0ce8999126a4f040b586431c4e486419a83df13aa0f4403087f3079e264a347c04d165911ee23d868f08be0f84a4d46958bce2fe2347d2d10ae701345fa447ba5a22c02225c44b08f6100e6828cb118d632541a084570fae100a23dc47b08962d0cb698c0088f7112c0268cd0889715cc42386ab0896300c5f28bd917da1a64b1481e10d1d112e20a8c75186a325c0d287d7033a266449a93c102d60cd409e83eb33c22adc641832b0e7a441cabe910c882b10546368c3f102e078434c81a50ffe112c0b597d50c6650f441881692c9a0264c26444b8d32192c34d813d0f0a5c9c558858b037231743b38c1501821a5463181ff0b764cb220ac7ff29ca05ac09e841515c232cc1958457165d10563c2864b0d321f5c23d84150d362aec6538c152e2232a44ca85bb0896328223dc7d70d32)) (q (ReplayFast.packedGroup 6 0xacc86044039f5a20ec2fc9763288a3b0415f8f8281ef05c40db80f7031e0eb429c8f9108063eb42f3c83b0fba3eba201c2a705820b1c1578f8332ca5e5c7c640f782e206dc15396b501ee100c0b785391dc9164e815930d1f7d05be32185d90d3e1abc41c883b31725aec713815f119a05ba29cc8432c09100e939883b0805145e01c9a26889f00e4a95444b89123e8a223d1011f1910560dc808f082a211221bc1c32c610ffe153804d158602fc7b883ff1d9d10560db8847082a04f421b4415908e06dc20a8437831e05ac0b98f70882b0a9c0db84151b9a53a4b5a86430d360a9c7df8ecf059a623c815875331721df220ac2a72d6a190c34d85d90d5e49cc93e97770f8252bc3e68c6f13a1100e7c18fad059a3b021ffcdcd29d10e1614597f31f110e0e3ee992c85a3118c245419d854e0672111c5b90a3a630c9cd42078ed21dac66041bda11a3c8c15990d2833b3b94b1898b9244105be3a7877e81ef190c34f86af2ae20d2c41b8e26811f06e404780f7168631ac0268cd103ba080c0dc816f033a2b7c0de816b0d2605e497d93c119e624dc8ee88a312fe07fc82780b7192a686c1f080932a920cec443815313d216e41278114837b06e4635816f033a2b7c0268cd1054e191cac1864707d65bacae18093067662420cec04d19a2077408b80bf0eca05ac32386a3033a1f2cd3785f5093205a40fb889f123e06f4673931919e616ac3b58538837b07dc44e8647040d067635182a71d9e40bc6d088370f9905be635804d19a207740dc8d0502de2b7c2f38c6b1a0a1f5c53c804d19a206e4323987313322654450891b033a339c1f59549297205a41118cf2833b18f4a1996eb192903de0ce81bd108603dc1688c6d088e5f543e88ab085a3210c07b87f502d607740bc87dd05a24bec28b8ae12d2a33d2168c2a7022e02fc7bc8edd2ae21ce207bc8430c96077409e87850b1603dc6368ab114ba545c586889930b6197ca9c8c6281ef1a6c09e88430c96077415382d101ee2b843eb86990ed261cc4cc88a103fe05a42c98a8924e60fac3709a4d295e5a2a07bc7850b160a9c1c180f719fa16dc67a87810ed64d3a07bc1dd01ee0d0c43b88792a72226c32a91a6870704f4153838301d21e04c3d43838f0a1da43e886030f965922168c7850b1604f4421864b017e69b4570895f30b61f5cc398acd15b226644ca863d0e7a245c48d98b727da473c55b41bd833a210c589819d168a1f5c2f3813d0fa22a1a0cec04d165a192c0268c4d0d5e0774153806f158a02fc3b28ccf033a0cc43c28ecf1fee0d2cd1788372d7506760268c4d00de2b14669816f8fae1f42047c08f18d62c4c5ec804d189a5b4c50d898d186a210c20a408f837205bc0268cd118022d0cb698cb103c2069453d8a79054e06740b5869302f2112c3ee93c108c60f8404781bd126e0864b209a452efe339c46c88a327960cfc1b29219070607fc36982b30e7a1d0c873419d837205bc5a1804d19a2300453d8a79054e191c0de819d14f229ec32381bd192a5b4c6588341034a525cafa845707fe239c48d88df234a113c98183eb217906f60d2936a833b01346688c0116865b4c201416f837a05bc0ce816b05a2210c28b8c0319661aac46b8c9685a305e4593943d10862d120cec1bd02de0e1442199e3033a300c4c68415192d067615388430d3604f432186af086e2fb454d87d7033a02fc3b4833110e2265c0b488c5151249cc16886d30dc21f04d26828d0efa0d2c4e844379086678c09e898d0d32210c20a8c75156e1da49c48331017e0a3c21b438582de04f4321869b037a0a9c5938a87108602fc5a287d7033a21c44cb8169118a1da4198927324fa0b4cbbb87c306e252bc89c41bd82de210c1c281bd0bcf05ac28bc7df02f24dfc498899530e506f60b78843037a0e1660196d3168906f60b7813d0c860a9c41481bd2da62a6c05f87690bce1e040748f20837b20a409e869b054e2c04543846125a2536c19192f3164259f471381af11d25ddc12b94af0ed2288c244910882df0134596804d17ea05bc347884682df05bc42341b9837a06e41c28c2518124ecc30643858e7606f40dc838518d6145c4218c6c8a2f07749bd816b027a2ac434c81dd01ea529c453889b14fa07ec62e81692cda389462a4385837a06e439d851702e2066c0ee8203079e4fdca8094170eba34140b580b7111e1a8c44d88d51c5e07ec34b8cf30ef20bcc11683850f9647046f84517a766145c0b587dd3491145e421813d15c2145c0ee86412a02046c09291be8ebb1904d19473b837206f40268cd1189a05c40cd81dd009a0f3ca80941719a602dc446888f0d3e482444d81fb0d2e330c3bc8ced21ca3322271d0b92da90ea605b8d8883730ea427181b88cb702bcb7245938c8e164a2edc3e1067207622c9d1a12635138e1f59012837306e45a143a9909606e60de81b9108620a41d4860c88ef17648a543a9809a2cb41d4804d189a01bc5628477193a138c6b0958489c71a7c32586c50b1601340ee8765199e17640d486af0ef2257c65d863d0e7a164c0268c9d0bb206a43258a4d14961a7c35782030bea68b4c2a81690932176c66484e319da02945d345db83ba12ec270890f122254e444d86551bd111de02681dd00de2b143b28ccf0bb206a4325869f0d5e208423b88210bb2192c5268a4b0d5e) (ReplayFast.packedGroup 6 0x1cf4317868d2b2656e430584e11c47178c9534e17864a1e44a0c4dfd8a3a16e4c408c8f257910162d384049bdb3f749e596bf3435291e4f2804d148d15ce2b98b569bb301345c7408986d2022490a4dd1812a043c03099e733820f526ced2e108624db26c4c46307ba021cb504d85834a697a6bdcab7181669a45c148b99172078a6b8cf97222e178c8944d478b361e446a34d6b9aa202726b0c1dd213535460f0909a96172c2ca204d4b8d0e455a68dd949052533f60b481870bae06540b54cf58d42620a62bc5b100ea246c489889129864d02627c5e902d52f463ff94e496174bf4a364599989e2f445558b0b0b32315a676c6cf2c5d33a607a832b1ea5338e4218baa926724cc3309a64932f17840268173132d2ff6bcc8bfc998f079c5c24bb3976601346634cdf80ba47ba66ed29d2cda336e04d8cd780b201748f846358c6a05cc0dd4cd3809a2dd2668c04d13b5333e5ba8af3031e35ca660c71d17692dce0b587f516e532d62d585b1196920b64168817171d325e325956a8b331cf42cc4be783ba2f9a648c64b2a7531f636895d298473fe476881251d15146674385191d992dce0c78b732faa2bccc6a8fa696e72dcc6b98af090bb16c439e807510ba4d22273d73f09cd306614082512c1d2ff6b5d828b050213e4393811297bf1714cca4bd78ffe51225e9d8cf254264f241ac04d10692f3e4b487b696f316ac3b592a296b7013454a4b3d809a2bca3c4c73d00ea16c43c44b1b83525ba2588c123025239c2586c1271d692bf6cde860c958f066c31d94a0913b154c44e495b92b62b1a1e0c74d24710efe1df83c095833d341598f48948b2b0473b449f8056127a4f1ca4513c52bee14182810e425fd2575d0cb1f1a178c86a4ac7a2d63a8c26e91628f9350543e491aa8fe733543f94ac19d2e0acc7494a45809a291224bc495092e429a552c753154a250255ac00f28cd0afe6e48e03057e34ba552c82118dd2a6617380a329f5237e46f8e0295133b0478d85e31e4929f668d91b101d129ce8448f1f0566433a536d08321920acc78c4a6bb11e3b3a533c7bf2e75234e4698c9094bb0014d104a5b854e0a82520c4a30225289e05382db2bb1047e08f8ff6944743345e78f1c942b22eca31457b8e4215ea4fac05924fd27a615380e2935f19bcd29407780a601da4d5ce891d9e049c8134981ab6a1e6494794c5130126a63369232932f05d458449938cde556a4c8c11126ea513a4c6d0c1228e0ad483c49818e56160a4bdd0ab219a0c348b7496d8b62335a1b0cc2f06c1257684682b521a5256e4ae916509be3a82187c30f12b521e6050887892bb136426d8ea492a325448b84315876a11a2187c30f1e960c247a6430f862a0c3c84e495b9eae42a418590c8926324c48b64951a1120ad48674937a2da421c1668f1c9263433415a9086925f14cc43c492d8eb247b4b9f82a4923f1c84947491da4463964445473ba80e06fc39d4911ad520522487d137210e0dc47d5444f8d666872108d4950435045605682110229103e141872d2e6d047e08f8f4081a7113c14540cf8f82103c2234001819e00040694077804a01da473c7d502d5237e0168d2e91b31ac42bc8dfd3321235e7238e330bc635c208fc11f1d11234ebd982fb05f23d7a2e5c4d10b9523469e5926f30de07b491b48c589a212ca45fc1170215228e3ac8864913f227cb1d969a91430114942489f805e4952432c2d72b91032e012809f33262194065489d828a0b94074489989f2488a1e0c3c10c5521de2d9887690f300c490e849c90ef169c2d68ac690eb1c2ca8e457b8af647b2413c827170a115c5bc4871973220d62268b8e904f11342288b768eb71d6ccc847f3aac633742d18cea8fb7168c56847d18f2233ea3e6c7cd01ea03ec56047cd953203e45f847658f222ed23aec75324a21cee07682a48d57494491b46559d763b4c2f18edc8c7f5aec2a58784888f1d6c4134437836257d2201c06f17cd0ffe03a863f1226224441a416f8c9605ba0dccc130c861a6cc74416f834a074a047c415011e31ac0268843189903de15391c110820a8c7c4408f8372023c20a80f702de100c22381b7031e1a8c15383ff107220ec21b8e41008215642a4997f26ba69ba21bc40303720a9c07b808f082a05bc22383ff2f8606dc6e684368bcf062ccbf978e87ff105404781b7031e1a8c6e681b9054e1954991804132fe0ffcca988212e16112e509902a87ff0a9c6ad8f8932260ffcb7244478676212a201c1b9011e105407b816f02e2100c2258f9102e20eb42f38fad0d560b0416382af0d4a3e0c2239964889706e4047841502e203dc0b7844a88070a9c351844b1f22100c15382c1058e3e0c76094452a6a17e2225c44b109505be0db82a70d3e210c6a5818f1b9a05bc39d865531124c8a39dc1b7031e1cec0a287848e770a9c0db818f2d6a373439d82a713a2483c7918f210eba3c5239dc1b7031e0a9cb5a869f0d5e031c153873b13a11d7613d879d0f251cee0c78dcd009a0a74ada91eb23825b9445f8cc28d570a9c7d682c1058e0abc7c199651f1a010ca9a80a723825c2a07bc08f036e03dc0c78d4a81ef06e404781b7082a0a9c3518d4b1b9a53a407b86552f8610da347c2bf1f7d19561538eed1dca654c1ffc821054503de0dc808f082a03dc0db81711c5e0ffa301cf1520f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6546f4457581722c4a25fc6a31b291246c7880b913e212442ba84bf259e2534448891b1296226c4a488db0c761a342d093db187e65d422b87bd10b22f5c80a806b0e6a092424382888aeb02e44f884910aea12fe35981ed08c220844dc94db27be4b4c20b8a1f0f8612fc709989d280e5b94c934575892227c405c868d16422c4c2ba8105296e1ffc5e8816b0d46455c59991c70c8a2cd496196788aeb2c9c5898b2108ae1a3459c87910b3618e43ff8bd10d722214b06816b12921cf43e588db12462ccc8d293190c1254dc59a449181724b44aa7849101de1f643cc92cf1292248c2ba89452a0a32a4aee859b322115d663187910b36163c821857518ba170c25d8c548fb3553c077843125ca124405c868d1626271459c87910b3618e435c89491296248c8ee971d0aea4f0459a84bb02d6619459945a1986a4e8c63a4537968a10f458944bfb4ba4f7a079d2cf129a2244a9140f184720e8203cc32b12a616a407980f110a201e2190d223064112f634695550936168480484bd097e05b429b87cf0fb2553205cc0b931e1167607c859d0d1a4f222d4c5a915152976a67949e940703bcaef49c7a59e18ec3ff93690f96270e4a6891b10b21cd4acf40b98d6a02e24b6c32b1c5d032e08c80ca8c6318c49f14497892e59c24acc11712d924ee09c8a98822b017c08a4437a5a210da039c1b300e5232ec1f8a5c90eb0134b6d481ba69659523c7c55910e91e2e9dd91f884ab08a412a476f92b2062a38dc01724c51bbe9589490839700ec0e540d1857603422c7c6890b1d1a9e2d88aa886bb1b9c1ae460588c65a82297c52f2a810fe6299876e87671a6c6a4421b8f961fb4729421784860e8c02082e883f72aec2158aa2817321141d992cf129a255448d889111020fe405c81fb065616cc10b8605043611840f6882131a6106414b86ef0d4e4e7c16c82dd07ca5734738818904211bbe0b58a510f960f9419397c100763962302d2cf129a22442d989551102252c44d83ef03c218140b587ed07ca0cd411c95cd1ce230bc0b4907f0da61b6ca36939d2ace3222302d2cf129a22444a591dd1136548c0b98a5128a668149ce87cb093202dca878c88842f4b3c4a6891b112207ec4aa88811296246444d86b3042e086c0f68821138616cc195863b0d1a548c60580bf1c8267c4d0280ef01f201d43308c8d19065fec8e38c88843731d449c946d2a461bbc6504217a59e25341b48d7b08ae000c83041fb956e24e4a36952303f502e61fc92cf1292248c359823308c606c405c821703b619840f0821b157603bc1958b3f12a6523c4658ca9194e02dc65086a50ef216d4a27421787b2679ca6f92cf1296226c3468531066a08e410b85d92b9a1a8c0b481f9016e1016bc482e910721d7210bd2cf1296226c0b58a51340a1f2c05b83272f1200348d541fb82d2101456640b98362118c11983f90c7602e455d8c0f0656391472040b987b2118ccf381b104664b3c4a5889b129a18ec0f0853103f60cac2d99a6914062804302878b0f221e3c05c87ed0d46315c60b9319183a698c59840b983c24b3c4a5889b02d6354405c821707f60fd47f24605940a0f6423199e7259e253c4b5941920aa305c3b08605276e580a302c16b14a24b943e5941083f7078434689b5154610ac6e281fb1ad62b4c0b487ed19ea505494f43f9a59e252c48c894d1292206c6d483e51a9a112483083f908c231d21fcd8871b52322411c8d4d0672248c34683ef03c21c6c3cc8c8d0f22166cb8e86050a2640b407783f927fe3e6c926900e90374b3c4a6881b12760f946a6844908c2418463a49c388c2206420c493b87ca0cec6a6844920c2302c45cc32508563fda40dc23307b2118c10b970d09fa303a05cd2cf1296226c34686a90ba605cc52887d90f9e243405c893a903356d4b72816a8ddf05a4202d23502d50ece42284051d160ecc73b8a87128616cc4a58955129e226c440896b07ca0cd411c8e6b1ce21e1c3c894b716721bbc59381ed104239648ea806b15162cd2377c23907ca0fbc0f096e302d24e74af38b35016e1de4afd43b38c721a3474b86b91292252c4a7889b12d60ecc7498b268767248c46d833916421ffc153836907de078422b988707ca08e459a871b16721bbc3c8965d0c0a4cecaab80ef05fe182459994b70766025cb7183f919ee052238dc08907ca0414a5b96e3031a1fb461786d30db648fcb9b97ed0e851bbe49189c713861e6459c87910c0a4cec3d987b520d6206440d871b0dde22e274bc59b0b4e2ce4c778b349d171014422868d0466537c1ec84630362679c6d48e7713922c9c54381e1128616cc4aa894f110225ac19a82390a6239ac8d587870f225e246fd8b39016e67ccaf3813301de05a403596592f82130cbcc4405880a0c945824405908a3a2c5908b050c7210145439a691c822c9c0778ec2880b1014749c4611a99101658286b3164e115c202842b051e2cd43528e93090e380c8588aa5330656d4b5f9a3b053d3a4e10b90c89d1708cc2318b05164e10ac1479a69150e124410b879916721e448694e7786562a1a72cc46104720cd4a4f97d71cb139c607792ab2fad39ae3da87b30e6a1d84145993105e539660d794d09ca729440b54e418d1a02fc2d99876853f1a949088941053e0a74b5f80b10aca1b4400396e5096938be07c98a29c4f) (q (ReplayFast.packedGroup 6 0x5ac0e98b0115364674caf8a511bc6252c60187cb0856226c5e39a05066e08e41f280b72bf60ba41938773127d16860e9819517b116362d9949c8aeb1b74371879520b912fe0d28d96897b12f43184287845608941ce41ff937a0bca0e9c0b931e103ce2d9984a817303cc24380b907d612fa079c0b9034a074c10c80ef0aea0c7c079806b03fe21f44a7894281e702e41f581a503ae191c0b581cf02d218b4b698575066a57d4a2e868103b619bc10c99e103a603cc34686b50d76255c4a587cb113621140fc8841017e163460783f3260667a41438c2f0db65fca2c6c25900c2095c71086db185e30222bac0b907d6122a25fd75f03a50ebe4e9931483ff16cc09841d381e602e4b6981a50d6627c41d781ff13660faccf089b515621634040808d0b42074c0b493030aea05ac0bf802103d656541098b590a2a1e6430280af2dca12fc1378dca897f12fc41c82ee8b43191c0b581790ae9163607980b9034a075c0e7864702d205ac2bad47b0b5a2f4455941ff817210c40d292e1075e27c407996d30d1a1ad41f599e12b86024c19d9549239618b4323816902d61074a4f888b008e1dbcc2e81e90d9e1b6436d8213048e0a943fb8105258e1e6466a85c90d72054c4a4894b016e2054491889b23ba39b40f0857503fe097c213964d230915d64bd842718aa318c2c68c5c883b0014008876e875f0ebc34680b901e627c40d283e7270605ac2ba85a100d618bc0d283e72706678448a8335047210744a689132c3a2b342d6873d23a64a9c9f68ad30f962b6435287792b2a66c220ec6b90d6e162c2cd887715921a943bc95950a3a1074cd845a1817206941d796d32bea12fc243857501720ebc0d296d32bea12fc13780f31dc2168225fc0b92da612fa302c791136620cc56c457593e202e42ba848728ba0f9c0e78605073250443b081a5063e47841d7868d305a2b32302c0b907ce073c0c18575066a06942438219250a5b4c1d795f501e6168655b8abb154607ec22b8a6c8aeb02e4b6981a507ce0ebc07989f123c2124411c95f5097f2aec55181fb12e91246a4f97d705165e64140825304265fcca08441daab215721d7c0b913e21a3404983ae87ff1e7488e43af87ce4dc40438431034a4b849c1816b0c5e073c0b4817d067639441d78021335204041299a1b02a2162c35c894b23ba588c3e594112fe6154c6ee80ea875f4ed430981a525c2073c1d7933287a308ac36b82250dd21fc41ce43438db6531c61740f3817203cc1b4858f034a118cb6983e12c822754323995c81e702e40d284630432199cb2083e133ce4b94b69834313aa018407993852e4e286caea40f38d1a02e41a180f308c60f8497281db02d646744a5889b07a205a40fc848b066a02fc60443d1834a118cb6983e12c824a64cf381d32efe0d9437389a281e703cc55843438d6a02e40d283e1108a03cc231821901de4b940ed92992c82679c346934b19c20ffc0b5831f06860f448ce81691ba2252c4aa89571066226c44087cb0dba1b8c0fc94110f2a02fc82e858b026201ac8f085d10ef228121ffc1a508c633840c1834287a303cc97281a508c64a6410c964107c2679c6e889b510650d0e1f0955d2e7a073a079c4632c820f84cf396d3034a4dc46c48d9d0c0a69140eb81cf008e0cecbbf828b118e0d9205cc6b51096107405c83ff08c207b4aee8197042902e620e92cf129a224448d83ff08c207b44f8882108320f4405c80f3068665d4a91885928b651b40b587350f9605a43518d951c2617e48e086450e160b64b4c434387a202e461a40f38cbe1074967895511020ffc23081ed13e2208420c86b3068603cc40c434381720f441ff8461180a16cc501834287ff0f4420e863b259e253444883ff128a4f6c63a43ff8172124420e83d115624b3c4a6889113e20ffc4f880b9083a0f4424884bf18120cd434692cf1292253444899751236252c44d88db0b42115c944824917ad12fe3468ab1259e2534448894b11360a4c1ffcc291b1e548c61c816b0c8a12fa1e8d2d108c6124420e83ff13e21a3405c8171128a4b3c4a68abb07be679c2ba8335036214c4448891b0f7a1a8ca7b9607281e1f2c39a806b00ea0a2c11e823b0fb260240c5801f02c250543a583d08fb325e498c8a2f28291ef6967894b23ba5ccc0b54575a59e252c44d81710aea25146074663a3720d921ffd2d10cbe10744f881b108c6124405c86b3000614c4cf38003259e252c44d894d0c761a3461f8a1b0656078414985b318120cd433181f92bc202dc62e86a50ef257ec177823d24a250542b28979093252641ff816b18aa17bcb36466394364b3c4a6816902e605ac3518c5718aa1914b3693b718ba505406084771e0d197e24880b9156106aec6981ed0356525414b93de87ff16bc1ff45758872482a20ec7bd08c207b405c841d1042105c2ba8b1316422f4431c960b128605ac4a686a3123650cc3e5967b0c8a510c5994575a5a21ef220ec575083a2d146bb8b20883b15d43de81ed092202e49d380ef150e14dc5a28c1b12864e943eb816b1292252c331865f102637bc2ec8923083a05a459a86a12cda4e6c5999a0316711ef659387bd0fb21a8c2ba842703c21a34428841d166a250c4a5894d113637a40b4966d24262cca428c491150d1f662ba92b316891ef62ba858fa3be05aa0cac1790d1a) (ReplayFast.packedGroup 6 0x4d445f4407986d227c4414809f02d618bc346804d0d76252c44d91dd00f2077405e815912ae55e49fd85d72bc21f2c05b80bf09321bec246844311da486c24e84d1181e543c736415980f205641f3809f0b6605a40b5862f0d1a1aec4aa8881304656ea03cc4a70d1a05ac317809f0d7627c40e9807912ae2fb4346894b23ba18bc9fd84990f96226c0e981e103f2578405b950f17f101e60e98bed02b2129c0b5816d02ee18bc346809f0d762554440894d1226252c48c81b703a615bc23884e917f227dc4f980c1097a01e2274c56f02d2027c2d9816b0c5e1a3435d895511020f9c0e98be5065613a422b902303ea5f0419a8239026614b4b2f456f82d205ac0bb862f0d1a027c35d895511022534489894b12320f9c0e981a90ade2fe44fb89f301820cac2d4806b23c62fdc25ec73d097915be4f8809f0b6605ac317868d0d76255444083e70ef20cacbe0833504726084bc499312f31129e04f816b0c5e1a3435d894b1136074c3468bc7064f0a4c5f6415993e215bc253815907ca5f041938c1f066a08e401d821709164934140415982d618bc346809f0d7615bc0ac83e503a613f45e3456f82d618bc04f81d316021a3435d894924120fd22b6c7ff321114b62da8ffc89d3045c0888bfb0f321e44a85448d82d618bc34694a5013d0fee593885716410fd6ad88b2682b32534448894b1136252490481dd02e6066ca5399d93409027e0b591df013e056455843459d2e57420acc16b23be05640b58345233a252404f920903ba0fd20acc16b23be056422f83fb07c2627a1fdc09f16260d14954816a82cf036c06a81672e090fd68cd8c34868b027c2c7821b83a62f620fdd19b163d06ee8cd8b20813f05ac10d919d129248240ee8159013e06ec0fd421b813e074c54d41bb8c5e1a341d491dd2689027e0ac816b0c5e06ec8ce89492412027c0ee821a813f05641a2816b037646744a4920903ba466c0b5836907de027a1f8d4a12b2603bc18180fb0636216ca0c8b1915b62c5a04fd19d129a2c845128a29013d0ea61ec834d2352117c976847d1a22006c69a434588be0f6499b816b0c5e46744a591dd0d1a0d34ced91a883770ea4b80808707ce0d140b5862f03a61a3435a809330320cec0b489dd108a27e45f287ff07e22fdc4e58083178e008419281bb2e7e24844a78bfb0b16170c4b587912e0e2fe21f8c821254e55543e58bf912f21a945e391c1064a64921d4c34507ca0cec1a481d3138e2c021a4c1d317c90d160b581d30d1a0f641a6862f0d76252c8ee91a913f2344210dd8191a9a05a4224957907520822102c6b52d6507ee8cd8ab683771adc35c8bf70b365cfc5fd4195851e0c946f6415b8b4e574204fc195013d05660b5815902b6477c61f415b82b607740ac816b06d228cc51b8abb0376134404f8b271aba31d4ade84491a99027e8ce894d1122252c8ee889b129248240ee862f02e629440cd94a7340a514ca36809e837728e451a816b233a2534489894b23ba252449186b519421cf42d68195164e0f9c2718ca70376340465441bb810e16e428e8c8f207e2114af798190d9a47fa0cac73d27e1027e3e781bb3422027ccc9803110c6225c42783490ba9056e0ac81d317d905660b5815902b607ec8ce8949129625340ca8ab12412248c44d91dd122654c461a83e11aba31542718c5d0b5a657c63681e108b634047138c630bae63bc2158c0883f7056c0e98bd9153605e45e8947b17ca16b46ae8bf682b716848ce894d032a3d3c9888b1282b305ac0ad8159040a657c570919d12924824a988ab707ce078410d81fb08b60d14af28acc868b46744a492092b26182c304894d1226252c8ee862f0d1a1cf42d684e3254e13847138ad30f9612646a99578843746744a689131296226c1f3862f0d1a33f42eb81cf256201ac3268acd0e7a16b427484eb0c0e388a102c16b233a25249049531129a244c4a591dd07ce0784102821b0856302c19c89cb0916320c224873d0b5a138c1049593331a32240778344840b05ac8ce894d1226252490483e703c218bc102833909161124104959301de0fc439e85ad1c4e6634727957887e341fc6ae8a5730325e843d89a1a840b0f9c6ae919d129a244c4a591dd1292248c90481e10c5e074c34686b5040a16b42718845043610ac1008c1d1a02389c610957927f616e4638421b99fa6062102cc1708b618b20acc15b07ce074c54d808713e2056410d8205178d086e0e983e708562f942389629228105660b581d30d1a35745fb86b70e7a16b44a4894b129a253c49191dd122625ac0ac833909c62fe435298ef01be1de45fd82f30f221fe42b7856d1116476a0acc68d03a62fdc35b894f12d6252c46185ad0e7a2f1c215828f064a385c0ac924728322fec5fc87610f0e1a9428e85b92aa21574c9088a12209056e0b58605233a2524904815b2b3a2a1a0adc60502d627c41fd919d129a22444a591dd1136252490481e10c5e174c34686a902e64cc40cd8d61294e6814a29821b07ea0fc40ad842b342200c404f848d0932242c296935f10de214c53192c714010fee0b589f1233a2534489891b1296226c4a4920903c2174c34686a92b66116c07780fb2b262ce4305862d160a3a5cc778b350cbe5e2cca294bb0b7a243492883fb1fd1197e2eb90271c4e16f4599462d88560c94597460583c2))) (q (ReplayFast.packedGroup 6 0x7de0fd81f686ff1b3459141fb83a607ec1afd2ad160107ee31c81d329522be20fbca851506074c9568a7e82270fac57940f381760a9c07983e513e21d2c26a83df0006044c0fd8c928227067c0b885e10c5a06dc32087ff0226505c447889b11aa07dc060835f06822c2c1c0837f19e21f2c01b931929aa33921afc62d079e32ba089cadd15721a649c840f387ca02ec1ef800301e6044c6ba8b80822702ec3a583df01e6000c26a87ff0ec6044c1a080bb090a59041af865f0cce401a32fc7ff0682067c6c799b9200e2e849cb99150d122eaa089c65f255a044a079c0f317151d8e5498a912c7a2a323a5c3e50e960fac4f88b41161e2c8c1ef869903c2493c58e474b87be0fac5788aef15c62b9ccdc8ae48df7023c2138c6a8de3109c20a46cd884e023a256c157160d090e12180070c861a6c256848c8d731ae4216808e8d731ad420a843d187d1aa63458b82879f2c8c1e78c3a81e72a345c68b7701e62d92345c457171d199e5de8b8b08522dc232fcb53177a2dfc5c588e516e118b63168caf084e31a2316c43d085a30ea302c5830b0a132494745f1812a16f42ba45d7904225e43519a2d0bea47043c7832180920c822eac393301116a69ee91bd294d1686589858f15e514de29b8af28b3b3154b918c5c8b1f05ac0c795868a6f14dc20a458d8a962cda2b7c7e7026514b66318c6d182a3172274cbad0ece2f021f8c6af2dba4de21b8cc6315621c7462a43498f8a5e420d7cb0117ca599c5ec4157887a105205dc157108602ea0d5d08306e244d205dc157090a13543c280bb066a0fac1f283df069259f42098e490c86278409e869b066a07b47618a2125e6536c41181af03565a04cf68b5904765a14b6c972e869304f45c18a9516ae0cacb3f415782ae02ec5df84d50d4602ec1f583df15e62e0cc3e8ba30c8a4a5c0cbcd9530ea2eb20abc0bb00060f7c5df8b831aee2f02089cb4916aa1ffc3eb868b335a4a9c5b4858b0b362d345a78b510c8a130c0ab40bb832e210c08980bb069211846004349832e02ec26a86a31042044c60081ed082e0fac1f285f109a9065e08980bb07d6000c1f283df09aa0d2420a843d168a05c4b1a8c0325e6536c0cb965b2d010d2605d800307ca105421e8d0483f710f41e74113890a07ec42181fb0176000c1ef834902e2044c3e596092ef50d2605d83eb168507ee24280bb066a0fac00183e507be135420a843d1a0a190c09e967d13c2392429b81710d36190c357989731a6080c2ec9635282e5dec44687cb2412129cb409273294e1a04008815d20de2b5cb3991c3337e540c97c40bb86920fac00183df01760d241f5800307be0774b288943129248241f887d703f50fc631c965132b625244a6894f2412246c4b594f528660fc458f40bb83a602ec31d81d30d1a1aec4a6891b017605c4aee96630c1644bc5f140bb81762bfa25ecf79205e07d476e434987d6000c1a484bd0f96074c3468a69160112f6242811389aa1a8c410833507d6000c1f283df0225129eb3d923d2cf10d261f5800307be129a089d1c112f2044c8ca834882271a8c8e08821202259ec32281131c3e5e442f386db00765fccb2b4113904225e435191c10bf25664c75800500120d8c36d825702260a12253c63903ba656c4a492092ca206ea246c8ad06e5120ea9f907e8753675ca7f4349a6c608ecc04997f120d086ec6982ef05e60a5c14c823b0dd6479429841f988ba32220bbd8d32eb105b617e8fd482b356d4907858882670ba417982990ef502f62ae95fd0abd027e0e98af91796599c5ed407982d618bc346809f0d762554440894b23ba2524491920900f227c42d980bd10424f0409980f50656464cb238e4112a6318c05b8c0918ba25e43bc86a50a3a1f2c8ac41338c5e1a3435d894b23ba4f0410d40bd8c5e1a3435d894b23ba252490481d32782645c5ec407982d618bc04f868d0d7602f403c894b23ba0ea40998763013e16cc0b5862f0d1a1aec4aa888125b23222099c68d013e02f43b189f10d4a05ac31786b50d1a027c08b80790d76252c8ee83a9017a252409985b303ba25544408c0b1c261de43e597a50932591c05b926d0ac215942da85112a723232099c09f017a02fc34685b303ba07f205ec09f0b6605ac346862f0d76252c8ee80bd12ae1f2c0e9811700f227c41d4894d112224644108133091a384c1a4952316020f9c90b8239066a07fc3b08bf90d1a568a099c9570f961a3431786bb129647749fd89191136074c05f81f90cc25fec5fc868d017e163431786bb12aa22042d9833102660144015894f12d62534448891b0d4a0d2442095230ffe1d840b6982d342a65c205ec1d300f205ac317868d013e1aec4a591dd075205cc58083e702b205a40bb83490ffe120c24683e704720cd405e448d83a62f1a241c68d03a616cc0b481170d6a2fdc2e892a70f96178c1d1954122c607d479597c101d105de34681d3013e05ac31786bb0b6605cc58083e702d2255444080bf0662120a0b6c8072e52642a0acc16b02e605a434681d30c5e027c03c89f10d76252c8ee83a916020f9c0ac8e130f965e9424c81d30d1a1aec580894d12360d243ff8807254e1cd4ca08bf682b305cc0b4862f03a62f1c2d981d30d1a1aec580894f12d6255444080bf0662163409980ef00d6550c2ce8bfb0a3a471c37892f4817b) (q (ReplayFast.packedGroup 6 0xfc636794c71cce36921b8c239013e0cd4176c53516d6527c39f86490d5e13d40488e67031a0eecc13815d0c5506d60b585a10bf62f62099ce49017a104a033c17b013e211419a81b5026608f411d83f1082a05ac3fa818f081a163c1b880670fce1f5425e406785da0a24030806685db09741764371813614b414486d928ee1cc41b8915d0ef6284220ac5d90c86105447497b10a5a387c66b97ad05120194917452d8136617220ac6430bb21abcb40927300220574a819673051110363fa818f0a810fc6422817b036a04cc11d823d013e0cd4ac8848b08c2120c4af841507e207bc20699d72d025dcc177441592be571c5b9858f0a590fc64af86490d5e17643c2869b2cfa53fc2dd81bf23d20bbc47480e5002e5a02099c335013e122c23082832e6e0a2c36788e90e5e1cc4345818f128e0fc4a9580d32e361bbc09943f192be0244bc181fe836b0cd404f8845091611840bd81b50022387c1f8823d04be1054abe87432d021c84392816b0a82163c7cd811122ba16722a0d9b716e9105613b8e1f108a1ad44af87e70a82105421e913b0de11506422895f0c920cd404f848b0c6e19bc20686c505de13e4bb996bb0a810fc60bd81b51c3e001419a809f108a0fc4abe894709d215bcbeb828100cf019c377d1ef06e115be13582ed80ae01748f782ec89d35e140ff43f192be1d042b741b5866a027c422848b08c2120c0bd86b509d2105421e81b5044a08f411d827704be490c3778277044a120c4af873f23ce1bc42ec869b2cfa0fc2378d541301a14b20dac483293e09ac0da8ab501365f2c01c82f31de63e6a274c335013e21142458461090605ec2748225047609dc12f92430c6e1bbec2e87210e4a3e6c08897bf021602b48ae978505dd1a2eb40927302ba47c231bc23d044a027c422833509161184241895f0e7e479c31b87f507765d9434d83f187e2106a31bc84512be0cd404f85410bb21a6c1f886ee8a83333c0b544e9a93e06d4a67957d0c6d06d6135895f012246dc39f81ff026667943a9976101ca02943728c5b23d105ee04f8845066a1abc32596d309061d8c345817b2b2206d411e823b24861504274895f32f60264cf094350f321874360922d142118fe54b8aad2fd22aaa296c52d1561150647486f10fe913a604f8335108a05ecac8864b0ec65b4c241868b036a08ec921823d09d21ad420a843d0c7e5a3c93981a302d6008414b854105de3f4c2ce463fada6120c325862902d605fc68a80211fa618fcb0946298b3a616c1b841b5813e0cd4ac8864b0ec61abca4f82832e6e0234397873103965a3c0d18021052e0bac1748fd32f0505ee04f83352da6120c32587630d1605ec112823d047609dc92181cf03ae068c0108193052e1bbc474968d23d105ee04f86af066a192c0bd96d309061d8c345949f0c5202640d181b52fa2268c14b82eb05d23f4cbc2468b84725c0448a949f01325f44010829705d60ba47e997852f065cda274c09f108a192c3b183352da6120c34584e92b2223a43fa9737047a08ec378d7650de11d8e040898e8de3490c8f48297299513a604f8335108a1a2cb6986f1047613a43b14541852e0b9c2a097612f060d8c8f445418d3a616c1488541022202d23b1cb751af22e8a274d59109061abc4af997b0132020ccf09435114a2d5c08892430c3a1b044128a9509d233a23a5c69116ea1f7c9d546f18d5e0a0cb9b828b0e5e1cc40e586368d17027c19a96d30906122c357868b2fca23a43fa97772afa0eec38191e70d361bac4af96dd010663943e181bf2f391a2e04f83352da6120c325868b044a08ec13b81cf03ae069c0d1802103260a5c377c7852d765d1c44c863f05dd1a2e04f86af0c9605ec19a8629034e527c0da8637928e2dd2314c09f0c961abc19a968f33c2075c01d808103961c9426797f330b607fa0bdc6290c3605eccf086d32fb1114e0e98ab7153618dc566437f98022d0c1bf94368437114c10d466797aa2f445f0465f866a027c2454635874605841ce462d8ffe2534ae589c2895b2d5c90495b1171d0fee2d994b0879f00149574381830e1bba1bfd06111510d7e0cd88a9112218d20fdc3352ebd067ebe78c0081e7184c31381d681775e541ce409f81e6135409e83eb00060f941ef80bb033e027c0e9808f084e32c204fc09f0d9a2fac59186412f3e636204fc09f128a2c844a2835e813f027c593419f833e03cc26a813d07d6000c1ef80bb177e2e3c5798b830c722eb408386a91292236cb0d419f83f603cc19c80df0ef257ec13a819f1421027eb28809e83f71354079813d1089067e0798339017657ec17782731221044e3d7902880ab18e49828895020e64fc02a8bac81e703cc42180f300060f941ef819f02261ad405d86f118e9067e079884301e60fac00183e502261ad405d86cd0d6a07dc0cf8cb30ffe4eba0fbc4ad1649044e08983df1705044e079884301e6135424283eb00060f941ef80bb2cfa2e3c1a08bc108521a2c89a40f38176044c1ef83e5000603cc5c181f70d9a31ca0fbc94503a659445ed40f380060f9426a811301e602ec0fb96670d9a05c43518ab90c824f6c44787ff033e21749c98c9f0f96191494b930719461264a9241f7977e044c07984d5152a1a8c6c78ba3232e19146b2411387ca02ec08983df00060fac1bf81d303ee2a0457b863907f5) (ReplayFast.packedGroup 6 0x4d9cc778bb483ef2e0c22c8b56819f1a84d16409180b2211409e809f06720244c4e846308c2105406783fb03ee21121fdc059108a04f41fd809f0122627423084630672105406743fb813e0164048989d08c2211435a86b900b2211409e816b013e0244c4e846107f62e3ca898b7487f7027c02c8091108a0fec20ac093192107de0fb8c6c87f707dc57143f195e62d5c31d86bb12924824ace8b8e86bf0774c5341b586be592a048c1b500b20ce404f8845027a122c048845f07f6016419c809f07e10fee42281b50cba01621facc01138e2f921f8c239042e5dc46fd8db52ed62f2406f90b28123024402c8339013e5d2a048c0590672027c422848b027a06d422f82390cba022404883f12e6e46d4bf980ba839701640e585232975086e31c906111522534c2794608397016404b81ca836b086c6368059108a04f40b5821b07ea06d45ba43f580b2272cb4a859c843721140fbc059027a05ac3fa8339013e122c35a821b02ae023c5e8842707ea063c6b981f708be2c7a1fac6b5011e109c5e8815700b2272cb4a83f508be3294b908ca087eb3204b908c868437016409e816b013e1fd46678059027a05ac3ee89cb2d2a0fd4c7f821a87eb2e849b78ce2843757dc02c880f0e95059ecf383f502ce086a1fac5e701b64b7a1e7c95910ee1f6c56543cb81ea03e45a843c9a6ea1cca1d9c6f7125d0ea64f6807914f50e065778b230d9a2c3a19ac239066a2efc53d8cb123560784bc48dfb016e1b44062816b042e68148eb819886a31bec65842ed84720cd4bc482e92c721dcc8e682a482f31a4c9e0817923b1090e506951905e508360d499dd069a4bb4b809353268e09520fdcc9501722e0a0ccc7cb0fda313a0adcb4301722bca069c6330fba05e4af6405980b2027c0fd405981a601641218a9b01722a52069c2ed06a2034c1c080591086056c19580f503ba080c02c975719622d0c37d9939041a33cc19a87791e7a08e4bc4811105d603643cd990682b70cac07a805902b6210cbab8cb1327250c437d8cf311561de443e95e52f12339c05b81988703034c02c837190862efa1a8c0d300b2090e4218ade81a7056c1a8820301a618e4c99894912aa482444084ad00f2080c07a83fb158e01acc0d824286a3016404f815b05da0d0e54a8abb128601e4346845b12964cc444d8a8726964e14b6f8ab085db034c0adc33502b6027cbaf415b80b2210c32f8449156e0bb456f8639152a056c56942ed95be068431c8a953356114cca680ef238e2b62106c20d19cd090e54383f51601072ead58ddc819f08e41a1817b05da5cda033c1710c8216a202cc09f066a0164baf8ae080b3072c11c809f066a211402c82d100ce190c2ec86af04860dc43f7865f08be0e04241878512be033cbe8952b23ca5f620e5c09f066a0164168884500ce1a6c32185d900b21abc19a809f09060f3c0e587d30cbe0d446e683a9174e08f411d91e50766462ca7f82ef078b1aac15243b38d5e257cc2d95032fb20f121a8c78507661b6c400835104760f2420a85bb2f590f26609869b0c861764357966d30b6290466e83c587920a221d4c69b0c860dc41d4950318320a2a1a8d2730d36190c1b883a919ba5e620e5c3cf108a019c3218059066a027c64b966f03521d8c0c2817f2bca122c3c297d10042033c11e825d039649d453383d283971e1434d86430bb21abcb5d8d150a9614fcc2d80d905de02c434184470db6200426781ca819f2114033869b0bb21abc19a837101b2163417495fb2d76033c3ae4067866a01640338ce106a20f1210bc239066a027c1d186351792399c49582172f025e221e2c06704720f3c02c8845066a027c24583c52ee237ec6da976b16d6257ca679798878b0e8c1ce8e67078e0f141e1803b26710d464228483013e019c1e88239079e05ac02c86af066a192cb3789150ec605f4af283cb05065324274848d073a1a74c2d8fd306a25e2417484470eba1e6496d87d52a0a39ba1e5c09f091606a432583cb07860e74bb88dfb2ed61c24917448d908a0cd404f80592cde05a4af2806702fa192c3b1891509060f4411c83cf02d613a47e997890ec220b2033c8450fea05ac02c86b5066a027c2458463091a019c667448d8fea05ac34886b50c96325cb3781a92bca02340b481930c5205843ef815706de09741e987fb0d2a2e8a1e7c05901a70cd404f81d880cf163c29b8bd928d22ac202cc09f108a019c0698239079e0e0432185d90d5e0cd412183710fde12343c2895f17fa266cbec8059299d12362ec8239013e0e6cb71966d02c65f644cd43818c860e021e7c0d30472019c4228335013e0d0c0bd973712be14d41e78239066a027c4e797612ed630ba21ecf83210a178c84744298f52441a069c84500ce034a20ac69b0c86176435783b324e61b843e097610e7611dc17743718d36190c1b88007091910360478b7481a71ad4069808f0d522caa069c40d01a62dd2206c429087a2e3a1d4c5d90d5e59b498c8dcd2eee55dc5d382a5250237ea0bdd7370e865fccbb640d3885a30fa033c84502f6019c11c8335013e0ea406986430d36090c4cd960f0e461c9c66d828081a708e419a809f081a37748a780d3299e36d4bc4440d847214d45b58a5c875308e419a86490122090c4af83718d361abcb9783a906e5024611c8335013e0dc46ee80912e6e)))) (q (q (ReplayFast.packedGroup 6 0x25242868923079e1664a02863e820f06a41f0845f33ce01543b1995d020d045603c89f10d460154410845f07c2679cb008647035217640e9848b2ad65c9c3b182630906041e92183d500421064310829b18dd02ee20895b526b9027e383920681235114834406db11e281c53540599c4217b47ef4055820e08e408a80592f420244c43812d29be0ce404f82d100da02ec4218055196229e453d8b43180233ccace83350a02229c36c825119f647746fd8afb0992066417686352e0904b602c8339013e045408389cb091608e404988492f320f0c60f4115822a01b408383170122016419c809f047204b42ec86a30fda307c61786db0f8a05ecb9b8645012e4c1c140949f00ca13ba096c1070472024402c8339013e085c096883b293e37ec04b86d902f504b60088b6b2dc5045604f80590672024408389cb091601b423881a50472024c248406d80b20ce404f81d9017601b40488843035e041c02a80590672027c245844906fe3252036c091020e0da4421805514f601b2083c11500b2024419c809f020e0b4405d884300aa1bec096838117d630ec6f88ef6825b016419c809f03b2041a08ac0590122041c05d884300aa176c1a84107820e02ec048884300aa0d42083c0550122210c0d78c0100aa0244421810718d601540488843035e02ec0cf8ef71685041e02a8091108602ec1a880bb022a05ac04881af108601540838666822b016404f809113960ce435186470bae01ec41d81150486065c0bf96c702ce024cbe89a3e820f02ec0b580550122016404f88430672122c22489cb3032024c43081692d5a064ca4f985d03de058411e86db2eba1fdc16d8e13343603bc0838c31190a5c8463f410797a20d7c6288c5919fe229a05dc05506e2024202ac09f00b20ce404880550176041c168812d00f2056c0dd87ed050e0c5c35185d91286252447181f703962fb44fc81e12f4208e4ae68c1f27520cfc06a978905d20a3420488130eb9072e0fb812d00b2024419c809f020e0b440ad89431292482402a80bb00f206ec3f6828729be1a340ee93312b2608244e4860b01de03ec59c81cb22ae2cca0fbc12d00b2024419c809f020e0b440ad8055017601e40dd87ed050e0c5c35185d903ee27e4bd082392b9a4ea406a840483ef116c096805901220ce404f810705a2056c4a1894f12d625249048055017601e40dd87ed050e28e459394a7310e5e8411c8ca70c6a169cb828a75167506ee4a18949241230fc589959d17b1056e096807900b2041c32396ea825b04b4083815b00b2024419c809f05a202ec5798b57171e5adc90489492e563f3c8ce8bad174611ec0b5415b80b20ce404f810705a202ec5ab845b171d04b602c80910672027c08382d1139604b49a5816b0d0e2d5c5d186b71292252c4a6892323ba244c68084e3176a63bc5d64107813e016419c809101760fec218810703a6250c4a4920907ea077434683450376621c4e381f9098231d2083c059013e02ec1fd843103ee627422486390d6a056c0fd821b175a041c2d38949129a236c48d8bd70d12695449c82490e6a5f1c5d1421b80b2621c04841f795e62d5c5c18b8f03ee086a218c3fb012201644e5934b02d601e43438415abee455c5d143fb8176015402c8339013e122c5ba81d308e104b602a8b748177016419c809f03b202440d780bb07f601e4351882100aa016419c809f1286253409687ed273e384c3b0841507eb1ad41fa8b00882b250c4a7896b129248240ee8345037607e4a5385a7167504b65898c3530fa04b46ca43fb812206bc05d8055013e2bcc5ba89ed13d62d5c1fd816b0fda384c5d68b3102d24ca48998b8287f718e402c8339013e1a1c8ce894b23ba11f48ce8af30c7218b45c141af80b2027c41740bb8122015402c83390bb6272c0d780790d1a4d2c2eb87cb18aa6684953406d80b2024404f89cb0672122c036823901265f44bcc94f1050202ec39391aa835f0164048809f1396176c02a8b7517464d2cafb85ad02d61a1cadf92a7129625343e591dd1226384c2718bac82cf07c414b975c80ab06bc0b3805507f6109c04f901287f7074c593965117d906be048805502ce074c1b480590672027c24581d9089206bc1a2d331164218e41a2416780aa01e40e980590672027c323848b082a059a0cbc64700b2027c9de98f282cf5bac238411580b2027c19c848b01be63bc1779a1b022a570a02ac43106d2024402c8339013e065c16889ed13d62bcc5ab97550c7605ac351987d1746191402a898702ce538c5d6868907e1059e35189ed00b20ce404f882108be370c25387cb1076202c3fd922902cd065e21886b50122016404f8197313a11840ad81fb13da27ac2248b8f0c76586c46e88e111b64774982897d2e66041c49c816b175a538c5d141978862024402c8af317060fecbaa8d7f2bee05acc8a86a30c8a065a218c059088e0694970809f08620ce4245846313961ad44f581fb174626743ff8d4b02d5111e02c809113962e8c1fd85ad30325bac0b4864728f605aa20ac059013e0ce40ec809113960da4c0c80932fa2218420a85d70c8e05fcb63807b30ba1b74921848f0ede02b4bae441580b260640b4809f06720764430809306d205acb568193293e07bc0b0975d05b6054c2c5947a87f72e0c5ab8ba3034257dc31c91572692194c344897d175a) (q (ReplayFast.packedGroup 6 0x55c613420582de20a43068c2482df2d840e98bc716c20134608803718164d545b040e981d230940b78b61040a27c44a1894d12360134608807903a61a8c9aa8af510b236543228bc2840b0a0c605416f81d22d840268c1102de309c9a58079184905be0748205184903a61418b6102de0a3c60587ff0c9601340748f770c66174c3068c11181e5c8c2b696d3183a25f45e3985b03424d9c610428f981603a4306828f12fe47749be8b04851f183407487d528b62c120b7c04d01d23ddc30687d50d32304421694a3287a51ac0b48999132a246c0b7856d160505be074860d102e1f541f3816f29ea302c30680e90faa18cc49a85e51eee13442e987ff1062134c44186ad17850a0e5b0828f0506303c30680e9009a3044a51943d02d259bc582428f96c20134608803718490a0e5b0804d182200dc1ec845f266e634c1a692ed29ae309430688291ab2122cb66825907360a0c09e848322650a0ebb88bc90541086e25f820f01f903a610d80e915fa304409e8aa281d33ddc3068283022e03a4414878116c24b0460e42838c8612820abc1571811086e0b58c11009a2d720d7c31f035e06ea10cc76b042f32fc0268ba8841301345d242018d461fa44c584ab0e2907f635197f083ef01344f541e7877a0ee4209419f845257e20ccc419076a5d720adc1e70bb2191c0d494551bbe06642ec86470352079ca2a86750ce613140cf88030db21b3c0cb934b00aa0f846cd803708be10641ea88652d3e1cb40fe8d3f02b60c6c6aa415b8cea19cc338815b1c6106660f388030db606a49a5819907c26084bde825107a506662ec8647035206640f3c8030db606a49a583e304a214c41e981e7231e4e120f3c84b033e0f8c0f3826f192d079e0cb86cf0c8e17640d495e3040208240fb880323e213341f1825107a614c436d934b068e085cbde81e6842f0f8c40181a904a20f4c29886df0dba58042058fd305e10826100833d033d08060cf833b320907f65e28d5483f310e4212842f170907de351883b0ef212ccd1641d981ae148472e419f8352191c2ec819f10360f8c12881d92c4a0a0a0ecc80303521764323825107a60f54af186af03b20a0c14087210e7e024c54e85cf1cc2382c1808dea83b3348c6ad96bd08164a0a0cfc8030db606a4323934b0d4617640cf81d9238217d442097bd0ce64a441f183d283b301546ef85d90c8e06a4401862b099a4a44b1286df0dba1b6c9a586a307c60f4c144809303b207dc0bf97bd1fa6208423b41f78352176432388030c561334a2a86df0dba065c35185f331e6151c7e981650e31079e0b7846c83b3191c0d485d925220f8c40183d30a62067c36d86d926960bbc205893d0549072e0e5911922421e7c89141cb83961ea43d1912683970ffc88d41bba30a1e9c3d69188835f1e943d79186833f1de402a81970352191c35185d9033e0b7c41d9a2d0332602a0cfc83b0ef201540d486470d4617642fa9a2d064206666ef9454832f1a8c0d4972682f7074c047415b8c8e5b9469982c91b9d0456128979a8217042c16582c91db1042e76282cf1f9102fe1558ebd0bc63bea05cc2c3056e3e2c2f190b4806f0f7c05f833b0916112408a810b00f202fc2fb833b017200dc45c8bed26622c9a05fc9f10172042c08a803702b605ec1a181dd0d1a02fc0cb8ca10b5e07f20cbc68d1a3505ee54d8bed134e2fda0adc0b902161a3408a80371286252c44d815b064e2a6a0adc03713e2045408589431296226c03c834303ba1a3405f8293234e5a9cc548c3e8217045405c803716ae2e3c0f3810b152a12b4147845b064603d44a4831d25d2669c97b8787176a2eb4c838ba2821700dc4f880b902162bcc5c789ed13d62d5c1f8959d0d121a1c9048bad02d62524a718fcf1745042e4f8833b006e2e3c08a80550bee6064b758d5d02d605a43088ba30b5a1cf4aaa8bad051e0c946a3810b176a16e485b4159849e4ce208ac05516c202e402a8037040201e45e38c0f2662250c58289490bee4824ad88aa2817302e42318055006e2e3c0d8821927965c32085d983053d041ea0e82ab1fd9016688a8f950bc6449201bc03708be0f7cc4f404180820af4165900080833ee41628fc8806f117c01b83d9069a4bb402a93372eea535cae78bf331a65b3424587cb04b20e6c0b48957226605aa01bc05908be01541ef8107022a010401b8259079a159cac1818f240a66da020c04116e900de083805900824b441ef845f040a015435a8fdf1c42063c70f8dcd0bde53a441d883d006e042c4e895b5241e15942e690190b662a5208ac3df03b1041eb6983df00b2010422f848b09062dd4083826f04b2159cc7e410787be06a44108fdf1c4205a43e5883d12ae05ac2ec86472c025c9c08340bb9426411a02cc041040a2f02020c07908be081402a81150176309c1ef848b181200dcac182590acd00de61380591c4220ec61388210d46129c2f08fdf0bde179c0208fbd203a405c7668533006d02ee1ef80ba825b3b2c76782bd1d8902ee03c89f11b861a8c410845f31a6074c35a81150bb201542458483025a184430b86452efe159c2988259017664ec53e91b1154a17441e78c32825b074c24186a31042634c35a85d92b06129c41d993b1b0656d4637834b2dca0a6c3ac8593082210e41e693a104c6093c13288d102b2490c4fe89430b9a) (ReplayFast.packedGroup 6 0x4af423881a702b1026e0068153029267b407f81fa802b0fac19d805501d20224421848b002a06545c54015806e00542384089801a02541f580932ea60cec4ee80550112210c0728821010e4d2c6ac809b037e5f843528223064e1e6402a80e90eca0e0a193c79900aa0c9c0744383864a400a0dfc00d07d6020c04a80e5269605ac19d981902fa024c4ee808700aa03a4421815302925f5ccf680ff2c5a172435288410ec206fc193c07903f70c943e89002837f2efc3438ba3064a60b45df409b801a606404a80e502fa35640438093067627740fd924300420e34bae80a7064d022600683eb01265d4c19d89dd00aa03a442286af0c965a54c7f848b0ec6570c3c0809b0112068c01089210b7e1b040df8106812b02541d480c3b1fe211204ac36901860fac19d848b06d2210c049981900aa02540748d5d04a217dc22f888707060a741c2438380aa58b41b495812f8603a401b816b16be0e0a1d4c36901870cec06143818702425415890e287030b2c15c905a867b24dc19e82cb059e3ba21bfc565028a15721b8cf7d20c50d7e31386172895007e1b4801e86a3483c0b7434b97de01345a74347aa5232e42cb8cc4868b2af4cb38ac28687381ca1c8d6c8683417c1648f02867b424c1648f308673042c2c94335a04e0b3c76a432785420522191cad50646166c2cf8ad086472b5456785b319d500ee01d96f88643284c82042b5856a07de0fb8a4a863b08a4112853d2c6203a2175c2eb1f1203a215ac05501d2285c190822904560cd420983390dca089436b831d067a0c8c1939071056a1df485f433d801a08a411584130dd21b9400e800b0032089c36b84892456319c50e433988761094518431d8452089402a80e92c623e2436b86e506421e0c2ac8a170dd25a1418e43358642285c02a80e90dd208a4112822b090e3e24242968506dd0c861908a17090e01540748229044a3e24112822b090a0cd2190c321045208ac2098a348643285c02a80e904520894115842506420c8c1939071056a42fc244833590760dba193c323142e0154074842507fa12248a04323942e0154074842504521224860432180aa03a411482251f125ee4114805501d20894b188f890ab2285c41d831d95d22a7c06796c885e3384c07442ed8d9e135a168c66d2c850a8600682292bad039619d80e5006e030e1f580931ca2026e02a83eb06766064049809b012a030ca4f429fa4ea5ef43e3884083f70fac8cc40e78592416a072cc6b1086038e6698c4c81875d14caa409b801a003c20e40958512655c140401b80aa03a4047843f085630ec4218c3c802b0fac0d299e12da600dc02a80e90d6a0054afb81fb171e2e8c5ba842506824d248ab897d0cb2195c20340159b0a05ac3438037082900364f68015001a1a8c00d8493012a18e401b809b345a1f2ccad894d318a28aa04dc015001a3cec00d8095006e18e4cad894d14b228ac4e4891b12710256006801b108629ea00fc439011d006e00a800d0d46124c00d89ed009a27bcd3a81d3145a291c6099a7f030e282c0bd401b840601bc241400d8136003404a86e30dba1b543bd801b0be21d0c0618a3b149228f42d1873d0ece007c8c140c3809a1b5436e801b0be21d0c04d86e30ef6003404a89e713b61d9c4ec9201003f16fc426401b8daa026c371877b001a0054249801b003e304c8c582ed0186292451e92c113ad030e02689ec8137005404a88fd003f2134006c00d13e2015407486e30daa1e0c5b1801f14ee279452f843f0eda031c790401f802a124ca13829e801b015400a809509260034371801b0daa1a8400f809b01c5007e00a86e30daa007a04dc77d2319007e35082d0802b005436a809b0dc60c843bd401581ca0bc404a8493001a4f5400a97db29de603413b827d03fd005606182f127aa013436a80952b8e276417893d501ce030c026800d003e006c00a831d26de277a073ccd101850396061809b054227fc36a86e30f0603a407284352055039607280c385e2026c04a84930dc61b540738a4914e2015407482a10f0629844ff927713625f9c0618b791e5a16ec24d8a5485430bc404d86e30daa1df49ea40e781ce239caa580e785420c840738a3c86430bc404a86e3092a1b743ca915c85431b5404d852b0dc61dec17886e70fe2025424980e706421d9ca77980d2b8e51fc13e912881cf1b5404d86e30ef60bc437387f1001a006c02a80e913f60a848bb90eb056e3cdc93b80e68643290cb918a3a81cb0134072431d8136003400f801b002a279c3ea89de85e3026c42240e593ce026e4f6804d149a27b4072809b00aa03a403c84830aea025437186dd0daa16e42de8a5f0efe2d8c3a18a530ed6031c79940e5a4ee120c04dc09b0752210c04dc9ed063a291c19080952dae0bb434f9a75001a007c0268a43145a03940c6809b05e10c8604a85bb0ae9026e0b981e1009a003400a8a3b013636fc03a8a3d1d024f543bc933481cb013404a96d705da124c006801b0c96616c72d80e5147a563451d431d83a627b218bc461287d0bc64dd804d136d0bbe81085e3202d0bb64d0804d1359041e083844a85a31df47a8429f8dc6006c150816e85373bb417780e88527015419280e8851f0e4c879428385be5192102ca1320563f8c2118ff682df0bc44e880e882af2fb422a8c9c81d32d84074816f040a))) (q (q (ReplayFast.packedGroup 6 0xa6014822e888b2d940268c3688871114026844288c353ac75c81191e19116e894911f0f5244920ddc45b19362e5a08ac70d0bf5022637b925880375d7420c84652d19000e08a8293000616e4082851d14ca323c30294b70c76157c3138c5e8007045419d879900061d948014003822a021c02a81d3003e0224352833b0006122c2308325003608fc0dd87990fa243f20ddc2250b72041428e8c8f092e5654a5b855e822b211c3528115000a001c0238043009600f48ff928b0376212c35a85c52d2a072c2428bdf0c5218b40a5876110760c7c28880ef0f3208fc138826d0ca6013400f886d34e24122329c6571746165c3294657975e2bb46b98b6c8ca752d44918965115d18863108bb10b2e2e7a310c5ad0b362e720ddc8470d4a06ea08ac8470d4a04540ddd1f3109504560dd8115109517d61ec821286af69c40268764822b4a2c35282250b8a1b14b4a80fd0c1e184c30b92e10396121441d8839022a4d7431696d1041e01f40398468822b12ac30b92e10c2a089407e867f0426040401084bd0c420d5c06185f5291a5d7408a84688beb5864a428468890b072c2e286a50d8a185c11285610aba0b441d3867f0a6212141c7821328f204041fa41cb86e617d20ddd28b111506be0e581af0f5606ea31fc3db08d118ee06b81eb326d18e639980948c6f135c2ae462d8d6659942afc22500420fd42af46298cfa19b4021855f8096157a310c393070e51e2308c61d0a3510763e582f085fb0dcc67c42a7854e0bf2074c41d01d10d4615383508c1b0a9c7c7460b854e687a2fdc2a72489059e0b380e883fb07f407445f79c3603a2121c24301d1003600680e8841b08340744091854e02422face5f01d117c6b1c80e8882b105407441ff83fe03a22c6c58d01d105de0bb80e880ab015407440f181e203a22f3d8b101d1145e15385168bcb0a9c91245db854e2602204c40901d1175e1538f048ba30a9c5524437854e10da2e7c2a7209917361539730880b101407445a9a68e03a22d0d82b01d1031606280e887f70fec074425584aa03a22ced38f01d11666153947c8b274d4c074458f983e03a20e1c2a7038515d615398d08ae30a9ca55456f854e5bd22b6c2a71be5150615388ca8a7f0a9cbf0453d854e398a29bc2a71cc914d615389cc8a630a9ca9a452d854e576228dc2a718dd04d615381348a1f63bc0744501854e1c6a27ec2a7261d13d693d80e888eb0a9c23a44f3854e658a277c2a7250d13a6153928489cf0a9ca9644e3854e49aa26bc2a72889135615399cc89a70a9cad642a3854e0a8a260c2a7330512fecd880e8897b0a9cada44ad854e58aa255c2a72eb5128615397c2893f0a9c4a04495854e4992249c2a72f710e161c280e889230a9c4d2448f854e5312246c2a7241d121e1539574890b0a9cb164483854e49ba23ec2a7252511ee49e80e888c70a9c8f5409b813603a222fc77301d10b9e17380e885c70b8c074423b847603a2123c2a7048d0b6e16d80e885c30b8407442e585ca03a216fc2df01d1038607080e885bb0b7407442d585aa03a216cc2d901d10b5e16b80e885330a64074445b854e46ba06cc0d901d108e611c80e8853b0a9c14e4459854e1e0a075c2a701d50bce17980e888a71ddc074423d847a03a2174c2e901d1113e153877c866f0cdc07440d581aa03a206dc0db01d10a5e14b80e8888f25e407443738ef203a20cec19d06e603a206fc0df01d11096bf1802087bf362c1ef82ab055237221efce03056237021d3c69f10810bf6332809082db09b413a827304b60f9426a83df084a0a9ca22920d090a0bf48148b2b0bc23a240b69103213e127c02983a7142a240a17ed0ef226a0bf485044258006109421c8b8e88773b2c1628ed888630b3c80e442da202041a211ccad0caa0adc7f38f690bc63fc205cc0b91a610b06698816b017302e465640bf858219541618d71059e3afa05cc0b9017e3afa18bc821062d107611c83db07350b06b7b8a89058e3eb48b385e322ed08d6b588234808301048158fbf05823fda0cfc75901290036006819e841b00341064415801a3f4a0efc00d03bd05de0068176882300346fe440b801a139a204c00d0f91101e006844e842300341084405801a13ca1ffc00d0d79031600680c487fb00342b843fb801a1e2a12ac00d04a90fd600692bc87e3003444443eb801a146a07fc00d01fd0f9e00699ba87c30034c0f43d9801a52521e7c00d26850f36006998e877b00349c543a9801a538a1c2c00d2e090e0e00691e4864f0034a7e428f801a5752111c00d2485086e006967681fb003407e41fb801a143a0dfc00d2b550656006941482b3003491540e5801a47a2061c00d2361026e00691aa812b00343754021801a0082044c845010f04f426a807980aa13f4074401587d60cec044848b002a01e404984711922211203cc0c3002b0254072934b002a01e4c0c817d010e0cec02a80e91086024c4ee832501360654006833b01260154c0c89dd07d6547c044809509160394043815902a205f423881a533024b8424884bf251a58b42a99410832b003419d809300aa60644ee83eb2a3e022404a80e909160394043815902a24d2c00a807902fa210c07981a91aba01cc99c8021257a09441e180a90b922d1c2c4874307820a2c14790fb08561dac6514159801a05f404994ab0436) (ReplayFast.packedGroup 6 0x314a013c2db1b160b9c1f285c30a5613442ec85df0c32183c49582a91b66369c6cf8d671a12142c37b8027093a24244b08089105220ac1dd8dbc8553369c11285d90bbe00f413b818d1b62359c37982a908e2289c17096b91b16364417c8d4488e3369c29586770cd2159468e82dd1b3e362c0fa887885530aa415843e58c32183c28382770a090d062ec99288583334c58442b18bb218643078d1d1b3e0b3c15b82c31b66362c6c8852f04de5a746848d45023209c46848da70c32183c6d8850b09ba2b32154c2a90086289c2438d8b1a8a367c1558d9104b20c2c6c342a985620aa43788d9e85631d2c5138a131b650aa6afe8d8a853b0a7415b86ea81730aa482b82c9017100de01b82be855329b415b80b8837b06f415982b71f0506f67c682c91ef505b62d385b3151d02e65368ef905623b9a01bcd29057a348200ac055002a465401b80790259021e02a83e5048d015e0b681bc802b1ba404380550a7a125424993c7006e01e4174870d107e20e441d809509ce1d4400a93b905520b0412383e50172015a160c2e900aa283c0258047058102e602a93b905d2091c1a080b9067705940af839e81730ba402a833b02d6063405c433b86760a9a1a0d69728de05241448061062d0cee30986450b9203fc2c442a980aa00dc6938495092614f4174870d012a1d449e3874f2dca177c0b5954127c202e202bc495092614f4174870d012a1d44273814f02a6015c01e8097048e0c5c15495450fe50c5e11180ab051e197c0f9401580aa01e400a93b882db0d0415b82b11ddd021e03c8055278e0c5c359853d092a124c01b82e90e1a05b404a84e7091620fc192808711a6380c6554087864a3f7435982b71a523c443a78313041e3ad201bc05526ca00dc0a193c70a7a125401c80eb014a175c0a0856d0676025c043433b80aa4fac3868095107e0aa63b99026810f015401b803926ca00549e388430ada15bc3f985170d62186435d403780aa4d94154804301d615c438684e7010e00dc05286b1239a18642cc4087814a1acc970861d0b3100de02a82a9008615c49b2833b02a24f1c244870d102a14f4273883b0ada065404380eb014a02a488080150a7e11c401b87d10a6e173c6dd96e48a6f01549e384890552205441d936506764404598816b096e0bba238c48b00aa11c412b865905120e3444c8b3105de05aa154d5fd00aa4f1c9b280150ade01e4b5e83df107e20e441d86bb0a6e5d8c02282a8891357f4244980521a2015223ec47d0b091ba6374805485df0bbc7b88f6905563daa3b9c76f0e9e382c1558df68edf362c1558e088c6f12ac31b45178b16145c1f8852501ae1fca2ccc43d0e9e1664467883924c11d9e3c2884485530ba402a816b12560aa4b8199848d7710f49e388390ae910f641f855b278d0aa6174805502d612dcb7b8aeb055210f2102c6bb04091d7626487948e9736cc6c082cb1b3d12064af85b72db21e14240429d853a3c52371c7a90f461b8a3a1d14705763c52015c4dd32e200acd0a4309861240da396d0131fc20adc7664079891201e235bc2cf0e5908be25e86b7045d0c4618885d08e83369c6b385e31b791cee7f4902705623f12398cfc71dae0b24814472da8e63b6a38dcfc520820b2c813463b8c3a18642ef863a8e33184c30b80688e1324c438482b905964162384d0df0562424a37dcf31056e437a36ecac10db90c8e191998a8de30ac46c046efa6ca27a42ad80a523221b5641c859881cf29cc07382b70da91bae8298ef505924302374c843278d1b9e874917505624262371cf3522ea0b2484c46e19c7e34ec1648dd68dbb3acc75882b11d6d1b561588eea87030e044a844c1800e296a22cc7530e1a116214ecef505623b8a076c4bd098203b414e46cd99a62d9a35ec16b188d039e0738efe8d77041c35d82c3057a0aac7db88151d911aee7ee82b705623b2c40a8fb88d730af482b46b78386001ccb546ab9d8e3abc18c8eda8d53029c52d424984923ce2350c2b3113d08361ee820c833320840cc469986d238aa34ac47317311a4699f82ea82db05b402a42018eea080209ec13d00dd1a3e00a806e84370ad410d419f8452067a346c04312751a2e70282b48d13296c02a42e9ac620ba21a4c3b906910a1e14382b48d0f5cd415a44bf84561f0c04a43fb922a0fea202c5d9080903de07b84be8813114c204466d80aa212a280c5df0a010bce77282f2855f362c15782ab05723842157ce03055e38fa333c18d074118a607086288ccb0d4c1ac83ec8c7701a401043d1871a12821b7c94706de063c0b0968082470f4415a4121931a048482982cb2189048615882b920f9046e08d81211d5e04a479e41218246301a08ec1211d1a18ec08e8e7e8c5308ec179447388e611542b94121824218a2096c665025a0b0c3474665825a3fdc1648fb88cbf05941cf465d86e6158232cc223083518ee31d94eb1d19195e7068e0f0d05194e69695471c5118eea758b10833f1c840cf4445869a03a20fcc1f9088a10ac2108b668c5b409c76a82c91f89118602b8cde823b048c08e8e748243048423046299d7204ac586444d82ae11346fc409d809a027466546218a9e4b9a08dcffd1daa046c7a245b98b4e16ac56145118b4e166c1048510868f0d1c02686208a23169c2cd8cbc892f01345c1448582fe0082117c4d70ac9)) (q (ReplayFast.packedGroup 6 0x1d648018a110f3e31f42e18ffc822701e430f80150c06015200ac61f00f2015408380150aa61a5c7fb90bb1f7e3f8c81395db04be044a34bc07900aa041c30f96f3300a1a5c1558fe08d2f01e402a861f0d2e09747e886bb026a3cf235dc07906163f7234bc05500f2187c08380150aa63ff4c02869704be3bcc1d746979ffe0a243d183c12005187e03c80550c3e1a36346869705860adc7ee4697ab2e3fda346d57f1d95187e02a80790cce187c21d812d2476015441f85d08ccf34746c882c31b3d10ee21d902b20020b0c76c443b8cce0b3c21d46679fee0b1c7674663aa82257c44543439b16235c15583428cbf15142a588cd2dca009caa846538586364a31cc83b07165a1a301d5fd008117a61be8f908baf061432387628b0b443c2c287ab0f4245f22c2c58522f5173e01e84aa8b933d9c7b9459f8f521e748aa45898c32177431c451580221454a5b45858f4a45fa2b8d7910acb0f8c92e453788a225ca242c48503c22f9a242ccc7169506160c284848a5f1934322818e8a2f30042d3834a8a074e9c331449d875a2df224ac4951f3e0ddc83a449586da0dac7c3448b8a620a6a244c0b123f911c63f487e302b6025221fc0c10d2e36fcb6a849b126510d6115800b003a199a1f2c5e923ae68121ddd0d505663c9205cc0b914d90ece86b8e9909ba43621c3c331065e2b121bac22504520baa15fc553278d0aee86a830d21590ac62cf85b1196d0abea6f809a833b067441d82f2855b00f4a5e429d8dce0a7415c82cb20bd0a8e41082a2853b25743734245853a180a0b5c16b048a0aec16790c0848b3bd415c874282d7431478b82b7228d03460a29364806f00dc15f82c305923702063c691017f1d643a682ea81131fb468a408784da3662041c6190c3602fa013c0271b3217642ee8cd8804f366413a80271b321764aa0808304e600c4ba882b08107009c6cc85d92a8219e42238083004e13ec2ec86190c1e36ac6d887af0f5236442978db28107009c0258713010e1764aa086190c1e020c286403580f25812018c6190c1e170cac5402d809a2eaa013c089004e0e4c6cc4027811218643078031072a009c016850b04e23802016c027011200c41ca826f1c01009e0448031072a00d40138d8b005a0894b5c86190c36187430782f92dd900b60448031005a0e546964027806a022401680310e22009c30c861b02d6031c69d824505ba09dc12e84e70e65031e2ee86190c1e031c282819f0f4234f2063c5030f5634e201ac089005a00c41ca803502d634b201ac0890c1e1864283850b005a0c7c11280d11a5e08e415795a70d1a234a018c031006a36f2018c031004e1864307827105c2142c0a09364806b00c401384d1055a0d0c6b68e0724a600d4479886b018e4d9408b83e5012e04e46858d631a9d031e02a8e030cf2176433482e71082384441580c6855b367c018816b01a3362c15580d082d7009c88040d18472022205fc7332d8500c6044802709a2089430c860f017e142c018816b055a0dd469480d12b4e4654bb38d3c86eb237c2ec802d1ada07d45ca837508690ab66a0802d1c3105ae3078619017e11c2068c5d90cd205ac33c88411a760344063cbb9009a3332018c60f0c3202fc28587070112009c2688031055a009c044860f0c3202fc2858707070e0d0c46b83bb018e0b541d94031870e0d0c46b8d410776031c01888ea8777378417182b71b150e1e18f83ba817f0224268826f017e0e1c1a183bb877600b46a0438784de237c2ec8b95070e10d65c4842104710e1e1378375005a09cc696437587de38646b68e0724a6240c44b83751bfe0e1c70040bf811209bc05f83bb0bb20eb21ddc343005a0ab2068c5d901a220ac46b8cee81a303442998e57105638ca068cd2f10563502018c8d71cae35040188a4f0dee14cc01680d106860b546c540c78cf219a442080c7086a235c47583bb059e350221ac5d919de2ee45ca876d086a38fa063c6790cd221042ec80bf077605ac0638cee8777235c47582cf055b34642f18d36818f176402680c7199a10fc6974089855a0eec044803d091212ac1398652891317742ec84890e221fda244c2ad11e2015404480270bb2026404b82730916180446b84890d9a310c4cb86c91a31122e66984891c3902fe6be8d4103ea391a044c08900aa183c30c850b0e0e17742ec87f711e2183c30c850b04ea176470e848919a61d0462340898c1e186428587070a0e23c41dd82ad004e17742ec8247011245346c587f7232a02fc70e83ad0c0210bc5b744899c5a0dec6b743bb8c32183c1dd447184e2142a1d9cd8b09a234746d98da71b3e359c05081f507650eee138826f0a150ab601386190c1e0ab402a84d30e0e142c04b9364855b205430c860f055a142c38385d90bba1fdc33c86691082211a156c027044a186430782772d7214140a195531b1609cc12e86190c36187430796ed06163792013c02707ca16d433b86190c3619a430782ad0aca0eec285826f011209746c582450f321cca1ddc2710112362c39f8244855b009c1f285c30aa60ab41388a27055d0ab61f285530086009c11285df0c32183c285826f055e029cbbe80208553362c044c0891a5e0aac6944089856e0ab470140838b822132013c3e50b8219dc33480270aca0dcc02a884c804f08942ec85df082a009cb7080830726) (ReplayFast.packedGroup 6 0x4c00d852b105220d4040cfe51f8240d463281e280cb01cc1b988370026006c027816f01b2037c02a86a510961ad40718081106a019418292190d2e37d40f4885e81032e64067808e80e7013c02a807301023db4071408180e60dcc17580130036013c0b7805501d20e6c130808101c201540fb81fa81032f74383407380e60dcc41b87cb0026006c027816f01c2036405b80550d4a14ac414822b01021fb4041806380c6408a041c83510e22cb430083e503b6084424240818f860c14ccb92190a0605949cd96a50f32154422689be80e71a941b9816f01c220dc175804f0036004c039822b079e0154425864b33a501ce03983e9073501ce02a997300e60f8c5ee80e300cb01940d58fa880e73e64071406580ca3e141b6907280cb0ddc7ce4063a06a3dcc7e080651fc9004e027806306e60bac0b780df0036020433698dd0756038402a848112be1e6428a80c90d0e0e6c1d196e3082a0f0c1e388370fd655641d2801332b20ef4392827d0e2e01cc10783d3009a1d94825903d1f963f6c0418e908193015431f40838dee499a040c055003611b2031c01b00c60154236406380aa038c02a837302de037c027801b1096120428a82b5082a018c0408f9924320dba040c05501be0dcc42584810a2a618c7b640638c9655a2009d95900260ef404197b700c5006e00d82f101020e2cbae81ed0826013c02a844508dd02061b9804f0a5620a47b7901d1f7a3f84809806598ca2402031c4cd0c560194399401b90420dcc175816f01c2037c35282b5003600442ef81ef0cb210649cd835902c61454bdf8fa080370ad417887cb009e0dcc0b780df00aa105400d8081019205640318fdf02ad018e02a87cb324e079c0ab81b303323db4127867b0cea1f0c1da85c90c561fdc2658063061e0bb412483771f6905661b9816f01be0154178801b0192020415a84150f96013c175861302ae3db47ef87c30fee09e4387968d00e604440cc89af0b6e16d432741578d9a0b046698aa7075a4b545e640c986e605bc15a8415009e0154064992b0c96212a064c08105e2006c1b9816f056a1054027968d2eba5b8417880e101be02dc1b980552ab226bcab486c31eda0322040c37302de013c04040c5a0f60ddc8a2408180aa212c609854d0f09006e41081ed0035013e0628373010205bc17581570cda0ad420a804f01c2496c0c980d90bae0384cce86a530ae150cb6886470d66036415a83d90402257cbec854d06e6120402a80e3036e09e41f180550a561e6423481c508d269c40ac8ea722f200ac8be4159904e05ec067c4271939031604086b302ae0dcc0b780e101b2037c02a866d02b20f6420a80cf072e111c17894110c3e19e4460818d0d7e1fbc32184a3018a1534266929123e2200cca1948108d207145629a71056242bc18490e0838b013441a8765206d033e20a80d901c20f64067868b031a0bc41ce861f0fde0314a8d8360819f033c20a415980aa07da064ccd3154e0d146248bcd1856591c22e80f514dd0206336815706e605bc07086a501920bc434580810a9a615a040c373285605bc070815701920bc4345864b0d5e257c0408739072e0e44bae867b019e10548e5837302de055c20a86df099e1b941c887e5072e03843458055038a18ac1138804819f192c3b1408186e605bc35281570d12150c07080c905e21a2c41086af26965b9415a822301020dcc0b780e102ae0324178868b10421a949a582b5079e1f8c02a81d70ae20f8c23784128193032440e881f06e60154236816f05d6055c07080d90d4a1a242a680cf04560a7c1c49275185a10540ac96bb0e2a601c495827d2a3d033e1b9816f0d4a055c344854d0192207c23580e107e60a7415a819324b611c406746898f0a615c495429d86e601540b780e101b20f6c14e858e81930dcc0b7815708d6015423680d9174e1abc07086a5088e1a2c93a98570aa20fcc064999c88d70dcc240415786e619b4240815687e701543cc8bdd08d60fcca82903682af0dcc0b780df0a2a01540af81612eba1e6423683f302ae2e3c34490368e0f3d0c7f2830b1fad1a2ed3e818c87a71e645629a71056236e42a89042862305740c683cf038a472a14ec7ed044e06a4345838284a305bc06f85c507020a743d18708844f089c1e9880303ee0f82113c22704a20f82117c0870e1a113c188822e89d3010c27446fb897a55b2379c4d108011bc60268b9a8ddf488caa086150b291bae0a1969705e50b1e16391768dd3419c1b590f08a6b5af41ef85348dcf005442640918d465b949ae8d1701225af235ccaaf05561ae2370cd571c860c646f346a9826e050438c4495892a243a102c043048e1b4435482048d931b8416582cf1a410d6e1ad8c0c8d77066c9fa41138c8e54641e740fd81fa044a1bfc51f06fd1a5e837811103e64e6a0c5c3d92d9d033e0c580cf03251a260269a708c3f1b6c3698195088d185630a957288c7005c25e80ed08c607bc341444f8ea6113a0ebc64b03ad0d5e3cc835700ad180e2e385c5096512761d6849d17fe2edc4c18b948573288c37d82cf05723bf2296c1c918450b1e88682c71e49121e3f187e901290406051848702020082214c52d0f5a10a2296d16b0f564412149c3a10569044e24381fa80f3010c38686ee802b01e4149861f002a044cafe9001014e0154880852d0d12))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac14180a501524f1c29e819501210406285819881870914061401d887a007408081510aa60afc29f80eb1072322c212431588aa085c2c88315009a2ec21aad5fd003d030e41d80c3073e0d54828460b8ce20e6c31b4207832a081a2f7cc7d14b5123e1928ff6840f1a94420402d805a081a18bc48f0df5091e18b82468bd31a0436a45d59c7a38d426e8d0e8b93343471984dd1c7516e641f80368417171436093c7232a20e410545b58b6a3fda151c6a5054621022dac1251d9d16b6744902909ba40922b9c3950ba905ae0b7826d02d515c67ae84dd1eb115461b5900c8a9b3ee41bc837706d640147b596c71fe5046e0a7811b08d505260a4911108d5150e037834a86273d041898fe2870b01bc5ff407f801e028c212405da96e03540a18039070a0f6403f805d04265d340294535850603ac21e93c707bf5af41ef8839232114be813902509b240a228bd01d058a404a28ac50912b60662212d4b7084909f60cc8141066e09f439e873089071e14331443790721a7c8f9820b0ee2007c2e2829114b5082e8f981990e7a01bc357853d2fe6039c20984370ea6120c308820a8a2319e41e2450389ba066201bc2e91a4600dc2e845018bb258ca267c23907151336179978705d112a6152816e8937130c0cc446b96b611aa232c7350e7a65ec0cc436f8c9206621b6c46506de16cc1b644018eae17bc20080df211614bcb3a448584be09941794347868e01345a84481976a01341ad447185d605040b7444d87de1a420bec305062205f41da4015802a1132065c015019502e600a80b881230054048446f802a145a236c01533950d5e00a8356813b005404e42b1802a0ac2160c015058111ae00a8ac488d300543324467802a1b320fcc01503f10d2e00a834a88cb00542dc4455802a14420ddc0150375111600a860a887f00546fc4435802a278a10bc015042d105600a86948433005410c4413802a15ca201c01517650fce00a8bf487db0054d3843e5802a32d21e9c01508050f1e00a87cc878700544384207802a081a0bac01502e90ef600a8bdc876b0054ac243ab802a65f21d0c01518950e7600a913c8737005468b4397802a377a1c8c01524050e2e00a83ec8713005463d4387802a330a1bdc01519790dc600a8c4286df005465f436d802a2afa1b3c01517250d8600a8c4486b700546644359802a2ca21a3c01517e10d1600a8c76862b00546624311802a2cb2187c015172d0c2600a8b90860b00545cc42c7802a312214fc01516110a7600a8a4a852700542364253802a2d2a128c01508dd093e00a8c4c8493005464e417d8b4a05f2122c15f1255089e00a84d7042a345c46642158bb2009c4454211842240bc7df837d1ee108461088fcd06f63d92108c37906ee3de2102c041040a10ea105c0152925080611c83db074507ee284819883ef00545c3804d193107be04c819883cf14742ec96d081f7126c0cc407188aa03ec2cd879100e2082c40689270c121984ca841db92be0662045c6450116537201dc4c30b7619248e191c5252a19dc29187950e521c84203941f007612a20ebc1ed08ca4baa0eac42f19a501be00a806e838b1cf40ccc199009a2e8a0d5c01508d1066600a8cba82fb05cc21f417b86563a120b2c8210cb1056600a8846807b00e401e82f281cb12fc0724157802a2e440e982168243068c0be81d481fb0054a7c85a70b5a1bc2029c015068d00ae029802a81d307d468e401b802a0894114801a81c737548488dd30c41038600a8466819f3cdc78982c5058d01a668c82c91ad1018e37688cc80ab089408a8799247e54cc061401f802a006e00d884a803b177c0f48598803702e402a80d701ba01942ac85490aa6006c41c883b0eea1dc400f80130d4a5a54b5d84350d8a4d7400e80210d12150468983a100c607cc18a80fc80c70d6c04a82530f325eda00dc06300ca20ec05c801f002601a4bf9827b050e09142e182650eea0eac06e80d7028204dc00d863b0b3101a639286df0db601940318265107220ec05c8771003e1a9413d81bf04fa18d41d180550ab20fd400281370d5201a49838310803720ec06e801b107200741fa855924ae01fc2838649109500761d5815f0a020e8200dc01d2fba006c14398ad07d20632065c04d03a610ac20140c987d2324205cc0132c0a4342039c51d329d007e03980810026020c35a9695003e02e4090883b06dd02e6039969500261abc04080b905d20bac1ef80dd107620e4930997f064a033a05cc013002a01ccb4a85c50d5e020415a827b04c202e409b932f3112184c354818f23de0fd43cc8251107620e42808f7e81730fb40b7835710761e14b6b818f0d2a3dfc1da80b880e7020400a80130d4a032441d883900e6032c1c380cf86e25d24be485e8819714d417440c980e60baa041c0151095020600a80e280e700d40094065b276004a031d0d1002501560368012809f1b7452280cb06323bc200dc22b0525004e1b980130036013c02a852b10520194226806280cb0dcc0b7804f0036004c0328447103a038406c807307460e841ed964106cd01ce1b99411056a0f6410a4065809e0dcc0b780d901be015403980651096192c2409569021d019603287ed06d20dcc3e5801b02de02dc02a80830c0202044388b2d07ca078464e408180260dcc29588290101020e032836906e6) (q (ReplayFast.packedGroup 6 0x166c0fb842b08420d9a07ec0fd02ae14e407ec02b23e603f20b6c6e30f2503f601580fd062a52ec33f867d0cee130c358858b012e052c271807728e2141a07ec315020a01da015c6a500561a7c06880fd0d4a00ac34f866b062a4c7c03b40fd907e1a8c35280fd2a8200ac2c5869f08d64d940b68199087609bc138850882db16bc2d2821682af11ac1b685ab009a05b410b40fd81fa20fc02040fd907e00ac34f86a50cd600d42c5831501a255b4a5d973f026e0d42068c19901fa168c10b402b805602dc41f833901a220fc015826f00460b3cc1c40d1805602dc166402b907e1a9401582b3107e1a94068810701a2033e88080408057033c01a80cf063e00ac34f86a30d4a1a143358157172a0c2418795bf0ed6252c4a7891912d614ecb2287b30a2606643c3956f06cd055e0db869f0d461a9410c876b19de1a8c35286850c5e0b4c41f883d02d21954aa08338819f00ac34f86a30d4a20fc179883d2a82033c16583251e1e08643b5815706960c2467785e3335d0b4e0e995bf2af2258c4a5834b0cc224644cf42cb9e163cb41628f1a80571a94015936505960b3641f843a859700ac01a42bb9e5639ec797829f8a12140a015c6a500560a7c0a2883f05671c6c8808320853f00ac41f80410d4a10b2015c6a30d4a00ac677876b036f20fc76c402b865e1a8c352802b1daa3b2c41f883d027e0ce4b8b954104b219545e4848d0d5500ae0db832f009a1a8c3528ecf1daa3b2c41f883d085e051c19c8ed908ce39ccaa082590ed619547698ec7071a0e4c0159a471dad08d6128834d052508b61d8846a836b0774a1088a723ba06d4c079452844f16ec0cc420b898e3634b7d838a837b005414986b8831719340cc40ff853e119c0b986bc80bb0bcc0a180ff02d60bcc02080df0ffa0dd402e818a82d7410482187a11ff903fe179804101be1ff40a182eb014e036c1ba80ff031641047a28ffd0f5640fc135816a83170bcc02080df00ed05ae17f8fd881ff0f640c58c7880ef01bc237405780ae137c26c8e9505963aa202bc05705961e7c84b40579d5a136c8c0402d86521102011c023091e00b403b827100ad01de247802d02d6228c07f844b0e0201da0b5c48f006a05ac247802d2bfa40b481581450f3e409a0b5d02d091e00d4016848f026e0c4a07fc023005a123c02bc4450a2900b622a802d00ae008c07f8515072e082c0b593c7107e367c2e840ff805a015c24784550386127c3a980ff004613f42778265107e18348ff93cd0dc236849ec416b8046153c2e181990baa17242e886e681ff015c247969d005b3b3c016988e80ef139c00f85fa80af0ce4016c023091e115401682710a2900b62c5848f063e08b402b876100ee0b4c4618967005a3bc409f8eb706321eca03bc48f1d1200b402b807704e2008c247851501fe115409f857081ff1c340cc8035027e170c7a58de109ce3d341868f5e80ef3a2402b870d005a008c08c846b00ee00cc28a80ff0332170c2738fd506320c2c86940ff804616b203bc0570e1a123c91d8de1107e08ba02bce89005a008c019848f205614542d6805722ca00d40cc85bd0f3a1e648b44057833200d408b813f0b7a015c52788f310d603fc03b8f4a81ff293c479886b3325015e78f879d0f323c8a019c271091d00b612c848e80471154011848f005a01140a280830f0a120c01987052de2013e2a389c0806740ac32888a30e121ea41c0402d8106015c011802d091e0e9c410803300961c4c138860313521944cf584b2806705bc24880330e0a013a016c6e7004640ac3b4876b005a1a742e28563097a120c0b7405780460ce4011902b0ed21dac02b802d091e09c407f81bd02d619420dec5db02d7171437340ff891e008c0b540578e1e008c247805709ae012c13887ed1b6e556491885c331021e64328405780460ce2019c16f2056013c02b833d0f3e00ca02bc5c70c0631f4260404f8f26194439e85c7033100ce79182cd2119008e1cf803300da1c2c011848f09ce00cc12c826d0b99008e02780330046123c251801f04e2015a073c2250296120c07f805280af61140cc40518eca01341f6404f80464f1c22a98890dcd00ce011870b091e378425185450a96113c41f969d0bb2174435785d10c0a014c71c4023873e1c2c011888b096a12bc003854b0aaa15140e181991866007c52284df08ea31f40734023873e1c2c027854b09f2534cba0954100463efc9e3848f1bc2291407384d10dea00cc7608455022e04fc36e883b00a20eec1be8234806729149e384d1091e06f4159803310764352019c2b3006622dc43499931e9a04fc01a404f8746013c02b839f091e1c2c2aa843d044e17a48e3854526ba0d5c21e82290ea6296c24f840d072e4f6202bc39f135611aa027c48f006a142c33a867b0e160e8c2aa843d009e1dc428d801e809f0e7c247870b0746155428585e9238e14ac268844f0bf630cc36e80570ad61e8c20180e704ca135415d804f0faa0eb22f4d69d003e47cc37345dd80421c64d2d45cda182428c18691488a1768a42474455806a123a21ec6790ce617a2206c6190bba06fc28643a3873e1c2c24784e7278e233c6f097412a821d4402b8c332ada20ec3d180e7062a1ad413d8947074610321cfc70b0ab21e3c25b8645278e14f4249883f032a0e5c2e642bf808a156438584b70ada) (ReplayFast.packedGroup 6 0x16401882a280b3015c00e801100560bac24584d71082470416881f90286008a018c4ad0081007602b803101ae070c01880570eea035c00e803902860164015801f102a182c13983f10bbe20ec19d85988063015c00e803901d60a0c018870d012e004413b82732d3220541cd8093014a02a429f856f026a0164015883910764644048861d125610941a183848063004401583de803b015c02c80310039016600d856c803b018c0cc8073003e1cf402b80dd0056154c3058011102a1dd43c788391076007402c83d107260544011806f065e43dc87a84db1d3501be037825308560f4c32c854100c21e641d7405980de008cbb18bff05de09d402c82ab1fd501ce0398057002203ac02190d080e7015c008800701ae14d402b80d70a7a004405280a900c60664011802b102a1c341cd9947032a1d3c6c582ab0e7a31f432b406380ae004415f8057006220e4043870100ae00440158063044a010c40a802700e609d439f839b01ae49841d4835f23c2007406140878056008c02b80111432142445281390aa614f4afe808700e64342043c0110d0220840ca82130e1a06f2039c02700e501ee15e8fc280e33f1c15e8ffe80db3f1415e8ffc80c700448684057802210ec02780110056015c34686670ba1015e008839b0b9e008c3298d1e809f00440964031814e070a008c035009e00c40088321009e00c40a29716809f00c4036801f04e2013c03680350062007c13780110b8614242ac80b10045013e01a803100da007c027823f04da096405d8199073609bc01180870036018c18f802b107220ec03883d1013a015c2a5813f0b8a1884001833b00f6008411180bd2f360ef407083b3056e3ca479384dd1cf102f60dd82a71792032cb75806f0e7a2d446a3849c80f71c6403d409d8736021c2ac926106760fd4354807b80f60a9c5b54071907602ec0cc8011291200c4036801f0a56018c222854b0b8a17e4001842317fe02745db8b9500e22eba05dc03101ce01b202bc19900221cf402b404f806201b400f826f0046205426b826d09420754255802b1076283c02740b19fd20adc76a406d80da09b40158087092614f4386819500e600c43964073808620541cd857480db00c4008806d113a1cea036c03100d901a61ce804d2bed00c6008803500620514afe871b0062219436895fd006a12f488080431382020a018c02b00e600c41179194806300ac30680730176008c25e81c301624d74003849f0ea65a7401a803100c602f428d96e50c3a5b3c066958900d265e41a387911a7a0b246ed4069979201a4074806f04a50336011999d03aa5bfc034817501fd02f61cd8d3f03aa0fb205dc03504de025c13e4073806a0044039814704de0cf2039c0310046042c1368271004610c401186b71db100c6008802b114612443ac96a31042146c01a808700620cf43648147004500c601a96a30056124441087590a36021c24680b301625b940318b1505da067c00388a30022378401881992aa2051c011873d01c60b2469c4063806a018c2df808280c700d40318073002202ec09d969d062e008c19e891d04e20aec1679040817712f43024073897a04dc0a2847c80c700d435880110056018c09b81450a8202ec00d851d01ba007c1fa80730c6e021c1368241064e0cec41d8320817700d403181450a8204dc358802b0ade15b405d8087008600842c385750a4a207c3ae40bb80c600d40a280110e75018e031827100d9018e01a80630b7a066439e987080c700d43588011057230cc112826d04de1c3403184c328a2142415686170dde20ecb4480bd238e29941234063838a015e8b58f2f056e4372029c02b108247040ca824103f1013ecdb84230d79004601a804f002206642d1859701a2014cb6b854280a708241bd404f8022162c03181d901da02ec151848d019a05b40cc858b028204dc06e80233242015c029870f009d03362c5806303b202ec1518011005603342b0837f10c902ee076858b00c600440cc801f0176162c07ec483010503b62c5806303b200442f780e784e2007a031c775005610f441d8062819b222c3f684d680c7039c03180230022162c0fb80ed00a6217c28e860f0c3a186c30c80cd0b0503b601580e700c6008c0fb80110b1614040b2829101da03f4043885e82cb5c4c93040ed802206642cb848080c700442c5814104de018c0299889086d018e358806323fd039e015867b0cea039c13785d1003d039e07680e701fb070c00f40e781da19fc008858b0056039c136881504b20cec2af85410d524cbc02940e78cfe00442c58e5509ae012c136833b01cd03b633a867b0056162c0559191029502f600f82710a12156438982ad005610f432f4011806a025c2c580fd017a007c138850900221564136872c802303f405e801f006a025c2c582710a12135c011801b005607640088e5d310226a44c9851f10820f841c784c50836593c0db401181fa02f400f8035012e162c138850909ae0ab412c8023003600ac09b91f3238e17740db801106a6059205ec0fd006a025c01181f70036162c01584bd017a1294076860f0c3a186c30c8031081a0334132875303b218ea076c0fd005612f401a8097004607dc00d84630ba203b420896d123e601bc1a3859b180107de35786b1073607540fb843906c2166c16341f786ce166c18741b78376))) (q (ReplayFast.packedGroup 6 0x20c039846b02b201f402683110c921a7c026985712be0a743008bd107d6093a03ec1991b5e1a7c026829d0c020c4432598570e7a1a9c5e88481049e16dc1f54073810601cc8f980798d3e0562039c0832dae01cc0cc804d009601e439e863d0ffe4fa203cc3ed12460ed4aab835a80e71abc026869d12be1714c44932f033205641d6873d0c1e185c1ce80030022072c1b9869325c2004c06f84991326563c20e83c480df00441b9833701be0bca02fc2d705c2007a025c04d071100762e08198802b00440ca806e801f020c00a8011001e133caa0804b0e2636dc13682752446191410a822500361abc02f801d301201cca2a81b3035a20ec01840738fc65c64008848701360a6c3ac8051035e171c235804f809e400a00ed54100961c4c6db80150ae6003c9118645042a089400887571b9a387c00e9455032a0d74037c09b1081017e38995412446012c6db800f002a15cc357864523e601ba02cc4292055015685290c3061a455200ac055002900de3d6879f21f9005600d8037002a488c41d808333d6284200ac2250e26012c6db9223006e006c00a861500b221040ca872f0511016600882e70106171c28c846a802b006c025954124461c4c6db800f3012016441c8397002a0044322822524be10241c6967a80bb04740a6846a802b550402587131b6e6024112922309da16540ae805d00be0054010405d80220b9c01b801b0291016611288410ce6065426285950c8a004411c801c80ab226407e4037a446006c008827105c6020ccf5901b203a008e3ce901e801f006c025954124461c4c6db800f00461914c0482252dc2515c0e881cf04da00c441b811280630a6c1508148804720ecc044015851e02bc011400faa8205fc3ab934b00961c4c6db92230c8a089400d8015001e131c3b1827504b609b4105972d281600c442083970106593ccbd846b2c3e5b9401b81ed0221013e74881251db500de0f9820f33da14b441a83ed0656400a018c6450ec64d2c10588210eb620e414d4015aa82012c3898db7244657943ab8215044a006c0088185002a09d413681c700620b9c03f8841238203841de8673103a065426281cd32861612018c149015a02ac057829b1072008e1cb96e4802b0894aa081850eae012c3898db72446191400d801123c2188c011801510820b8c0a480ab0cb50056a8f91e12a7603cc11280110cfa1a0440f8821103a06540df846d002a50d4018964f010500c62358c2305aa09641e480b4804755049118645003654ec8f08225030a012c3898db72bca1d5c00882e105ce035450480a90226470440f881d08da00540df96c105125f7c1e38f428037006c01180992445008e00d803f00460264a41402b818a3e92011c01b00464d2c68380830d3e615a011c0232e8663ac27d80278f0a020a011c023003600fc27d8d0709661a8cad286d323821a6404040238036008ca5986a30c8e00aa011c099003700fc03584990022006c01b8031004648c42588d070d9e1b4c387818f004e015423581ff063e013c4a384670582334c35e837128a616acc174055831e11c4b9f829708f63dfc2338cd3125a1af41b883611e9e16443c88fb2804f025c235966102de009c108846719a6055c0394027a8221abc34f83a723821442011c6a30bb200c415a803700364c7401f801100aa07fc13c805909f613fc27893b7010a008c02e88212382088c23b87570fc61a0c0b780b3001a0084013807902c618ac8a991510e52167a03cc46b1f32119c6698073a80a0dc202ec037007e006c02a86a300b213ec011808509fe00c402e816f00df11dc63088372cf1017635180230bb20ad402e806f00420f140f480150526009c818406f8d46008c2ec88370911017635185d928224c6c6e683c480b300dc00d803f0966520cd048ab50da247042544055806e4c740088097066e1bac3c280d11cf900c601b801b007e00441cd80310966520ca5986d703fa50442ec86a31042015423883370bce01f405383cd00b90156d048ab5078a05ba018c0310d3e020a029c3b9076d00c627f8030809f025c13c81fe806f00fc00884532e8663ac6db8645006313ec015c6c50105009e362815680471abc33886730cea1ac4191401d8f76602200dd69701f90046008801b0876009c0538023003a1792013c059003700dc24f80270022006c011802b104200c42e7870d0736013c02982a927b2149c467405383e2173c1cd870d04ba0c743a980ad01661a0c30d858901061c3402a84e6809f070c01bc01100361a32018c011003616e2013c0110036008c0158030803757f40118039003a11ac008802b006e006c00f85530ab21524305807904ee18640138d8b2d72160c0cc804f065a0aac1588e36809f19ec33c8e071c12136432b4023809e008c00e805306aa4d92029c02300220102027c04f0047014c00880230d19014e01180110876008c008805280af3a1443381271d95014e2798148804700749b28023003a11ac008805700a60e6c037855300f2009c3b785b1033101be00e846b0662015c008941c80a70894011881509a614c4367805280c719dc10a855c80af00745134037803a4d92018c277006d0076008801d020e007402b80310022033a018c01d00ae004406b80310082018c15183950a2e3fd2031c01d00b30044083403180ae004406e801d01ae) (q (ReplayFast.packedGroup 6 0x117a058c01106e502ae008845281531344257409f89a212c204ec50d033102662828198812f141c0cc409389f20662048c4fb0331023e2518198811712940cc408989da0662043c73f0331021627b819880ff19140cc407d898e0662039c4c5033101361ac804d15d901be1a2804d16f5019e59e831080cb125c1c4403b9bb2092201ac01107f5004e9c081328007020c0018159090200d420986b50026019401d808e8027004c01a804d08d601fc0cc84131c4a0c42032c03500ce104c01dc0110a1e00d40098065009a10fc1c383112b3a229c8ee803b075a514c0da80fa80771904c6e81693465004e00184810026019403e8035009a10fc033803b0c4a457420983870d1e64e4235406780ca109c026824e807700ec0d480670c96511c0cc806507de00d414998e32bc6119403e81590856013421f81e107ba0abc1ea98ff08d60cac2d8841301ea40cc95d80b70909019e009807d0c9600ec0d4806507de00d4149804d087e186c30c85d91c9a0eb41f6846500ce457403983872c420662009c03b035201941f780350526013421f8799247e1194009861b0bbe392c037872104be099405f87948027019403e8159084e10ac01d804d049e1abc34f87990352192caf187950eaa4a3cc7f8d030472004cceb84f480fb019401a804d087e0fbc149902280cf130c2dd9081288d01960ac8011007601340428067010e0a741248821069a019428785bf0d1e0e1c03e83110c0202240cc81b5188211249768e49123e55b2044d36f0f961672032c69f009a11ac03283112dba38940cc4065802200ec1a681671042013414e94df03520f74b80820d269616a42c9825508920084c9c838706e6111c110806507324d42043c0030901019e04281dd02b2000c026835b049e09240338601010e11ac008804d01a605e41c380b705f9021e349804d0d761a3c1884067800601341ad8821049e0ad434f80110076190c043850f0b7e1a3c1c38311033605c40338ef7282e0c6c18184491126129c4b587cb2fd65dec0cc87fb0986022c2054087806a00ec008882103fa370c2ec8003009a0d6c12782b50d3e1abc235832b01ea019c188960102b6065c00a809b012a003429185270ebe00843c38087070e03042d59647110211944b887b4810f132c0088643056a1a7c2db83fd017211848f789910aba027c2009824810b00d4209407d90421a7c00886af31ba1fb4b5d81fd080a4c9a01ac003009a00d41ad4047833247cc235403580fa020c01d8035008e05643f698dd031206040d883db050e077c10940478106011c03e803b12be0564b6b801104660dcc11c822119f202e436880d90549011e01d808300fa00d402383ad2dae11ac026807f02fa066203fce5b02b1011eb6b81b10c960f741a792b128465654ab5821330b6060cb30810903be0a841128123050e20ec0b74035810601f401d8087033200d432583dd2562508cab5985b02d201ac02683ad257e0e1a01ac083010e1a0403e8089006a0eb403f8158806b02440418085011209140f4818d008e002cb6b81ed03d601f401d978105d200d4157815881230244041867b007606c436195e2812302140f48089031a011c12281ed03d619fc33d807d007606c404886d90992578c15285830b0205bc10783c107b6159a048c08503d202240c6800b0106021c340807d0076056400894df013601fc1d640898106021c340807d0c86616c0ac801103fa0222042c083010a021e33796dc810b05640cc80832dae11ac340807d009a0044c6e83ad00fe0dcc0be407f833201341d387cb0fd64dbc110838680e70134039407d80764b440e9804d011e01ce1278427049101be1ea83d707ba0d92001c08300060562025c1990b8e11aa001c0030b221e4434f804b033212ecaab873d124a244c31883ad0c862042025c00323e608b2001c569009a0fb43cc80030096045c07c81111e8d012e23581590096171400881cb090601ba001c04b0d3a00ec039846b25a217140018159003e00441b992510bed01ce025871d03b5012e0268386807701f4025803b00e601fc347841280ff013403f8891010a0c42039c04b0076020c048819904a2013403981590d3e021a048c46b009601f401d809300e60242049c03b04a1024639e83ad0c661ffc20985b106561a4c2e986ad03ba068407a943731c2408c95d88a7115207d4a43407d812602440cc803b0096013403e88a9123624e41884093810600ec026809308d604f41f940938122025c0cc803b0106012c02683e50c861a6c04940978122066404186430d3600ec025969508d616c4049c81100fd02460488158810f5b74043409181061a6c01d804b009a09440398e5b010f47cc1f6879902220f1c7b0407f915201f6a1b841280e71174209403b80e611ac041804b02b201f401d807f2696012c041807302b201f4235803b00fe069435785d90c860eac37f869f30ae67b4077858b00220cac35a804d011e093c2138087033216ec1f69003203e3f6c13c826d04f6092c7488fcb08664122043c32b009a1c74408887b025e0304124848103ce0e1a03fc04d062100ee6d78199252e013401d816902e26374127407d81060564039804b00fa01fa042c04d2a46180203ec46b00fa0134300817312be00ee026829d06560e1c06083b10b56120401d80ef025e4f3ca36407f8096) (ReplayFast.packedGroup 6 0x5cec80240719b2204246d186d911d2236480293072d820e82036c6af2db200746d187250e46101c93c8104806704943d08ed8805b1c3491d868d047208ec9898125066600cc016806d2ee623a46d1801c80db3b74b5d83a080c3009c361808280af04941808ec6807b009ccf68148807300bc12d8518806704943d28ed6805f009c0a4812d05e60ba4056802f264a0184b4f85f1020622fc2bc92d104ae490436781ed01060bcc36096d9044e133441c873d1b621a0a017c00302920ba401382850af6013c1958fd10e3e3ee47fb82f305021cd43b0812d02f6162c3db897111fe00bc45888b5117623bc12683a525e217c40738d42805f3fdc014924b06d6401431c8ff2805b152ca374027800a04a402b812b01fd0016002802d00661cec7f480271ffa03b401e9043005e3f641858f4500da01c401c87350e421ed427a896f016e21fc097407180d61ff4098816f11021d844b887b280db007c0ac402f800a00ba01ec005005a3fa41868fd9005f09941318038804f0ca4019802d063e0ba47e2800520721cec10e88b511de3fa4813803d00060be417b82fb05ea11047a2903120863f64cb68138800b00cc0168027000a0bac2ac82e8800b02ec0024027806600b401780050e0a05bc0228027246100be002802d00661cec7f4802f05ca09947ec830d20861c8427a402f800a4c74746806d0e0a00b4019873b1f8a409c1748029008a12dc45a88c50bc21e144778977010e1b9c414883b0886411409c86fd0fc208ac3dc809a800b00b4019873b1f8a40fc37a80051ffa0bac17484b70e16156402288c500da1e941189043116a58444bb801b143201fa002c0331f8a40fc37a802d0e763fa4813873d00e205bc76a870b014200bc03d806d046e22dc4398095246217acba18005000e3dd47469987014e3d14081849b013a0dbc0414095805a409c7f480330e7605bc76a80a11f8a40fc37a802f046e22c445e88b511de02fc09c822b12ee1d9c03fc07f0bc200cc7e2903f0dea20a4059883b0242411403987e10f72025205fc29508861d14414877a80f701c4019802d02de40fc39e801f0aaa01ea038d03f0e7a00b40198071003e155c03dc11d0dcd01c601680330e760b94820903f0f3a410c36580450e7a48c43c2807f0f321b9c24d812080db00cc7e2902706f20ddc82287571ee9010600186a0806740641368032807340fc746829f207100ce7fe803300e201b41739041005a3fa4020825f007101060208ffc80e33ff40168fe904ba00e617a8fd8805b00e476a902700e23f14316807b05b23ff408d806d0be202fc45a88ef203200b41bc836b208a18e4805402d87de409c001802c817f509481f827f203101ee0388fc500723b5482099c500e23f1401c82f300f63a3476a80a71e8a410437c862d116222d445d88ef02b202fc01d96a920861e7481f82651fb254241d28457035640c205fc8290c5a3f1481383ef08860de41b58377208a402c7ba90192d8e098413d83a51fb268ac81f40bb84f64062053c0ef023203f203dc07100720bcc13c901880e300e403882d505ba3ff4036904104ee0102038c03900e1016e16e8277035d00e601c8ffd00660b7c82082db0f42410c05f91c9008100f6813836906f20dac1bb904520163dd480c85652d8d00e601c82d72d3a13a438d40399e8a01ec05382291b56409c6d68ffd01f200f4019803906d20b6c7e2837906d60ddc822900b1eea40640b08349004206442f689f4807b029c7a282292bfa410403d8ffd01f200cc17f8307060600f416d8fd9208640c47e2826700b609ac42a80c7081e078c010900b07de0e940aa88b080f757f416b88a30e36410c12c83191fb101c6008833524764102036c86701fd01063d68dc68067010401980c500da1a342ad811d01c101b6afe84f302350106020806d085a10ea036c04100f601b2019c0710066010605d8040806701c4036803308760814060804304822312019c07100da0044068870d0d1a010c4628107055600ca083cfe709b2136c7f582771d0501b6008902700da0b14155904101a23fa2038c071204e0b1415582c320823fa4afe8ed480e301c4062c43b020e029c2468136818303041628033806614ba060d047207609dc26d8e8e80e301c403dc70d019a03143d3902d05563fba038d0d1025a01043a98559018201c429784d900f504e67f483f7201504de0b58e6920061eb482541299ce63a1407f81291d19015e02b80fe826b029c69240f9954203e2099c0030829049e13d81fa8247122414d41218132006c04e411d86de0074362411780f21b12089c0f50225045607a946e8223191c088411381be03fa088c18702425b8a087c07f011e17ca04bc09d2de2025a086c06b0201042e24d85828213045c2e54105822e0432081c117021d03fe0a9846a81fb052c23540fb829e11aa07cc15108d5037e06f846a81eb171423540f38b7e11aa076c33708d503ae081846a81d3041423540d581aa11aa06dc0db08d501de03b815680e301c4814406d80da409a073c54d1fed038e374910481c3004437340dd8162081a06bc0110b1d034e05891fa80c719a403140d188b20b72067c0110c3d0336008844e8197004432e40c580220452061c0b11cb9030600884fc8137004404d40bd80220bc205dc011278d02e60088166816b00440fe40b38022)))) (q (q (ReplayFast.packedGroup 6 0xea026d29b0075012e9d3803a8093208401d404583da00ea020c419007500fe1f781aa801301fc004801d803603b2004c01d02b200440588008806f076c041402b853200ea00ec0df003700440ac400980121582006c4cb01d6160a004c00f05e5001e0038083044e1e640038083001e02440498009001a012c113801d0b16014403880138656412c8248fcb1d221be439b901f04c23f6c933940909020ed4b1b88f4801b001c04182270f32002416c82e50ec2001c041804b0656089c04980910b16003c02887b31fde41247e58e911db6259437a811912460104b2e84808013001c041804b0656089c00e8093012202140078285001200ac00d85d900265164006402b8e161abc2668045096e3494052869b29fd006e04186af001e001c0488093050a02141458089077e012c19582271052006c02887991d3e448c885906b22561b1c37a8379116a00ac477844307de21d40d591128037001c041804b10760022009c2eb096e0ba2006c0511c29001e00380828013003c2c68056800f003c0ac80070b1a006c004805705e60bac07980db022a013a004c159001e001c2c6869f0e16231405480450092190c0ce9272800f05642c58499063e001c3b0870b01622314054804924e61f2c02a4007800e0c7c2c5849901da00242db8051120a18f439e896f12d2225448b891b09c200dc3c49401097601ac026806f0c962c6a004c1590d3e003c00d88c528de027c38786430e7a470401680710f1a0024033915f163606aa004c02d00761e3420f806701022c6c1f48110800f03b40248159063e162c24c8007002616dc31e873d00a224144b78969112a245cab284e10f961e2425d85a10099001e007804502de001c0ac869f00121b4438791c105490026084800f008a05bc024803f0012056418f858b093202a4c6e927301021f2c3f1873d2aca25a4482878700b20034264805b04f606e403380751d0d016ea8683631f3209841c5955f0e65016604083651ed9015e17982eb008a04d202ac73d2a2a2f3a027c28528b22842007c23902b2004c007403789ca17fc275400380060f2a016c003078500ae00188b28053000c5dd401f80062efa00cc05b00b9004e001807b08ce02741958013003e672400c802b0051006600180b100b202f422d803b01061f7420f8019172900ae058807b0026007c0d7872b013a0cacce486a519da023c08785ed013100a6058807b0026007c0d782b500521a9406786cb002900a603d809d00260cac00f99c90d4a02c415a8029090e023ca704029816201ec009801f035e3eec3ca401f8026027403d86a50162004415a805f0196030ca2789930a3e00b4387801f04da0b5412c802b19da48143cb80e50ca200ec01491610f3e0152015c0cb011e1cf42d89150803f000c058807b00be030c01680cb00260274233801f19da023c069873d0b6242448b583771f61007e001809d003e0a34058807b00be030c01687cb0a42147c15289931352032c38784bf082e1124352944f012a1e5c04b84668027000c04e846700f61a9405882b50026017c138827b0196030c4c9801f0e0a19dc338851f0a4200b4152802b010e023c04584bf07fe3e643df805724e100ae2d886f30055004e03d80b1002609d40278721006d013e0018467002609d404e832b009e34ac008823d00f602c403186290d4a0ad406e819501423eec0c9815f27361e5c01b404f8022004c11e809d00f60ad402785b1010e03740509204809f004c13a809d065601ec87b4013800602c40088629013a0cac233807b0d4a0bcc00980d90b6203dc70480e31c16441483387030f86013c1bb8da30fee58942f68f928027000c00880d90d4a02c407b870306821f2c00f828d0c521cd404e846700f60ad40438195072e02847dd87f70d2212fc3df801324e2015c1e7838307163e62009c55d002614742248095901225f44c488c911fe4d8404a40a18d4a02c42438a4129c1017e008805e806f5e3401b97a721ed027603d80b10022037c04180ed02260bcc139827721f1025e04b809d0f3a403c1b5902c813b154481540979f961e747e44095800625b41b3407f81ea020a018d56903a2068c018407b8006020c07a801d0b6e3302038c003060901b63cc8051203d018603980870201015e0ae8192809f0ad40b183832d19005e00b968d0171010e0218d24807b089c2d5800480730dbc24d809680671b1433580e90b06189ca264019811e5aea005c0190016349418e402f8d8a00142d8836e805b19aca904029a18e0fdc898402780e60272000c02702920004cf69002800300bc00082f304ea3fd2000c02f1d0a009401381490e0200cc7e89313019a00b47dc802900020fbc2f840299fee00a4925821d06ee40147fd8f6b0a961d5a000c71f1d963fdc45888b5116e22ec4778873049a000c1d2800101ce14ac2218829099900ce1348ff4805f3ffc01280270e7a012c041402d8e1a033416e4025810605ec01e804f007200bc0128011005a0b7402b9312805b00bc0128011047608f4030803d009e05ec0138149063a0a6c5088033015a3644765900100da003c7fd8533076900960bd80270b6a1b04030803d009e00e40178149063a00b414d843b142202b411c823d047609d40198d911fa23b2c800821f0e3e00943a3806d28de3fec29986f700e20fe479f882b0f72) (q (ReplayFast.packedGroup 5 0x54055805b2ad6015200ac3e901ae032411a82390c6a0a1c9a5869f0c961abc042801500c21cf481982650e465f3402f804900b6018c04581a70082589201ec009010605649a580270f9600e40f7801f0192004c01d4039801205649a5807f26de00a2013c009011a020c0ac869f00fe192c01381a501926134b938b1b010205a403496170051009e239800901060ccc013802f87c600ec128846503c9009e041800908e6023432590152ad6094200fc2270071000e02887990006357c7aa4011a322024a004c0670106012c39a873d02b2007c004807f066619041b7802f00360044016936111ea009c25c860901220704003810c804f120449180512675007e1b78227003d004603f808300961cf4013804f00220192013c03d0f32000c6af80511e8d002603f80812c2a00a404082b50666020c0ac869f00961cf41b786af00361764013967b0fd21f8c02c838b00a60e4403e849b00e6086c04d80091fee090c20f806f00c500260258735005e006c136827900a21e640044059810600bc02c40278102020c0ac804b0e7a00bc03a841f004e0166002822700d9009e02480b50096020c39e802f06660e2c02c8027000a089c02893d2804f020415a80830d3e012c39e836f0e6a00bc00d826d04f201740138007044e0184028879901360022013c2b5024e009c044801480eb020c00d833326b23fdc80988f904da246c448805d02d257fca7b405d9826001c24a404b82b2020c017805d00ce01fc024869f00f61fec303806926ee28fc2098481008a01d402581b1010254bc8f89615005101ee03f808306666964b87898512d61ed401e805080bb006c199805d00ce00b423f88f91236581cb87880902d201ec034405d8666020420f8ff7202609ec81440138316004a00fc49b0121004e0f78b1a802314dc03f87ff25e223d447c8923123622449a4801102d251b400940118a6e4bc447c891b11ea248c22887ff002201fc199801f0c8247dc2fe87490f960cfc0788080803f1ffc9a48013803e019c34f985700ba089c077971d09010026004801280af002402b409380123492005c0090015024600481208073002401c4077801201da047c009280d022e0048de0811300243ab4087801214a2042c009246101fe00483b4805f00242d5858b0b66085c03c802e80f71f2c10040418cf219ec020404380120bac021829a801b19fc0064037889201340994009801200dc2d8807b000900ee6af80030266094402887991ec1005e00b803a80eb075c01d406f88d200ea031c177007500b61f7802c80bf0fbc617405db38600ea02dd1c1007501666e1803a80ab0fbc616404f8466) (ReplayFast.packedGroup 4 0x23e447d891b12d6002c3b088410f96202423287990045002e3d987b708ca0142000c0030102056419980010016012441b841f221a1f74014400b8002000c040808302b2002c013869f00121abc00d83331082003c00a8e011c060f8c20f8016802b0044091400f8102192c357809300860bcc11e920506821fdc3df800f1a5609cc018400f8326068c0af862b0d06023c2be857f0aee0062000c0030106056400d80090016003c15a80270d3e1abc2ec96bb182620dc008829b0912175c1f18000801f003c02b4001804e002419981c900023a7408f85b50146024a000c159001207240018081004e0ccc20f801701260002005c0030102020c0ac869f00fe002400d833310763fd41f180690016005401496bb000e615a00ac7dd2c2e44341bb906c80170ccc00d8ff504e60b9c0124003802a006c11c800902b24d2c1f48083004e1a7c199800b01920a2c14087270006007c6d186d101561fac226805a801700240f780150016006c11c83e90106056434f864b00721f2c06b863530ae5b0401a8234802b00240ac934b00fe006c01e85a102d2005403581ef257e00a200ac15900120fa401e80d701064d2c01380c908e608d400a86d30db6537c01d801f08ca368c819401582b2020c01e800907d2035c00d80c908e61684013869f0c96))) (q (q (ReplayFast.packedGroup 3 0x12003c36f022d000e07480030cfe03ccc7a8032800703cc07494710065000600d8083001201fc0ac869f000602040008681009220dcc20841330ae5174003803f2d76004cb9080288003000c040808302b2006c00080270d3e01fc2d580090c961abc199800f083e00b423c88f711f6610446a896b0826002c0d298570ec2674c003884102d266743e591a3002201941f19142801f020c0ac801b0002000c15a80270d3e01fc2d580090d5e0ccc00783e304f209b400b984d002a6674059802b002205ba00bc037005d00563579857309a0eac0268045333a57ac34180af010d003e007844907ce04ca007c69f08fe) (ReplayFast.packedGroup 2 0x3cc000400797a601c2002c07f125201c2000c071000201fc0048005003a042c335804701f6002c006400581d200140038003082500360038c010036036c06a8003296e10d4010800d0be9004634f8046800f01fc00480070021001603b8004802300141018076801f0004038400b80fe169c00240098b46)) (q (ReplayFast.packedGroup 1 0x600780010105000e0058083001e011c0018004801701e4041400981060024325806680130024007811701e6001600284808013056400780108003) (ReplayFast.packedGroup 0 0x400180070006066c004400180021202001c0030825)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40832 : (runProg 6 (evenMask 217) (s40832,get4 s40832 0) p40832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h63 h64 h78 h80 h84 h87 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40832 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u107 Z3041 107),(R (R Z7339 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z697 u16 16),(R (R Z4365 u63 63) u127 127),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1488,(R (R Z5306 u63 63) u127 127),Z1488,Z1488⟩,⟨(R u43 Z2213 43),(R Z6454 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u84 Z175 84),Z3399,(R Z7451 u28 28),(R u84 Z175 84)⟩,⟨(R u84 Z1036 84),Z4739,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5678,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2327 109),(R Z6755 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z331,Z3620,(R Z7652 u94 94),Z331⟩,⟨(R u23 Z1155 23),(R (R Z4936 u63 63) u127 127),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1879,(R (R Z5856 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u113 Z2549 113),Z6967,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z495,Z3860,Z7823,Z495⟩,⟨(R Z1330 u28 28),(R Z5136 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2043,(R (R Z6234 u16 16) u80 80),Z2043,Z2043⟩,⟨(R Z2784 u120 120),(R Z7192 u28 28),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3141 109),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4492,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1521,(R (R Z5493 u63 63) u127 127),Z1521,Z1521⟩,⟨(R u107 Z2236 107),(R Z6542 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3456,(R Z7513 u94 94),(R u1 Z200 1)⟩,⟨(R Z1091 u87 87),Z4808,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1756,(R (R Z5724 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u109 Z2360 109),(R Z6849 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z360,Z3677,Z7678,Z360⟩,⟨(R u23 Z1203 23),(R (R Z5001 u63 63) u127 127),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u109 Z1925 109),Z6042,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2602 113),(R Z7005 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u43 Z531 43),(R Z3980 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1358 u94 94),(R Z5163 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2060,(R (R (R Z6260 u16 16) u80 80) u94 94),Z2060,Z2060⟩,⟨(R u56 Z2844 56),Z7246,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3209 u94 94),(R (R Z7384 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z924 84),Z4567,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1540,Z5608,Z1540,Z1540⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6588 u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨Z262,Z3527,(R (R Z7588 u28 28) u94 94),Z262⟩,⟨Z1108,Z4861,Z1108,Z1108⟩,⟨Z1807,Z5766,Z1807,Z1807⟩,⟨(R u128 Z2475 128),(R Z6908 u94 94),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z391,Z3733,(R (R Z7733 u28 28) u94 94),Z391⟩,⟨Z1255,Z5049,Z1255,Z1255⟩,⟨Z1972,Z6094,Z1972,Z1972⟩,⟨(R u84 Z2670 84),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4116,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1395,(R (R (R Z5192 u63 63) u78 78) u127 127),Z1395,Z1395⟩,⟨Z2086,Z6302,Z2086,Z2086⟩,⟨(R u113 Z2924 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3339,(R Z7424 u28 28),(R u65 Z126 65)⟩,⟨(R u84 Z1020 84),Z4644,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1601,Z5636,Z1601,Z1601⟩,⟨(R u45 Z2310 45),Z6664,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z292,Z3578,Z7620,Z292⟩,⟨Z1133,(R (R Z4903 u63 63) u127 127),Z1133,Z1133⟩,⟨Z1858,Z5805,Z1858,Z1858⟩,⟨(R u113 Z2515 113),Z6934,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3816,(R Z7772 u94 94),(R u65 Z440 65)⟩,⟨Z1302,(R (R (R Z5101 u63 63) u78 78) u127 127),Z1302,Z1302⟩,⟨Z1992,Z6158,Z1992,Z1992⟩,⟨Z2734,Z7149,Z2734,Z2734⟩⟩,⟨⟨(R u45 Z628 45),(R Z4168 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1445,Z5253,Z1445,Z1445⟩,⟨Z2155,Z6356,Z2155,Z2155⟩,⟨Z2971,(R (R (R Z7322 u16 16) u28 28) u80 80),Z2971,Z2971⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7345 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z748 u16 16),Z4423,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1492,(R (R Z5442 u63 63) u127 127),Z1492,Z1492⟩,⟨(R u43 Z2223 43),Z6470,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u84 Z179 84),Z3417,(R Z7456 u94 94),(R u84 Z179 84)⟩,⟨(R u84 Z1040 84),(R Z4753 u78 78),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u128 Z1669 128),(R (R Z5686 u63 63) u127 127),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u45 Z2331 45),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z344,Z3639,(R Z7656 u94 94),Z344⟩,⟨(R u23 Z1159 23),Z4981,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1886,(R (R Z5966 u16 16) u80 80),Z1886,Z1886⟩,⟨(R u113 Z2553 113),(R Z6973 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z505,Z3864,Z7843,Z505⟩,⟨Z1336,(R Z5142 u78 78),Z1336,Z1336⟩,⟨Z2048,(R (R Z6241 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u56 Z2790 56),Z7200,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3158,(R (R (R Z7365 u16 16) u80 80) u94 94),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4511 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1526,Z5587,Z1526,Z1526⟩,⟨(R u107 Z2240 107),(R Z6554 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3463,(R Z7531 u94 94),(R u65 Z227 65)⟩,⟨Z1096,Z4829,Z1096,Z1096⟩,⟨Z1772,(R (R Z5737 u63 63) u127 127),Z1772,Z1772⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6865,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z369,Z3686,Z7683,Z369⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5014,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1939,Z6054,Z1939,Z1939⟩,⟨(R u113 Z2612 113),Z7011,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4000,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1381 u28 28),(R Z5167 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2064,(R (R Z6269 u16 16) u80 80),Z2064,Z2064⟩,⟨(R u56 Z2852 56),(R Z7257 u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R Z7389 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z936,Z4584,Z936,Z936⟩,⟨Z1572,Z5612,Z1572,Z1572⟩,⟨(R u107 Z2273 107),Z6606,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z268,Z3536,(R Z7597 u94 94),Z268⟩,⟨Z1112,Z4869,Z1112,Z1112⟩,⟨(R u107 Z1827 107),(R (R Z5773 u63 63) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2492 49),(R (R Z6919 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3758,(R (R Z7738 u28 28) u94 94),(R Z400 u80 80)⟩,⟨Z1276,(R Z5061 u78 78),Z1276,Z1276⟩,⟨Z1979,Z6110,Z1979,Z1979⟩,⟨(R u49 Z2687 49),(R Z7073 u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z605,(R (R Z4120 u63 63) u127 127),Z605,Z605⟩,⟨Z1403,Z5235,Z1403,Z1403⟩,⟨(R Z2096 u120 120),(R Z6314 u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2942,(R (R Z7303 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z139,Z3357,Z7430,Z139⟩,⟨(R u84 Z1024 84),(R (R Z4648 u63 63) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5645,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2314 109),Z6682,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3596,Z7627,(R Z297 u78 78)⟩,⟨(R Z1142 u94 94),(R Z4911 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1862,(R (R Z5816 u63 63) u127 127),Z1862,Z1862⟩,⟨(R u113 Z2519 113),Z6940,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z459,Z3828,(R Z7779 u94 94),Z459⟩,⟨Z1307,(R Z5118 u78 78),Z1307,Z1307⟩,⟨Z1996,Z6174,Z1996,Z1996⟩,⟨(R u56 Z2749 56),(R (R Z7175 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4185 u63 63) u78 78) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u84 Z1453 84),Z5262,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2178,Z6372,Z2178,Z2178⟩,⟨Z2989,(R (R Z7326 u16 16) u80 80),Z2989,Z2989⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z7351 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z767,Z4448,Z767,Z767⟩,⟨Z1509,(R (R Z5472 u63 63) u127 127),Z1509,Z1509⟩,⟨(R u107 Z2227 107),Z6478,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R u84 Z183 84),Z3434,Z7474,(R u84 Z183 84)⟩,⟨(R u23 Z1056 23),(R Z4763 u78 78),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5697 u63 63) u127 127),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2335 45),(R (R Z6776 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z350 u87 87),Z3653,Z7663,(R Z350 u87 87)⟩,⟨(R u23 Z1163 23),Z4989,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1890,Z6006,Z1890,Z1890⟩,⟨(R u113 Z2557 113),Z6979,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z509,Z3874,Z509,Z509⟩,⟨Z1343,(R Z5149 u78 78),Z1343,Z1343⟩,⟨(R u56 Z2052 56),(R (R Z6246 u16 16) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 (R u23 Z2797 23) 56),(R Z7229 u94 94),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3181 u64 64),(R (R Z7371 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z905 u20 20),Z4546,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1531,Z5593,Z1531,Z1531⟩,⟨(R u43 Z2244 43),(R Z6572 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3488,(R Z7569 u94 94),(R u65 Z237 65)⟩,⟨Z1100,(R (R Z4837 u63 63) u127 127),Z1100,Z1100⟩,⟨Z1779,(R (R Z5746 u63 63) u127 127),Z1779,Z1779⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6886,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3710,(R Z7694 u28 28),(R Z378 u16 16)⟩,⟨(R u56 Z1217 56),Z5024,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1959,(R Z6068 u94 94),Z1959,Z1959⟩,⟨(R u113 Z2617 113),Z7023,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4044,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1385 u28 28),(R Z5173 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u56 Z2068 56),(R (R Z6274 u16 16) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7278,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3319,Z7411,(R u1 Z89 1)⟩,⟨(R u84 Z971 84),Z4596,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u23 Z1577 23),Z5620,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2297 45),Z6630,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z272,Z3560,(R Z7601 u94 94),Z272⟩,⟨Z1119,Z4878,Z1119,Z1119⟩,⟨Z1837,(R (R Z5782 u63 63) u127 127),Z1837,Z1837⟩,⟨(R u113 Z2507 113),(R (R Z6924 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3762,(R Z7754 u28 28),(R Z404 u80 80)⟩,⟨Z1284,(R Z5066 u78 78),Z1284,Z1284⟩,⟨Z1984,Z6124,Z1984,Z1984⟩,⟨(R u113 Z2713 113),Z7112,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4139 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1409,Z5239,Z1409,Z1409⟩,⟨(R Z2101 u120 120),Z6326,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u60 Z2950 60),(R (R Z7308 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨Z152,Z3376,(R Z7435 u94 94),Z152⟩,⟨(R u84 Z1028 84),Z4688,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1624 u87 87) u127 127),Z5657,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 Z2319 109),Z6713,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u23 Z303 23),Z3603,Z7637,(R u23 Z303 23)⟩,⟨(R Z1146 u94 94),(R Z4919 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1867,Z5830,Z1867,Z1867⟩,⟨(R u49 Z2524 49),(R Z6950 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z471,Z3832,(R Z7787 u94 94),Z471⟩,⟨Z1315,(R Z5122 u78 78),Z1315,Z1315⟩,⟨Z2018,(R Z6198 u94 94),Z2018,Z2018⟩,⟨Z2768,(R (R (R Z7179 u16 16) u80 80) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u109 Z664 109),Z4236,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1467,Z5270,Z1467,Z1467⟩,⟨Z2202,Z6404,Z2202,Z2202⟩,⟨(R Z2993 u124 124),(R (R Z7330 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u45 Z3124 45),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u65 Z29 65)⟩,⟨(R Z775 u80 80),(R (R Z4467 u63 63) u127 127),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1516 u94 94),Z5482,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2232 107),Z6486,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u84 Z187 84),Z3451,Z7483,(R u84 Z187 84)⟩,⟨Z1077,Z4774,Z1077,Z1077⟩,⟨Z1731,Z5710,Z1731,Z1731⟩,⟨(R u45 Z2339 45),Z6810,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z354,Z3668,Z7673,Z354⟩,⟨(R u23 Z1167 23),Z4995,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u45 Z1910 45),Z6034,(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨(R u49 Z2577 49),(R Z7001 u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u43 Z516 43),Z3878,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1353,(R (R (R Z5156 u63 63) u78 78) u127 127),Z1353,Z1353⟩,⟨Z2056,(R (R (R Z6254 u16 16) u28 28) u80 80),Z2056,Z2056⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z7238 u28 28),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3186 128),(R (R Z7377 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u84 Z920 84),(R (R Z4552 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1536,Z5599,Z1536,Z1536⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6580 u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨Z249,Z3496,Z7574,Z249⟩,⟨Z1104,Z4854,Z1104,Z1104⟩,⟨Z1784,Z5756,Z1784,Z1784⟩,⟨(R Z2457 u16 16),Z6895,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z383,Z3716,(R Z7701 u94 94),Z383⟩,⟨Z1241,(R (R Z5041 u63 63) u127 127),Z1241,Z1241⟩,⟨Z1966,Z6082,Z1966,Z1966⟩,⟨(R u60 Z2636 60),(R (R Z7054 u16 16) u80 80),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4076,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1390,(R Z5181 u78 78),Z1390,Z1390⟩,⟨Z2079,(R (R Z6282 u16 16) u80 80),Z2079,Z2079⟩,⟨Z2893,(R (R Z7295 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3327,Z7417,(R u65 Z116 65)⟩,⟨(R u84 Z1016 84),(R (R Z4620 u63 63) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1584,Z5627,Z1584,Z1584⟩,⟨(R u45 Z2301 45),Z6654,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z283,Z3570,Z7607,Z283⟩,⟨Z1125,(R (R Z4888 u63 63) u127 127),Z1125,Z1125⟩,⟨Z1849,Z5794,Z1849,Z1849⟩,⟨(R u113 Z2511 113),(R (R Z6928 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3773,(R Z7761 u28 28),(R u1 Z414 1)⟩,⟨Z1292,(R Z5091 u78 78),Z1292,Z1292⟩,⟨Z1988,Z6138,Z1988,Z1988⟩,⟨(R u113 Z2720 113),(R Z7138 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4156 u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1440,(R (R Z5246 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6336,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z2960 60),(R (R Z7314 u16 16) u80 80),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3393,(R (R Z7444 u28 28) u94 94),(R Z165 u20 20)⟩,⟨(R u84 Z1032 84),(R (R Z4706 u63 63) u127 127),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1647 u28 28) u64 64),Z5666,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u109 Z2323 109),Z6723,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u23 Z310 23),Z3616,(R Z7647 u28 28),(R u23 Z310 23)⟩,⟨(R u23 Z1151 23),Z4926,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1875,(R (R Z5842 u63 63) u127 127),Z1875,Z1875⟩,⟨(R u49 Z2529 49),Z6963,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z478,Z3849,Z7800,Z478⟩,⟨Z1325,(R Z5128 u78 78),Z1325,Z1325⟩,⟨Z2026,Z6218,Z2026,Z2026⟩,⟨Z2780,(R (R Z7186 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4252 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1473,(R (R Z5291 u63 63) u127 127),Z1473,Z1473⟩,⟨Z2206,Z6432,Z2206,Z2206⟩,⟨(R Z2998 u124 124),(R (R Z7335 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u107 Z3045 107),(R (R Z7340 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z724,(R (R Z4367 u63 63) u127 127),Z724,Z724⟩,⟨Z1489,(R (R Z5312 u63 63) u127 127),Z1489,Z1489⟩,⟨(R u43 Z2214 43),(R Z6458 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z176,Z3401,(R Z7453 u94 94),Z176⟩,⟨(R u84 Z1037 84),Z4740,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1656,(R (R Z5679 u63 63) u127 127),Z1656,Z1656⟩,⟨(R u109 Z2328 109),(R (R Z6766 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z333,Z3632,(R Z7653 u94 94),Z333⟩,⟨(R u23 Z1156 23),Z4954,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1882,(R (R Z5862 u63 63) u127 127),Z1882,Z1882⟩,⟨(R u113 Z2550 113),Z6968,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z499,Z3861,Z7833,Z499⟩,⟨Z1332,(R (R (R Z5137 u63 63) u78 78) u127 127),Z1332,Z1332⟩,⟨Z2044,(R (R Z6236 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2785,(R Z7193 u94 94),Z2785,Z2785⟩⟩⟩,⟨⟨⟨Z35,(R u109 Z3150 109),(R (R (R Z7362 u16 16) u80 80) u94 94),Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z4508,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1522,(R (R Z5498 u63 63) u127 127),Z1522,Z1522⟩,⟨(R u107 Z2237 107),(R Z6546 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3458,(R (R Z7522 u28 28) u94 94),(R u65 Z221 65)⟩,⟨Z1093,(R (R Z4812 u63 63) u127 127),Z1093,Z1093⟩,⟨Z1768,Z5727,Z1768,Z1768⟩,⟨(R u109 Z2361 109),(R Z6850 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z363,Z3680,Z7679,Z363⟩,⟨(R u23 Z1204 23),Z5007,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u109 Z1930 109),Z6044,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2603 113),(R Z7006 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3997,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1359 u94 94),(R (R (R Z5164 u63 63) u78 78) u127 127),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u56 Z2061 56),(R (R Z6261 u16 16) u80 80),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2846 56),(R (R Z7248 u28 28) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3306 128),(R (R Z7385 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z926,Z4568,Z926,Z926⟩,⟨Z1541,Z5609,Z1541,Z1541⟩,⟨(R u107 Z2269 107),(R Z6590 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z263,Z3528,(R Z7591 u28 28),Z263⟩,⟨Z1109,Z4863,Z1109,Z1109⟩,⟨(R u107 Z1815 107),(R (R Z5767 u63 63) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u128 Z2478 128),Z6911,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z392,Z3735,(R (R Z7734 u28 28) u94 94),Z392⟩,⟨Z1258,(R (R Z5050 u63 63) u127 127),Z1258,Z1258⟩,⟨Z1973,Z6102,Z1973,Z1973⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7060 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4117 u63 63) u127 127),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1397,Z5213,Z1397,Z1397⟩,⟨Z2088,Z6304,Z2088,Z2088⟩,⟨(R u113 Z2928 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3351,(R Z7425 u94 94),(R u65 Z127 65)⟩,⟨(R u84 Z1021 84),(R (R Z4645 u63 63) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1604,(R (R Z5637 u63 63) u127 127),Z1604,Z1604⟩,⟨(R u45 Z2311 45),Z6666,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3589,Z7623,(R Z294 u78 78)⟩,⟨Z1134,(R Z4908 u78 78),Z1134,Z1134⟩,⟨Z1859,(R (R Z5806 u63 63) u127 127),Z1859,Z1859⟩,⟨(R u113 Z2516 113),(R Z6936 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R Z7776 u94 94),(R u65 Z446 65)⟩,⟨Z1304,(R Z5115 u78 78),Z1304,Z1304⟩,⟨Z1993,Z6160,Z1993,Z1993⟩,⟨(R u56 Z2736 56),Z7160,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4170 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u84 Z1447 84),Z5256,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2175,Z6358,Z2175,Z2175⟩,⟨Z2978,(R (R (R Z7323 u16 16) u80 80) u94 94),Z2978,Z2978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z7347 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z749 u16 16),Z4432,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1503,(R (R Z5453 u63 63) u127 127),Z1503,Z1503⟩,⟨(R u43 Z2224 43),Z6472,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z180,Z3418,(R Z7457 u94 94),Z180⟩,⟨(R u84 Z1041 84),(R Z4755 u78 78),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R (R Z1672 u80 80) u94 94),Z5687,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u45 Z2332 45),(R (R Z6771 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z347 u87 87),Z3641,(R Z7657 u94 94),(R Z347 u87 87)⟩,⟨(R u23 Z1160 23),Z4983,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1887,Z5982,Z1887,Z1887⟩,⟨(R u113 Z2554 113),Z6975,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3866,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1337,(R Z5143 u78 78),Z1337,Z1337⟩,⟨Z2049,(R (R Z6242 u16 16) u80 80),Z2049,Z2049⟩,⟨(R u56 (R u23 Z2791 23) 56),Z7215,(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3176,(R (R (R Z7366 u16 16) u80 80) u94 94),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4512 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1527,Z5588,Z1527,Z1527⟩,⟨(R u107 Z2241 107),(R Z6558 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3464,(R Z7533 u94 94),(R u65 Z231 65)⟩,⟨Z1097,Z4830,Z1097,Z1097⟩,⟨Z1774,Z5738,Z1774,Z1774⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6869,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z372,Z3688,Z7685,Z372⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5015,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z1943,Z6056,Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z7016,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4004,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1382 u28 28),(R Z5170 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u56 Z2065 56),(R (R Z6270 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2853 56),(R Z7259 u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R (R Z7392 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u23 Z953 23),(R (R Z4586 u63 63) u127 127),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1573,Z5615,Z1573,Z1573⟩,⟨(R u107 Z2275 107),Z6610,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z269,Z3540,(R Z7598 u94 94),Z269⟩,⟨Z1113,Z4871,Z1113,Z1113⟩,⟨(R u107 Z1828 107),Z5774,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2499 49),(R (R Z6920 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3759,(R (R Z7739 u28 28) u94 94),(R Z401 u80 80)⟩,⟨Z1279,(R Z5063 u78 78),Z1279,Z1279⟩,⟨Z1981,Z6114,Z1981,Z1981⟩,⟨(R u49 Z2688 49),(R Z7086 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z606,(R Z4124 u78 78),Z606,Z606⟩,⟨Z1404,Z5236,Z1404,Z1404⟩,⟨(R Z2098 u120 120),(R Z6316 u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2946,(R (R Z7304 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z141,Z3359,Z7431,Z141⟩,⟨(R u84 Z1025 84),Z4656,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1621 u127 127),(R (R Z5646 u63 63) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 Z2315 109),Z6690,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3598,Z7628,(R Z298 u78 78)⟩,⟨(R Z1143 u94 94),(R Z4912 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1863,Z5818,Z1863,Z1863⟩,⟨(R u113 Z2521 113),Z6941,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z460,Z3829,(R Z7782 u94 94),Z460⟩,⟨Z1312,(R Z5119 u78 78),Z1312,Z1312⟩,⟨Z2006,Z6178,Z2006,Z2006⟩,⟨(R u56 Z2750 56),(R (R Z7176 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4186 u63 63) u78 78) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u84 Z1456 84),Z5263,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2179,Z6380,Z2179,Z2179⟩,⟨Z2990,(R (R Z7327 u16 16) u80 80),Z2990,Z2990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3105,(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),(R u65 Z26 65)⟩,⟨(R Z772 u80 80),Z4464,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1513 u94 94),Z5474,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2228 107),Z6480,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u84 Z184 84),Z3436,Z7475,(R u84 Z184 84)⟩,⟨(R u23 Z1057 23),(R Z4766 u78 78),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5700,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2336 45),(R Z6784 u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z351 u87 87),Z3654,Z7664,(R Z351 u87 87)⟩,⟨(R u23 Z1164 23),(R (R Z4990 u63 63) u127 127),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u45 Z1892 45),Z6014,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2558 113),Z6980,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3875,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1347,(R Z5150 u78 78),Z1347,Z1347⟩,⟨Z2053,(R (R Z6248 u16 16) u80 80),Z2053,Z2053⟩,⟨(R (R Z2834 u120 120) u127 127),Z7232,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3182 u64 64),(R (R Z7372 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z906 u20 20),(R (R Z4549 u63 63) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1533,Z5596,Z1533,Z1533⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6574 u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3491,Z7570,(R u65 Z239 65)⟩,⟨Z1101,Z4840,Z1101,Z1101⟩,⟨Z1780,(R (R Z5752 u63 63) u127 127),Z1780,Z1780⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6888,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3712,(R Z7695 u28 28),(R Z379 u16 16)⟩,⟨(R u56 Z1221 56),(R (R Z5028 u63 63) u127 127),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1962,Z6070,Z1962,Z1962⟩,⟨Z2626,Z7027,Z2626,Z2626⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4046 u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1386,(R Z5176 u78 78),Z1386,Z1386⟩,⟨(R u56 Z2069 56),(R (R Z6278 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7280,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3321,(R Z7413 u28 28),(R u1 Z91 1)⟩,⟨(R u84 Z972 84),Z4604,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1578,Z5623,Z1578,Z1578⟩,⟨(R u45 Z2298 45),Z6638,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z273,Z3561,(R Z7602 u94 94),Z273⟩,⟨Z1121,(R (R Z4882 u63 63) u127 127),Z1121,Z1121⟩,⟨Z1840,(R (R Z5788 u63 63) u127 127),Z1840,Z1840⟩,⟨(R u113 Z2508 113),(R (R Z6925 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3763,(R Z7755 u28 28),(R Z405 u80 80)⟩,⟨Z1286,(R Z5068 u78 78),Z1286,Z1286⟩,⟨Z1985,(R Z6130 u28 28),Z1985,Z1985⟩,⟨(R u113 Z2714 113),Z7114,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4142 u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1410,Z5241,Z1410,Z1410⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6330,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z2957 60),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨Z156,Z3378,Z7436,Z156⟩,⟨(R u84 Z1029 84),(R (R Z4690 u63 63) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1625,Z5658,Z1625,Z1625⟩,⟨(R u109 Z2320 109),(R (R Z6715 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u23 Z306 23),Z3613,(R (R Z7643 u28 28) u94 94),(R u23 Z306 23)⟩,⟨(R Z1147 u94 94),(R (R (R Z4920 u63 63) u78 78) u127 127),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1870,(R (R Z5831 u63 63) u127 127),Z1870,Z1870⟩,⟨(R u49 Z2525 49),Z6959,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z472,Z3833,(R Z7788 u94 94),Z472⟩,⟨Z1316,(R Z5125 u78 78),Z1316,Z1316⟩,⟨Z2020,Z6202,Z2020,Z2020⟩,⟨Z2769,(R (R Z7180 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4249 u63 63) u127 127),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1468,Z5271,Z1468,Z1468⟩,⟨Z2203,(R Z6416 u94 94),Z2203,Z2203⟩,⟨(R Z2994 u124 124),(R (R Z7332 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u45 Z3125 45),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u65 Z30 65)⟩,⟨Z776,(R (R Z4468 u63 63) u127 127),Z776,Z776⟩,⟨(R Z1517 u94 94),Z5483,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2233 107),(R Z6498 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z189,Z3452,Z7489,Z189⟩,⟨Z1088,(R (R Z4783 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1742,Z5712,Z1742,Z1742⟩,⟨(R u109 Z2356 109),(R Z6819 u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z356,Z3672,Z7674,Z356⟩,⟨(R u23 Z1168 23),Z4996,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1913,(R (R Z6037 u16 16) u80 80),Z1913,Z1913⟩,⟨(R u49 Z2578 49),(R Z7002 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3879,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1354 u94 94),(R Z5157 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u56 Z2057 56),(R (R (R Z6256 u16 16) u28 28) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z7239 u94 94),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3195 128),(R (R Z7379 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u84 Z921 84),Z4556,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1537,Z5603,Z1537,Z1537⟩,⟨(R u43 Z2249 43),(R Z6582 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z256,Z3498,Z7576,Z256⟩,⟨Z1105,(R (R Z4858 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u43 Z1789 43),(R (R Z5760 u63 63) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6901 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z385,Z3719,(R Z7703 u94 94),Z385⟩,⟨(R u84 Z1244 84),Z5042,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1967,Z6086,Z1967,Z1967⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7055 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4084,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1391,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1391,Z1391⟩,⟨Z2080,(R (R Z6284 u16 16) u80 80),Z2080,Z2080⟩,⟨(R u49 Z2902 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3328,Z7418,(R u65 Z117 65)⟩,⟨(R u84 Z1017 84),Z4624,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u23 Z1586 23),Z5630,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2306 45),Z6658,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z285,Z3572,Z7608,Z285⟩,⟨Z1127,(R (R Z4893 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1850,(R (R Z5795 u63 63) u127 127),Z1850,Z1850⟩,⟨(R u113 Z2512 113),(R (R Z6929 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z429,Z3774,(R Z7763 u28 28),Z429⟩,⟨Z1293,(R Z5094 u78 78),Z1293,Z1293⟩,⟨Z1989,Z6140,Z1989,Z1989⟩,⟨(R u113 Z2725 113),(R Z7139 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z618,(R Z4160 u78 78),Z618,Z618⟩,⟨(R u84 Z1441 84),Z5247,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6338,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 Z2961 60),(R (R Z7317 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨Z172,Z3394,(R Z7447 u28 28),Z172⟩,⟨(R u84 Z1033 84),(R (R Z4708 u63 63) u127 127),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z5671 u63 63) u127 127),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2324 109),Z6725,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u23 Z320 23),Z3617,(R Z7648 u28 28),(R u23 Z320 23)⟩,⟨(R u23 Z1152 23),Z4928,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1876,(R (R Z5846 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u49 Z2530 49),Z6964,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z484,Z3854,Z7808,Z484⟩,⟨Z1326,(R Z5131 u78 78),Z1326,Z1326⟩,⟨Z2032,Z6222,Z2032,Z2032⟩,⟨(R Z2781 u120 120),Z7189,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z694 u16 16),Z4340,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1475,(R (R Z5297 u63 63) u127 127),Z1475,Z1475⟩,⟨(R u43 Z2210 43),Z6436,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2999,(R (R Z7336 u16 16) u80 80),Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3047 u124 124) u127 127),(R (R Z7341 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z746 u16 16),(R (R Z4368 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1490,Z5431,Z1490,Z1490⟩,⟨(R u43 Z2216 43),(R Z6460 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R u84 Z177 84),Z3403,(R Z7454 u94 94),(R u84 Z177 84)⟩,⟨(R u84 Z1038 84),Z4746,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u128 Z1658 128),Z5682,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨Z2329,(R (R Z6767 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z335,Z3635,(R Z7654 u94 94),Z335⟩,⟨(R u23 Z1157 23),(R (R Z4965 u63 63) u127 127),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1884,(R (R Z5868 u63 63) u127 127),Z1884,Z1884⟩,⟨(R u113 Z2551 113),Z6969,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z500,Z3862,Z7834,Z500⟩,⟨(R Z1333 u28 28),(R Z5138 u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2046,(R (R Z6237 u16 16) u80 80),Z2046,Z2046⟩,⟨(R Z2786 u120 120),Z7194,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3151 109),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4509 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1524,(R (R Z5502 u63 63) u127 127),Z1524,Z1524⟩,⟨(R u107 Z2238 107),(R Z6549 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3460,(R Z7525 u28 28),(R u65 Z225 65)⟩,⟨(R Z1094 u87 87),Z4826,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1770,Z5730,Z1770,Z1770⟩,⟨(R u109 Z2363 109),(R Z6851 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z365,Z3683,Z7680,Z365⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5010,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u109 Z1931 109),Z6048,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2604 113),(R Z7007 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3998,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1360,(R Z5165 u78 78),Z1360,Z1360⟩,⟨Z2062,(R (R Z6264 u16 16) u80 80),Z2062,Z2062⟩,⟨(R u56 Z2847 56),(R Z7251 u28 28),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R (R Z7386 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z927,Z4570,Z927,Z927⟩,⟨Z1544,Z5610,Z1544,Z1544⟩,⟨(R u107 Z2270 107),(R Z6592 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z265,Z3531,(R Z7593 u28 28),Z265⟩,⟨Z1110,(R (R Z4867 u63 63) u127 127),Z1110,Z1110⟩,⟨(R u107 Z1818 107),Z5769,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2483 u80 80),(R (R Z6917 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z395,Z3739,(R (R Z7735 u28 28) u94 94),Z395⟩,⟨Z1267,(R (R Z5056 u63 63) u127 127),Z1267,Z1267⟩,⟨Z1975,(R (R Z6106 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2681,(R (R Z7062 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z593,(R (R Z4118 u63 63) u127 127),Z593,Z593⟩,⟨Z1398,Z5217,Z1398,Z1398⟩,⟨Z2090,(R Z6309 u28 28),Z2090,Z2090⟩,⟨(R u113 Z2934 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3352,Z7426,(R u65 Z128 65)⟩,⟨(R u84 Z1022 84),(R (R Z4646 u63 63) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1610,Z5638,Z1610,Z1610⟩,⟨(R u45 Z2312 45),Z6674,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3591,Z7624,(R Z295 u78 78)⟩,⟨Z1137,(R Z4909 u78 78),Z1137,Z1137⟩,⟨Z1860,Z5809,Z1860,Z1860⟩,⟨(R u113 Z2517 113),(R Z6937 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3826,(R Z7777 u94 94),(R u65 Z449 65)⟩,⟨Z1305,(R Z5116 u78 78),Z1305,Z1305⟩,⟨Z1994,Z6162,Z1994,Z1994⟩,⟨Z2742,(R (R Z7173 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R u45 Z633 45),(R Z4172 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u84 Z1450 84),(R (R Z5257 u63 63) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2176,(R Z6362 u28 28),Z2176,Z2176⟩,⟨Z2979,(R (R Z7324 u16 16) u80 80),Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 (R Z3076 u28 28) 60),(R (R Z7349 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z750,Z4433,Z750,Z750⟩,⟨Z1506,Z5459,Z1506,Z1506⟩,⟨(R u43 Z2225 43),Z6474,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u84 Z181 84),Z3432,(R Z7458 u94 94),(R u84 Z181 84)⟩,⟨Z1042,(R Z4757 u78 78),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5692 u63 63) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2333 45),(R (R Z6773 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z348,Z3649,(R Z7658 u94 94),Z348⟩,⟨(R u23 Z1161 23),Z4985,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1888,(R Z5994 u94 94),Z1888,Z1888⟩,⟨(R u113 Z2555 113),Z6976,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3868,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1341,(R Z5146 u78 78),Z1341,Z1341⟩,⟨Z2050,(R (R Z6244 u16 16) u80 80),Z2050,Z2050⟩,⟨(R u56 Z2793 56),(R Z7218 u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3179 u64 64),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u1 Z40 1)⟩,⟨Z883,Z4516,Z883,Z883⟩,⟨Z1529,Z5589,Z1529,Z1529⟩,⟨Z2242,(R Z6562 u28 28),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z232 65),Z3465,(R Z7537 u94 94),(R u65 Z232 65)⟩,⟨Z1098,Z4831,Z1098,Z1098⟩,⟨Z1775,(R (R Z5742 u63 63) u127 127),Z1775,Z1775⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6874,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3707,(R (R Z7688 u28 28) u94 94),(R Z375 u16 16)⟩,⟨Z1215,(R (R Z5020 u63 63) u127 127),Z1215,Z1215⟩,⟨Z1950,(R Z6062 u28 28),Z1950,Z1950⟩,⟨(R u113 Z2614 113),Z7018,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4012,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1383 u28 28),(R (R (R Z5171 u63 63) u78 78) u127 127),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u56 Z2066 56),(R (R Z6272 u16 16) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2856 56),(R Z7261 u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨Z87,(R u128 (R (R Z3316 u120 120) u124 124) 128),(R (R Z7393 u16 16) u80 80),Z87⟩,⟨(R Z960 u20 20),(R (R Z4588 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u23 Z1574 23),(R (R Z5616 u63 63) u127 127),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u107 Z2277 107),Z6618,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z270,Z3553,(R Z7599 u94 94),Z270⟩,⟨Z1114,(R (R Z4875 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u107 Z1830 107),Z5777,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2505 49),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z402,Z3760,(R Z7744 u28 28),Z402⟩,⟨Z1281,(R Z5064 u78 78),Z1281,Z1281⟩,⟨Z1982,Z6120,Z1982,Z1982⟩,⟨(R u113 Z2708 113),(R Z7098 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z607,(R Z4137 u78 78),Z607,Z607⟩,⟨Z1407,Z5237,Z1407,Z1407⟩,⟨(R Z2099 u120 120),Z6318,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u60 Z2947 60),(R (R Z7305 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨Z146,Z3373,Z7432,Z146⟩,⟨(R u84 Z1026 84),(R (R Z4670 u63 63) u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z5652 u63 63) u127 127),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u109 Z2316 109),Z6694,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3601,(R Z7633 u28 28),(R Z299 u78 78)⟩,⟨Z1144,(R Z4914 u78 78),Z1144,Z1144⟩,⟨Z1864,(R (R Z5822 u63 63) u127 127),Z1864,Z1864⟩,⟨Z2522,Z6942,Z2522,Z2522⟩⟩,⟨⟨Z466,Z3830,(R Z7783 u94 94),Z466⟩,⟨Z1313,(R Z5120 u78 78),Z1313,Z1313⟩,⟨Z2009,Z6186,Z2009,Z2009⟩,⟨Z2754,(R (R Z7177 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4188 u63 63) u78 78) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1462 u124 124),(R (R Z5267 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2197,Z6386,Z2197,Z2197⟩,⟨Z2991,(R (R Z7328 u16 16) u80 80),Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u45 Z3113 45),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u65 Z27 65)⟩,⟨(R Z773 u80 80),(R (R Z4465 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1514 u94 94),Z5476,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2229 107),Z6482,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z185,Z3437,Z7479,Z185⟩,⟨Z1067,(R (R (R Z4767 u63 63) u78 78) u127 127),Z1067,Z1067⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5701 u63 63) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2337 45),Z6786,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z352 u87 87),Z3656,Z7668,(R Z352 u87 87)⟩,⟨(R u23 Z1165 23),Z4993,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u45 Z1898 45),Z6018,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2574,(R (R Z6992 u28 28) u94 94),Z2574,Z2574⟩⟩,⟨⟨(R Z511 u78 78),Z3876,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1348,(R Z5151 u78 78),Z1348,Z1348⟩,⟨Z2054,(R (R Z6249 u16 16) u80 80),Z2054,Z2054⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z7233,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3184 u64 64),(R (R Z7373 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z907 u20 20),(R (R Z4550 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1534,(R (R Z5597 u63 63) u127 127),Z1534,Z1534⟩,⟨(R u43 Z2246 43),(R Z6576 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z244,Z3493,Z7571,Z244⟩,⟨Z1102,Z4843,Z1102,Z1102⟩,⟨Z1781,Z5753,Z1781,Z1781⟩,⟨Z2435,Z6889,Z2435,Z2435⟩⟩,⟨⟨Z380,Z3713,(R Z7697 u94 94),Z380⟩,⟨(R u84 Z1238 84),(R (R Z5035 u63 63) u127 127),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1964,Z6072,Z1964,Z1964⟩,⟨Z2628,Z7031,Z2628,Z2628⟩⟩,⟨⟨Z559,(R (R Z4048 u63 63) u127 127),Z559,Z559⟩,⟨Z1387,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1387,Z1387⟩,⟨Z2076,(R (R Z6280 u16 16) u80 80),Z2076,Z2076⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7293 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3325,(R Z7414 u94 94),(R u1 Z92 1)⟩,⟨Z982,Z4616,Z982,Z982⟩,⟨(R u23 Z1580 23),(R (R Z5624 u63 63) u127 127),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2299 45),Z6642,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z276,Z3564,(R Z7603 u94 94),Z276⟩,⟨Z1122,Z4884,Z1122,Z1122⟩,⟨Z1841,Z5789,Z1841,Z1841⟩,⟨(R u113 Z2509 113),(R (R Z6926 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z406,Z3764,(R Z7756 u28 28),Z406⟩,⟨Z1287,(R Z5071 u78 78),Z1287,Z1287⟩,⟨Z1986,(R Z6132 u28 28),Z1986,Z1986⟩,⟨(R u113 Z2718 113),Z7115,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z615,(R Z4144 u78 78),Z615,Z615⟩,⟨Z1411,Z5242,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6332,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 Z2958 60),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨Z159,Z3380,Z7438,Z159⟩,⟨(R u84 Z1030 84),(R (R Z4692 u63 63) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1627,(R (R Z5662 u63 63) u127 127),Z1627,Z1627⟩,⟨(R u109 Z2321 109),Z6719,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u23 Z308 23),Z3614,(R Z7645 u28 28),(R u23 Z308 23)⟩,⟨(R u23 Z1149 23),Z4922,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1873,(R (R Z5837 u63 63) u127 127),Z1873,Z1873⟩,⟨(R u49 Z2526 49),(R Z6961 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z475,Z3842,(R Z7791 u94 94),Z475⟩,⟨Z1317,(R (R (R Z5126 u63 63) u78 78) u127 127),Z1317,Z1317⟩,⟨Z2021,Z6210,Z2021,Z2021⟩,⟨Z2777,(R (R Z7182 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z688,(R (R Z4250 u63 63) u127 127),Z688,Z688⟩,⟨Z1470,(R (R Z5276 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2204,Z6420,Z2204,Z2204⟩,⟨(R Z2995 u124 124),(R (R (R Z7333 u16 16) u28 28) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u109 Z3137 109),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4470,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1518,(R (R Z5487 u63 63) u127 127),Z1518,Z1518⟩,⟨(R u107 Z2234 107),(R (R Z6534 u28 28) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z194,Z3454,(R Z7492 u94 94),Z194⟩,⟨(R Z1089 u87 87),Z4804,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1754,(R (R Z5716 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u109 Z2357 109),(R Z6820 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z357,Z3674,Z7675,Z357⟩,⟨(R u23 Z1172 23),Z4997,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u109 Z1918 109),(R (R Z6038 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2579 49),(R Z7003 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3881,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1355 u94 94),(R Z5158 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2058,(R (R (R Z6257 u16 16) u80 80) u94 94),Z2058,Z2058⟩,⟨(R u56 Z2841 56),Z7240,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3196 128),(R (R Z7380 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u84 Z922 84),Z4560,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1538,Z5606,Z1538,Z1538⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6584 u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨Z258,Z3517,(R Z7578 u28 28),Z258⟩,⟨Z1106,Z4859,Z1106,Z1106⟩,⟨(R u43 Z1792 43),Z5761,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6904,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z386,Z3722,Z7708,Z386⟩,⟨(R (R Z1251 u87 87) u120 120),Z5045,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1969,Z6090,Z1969,Z1969⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7056 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4092,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1393,(R Z5185 u78 78),Z1393,Z1393⟩,⟨Z2082,(R (R Z6286 u16 16) u80 80),Z2082,Z2082⟩,⟨Z2916,(R (R (R Z7297 u16 16) u28 28) u80 80),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3335,Z7419,(R u65 Z118 65)⟩,⟨(R u84 Z1018 84),Z4628,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u23 Z1589 23),(R (R Z5631 u63 63) u127 127),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2308 45),Z6660,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z286,Z3574,Z7618,Z286⟩,⟨Z1128,Z4896,Z1128,Z1128⟩,⟨Z1853,Z5797,Z1853,Z1853⟩,⟨(R u113 Z2513 113),(R (R Z6930 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3810,(R Z7764 u28 28),(R u65 Z434 65)⟩,⟨Z1296,(R Z5096 u78 78),Z1296,Z1296⟩,⟨Z1990,Z6142,Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R Z7140 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4164 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1442,Z5248,Z1442,Z1442⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6340,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 Z2962 60),(R (R Z7320 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3395,(R Z7449 u28 28),(R u84 Z173 84)⟩,⟨(R u84 Z1034 84),(R (R Z4732 u63 63) u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5674,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2325 109),(R (R Z6732 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z328,Z3618,(R Z7649 u28 28),Z328⟩,⟨(R u23 Z1153 23),Z4931,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1877,(R (R Z5852 u63 63) u127 127),Z1877,Z1877⟩,⟨(R u49 Z2531 49),Z6965,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z488,Z3858,Z7809,Z488⟩,⟨Z1327,(R Z5132 u78 78),Z1327,Z1327⟩,⟨Z2034,Z6226,Z2034,Z2034⟩,⟨(R Z2782 u120 120),Z7190,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z695 u16 16),Z4348,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1477,Z5301,Z1477,Z1477⟩,⟨(R u43 Z2211 43),Z6440,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z7337 u16 16) u80 80),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R u60 Z3073 60) u64 64),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u65 Z20 65)⟩,⟨(R Z747 u16 16),Z4421,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1491,Z5435,Z1491,Z1491⟩,⟨(R u43 Z2222 43),Z6466,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z178,Z3412,(R Z7455 u94 94),Z178⟩,⟨(R u84 Z1039 84),(R (R Z4750 u63 63) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u128 Z1660 128),Z5685,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 Z2330 45),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z341,Z3637,(R Z7655 u94 94),Z341⟩,⟨(R u23 Z1158 23),Z4980,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1885,Z5958,Z1885,Z1885⟩,⟨(R u113 Z2552 113),(R Z6972 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z501,Z3863,Z7837,Z501⟩,⟨Z1335,(R Z5141 u78 78),Z1335,Z1335⟩,⟨Z2047,(R (R Z6238 u16 16) u80 80),Z2047,Z2047⟩,⟨Z2787,Z7196,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3153 u127 127),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4510 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1525,(R (R Z5508 u63 63) u127 127),Z1525,Z1525⟩,⟨(R u107 Z2239 107),(R Z6550 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3462,(R Z7527 u28 28),(R u65 Z226 65)⟩,⟨Z1095,Z4828,Z1095,Z1095⟩,⟨Z1771,(R (R Z5731 u63 63) u127 127),Z1771,Z1771⟩,⟨(R Z2381 u78 78),Z6860,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z366,Z3684,Z7682,Z366⟩,⟨(R u23 Z1209 23),(R (R Z5011 u63 63) u127 127),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u109 Z1936 109),Z6052,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2605 113),Z7009,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3999,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1371,(R Z5166 u78 78),Z1371,Z1371⟩,⟨(R u56 Z2063 56),(R (R Z6266 u16 16) u80 80),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2850 56),(R Z7255 u28 28),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),(R (R Z7388 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z934,Z4572,Z934,Z934⟩,⟨Z1545,Z5611,Z1545,Z1545⟩,⟨(R u107 Z2272 107),(R Z6594 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z267,Z3533,(R Z7594 u28 28),Z267⟩,⟨Z1111,Z4868,Z1111,Z1111⟩,⟨(R u107 Z1819 107),Z5772,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2491 49),(R (R Z6918 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z398,Z3756,(R (R Z7737 u28 28) u94 94),Z398⟩,⟨Z1275,(R Z5060 u78 78),Z1275,Z1275⟩,⟨Z1976,(R (R Z6108 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u49 Z2682 49),(R (R Z7065 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z594,(R (R Z4119 u63 63) u127 127),Z594,Z594⟩,⟨Z1399,(R (R Z5221 u63 63) u127 127),Z1399,Z1399⟩,⟨Z2093,(R Z6310 u28 28),Z2093,Z2093⟩,⟨(R u113 Z2937 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3353,Z7428,(R u65 Z130 65)⟩,⟨(R u84 Z1023 84),(R (R Z4647 u63 63) u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1619 u87 87),(R (R Z5642 u63 63) u127 127),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2313 109),Z6678,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z296,Z3593,Z7625,Z296⟩,⟨Z1140,(R Z4910 u78 78),Z1140,Z1140⟩,⟨Z1861,(R (R Z5810 u63 63) u127 127),Z1861,Z1861⟩,⟨(R u113 Z2518 113),Z6938,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z455,Z3827,(R Z7778 u94 94),Z455⟩,⟨Z1306,(R Z5117 u78 78),Z1306,Z1306⟩,⟨Z1995,(R (R Z6170 u16 16) u80 80),Z1995,Z1995⟩,⟨(R u56 Z2748 56),(R (R Z7174 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4184 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1451,Z5258,Z1451,Z1451⟩,⟨Z2177,(R Z6366 u94 94),Z2177,Z2177⟩,⟨Z2982,(R (R Z7325 u16 16) u80 80),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z7350 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z764,Z4435,Z764,Z764⟩,⟨Z1507,(R (R Z5463 u63 63) u127 127),Z1507,Z1507⟩,⟨(R u107 Z2226 107),Z6476,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z182,Z3433,(R Z7459 u94 94),Z182⟩,⟨(R u23 Z1044 23),(R Z4760 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5693,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2334 45),(R (R Z6775 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z349 u87 87),Z3652,Z7662,(R Z349 u87 87)⟩,⟨(R u23 Z1162 23),Z4986,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1889,(R Z5996 u94 94),Z1889,Z1889⟩,⟨(R u113 Z2556 113),Z6978,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3873,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1342,(R (R (R Z5147 u63 63) u78 78) u127 127),Z1342,Z1342⟩,⟨Z2051,(R (R Z6245 u16 16) u80 80),Z2051,Z2051⟩,⟨(R u56 (R u23 Z2794 23) 56),(R Z7228 u28 28),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3180 u64 64),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u1 Z41 1)⟩,⟨(R Z904 u20 20),Z4520,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1530,Z5590,Z1530,Z1530⟩,⟨(R u43 Z2243 43),(R Z6570 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3467,Z7554,(R u65 Z233 65)⟩,⟨Z1099,Z4836,Z1099,Z1099⟩,⟨Z1778,Z5745,Z1778,Z1778⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6885 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3708,(R Z7693 u28 28),(R Z377 u16 16)⟩,⟨(R u56 Z1216 56),Z5023,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1956,(R Z6066 u94 94),Z1956,Z1956⟩,⟨(R u113 Z2616 113),Z7022,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4020,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1384 u28 28),(R Z5172 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2067,(R (R Z6273 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u56 Z2859 56),(R Z7263 u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨Z88,Z3317,(R (R Z7395 u16 16) u80 80),Z88⟩,⟨(R u84 Z970 84),Z4592,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1575,Z5617,Z1575,Z1575⟩,⟨(R Z2294 u124 124),Z6620,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z271,Z3557,(R Z7600 u94 94),Z271⟩,⟨Z1115,Z4876,Z1115,Z1115⟩,⟨Z1833,(R (R Z5778 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u113 Z2506 113),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3761,(R Z7748 u28 28),(R Z403 u80 80)⟩,⟨Z1283,(R Z5065 u78 78),Z1283,Z1283⟩,⟨Z1983,Z6122,Z1983,Z1983⟩,⟨(R u113 Z2712 113),(R Z7109 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4138 u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1408,Z5238,Z1408,Z1408⟩,⟨(R Z2100 u120 120),Z6320,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u60 Z2949 60),(R (R Z7307 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨Z150,Z3375,(R Z7434 u28 28),Z150⟩,⟨(R u84 Z1027 84),(R (R Z4672 u63 63) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5653,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2317 109),Z6702,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z300,Z3602,(R Z7634 u94 94),Z300⟩,⟨(R Z1145 u94 94),(R Z4916 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1866,(R (R Z5827 u63 63) u127 127),Z1866,Z1866⟩,⟨(R u49 Z2523 49),Z6943,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z470,Z3831,(R Z7784 u94 94),Z470⟩,⟨Z1314,(R Z5121 u78 78),Z1314,Z1314⟩,⟨Z2017,(R Z6194 u28 28),Z2017,Z2017⟩,⟨Z2759,(R (R (R Z7178 u16 16) u28 28) u80 80),Z2759,Z2759⟩⟩,⟨⟨(R u109 Z663 109),Z4216,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1466,Z5269,Z1466,Z1466⟩,⟨Z2201,Z6394,Z2201,Z2201⟩,⟨Z2992,(R (R Z7329 u16 16) u80 80),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 Z3115 45),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u65 Z28 65)⟩,⟨(R Z774 u80 80),(R (R Z4466 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1515 u94 94),(R (R Z5480 u63 63) u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2230 107),Z6484,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u84 Z186 84),Z3439,Z7480,(R u84 Z186 84)⟩,⟨Z1076,Z4771,Z1076,Z1076⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5707 u63 63) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2338 45),(R Z6809 u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z353,Z3658,Z7669,Z353⟩,⟨(R u23 Z1166 23),Z4994,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u45 Z1899 45),Z6032,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2575,(R Z6997 u28 28),Z2575,Z2575⟩⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,⟨Z1349,(R Z5152 u78 78),Z1349,Z1349⟩,⟨(R u56 Z2055 56),(R (R Z6250 u16 16) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R Z2836 u87 87) u120 120),Z7234,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3185 128),(R (R Z7374 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z908,(R (R Z4551 u63 63) u127 127),Z908,Z908⟩,⟨Z1535,Z5598,Z1535,Z1535⟩,⟨(R u43 Z2247 43),(R Z6578 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z247,Z3495,Z7572,Z247⟩,⟨Z1103,(R (R Z4848 u63 63) u127 127),Z1103,Z1103⟩,⟨Z1782,Z5754,Z1782,Z1782⟩,⟨(R Z2456 u64 64),(R Z6892 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z382,Z3715,(R Z7699 u94 94),Z382⟩,⟨(R u84 Z1239 84),Z5036,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1965,Z6074,Z1965,Z1965⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7032,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z565,(R Z4052 u78 78),Z565,Z565⟩,⟨Z1389,(R Z5178 u78 78),Z1389,Z1389⟩,⟨Z2077,(R (R Z6281 u16 16) u80 80),Z2077,Z2077⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7294 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3326,Z7415,(R u65 Z115 65)⟩,⟨(R Z988 u87 87),(R (R Z4618 u63 63) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u23 Z1583 23),Z5625,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2300 45),Z6646,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z277,Z3569,Z7605,Z277⟩,⟨Z1124,Z4887,Z1124,Z1124⟩,⟨Z1847,Z5791,Z1847,Z1847⟩,⟨(R u113 Z2510 113),(R (R Z6927 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3765,(R Z7759 u28 28),(R u1 Z411 1)⟩,⟨Z1290,(R (R (R Z5072 u63 63) u78 78) u127 127),Z1290,Z1290⟩,⟨Z1987,(R Z6134 u94 94),Z1987,Z1987⟩,⟨(R u113 Z2719 113),(R Z7137 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4152 u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1412,Z5245,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6334,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 Z2959 60),(R (R Z7312 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3392,Z7442,(R Z164 u20 20)⟩,⟨(R u84 Z1031 84),Z4704,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1646 u16 16) u28 28),Z5665,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u109 Z2322 109),(R Z6722 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z309,Z3615,(R Z7646 u28 28),Z309⟩,⟨(R u23 Z1150 23),Z4925,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1874,Z5841,Z1874,Z1874⟩,⟨(R u49 Z2528 49),(R Z6962 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z477,Z3847,(R Z7792 u94 94),Z477⟩,⟨Z1324,(R Z5127 u78 78),Z1324,Z1324⟩,⟨Z2023,Z6214,Z2023,Z2023⟩,⟨Z2778,(R (R Z7184 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4251 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1471,(R (R Z5284 u63 63) u127 127),Z1471,Z1471⟩,⟨Z2205,Z6428,Z2205,Z2205⟩,⟨(R Z2996 u124 124),(R (R (R Z7334 u16 16) u80 80) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u109 Z3139 109),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4484,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1520,Z5489,Z1520,Z1520⟩,⟨(R u107 Z2235 107),(R Z6538 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3455,(R Z7503 u94 94),(R u1 Z195 1)⟩,⟨(R Z1090 u87 87),Z4806,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1755,Z5720,Z1755,Z1755⟩,⟨(R u109 Z2358 109),Z6826,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z359,Z3675,Z7676,Z359⟩,⟨Z1201,Z5000,Z1201,Z1201⟩,⟨(R u109 Z1924 109),(R (R Z6040 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2588 49),(R Z7004 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3976,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1356 u94 94),(R Z5160 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u56 Z2059 56),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2843 56),Z7242,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3198 128),(R (R Z7383 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u84 Z923 84),Z4565,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1539,(R (R Z5607 u63 63) u127 127),Z1539,Z1539⟩,⟨(R u43 Z2251 43),(R Z6586 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z261,Z3521,Z7584,Z261⟩,⟨Z1107,Z4860,Z1107,Z1107⟩,⟨(R u43 Z1793 43),Z5763,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6905,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z389,Z3724,Z7709,Z389⟩,⟨Z1254,(R (R Z5046 u63 63) u127 127),Z1254,Z1254⟩,⟨Z1970,Z6092,Z1970,Z1970⟩,⟨(R u84 Z2664 84),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z589 u28 28),Z4100,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1394,(R (R (R Z5186 u63 63) u78 78) u127 127),Z1394,Z1394⟩,⟨Z2084,Z6294,Z2084,Z2084⟩,⟨(R u113 Z2921 113),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3337,Z7420,(R u65 Z125 65)⟩,⟨(R u84 Z1019 84),Z4632,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1599,Z5632,Z1599,Z1599⟩,⟨(R u45 Z2309 45),Z6662,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z289,Z3575,Z7619,Z289⟩,⟨Z1131,(R (R Z4897 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1856,(R (R Z5801 u63 63) u127 127),Z1856,Z1856⟩,⟨(R u113 Z2514 113),Z6933,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3813,(R Z7771 u94 94),(R u65 Z437 65)⟩,⟨Z1301,(R Z5097 u78 78),Z1301,Z1301⟩,⟨Z1991,Z6156,Z1991,Z1991⟩,⟨Z2731,(R Z7142 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u45 Z627 45),(R Z4166 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u84 Z1444 84),Z5252,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6352,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2965,(R (R Z7321 u16 16) u80 80),Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z174,Z3397,(R Z7450 u28 28),Z174⟩,⟨(R u84 Z1035 84),Z4734,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5675,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2326 109),Z6736,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z330,Z3619,(R Z7650 u28 28),Z330⟩,⟨(R u23 Z1154 23),Z4935,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1878,Z5855,Z1878,Z1878⟩,⟨(R u49 Z2532 49),Z6966,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z489,Z3859,Z7812,Z489⟩,⟨(R Z1328 u28 28),(R Z5133 u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2035,Z6227,Z2035,Z2035⟩,⟨(R Z2783 u120 120),Z7191,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z696,Z4364,Z696,Z696⟩,⟨Z1487,(R (R Z5302 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u43 Z2212 43),Z6450,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R Z7338 u16 16) u80 80),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40832 ok40832)
