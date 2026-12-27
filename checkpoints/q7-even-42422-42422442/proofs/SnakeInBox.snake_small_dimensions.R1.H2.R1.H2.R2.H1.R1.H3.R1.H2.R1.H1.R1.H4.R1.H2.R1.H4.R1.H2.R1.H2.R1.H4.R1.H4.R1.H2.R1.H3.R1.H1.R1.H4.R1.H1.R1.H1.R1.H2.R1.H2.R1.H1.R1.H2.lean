import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s39511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 11068532865973856059404) (lf 8855274911780210950174) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344237589254090412032012) (lf 1080977168320561230) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 17181229094) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3375481) (lf 2885787659) (lf 2885787659)) (node (lf 8120639543) (lf 102266124582956) (lf 8120639543) (lf 8120639543)) (node (lf 1080987069898670284) (lf 140748226887688) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1657386792662171728) (lf 8707718984583891894322) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1269787) (lf 12215148598) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 112163071557696) (lf 12953575607) (lf 12953575607)) (node (lf 680011) (lf 13153894412) (lf 680011) (lf 680011)) (lf 1040507)) (node (node (lf 10846928731713944436742) (lf 1144021520621748288) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8412670172895966150788) (lf 864793391090106426) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 12751994942) (lf 7852597349) (lf 7852597349)) (lf 3457297))) (node (node (node (lf 7158066364012550996100) (lf 3539277) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040419471) (lf 927828392710619166) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465414) (lf 129756533358700) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693645) (lf 7674692304856976687146) (lf 7315693645) (lf 7315693645))) (node (node (lf 13892706443) (lf 3359103) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 819749698234925100) (lf 33539064487979) (lf 33539064487979)) (node (lf 134704738771093) (lf 134149546344456) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153054011597586640) (lf 8560226100085774745656) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12684894357) (lf 13691805772) (lf 12684894357) (lf 12684894357)) (node (lf 9371810785588751548574) (lf 123158993305676) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321749) (lf 1062957271447273484) (lf 6510321749) (lf 6510321749)) (lf 1711434935858593852)) (node (node (lf 31338833174565) (lf 1008922877850550356) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 8265096210403906191418) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 855787294031331388) (lf 15369543845) (lf 15369543845)) (lf 3473695))) (node (node (node (lf 882795696851320965) (lf 3391835) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 133603213598867) (lf 113260972589096) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750412365) (lf 15839420524) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 104466221613116) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 864777994168983582) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 8265069181109560524844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 974871) (lf 8707908112678497615880) (lf 974871) (lf 974871)) (node (lf 8121131109) (lf 8560226102284798001212) (lf 8121131109) (lf 8121131109))) (node (node (lf 8191075032088930599054) (lf 983107) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197728417) (lf 16107110512) (lf 141300197728417) (lf 141300197728417)) (node (lf 12986944728738600517712) (lf 17181032462) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204578824383)) (node (node (lf 128104447385737) (lf 6862963501421172195358) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 9371864829330008408128) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 140753327358060) (lf 15503777959) (lf 15503777959)) (lf 3457325))) (node (node (node (lf 1122313) (lf 3228009) (lf 1122313) (lf 1122313)) (node (lf 135802102669491) (lf 7527136365566029725736) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510223433) (lf 855758700151930888) (lf 6510223433) (lf 6510223433)) (node (lf 17114734831) (lf 127557308317776) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671546515) (lf 107213658980392) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244535) (lf 113261912113206) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288981) (lf 765702099425329164) (lf 6510288981) (lf 6510288981)) (node (lf 17114783987) (lf 8707908152260916215888) (lf 17114783987) (lf 17114783987))) (node (node (lf 1400995) (lf 900827140340645946) (lf 1400995) (lf 1400995)) (node (lf 46734143692805) (lf 8855355989767643299894) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990885) (lf 1153051256911921172) (lf 1990885) (lf 1990885)) (lf 141303352131776)) (node (node (lf 102815948431499) (lf 123155906297886) (lf 102815948431499) (lf 102815948431499)) (node (lf 5167996939) (lf 9371954905720602493000) (lf 5167996939) (lf 5167996939)) (node (lf 132506789388489) (lf 130852890460196) (lf 132506789388489) (lf 132506789388489)) (lf 3211583)))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 7600923336363444011038) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 9372026969911710318676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 101166478721066) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3473785) (lf 11476885643) (lf 11476885643)) (node (lf 8120639529) (lf 113261241024556) (lf 8120639529) (lf 8120639529)) (node (lf 942163) (lf 1153011673687425032) (lf 942163) (lf 942163)) (node (lf 141303419363565) (lf 1153051258925187122) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1302683) (lf 12483584058) (lf 1302683) (lf 1302683)) (node (lf 17114341567) (lf 131954281152576) (lf 17114341567) (lf 17114341567)) (node (lf 1007643) (lf 15972810764) (lf 1007643) (lf 1007643)) (lf 8523833403)) (node (node (lf 10847144912192639614982) (lf 1080973874818842696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302181895) (lf 8855337977568157040698) (lf 5302181895) (lf 5302181895)) (node (lf 7852564549) (lf 15839002732) (lf 7852564549) (lf 7852564549)) (lf 3195157))) (node (node (node (lf 1409392645) (lf 3457359) (lf 1409392645) (lf 1409392645)) (node (lf 104465014505614) (lf 1008893186003435550) (lf 104465014505614) (lf 104465014505614)) (node (lf 100949364644899552838074382) (lf 14966620196) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873069) (lf 1153025969620500522) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 927828394254614662) (lf 3473791) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 94905178115550791936065562) (lf 7600896322462261133356) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1098997070630109332) (lf 7231952413996934955016) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 111830139851395719213236274) (lf 9003056044246666379320) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12617777306) (lf 14227767331) (lf 12617777306) (lf 12617777306)) (node (lf 1441187619047702584) (lf 116562057658446) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 761941) (lf 1099008059235991564) (lf 761941) (lf 761941)) (lf 14093884496544902529118)) (node (node (lf 57728185999399) (lf 1080987068958376032) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485877828) (lf 8855446063959214129210) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 1044939577892864062) (lf 7047274535) (lf 7047274535)) (lf 3195173))) (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (node (lf 1089973376418857106) (lf 11275272232) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62127843434569) (lf 140751649783858) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 129754989428796) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5704425491) (lf 900806791724818462) (lf 5704425491) (lf 5704425491)) (node (lf 1548349) (lf 8855392013067104190508) (lf 1548349) (lf 1548349)) (node (lf 1777863) (lf 1153055654153191432) (lf 1777863) (lf 1777863)) (node (lf 16443654372) (lf 8707908141265799938108) (lf 16443654372) (lf 16443654372))) (node (node (lf 8191210140077751713934) (lf 17047249022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9445602264933595545760) (lf 7379535399074901999670) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123709622460577) (lf 7674701296663068655630) (lf 123709622460577) (lf 123709622460577)) (lf 9445881521099197104318)) (node (node (lf 1044928033423917192) (lf 7822194193255813709854) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119311039013001) (lf 954868682172563520) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129454243913) (lf 93469494558756) (lf 62129454243913) (lf 62129454243913)) (lf 3277107))) (node (node (node (lf 598025) (lf 3211631) (lf 598025) (lf 598025)) (node (lf 135802102669479) (lf 7600959370658021179432) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085573325) (lf 7010402333927667777544) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040943823) (lf 17181573200) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282159239) (lf 13087637548) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956087) (lf 12214796342) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288969) (lf 936838887815544844) (lf 6510288969) (lf 6510288969)) (node (lf 16577781943) (lf 1153051260938453072) (lf 16577781943) (lf 16577781943))) (node (node (lf 88255274378863047984037892) (lf 954870335869190202) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 9371873831031705026614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 855774099891798052) (lf 1990887) (lf 1990887)) (lf 3260675)) (node (node (lf 8633913990596238000266) (lf 6863008537417445982238) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893214411) (lf 8855365009061525962828) (lf 13893214411) (lf 13893214411)) (node (lf 1080992019110461640) (lf 7674692301558441803812) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (node (lf 129754989961386) (lf 9371810767442782191646) (lf 129754989961386) (lf 129754989961386)) (node (lf 130306155323589) (lf 116009215262728) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 114360618450986) (lf 1941613) (lf 1941613))) (node (node (lf 5167489029) (lf 3219847) (lf 5167489029) (lf 5167489029)) (node (lf 12886417590) (lf 11543707692) (lf 12886417590) (lf 12886417590)) (node (lf 1990867) (lf 93467615510536) (lf 1990867) (lf 1990867)) (node (lf 141303419347177) (lf 9002857885863061717048) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671579283) (lf 12886237248) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866551) (lf 113263120072776) (lf 140200551866551) (lf 140200551866551)) (node (lf 1826971) (lf 936849882931986444) (lf 1826971) (lf 1826971)) (lf 16846315707)) (node (node (lf 100616656707719) (lf 1008918479804039244) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512007) (lf 8265060181606887161914) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 846774597218435122) (lf 16443580645) (lf 16443580645)) (lf 3408153))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 130854635749518) (lf 1144001175227400222) (lf 130854635749518) (lf 130854635749518)) (node (lf 131405532717199) (lf 14966784056) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057627309) (lf 103366441533496) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5435924489) (lf 774706001822973982) (lf 5435924489) (lf 5435924489)) (node (lf 103916399583387) (lf 837764096744439852) (lf 103916399583387) (lf 103916399583387)) (node (lf 974937) (lf 1153022668803866632) (lf 974937) (lf 974937)) (node (lf 16846348531) (lf 1153055657374416952) (lf 16846348531) (lf 16846348531))) (node (node (lf 10551960965571011592206) (lf 15033172003) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691421881) (lf 139651802185806) (lf 106115691421881) (lf 106115691421881)) (node (lf 1040479) (lf 10738581518) (lf 1040479) (lf 1040479)) (lf 115457101795695841518534718)) (node (node (lf 57727112224777) (lf 139651063988344) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 9372026955618059157562) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 140750240350270) (lf 16040927463) (lf 16040927463)) (lf 3211559))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (node (lf 34638441930791) (lf 7084387486198430908456) (lf 34638441930791) (lf 34638441930791)) (node (lf 7583965263) (lf 140751649931332) (lf 7583965263) (lf 7583965263)) (node (lf 13503521126143666995278) (lf 114361960628286) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14295408773) (lf 1008913529518686238) (lf 14295408773) (lf 14295408773)) (node (lf 4362575917) (lf 1008900882584829996) (lf 4362575917) (lf 4362575917)) (node (lf 2023635) (lf 9932275724) (lf 2023635) (lf 2023635)) (node (lf 2023543) (lf 1153051259596275772) (lf 2023543) (lf 2023543))) (node (node (lf 15101075617) (lf 900827140072210486) (lf 15101075617) (lf 15101075617)) (node (lf 565315) (lf 8264979114614571089974) (lf 565315) (lf 565315)) (node (lf 1013431976446263456) (lf 1153035863346249742) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 141304358904001)) (node (node (lf 1400875) (lf 9371720695450234617886) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 8265060189303468556360) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642281) (lf 1153014974101405732) (lf 66528037642281) (lf 66528037642281)) (lf 3506487))) (node (node (node (lf 110512261111941) (lf 3375473) (lf 110512261111941) (lf 110512261111941)) (node (lf 9076653869361651925142) (lf 8265060171711282511912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353743) (lf 828750301493657608) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017742) (lf 130857722298476) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3825393673) (lf 1008900880973791267) (lf 3825393673) (lf 3825393673)) (node (lf 69823216705567) (lf 112162668904506) (lf 69823216705567) (lf 69823216705567)) (node (lf 729161) (lf 11408850956) (lf 729161) (lf 729161)) (node (lf 66528306077753) (lf 1153051262549065832) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 125905692598437) (lf 900827140743299136) (lf 125905692598437) (lf 125905692598437)) (node (lf 112713432342661) (lf 1008906380142968886) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 11409817642) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 59926403964965) (lf 819742001653530654) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 1080976068808933452) (lf 13893197963) (lf 13893197963)) (node (lf 1080992018976014504) (lf 1153029267752779812) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3506497)))) (node (node (node (node (lf 1335435) (lf 3375437) (lf 1335435) (lf 1335435)) (node (lf 11476983951) (lf 7600977379558972555294) (lf 11476983951) (lf 11476983951)) (node (lf 129756131049668) (lf 9932791828) (lf 129756131049668) (lf 129756131049668)) (node (lf 7584194661) (lf 134151828045866) (lf 7584194661) (lf 7584194661))) (node (node (lf 2080497675) (lf 3441021) (lf 2080497675) (lf 2080497675)) (node (lf 1531963) (lf 7600878308063751618604) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632900) (lf 107761266884616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731837160) (lf 8781505964177399201848) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12550627467) (lf 13423108168) (lf 12550627467) (lf 12550627467)) (node (lf 12819292319) (lf 13422755912) (lf 12819292319) (lf 12819292319)) (node (lf 2056395) (lf 936852081955274764) (lf 2056395) (lf 2056395)) (lf 7852630077)) (node (node (lf 15503515783) (lf 113257751363619) (lf 15503515783) (lf 15503515783)) (node (lf 8486430125394151096454) (lf 7822347331036307374138) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 855785095008075832) (lf 15906676933) (lf 15906676933)) (lf 3522841))) (node (node (node (lf 13221568645) (lf 3408215) (lf 13221568645) (lf 13221568645)) (node (lf 11289920815357025861650) (lf 102265856147496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092566125265038) (lf 14966816828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855504637150434525356) (lf 129754720993336) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 149538950201352) (lf 10603749406) (lf 149538950201352) (lf 149538950201352)) (node (lf 102816351084699) (lf 8855337969871575646252) (lf 102816351084699) (lf 102816351084699)) (node (lf 679959) (lf 1153024867827154952) (lf 679959) (lf 679959)) (node (lf 2007157) (lf 8560172059089269456956) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572064459407374) (lf 16107462768) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197744825) (lf 139652204838996) (lf 141300197744825) (lf 141300197744825)) (node (lf 2089183) (lf 101164599672846) (lf 2089183) (lf 2089183)) (lf 141304358953199)) (node (node (lf 128104447402149) (lf 8264898036627138740254) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 7822320312737077985344) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 140751448309840) (lf 16577847527) (lf 16577847527)) (lf 3195179))) (node (node (node (lf 13355835527) (lf 3309923) (lf 13355835527) (lf 13355835527)) (node (lf 93696104703966975552176150) (lf 8855274917277769089064) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62128917192781) (lf 140753326932051) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 114362363281476) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 188423) (lf 13087604776) (lf 188423) (lf 188423)) (node (lf 12685107373) (lf 102266795671606) (lf 12685107373) (lf 12685107373)) (node (lf 1630359) (lf 103364830920716) (lf 1630359) (lf 1630359)) (node (lf 8121147447) (lf 1153051259730493502) (lf 8121147447) (lf 8121147447))) (node (node (lf 352291) (lf 100063611633699) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 9371810780636921724982) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 93468420816916) (lf 876645) (lf 876645)) (lf 141304291786944)) (node (node (lf 90068884532266470469812234) (lf 109961766567966) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443753096) (lf 927851482454802504) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751456828358694338600) (lf 104464611000356) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178813))) (node (node (node (lf 109962438189190) (lf 3482023) (lf 109962438189190) (lf 109962438189190)) (node (lf 1515577) (lf 9371900844932887904296) (lf 1515577) (lf 1515577)) (node (lf 132506252353737) (lf 936836692550746120) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 17181868148) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261056277933637652) (lf 1144008871808172067) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 106115691405495) (lf 131953878499386) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272265) (lf 11945787404) (lf 15101272265) (lf 15101272265)) (lf 113643491687329514818043960)) (node (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747289221) (lf 7527136375461634375738) (lf 117111747289221) (lf 117111747289221)) (node (lf 1597603) (lf 1062942981286101034) (lf 1597603) (lf 1597603)) (lf 3178765)) (node (node (lf 33538124849165) (lf 7527109338470707314718) (lf 33538124849165) (lf 33538124849165)) (node (lf 42336231399437) (lf 9371900865823608832078) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960523) (lf 101166210285606) (lf 7449960523) (lf 7449960523)) (lf 3195205))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460059301) (lf 837756400163045406) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827885064449117683724) (lf 1144027563506466894) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 9002857875967457067046) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403045515) (lf 3408249) (lf 10403045515) (lf 10403045515)) (node (lf 4362543145) (lf 105564659515436) (lf 4362543145) (lf 4362543145)) (node (lf 1080987069898670280) (lf 90169080578056) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1657386792662138960) (lf 1153025970157371442) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 2080595987) (lf 12214362166) (lf 2080595987) (lf 2080595987)) (node (lf 106115691372703) (lf 113262583201856) (lf 106115691372703) (lf 106115691372703)) (node (lf 679963) (lf 13959299084) (lf 679963) (lf 679963)) (lf 1007731)) (node (node (lf 10847144912192706764834) (lf 918844288233209928) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1630279) (lf 9371810782835944980538) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 13154648132) (lf 7047258181) (lf 7047258181)) (lf 3490065))) (node (node (node (lf 872488965) (lf 3359055) (lf 872488965) (lf 872488965)) (node (lf 12819161231) (lf 9371873817837565493278) (lf 12819161231) (lf 12819161231)) (node (lf 100948774286038799349235726) (lf 134151156957267) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315693613) (lf 8707709972986590625834) (lf 7315693613) (lf 7315693613))) (node (node (lf 10671480967) (lf 3383707) (lf 10671480967) (lf 10671480967)) (node (lf 34638576115755) (lf 9371765739143089799212) (lf 34638576115755) (lf 34638576115755)) (node (lf 134704470204565) (lf 17180983304) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 8707800052675719594040) (lf 1990771) (lf 1990771))) (node (node (lf 103364831690900) (lf 13825064995) (lf 103364831690900) (lf 103364831690900)) (node (lf 1581121) (lf 131955086458956) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 1062963868517138444) (lf 6510321741) (lf 6510321741)) (lf 14020074998952721350716)) (node (node (lf 22542605918217) (lf 1080980471888609364) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 8855392020763685584954) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 1062952876890751036) (lf 7449944167) (lf 7449944167)) (lf 3490079))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 837769598262853778) (lf 116559507521576) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843434573) (lf 2097235) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574827) (lf 107764756545596) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013707411) (lf 864780749256523806) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 927836089292013612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103367511432038938879508502) (lf 9003056017858387312648) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121131093) (lf 8707800054874742849596) (lf 8121131093) (lf 8121131093))) (node (node (lf 8191210140627843104918) (lf 1597560) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695649) (lf 139654083887216) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457348696) (lf 6936804512115580141582) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 140204310388927)) (node (node (lf 128105521160329) (lf 7379472335485979164702) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906181) (lf 7822347334334842257472) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 1099009161700474990) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162419))) (node (node (node (lf 73735) (lf 3309929) (lf 73735) (lf 73735)) (node (lf 105015777091735) (lf 864783495485456424) (lf 105015777091735) (lf 105015777091735)) (node (lf 7583965257) (lf 1098953083653816328) (lf 7583965257) (lf 7583965257)) (node (lf 16175194319) (lf 129756331606096) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282159251) (lf 11543085091) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244511) (lf 116560447045686) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973385289) (lf 11006148620) (lf 5973385289) (lf 5973385289)) (node (lf 16577880247) (lf 9003056057440805912656) (lf 16577880247) (lf 16577880247))) (node (node (lf 1466531) (lf 918841538850160698) (lf 1466531) (lf 1466531)) (node (lf 55531042086981) (lf 9371864823832450269238) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 765702107344224292) (lf 1876163) (lf 1876163)) (lf 3162371)) (node (node (lf 129205167038635) (lf 131951999451166) (lf 129205167038635) (lf 129205167038635)) (node (lf 7181295691) (lf 1080973869785677896) (lf 7181295691) (lf 7181295691)) (node (lf 132506789388457) (lf 134151425392676) (lf 132506789388457) (lf 132506789388457)) (lf 3244351)))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (node (lf 103365704237220) (lf 7822284265248361283614) (lf 103365704237220) (lf 103365704237220)) (node (lf 114912724082885) (lf 1144030862041350228) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846250155) (lf 103365502009386) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3506553) (lf 13624500363) (lf 13624500363)) (node (lf 106115288719529) (lf 116559775957036) (lf 106115288719529) (lf 106115288719529)) (node (lf 679955) (lf 91268592222216) (lf 679955) (lf 679955)) (node (lf 132507192107217) (lf 1153055656971763762) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269907) (lf 12482797626) (lf 1269907) (lf 1269907)) (node (lf 140200686117023) (lf 12885884992) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608356753915930) (lf 16375513100) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816755)) (node (node (lf 12282306727) (lf 109964249989192) (lf 12282306727) (lf 12282306727)) (node (lf 98531217785703672605851654) (lf 900822188109135930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 15973220462) (lf 7852564517) (lf 7852564517)) (lf 3277077))) (node (node (node (lf 2483134469) (lf 3539279) (lf 2483134469) (lf 2483134469)) (node (lf 130854635782310) (lf 9371954882630858309662) (lf 130854635782310) (lf 130854635782310)) (node (lf 131405666967755) (lf 14966636582) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307900154029) (lf 1153029268155433002) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1006739465) (lf 3506559) (lf 1006739465) (lf 1006739465)) (node (lf 105016045559979) (lf 7822257251347178405932) (lf 105016045559979) (lf 105016045559979)) (node (lf 9002984002601856041108) (lf 7674674271766769500168) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 1153049060304551992) (lf 16577896691) (lf 16577896691))) (node (node (lf 12617728148) (lf 14228414548) (lf 12617728148) (lf 12617728148)) (node (lf 175926223028284) (lf 123159127523406) (lf 175926223028284) (lf 175926223028284)) (node (lf 761933) (lf 140753326931980) (lf 761933) (lf 761933)) (lf 14093884496544902398014)) (node (node (lf 57727112241161) (lf 123158389522528) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135164195684672269221896) (lf 1008908579166224442) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927751) (lf 1062953976402378814) (lf 7449927751) (lf 7449927751)) (lf 3309861))) (node (node (node (lf 4765048839) (lf 3473761) (lf 4765048839) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 139649252048936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465225) (lf 140751649833016) (lf 5436465225) (lf 5436465225)) (node (lf 69826438324303) (lf 130854501072956) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5704425477) (lf 900827138461597726) (lf 5704425477) (lf 5704425477)) (node (lf 35738222026797) (lf 954857687056285740) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023641) (lf 9529573388) (lf 2023641) (lf 2023641)) (node (lf 16443654356) (lf 9003056046445689634876) (lf 16443654356) (lf 16443654356))) (node (node (lf 12953329823) (lf 878304194132918326) (lf 12953329823) (lf 12953329823)) (node (lf 1153027620231151776) (lf 7527109351664846848054) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 141302345441441) (lf 7674728318260832927758) (lf 141302345441441) (lf 141302345441441)) (lf 9445881518900173848766)) (node (node (lf 8560118005452542083208) (lf 8264916051025648255006) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035209) (lf 9372026958916594040896) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642341) (lf 6936741473815424745508) (lf 66528037642341) (lf 66528037642341)) (lf 3326259))) (node (node (node (lf 4899282953) (lf 3244399) (lf 4899282953) (lf 4899282953)) (node (lf 135802505322675) (lf 8265042157312772997160) (lf 135802505322675) (lf 135802505322675)) (node (lf 132505178595533) (lf 7674485120582419595272) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 129757942218856) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 819742003734659206) (lf 878301994438541356) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956063) (lf 139650191573046) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120967257) (lf 1062939679260966924) (lf 8120967257) (lf 8120967257)) (node (lf 1144050111280365750) (lf 1153052360450097232) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10773348921001831055364) (lf 1080966176089964602) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681115943859833552900) (lf 8265096208204882935862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 140748495519780) (lf 1892547) (lf 1892547)) (lf 3285391)) (node (node (lf 1417261) (lf 7084369466302363254814) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 927853681478058060) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461608) (lf 8707709969688055742500) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3539273) (lf 1335431) (lf 1335431)) (node (lf 1062952877763674276) (lf 7822320294045380313118) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062963875027697860) (lf 679948) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584194667) (lf 127554758180906) (lf 7584194667) (lf 7584194667))) (node (node (lf 5167751181) (lf 3375485) (lf 5167751181) (lf 5167751181)) (node (lf 12416630952) (lf 139649520484396) (lf 12416630952) (lf 12416630952)) (node (lf 1728659) (lf 101164197019656) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 1153024871048380472) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671579275) (lf 12885450816) (lf 10671579275) (lf 10671579275)) (node (lf 12819325087) (lf 116561655005256) (lf 12819325087) (lf 12819325087)) (node (lf 1728715) (lf 1062950674377408524) (lf 1728715) (lf 1728715)) (lf 16846250171)) (node (node (lf 127005875314855) (lf 1080976073842098252) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503843527) (lf 8855355991966666555450) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 855781796473192498) (lf 15638241477) (lf 15638241477)) (lf 3424537))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 94569274638376) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 12617146428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307497500845) (lf 104465953177656) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 149534520999944) (lf 878296495940796446) (lf 149534520999944) (lf 149534520999944)) (node (lf 138001394393259) (lf 9371783753541599313964) (lf 138001394393259) (lf 138001394393259)) (node (lf 729111) (lf 7231970428395444469768) (lf 729111) (lf 729111)) (node (lf 16577880243) (lf 7674701321951836094524) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399830) (lf 15033720928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691421857) (lf 123159530176596) (lf 106115691421857) (lf 106115691421857)) (node (lf 778271) (lf 1098966279539032078) (lf 778271) (lf 778271)) (lf 141304358985975)) (node (node (lf 57728185999369) (lf 92369580261406) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 1144016568390189114) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 140750643003460) (lf 16577798375) (lf 16577798375)) (lf 3227943))) (node (node (node (lf 13355786375) (lf 3162467) (lf 13355786375) (lf 13355786375)) (node (lf 93694038668630720082395158) (lf 7527109343968265453608) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53331750395977) (lf 1098994321514725456) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 129755123646526) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 116558232961156) (lf 1080971123556745246) (lf 116558232961156) (lf 116558232961156)) (node (lf 1423172670715281452) (lf 1080958476622889004) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1728663) (lf 882786895388639244) (lf 1728663) (lf 1728663)) (node (lf 8121147507) (lf 1153052359107919932) (lf 8121147507) (lf 8121147507))) (node (node (lf 123158188531870) (lf 918841538581725238) (lf 123158188531870) (lf 123158188531870)) (node (lf 581699) (lf 8855274924974350483510) (lf 581699) (lf 581699)) (node (lf 1153045214564909216) (lf 1153055654555844622) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 141304358772929)) (node (node (lf 10994520700901422022666) (lf 100066161770526) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560226109437932765320) (lf 8855355999663247949896) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 97867541135396) (lf 62129453998121) (lf 62129453998121)) (lf 3359035))) (node (node (node (lf 92368171745412) (lf 3408241) (lf 92368171745412) (lf 92368171745412)) (node (lf 9076626847213796245654) (lf 8855355982071061905448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085556937) (lf 846764700003172360) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 134156257230956) (lf 1974385) (lf 1974385))) (node (node (lf 3825377289) (lf 1008900880973979692) (lf 3825377289) (lf 3825377289)) (node (lf 69823216672799) (lf 113262180548666) (lf 69823216672799) (lf 69823216672799)) (node (lf 991321) (lf 846770192460890124) (lf 991321) (lf 991321)) (node (lf 13872496543863466164312) (lf 9003083092232709718120) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125905424130181) (lf 918841539252813888) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377215173) (lf 9371954895824997842998) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 801734202898137130) (lf 1925283) (lf 1925283)) (lf 3482023)) (node (node (lf 33538124898317) (lf 9371765731446508404766) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634004080183119200394) (lf 1144026463994839116) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 1153035864822644772) (lf 1925227) (lf 1925227)) (lf 3522881)))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 1597579) (lf 1597579)) (node (lf 16040419495) (lf 918821193455861790) (lf 16040419495) (lf 16040419495)) (node (lf 129756332400836) (lf 122606956314666) (lf 129756332400836) (lf 129756332400836)) (node (lf 7584194637) (lf 17181261866) (lf 7584194637) (lf 7584194637))) (node (node (lf 2080497671) (lf 3473789) (lf 2080497671) (lf 2080497671)) (node (lf 34638710399027) (lf 7822239236948668891180) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762089264516544363790356) (lf 114358336749576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587536) (lf 9002866893062316474424) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10805797013) (lf 13423370312) (lf 10805797013) (lf 10805797013)) (node (lf 17114325175) (lf 139651399532616) (lf 17114325175) (lf 17114325175)) (node (lf 1663131) (lf 1062952873400696844) (lf 1663131) (lf 1663131)) (lf 1711434936395595868)) (node (node (lf 127005875298439) (lf 113260637388878) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 8265069188806141919290) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1062950677867495480) (lf 15906676901) (lf 15906676901)) (lf 3359007))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (node (lf 102816619585683) (lf 105564391079976) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 14161674320) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218401956012) (lf 130854232637496) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 149538950184968) (lf 13087522846) (lf 149538950184968) (lf 149538950184968)) (node (lf 138001260109995) (lf 900814491527741484) (lf 138001260109995) (lf 138001260109995)) (node (lf 778263) (lf 7674701293364533772296) (lf 778263) (lf 778263)) (node (lf 8121131123) (lf 8707746011679214305340) (lf 8121131123) (lf 8121131123))) (node (node (lf 88521357582479) (lf 16107724912) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744801) (lf 131956428636256) (lf 141300197744801) (lf 141300197744801)) (node (lf 1826975) (lf 103363622961166) (lf 1826975) (lf 1826975)) (lf 141304358953151)) (node (node (lf 101716168335497) (lf 9371702681051725103134) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 900825486644019264) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 1062977066146562152) (lf 16040911047) (lf 16040911047)) (lf 3244331))) (node (node (node (lf 11208417415) (lf 3342691) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407757334) (lf 837761897721184296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510223437) (lf 140753863868499) (lf 6510223437) (lf 6510223437)) (node (lf 132507192058063) (lf 127556503011396) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 450583) (lf 878307491728326696) (lf 450583) (lf 450583)) (node (lf 12953559213) (lf 105565330604086) (lf 12953559213) (lf 12953559213)) (node (lf 2023575) (lf 107762877497356) (lf 2023575) (lf 2023575)) (node (lf 8523800691) (lf 1153035866970128452) (lf 8523800691) (lf 8523800691))) (node (node (lf 417827) (lf 100063611740214) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 7822320307239519846454) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 103364025614356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304291655872)) (node (node (lf 12550774955) (lf 112160789856286) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 8265096218100487585864) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 114360215797796) (lf 132506789404873) (lf 132506789404873)) (lf 3195197))) (node (node (node (lf 109962438189188) (lf 3506545) (lf 109962438189188) (lf 109962438189188)) (node (lf 4362543159) (lf 8855446054063609479208) (lf 4362543159) (lf 4362543159)) (node (lf 8855446076609906966728) (lf 1044923083607834632) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129722695761) (lf 9002839868166017318962) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573028832359645192) (lf 1144008874291871788) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 12953575611) (lf 12483231802) (lf 12953575611) (lf 12953575611)) (node (lf 761931) (lf 12348489740) (lf 761931) (lf 761931)) (lf 13872496543862660726840)) (node (node (lf 1026913085091496068) (lf 1080971125838446656) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412670172896167502018) (lf 7600923351756606799930) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 140748898172970) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301)) (node (node (lf 59927477723173) (lf 7600896314765679738910) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162629) (lf 8855446074954330406990) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 103365233573926) (lf 7449960491) (lf 7449960491)) (lf 3227973))))) (node (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (node (lf 130303739125925) (lf 9371783745845017919518) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 1008922872817385556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846282987) (lf 1153035864956862502) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023593) (lf 109962706092076) (lf 66524816023593) (lf 66524816023593)) (node (lf 1080987069898653896) (lf 6789140484234552836104) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1657386792527921232) (lf 1153029268692303922) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 2080595979) (lf 13087719478) (lf 2080595979) (lf 2080595979)) (node (lf 140200686117047) (lf 116561118134336) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007691) (lf 15570108428) (lf 1007691) (lf 1007691)) (lf 1007723)) (node (node (lf 10847144904496058220550) (lf 954873085252239432) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302198343) (lf 7600959380553625829434) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 13959954512) (lf 7047258149) (lf 7047258149)) (lf 3522833))) (node (node (node (lf 1409359877) (lf 3408207) (lf 1409359877) (lf 1409359877)) (node (lf 16040386703) (lf 954849990474891294) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465358) (lf 17181179987) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315497005) (lf 1153024870108856362) (lf 7315497005) (lf 7315497005))) (node (node (lf 13892706439) (lf 3408255) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550665754) (lf 7379535393577343860780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1098997070630109380) (lf 6936804508817045258248) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986913395) (lf 9002947957855609290808) (lf 7986913395) (lf 7986913395))) (node (node (lf 10738679956) (lf 13825761358) (lf 10738679956) (lf 10738679956)) (node (lf 35738356260921) (lf 13691191372) (lf 35738356260921) (lf 35738356260921)) (node (lf 794717) (lf 1098992666072973324) (lf 794717) (lf 794717)) (lf 1711431637323710524)) (node (node (lf 57727112241189) (lf 116561319755860) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 954865383637680186) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 140750106132540) (lf 7986815079) (lf 7986815079)) (lf 3522847))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376620322978) (lf 123156577386536) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5436465229) (lf 2097363) (lf 5436465229) (lf 5436465229)) (node (lf 62129856929871) (lf 114361826410556) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013723795) (lf 864777994370547742) (lf 12013723795) (lf 12013723795)) (node (lf 9224218816401005428890) (lf 9371873825534146887724) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777875) (lf 1153049057083326472) (lf 1777875) (lf 1777875)) (node (lf 66528306045013) (lf 9002947960054632546364) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 8191210140627843104910) (lf 17046683683) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 869299194305118368) (lf 17046683768) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1585320401457315920) (lf 7010591488410552565774) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9445881521099734106334)) (node (node (lf 828755251310133384) (lf 7527046288075924013086) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119310502109321) (lf 927847084408291392) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 140753864228980) (lf 1908841) (lf 1908841)) (lf 3195187))) (node (node (node (lf 73733) (lf 3342697) (lf 73733) (lf 73733)) (node (lf 135802505339063) (lf 9371810772940340330536) (lf 135802505339063) (lf 135802505339063)) (node (lf 7584096337) (lf 720654014831771656) (lf 7584096337) (lf 7584096337)) (node (lf 140203773485263) (lf 130855843250256) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671546503) (lf 11544059948) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956091) (lf 123157516910646) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120901717) (lf 846766893925957644) (lf 8120901717) (lf 8120901717)) (node (lf 17114783975) (lf 1153049061915164752) (lf 17114783975) (lf 17114783975))) (node (node (lf 1351717) (lf 927843788759089210) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 8855364996966898057270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 11007164452) (lf 1876131) (lf 1876131)) (lf 3227907)) (node (node (lf 12550758539) (lf 10604183582) (lf 12550758539) (lf 12550758539)) (node (lf 5302214667) (lf 1144024264971583560) (lf 5302214667) (lf 5302214667)) (node (lf 128108474212521) (lf 17181212708) (lf 128108474212521) (lf 128108474212521)) (lf 3326271)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (node (lf 1062952877763674276) (lf 8855301933377975222302) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323595) (lf 1144037459111116896) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772246187) (lf 104465013653546) (lf 15772246187) (lf 15772246187))) (node (node (lf 909820593553129611) (lf 3539321) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105565532897448) (lf 123156845821996) (lf 105565532897448) (lf 105565532897448)) (node (lf 1745107) (lf 6789149491433807593480) (lf 1745107) (lf 1745107)) (node (lf 141303419363561) (lf 7010609525898806263864) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269899) (lf 13087752250) (lf 1269899) (lf 1269899)) (node (lf 12819325111) (lf 139650862661696) (lf 12819325111) (lf 12819325111)) (node (lf 1827019) (lf 2097164) (lf 1827019) (lf 1827019)) (lf 17114816747)) (node (node (lf 11342766215) (lf 1144024264971190307) (lf 11342766215) (lf 11342766215)) (node (lf 13893181639) (lf 9371846811632964010042) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 16375873652) (lf 6778560549) (lf 6778560549)) (lf 3326229))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 130853293572238) (lf 1080950780041494558) (lf 130853293572238) (lf 130853293572238)) (node (lf 131405666967695) (lf 14161362986) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823949) (lf 129754318340146) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5435940877) (lf 3539327) (lf 5435940877) (lf 5435940877)) (node (lf 103916399648939) (lf 8264979109117012951084) (lf 103916399648939) (lf 103916399648939)) (node (lf 1098995421161226388) (lf 8560117987306438590472) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846332147) (lf 9003074058645175894072) (lf 16846332147) (lf 16846332147))) (node (node (lf 12617777300) (lf 14227767363) (lf 12617777300) (lf 12617777300)) (node (lf 175926223028280) (lf 131955220676686) (lf 175926223028280) (lf 175926223028280)) (node (lf 794719) (lf 140753461166092) (lf 794719) (lf 794719)) (lf 14093884496544365527102)) (node (node (lf 31338833158153) (lf 131954482544752) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754491495030974873608) (lf 9371954898024021098554) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7449927719) (lf 1071961175657136190) (lf 7449927719) (lf 7449927719)) (lf 3326245))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 7084369471799921393704) (lf 1499191) (lf 1499191)) (node (lf 62128917192783) (lf 140751649882174) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291535) (lf 134153036005436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1243039678052057092) (lf 918841536971112478) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362575931) (lf 9371900847131911159852) (lf 4362575931) (lf 4362575931)) (node (lf 1777815) (lf 855761998686830604) (lf 1777815) (lf 1777815)) (node (lf 134706416615636) (lf 1153049060572987452) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 15100813471) (lf 878307492667850806) (lf 15100813471) (lf 15100813471)) (node (lf 1153027620231119008) (lf 7600896327959819272246) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345375905) (lf 8707800029585975410702) (lf 141302345375905) (lf 141302345375905)) (lf 9408965512754617893054)) (node (node (lf 1044936279962468488) (lf 8855211861385427648542) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906121) (lf 1144019866925072448) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129454227529) (lf 7674611236765148987428) (lf 62129454227529) (lf 62129454227529)) (lf 3359031))) (node (node (node (lf 4899282953) (lf 3285391) (lf 4899282953) (lf 4899282953)) (node (lf 7010591510958326464662) (lf 900812292504485928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085573321) (lf 738678308946083848) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718439) (lf 130857453863016) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675913) (lf 837764099630121004) (lf 1543675913) (lf 1543675913)) (node (lf 34638576148511) (lf 105565599039546) (lf 34638576148511) (lf 34638576148511)) (node (lf 794713) (lf 140748494503948) (lf 794713) (lf 794713)) (node (lf 66528440393785) (lf 1153055658985029712) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10773348923200854310916) (lf 1080971125435793466) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747322053) (lf 8855392018564662329398) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 11141382182) (lf 1892515) (lf 1892515)) (lf 3293443)) (node (node (lf 33538124898341) (lf 7822239229252087496734) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980235) (lf 8855446073854818779212) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 9002857874867945439268) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440961)))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (node (lf 129754989961380) (lf 900806794946347038) (lf 129754989961380) (lf 129754989961380)) (node (lf 114362968260804) (lf 1728524) (lf 114362968260804) (lf 114362968260804)) (node (lf 7315742797) (lf 129753781469226) (lf 7315742797) (lf 7315742797))) (node (node (lf 9887797121270128132100) (lf 3391869) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105565532897448) (lf 6863008545114027376684) (lf 105565532897448) (lf 105565532897448)) (node (lf 1744981) (lf 103363220307976) (lf 1744981) (lf 1744981)) (node (lf 141303419347153) (lf 7674701319752812838968) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12550660251) (lf 13087801408) (lf 12550660251) (lf 12550660251)) (node (lf 17114325179) (lf 123158724870216) (lf 17114325179) (lf 17114325179)) (node (lf 2056403) (lf 1098979471933243404) (lf 2056403) (lf 2056403)) (lf 1144052310303654074)) (node (node (lf 12282290311) (lf 112163273244748) (lf 12282290311) (lf 12282290311)) (node (lf 13893165191) (lf 918836586618650682) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 140749435043890) (lf 15638241445) (lf 15638241445)) (lf 3473689))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (node (lf 11289668611578869858322) (lf 774711502937882664) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8191291231262545068174) (lf 14161510460) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218402152652) (lf 114361557975096) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1225023080049508360) (lf 10603487262) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 105015911211163) (lf 7822320301741961707564) (lf 105015911211163) (lf 105015911211163)) (node (lf 680007) (lf 7674692286165279014920) (lf 680007) (lf 680007)) (node (lf 16846315699) (lf 8707718990081450033212) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777399822) (lf 15033983072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197744829) (lf 131955623329876) (lf 141300197744829) (lf 141300197744829)) (node (lf 1843423) (lf 140748226936846) (lf 1843423) (lf 1843423)) (lf 141304358985967)) (node (node (lf 101716168335525) (lf 7084306415907579953182) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 7527172407557188288576) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 1062963872007028816) (lf 15638257863) (lf 15638257863)) (lf 3326247))) (node (node (node (lf 10134610055) (lf 3195235) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123407855654) (lf 7600896320263237877800) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62127843418185) (lf 140751447679056) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090831) (lf 134153170223166) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237015) (lf 107212987891742) (lf 1237015) (lf 1237015)) (node (lf 106115557187757) (lf 9372026947921477763116) (lf 106115557187757) (lf 106115557187757)) (node (lf 2023647) (lf 93469226123276) (lf 2023647) (lf 2023647)) (node (lf 8523817079) (lf 1153055657642852412) (lf 8523817079) (lf 8523817079))) (node (node (lf 303139) (lf 954870335600754742) (lf 303139) (lf 303139)) (node (lf 614467) (lf 837769594302578742) (lf 614467) (lf 614467)) (node (lf 1153045214564843680) (lf 10738630676) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141303419248833)) (node (node (lf 10994736881380184383522) (lf 102265185058846) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262138234951729288) (lf 918844283200045128) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500509225) (lf 101166076067876) (lf 66527500509225) (lf 66527500509225)) (lf 3391803))) (node (node (node (lf 109960357789828) (lf 3441009) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651826838) (lf 927833890268758056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178579145) (lf 855771899257929736) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946281) (lf 17181802604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1261038683465875464) (lf 1080971124496269356) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 11732417495893935570974) (lf 116560715481146) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15101272277) (lf 936842186350477324) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466164280) (lf 1153055660595642472) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 774711505958748292) (lf 954868685058244672) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 117111478853765) (lf 1144014369366933558) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 846770199171924010) (lf 1990851) (lf 1990851)) (lf 3514795)) (node (node (lf 59927477723179) (lf 7084387480700872769566) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679437) (lf 8855392031758801862734) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1153049058962374692) (lf 7449976939) (lf 7449976939)) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 12819193999) (lf 9371864810638310735902) (lf 12819193999) (lf 12819193999)) (node (lf 1695823) (lf 1728672) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 8707664936990316838954) (lf 7584194605) (lf 7584194605))) (node (node (lf 5301854223) (lf 3506557) (lf 5301854223) (lf 5301854223)) (node (lf 34638710399019) (lf 8264961094718503436332) (lf 34638710399019) (lf 34638710399019)) (node (lf 102762974726248130400632852) (lf 127552476479496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837136) (lf 1153025970560024632) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12684894363) (lf 13690830883) (lf 12684894363) (lf 12684894363)) (node (lf 140200551833759) (lf 113263388508236) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056347) (lf 140750105313292) (lf 2056347) (lf 2056347)) (lf 1711434936395595836)) (node (node (lf 8486322021408760414342) (lf 113257751363651) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 8855364999165921312826) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 1098979474886524984) (lf 16443547845) (lf 16443547845)) (lf 3408159))) (node (node (node (lf 13221666949) (lf 3490135) (lf 13221666949) (lf 13221666949)) (node (lf 133603213631667) (lf 109962437656616) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 14966980688) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 134152767569976) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1812111379) (lf 819744752982736926) (lf 1812111379) (lf 1812111379)) (node (lf 7010609527555859234970) (lf 9371846803936382615596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 974919) (lf 1153025967338799112) (lf 974919) (lf 974919)) (node (lf 66528306159701) (lf 9002893916859104002108) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 105014166282391) (lf 983075) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115557171361) (lf 15033368672) (lf 106115557171361) (lf 106115557171361)) (node (lf 1843297) (lf 114358739402766) (lf 1843297) (lf 1843297)) (lf 141304358887615)) (node (node (lf 101716168319113) (lf 94568603549726) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 9371846814931498893376) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 140753058922600) (lf 16040911015) (lf 16040911015)) (lf 3260715))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 105015777091763) (lf 9371783751342576058408) (lf 105015777091763) (lf 105015777091763)) (node (lf 7583965261) (lf 87970057125896) (lf 7583965261) (lf 7583965261)) (node (lf 16175194343) (lf 129755526299716) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080563219) (lf 900827139132686376) (lf 2080563219) (lf 2080563219)) (node (lf 105565801365676) (lf 109963377180726) (lf 105565801365676) (lf 105565801365676)) (node (lf 9076798002143725928598) (lf 129753110380556) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523800679) (lf 1153051260133146692) (lf 8523800679) (lf 8523800679))) (node (node (lf 1351843) (lf 107214598504502) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 900819989085880374) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 129752305074196) (lf 1892581) (lf 1892581)) (lf 1157564758318907584)) (node (node (lf 11611234443) (lf 113260301500446) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 9371900862525073948744) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 127554355527716) (lf 132506789404841) (lf 132506789404841)) (lf 3244349))) (node (node (node (lf 1138699) (lf 3391859) (lf 1138699) (lf 1138699)) (node (lf 66524816023607) (lf 1008898683561574440) (lf 66524816023607) (lf 66524816023607)) (node (lf 1008921229322191048) (lf 1062937482117349384) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577312605488510992464) (lf 8707709977384637136946) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1261056277933637640) (lf 1144021519279570988) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 106115691405471) (lf 139650460008506) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007709) (lf 12616957964) (lf 1007709) (lf 1007709)) (lf 13872496542763149099064)) (node (node (lf 1026915284114751620) (lf 107215269593152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 7822284280641524072506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 12349341752) (lf 1876069) (lf 1876069)) (lf 3375377)) (node (node (lf 59926403915789) (lf 7822257243650597011486) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 1008919574282502222) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 114360350015526) (lf 16040960235) (lf 16040960235)) (lf 3260741))))) (node (node (node (node (node (lf 1138821) (lf 3342663) (lf 1138821) (lf 1138821)) (node (lf 130304812884139) (lf 7379562407478526738462) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939107644646129676) (lf 9371954912317672259668) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943819) (lf 97867943788586) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 8120705081) (lf 112161729380396) (lf 8120705081) (lf 8120705081)) (node (lf 696403) (lf 6936714436824497684488) (lf 696403) (lf 696403)) (node (lf 132507192107241) (lf 8560226096787239862322) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3959676955) (lf 12482723875) (lf 3959676955) (lf 3959676955)) (node (lf 12953575583) (lf 123158187999296) (lf 12953575583) (lf 12953575583)) (node (lf 614427) (lf 15838576652) (lf 614427) (lf 614427)) (lf 1007675)) (node (node (lf 88859811120682653817520134) (lf 1008916280780783688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6912860231) (lf 8265042167208377647162) (lf 6912860231) (lf 6912860231)) (node (lf 7315693637) (lf 15570567272) (lf 7315693637) (lf 7315693637)) (lf 3178773))) (node (node (node (lf 2483101701) (lf 3440975) (lf 2483101701) (lf 2483101701)) (node (lf 16040583311) (lf 9371900839435329765406) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929432590) (lf 14161313828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873101) (lf 8707718980185845383210) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13892837519) (lf 3441023) (lf 13892837519) (lf 13892837519)) (node (lf 94905178124558541550600218) (lf 7527109346167288709164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 972894631594852500) (lf 7010591485112017682440) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7852679219) (lf 1153035866164822072) (lf 7852679219) (lf 7852679219))) (node (node (lf 103364831690900) (lf 13826023502) (lf 103364831690900) (lf 103364831690900)) (node (lf 1441187619047702584) (lf 139651667968076) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241820749) (lf 140751447654412) (lf 6241820749) (lf 6241820749)) (lf 2089087)) (node (node (lf 31338833174537) (lf 1144030866671910996) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 9371900854828492554298) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 882809991307231294) (lf 7047274567) (lf 7047274567)) (lf 3178789))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (node (lf 1089971177395601554) (lf 131952670539816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750412361) (lf 2097375) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574823) (lf 127555966140476) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 878307491057238046) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 8265096202707324796972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827033) (lf 1153051256106614792) (lf 1827033) (lf 1827033)) (node (lf 134706416615636) (lf 1153035866433257532) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8191210140627843072142) (lf 17046986878) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1153027620231151800) (lf 7084387493895012302902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345441489) (lf 7674674275065304383502) (lf 141302345441489) (lf 141302345441489)) (lf 9445881521099733975230)) (node (node (lf 1044936279962468516) (lf 7600833264370896437278) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595131529) (lf 9371873836529263165504) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642343) (lf 91270471270436) (lf 66528037642343) (lf 66528037642343)) (lf 3227955))) (node (node (node (lf 335881) (lf 3162479) (lf 335881) (lf 335881)) (node (lf 101717107859607) (lf 7527172394363048755240) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912858317001) (lf 78074452492296) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718443) (lf 134154378182736) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282224791) (lf 11543273516) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211743) (lf 131953610063926) (lf 35738356211743) (lf 35738356211743)) (node (lf 729173) (lf 882795691481792524) (lf 729173) (lf 729173)) (node (lf 17114783927) (lf 9003074071839315427408) (lf 17114783927) (lf 17114783927))) (node (node (lf 10773096719422698307588) (lf 927848738104918074) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 97926681079912863791333380) (lf 927841586850152502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 846766900637040676) (lf 1925351) (lf 1925351)) (lf 3252619)) (node (node (lf 15772115115) (lf 139648580960286) (lf 15772115115) (lf 15772115115)) (node (lf 99740291179273090748661770) (lf 8265069198701746569292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789159081) (lf 7010591500505180471332) (lf 132506789159081) (lf 132506789159081)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 1138823) (lf 1138823)) (node (lf 129753983303844) (lf 864777997927317534) (lf 129753983303844) (lf 129753983303844)) (node (lf 130305886871749) (lf 1144046255204139120) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 107763548586026) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5167489035) (lf 3187075) (lf 5167489035) (lf 5167489035)) (node (lf 105565532897448) (lf 131952938975276) (lf 105565532897448) (lf 105565532897448)) (node (lf 1728707) (lf 6936723444023752441864) (lf 1728707) (lf 1728707)) (node (lf 141303419363537) (lf 7674692312553558081592) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1532059) (lf 12885426211) (lf 1532059) (lf 1532059)) (node (lf 105015911309471) (lf 112163608428616) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056415) (lf 855785088431357964) (lf 2056415) (lf 2056415)) (lf 17114816699)) (node (node (lf 15503532199) (lf 1144024269602144328) (lf 15503532199) (lf 15503532199)) (node (lf 15503794375) (lf 7600977394952135344186) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 2097312) (lf 15906709733) (lf 15906709733)) (lf 3375385))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 130854635782286) (lf 9372026940224896368670) (lf 130854635782286) (lf 130854635782286)) (node (lf 113813078204559) (lf 14966669354) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057823917) (lf 17181327410) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5435940873) (lf 774706000279396382) (lf 5435940873) (lf 5435940873)) (node (lf 138001394393267) (lf 8855274919476792344620) (lf 138001394393267) (lf 138001394393267)) (node (lf 729159) (lf 9002839845076273135624) (lf 729159) (lf 729159)) (node (lf 16443662515) (lf 1153051259327840312) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 175926223011896) (lf 13825409102) (lf 175926223011896) (lf 175926223011896)) (node (lf 778319) (lf 140753863868428) (lf 778319) (lf 778319)) (lf 14093884494345342271550)) (node (node (lf 57728185999397) (lf 1144046259834699888) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527523827993837576) (lf 1080966173204283450) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 6912794663) (lf 1098982773421408318) (lf 6912794663) (lf 6912794663)) (lf 3162407))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 34638441930803) (lf 8264961092519480180776) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510223439) (lf 140750642372676) (lf 6510223439) (lf 6510223439)) (node (lf 13503584177088541573222) (lf 17181409340) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14295408787) (lf 954870333990141982) (lf 14295408787) (lf 14295408787)) (node (lf 4094124077) (lf 8855446056262632734764) (lf 4094124077) (lf 4094124077)) (node (lf 1728711) (lf 738671705165299724) (lf 1728711) (lf 1728711)) (node (lf 16443539668) (lf 9003074060844199149628) (lf 16443539668) (lf 16443539668))) (node (node (lf 123708011454623) (lf 900819985864507427) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027620096901280) (lf 7822257256844736544822) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1153045214564909264) (lf 9002947934765865107470) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 141304358904033)) (node (node (lf 1044936279962452104) (lf 774706005379743774) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262142083443769540) (lf 7600977402648716738632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642313) (lf 8707628904894762926116) (lf 66528037642313) (lf 66528037642313)) (lf 3424567))) (node (node (node (lf 110512261111943) (lf 3342703) (lf 110512261111943) (lf 110512261111943)) (node (lf 9076653869361651925158) (lf 9371846801737359360040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178595529) (lf 10738532360) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718415) (lf 17181769832) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825393685) (lf 918841537910636588) (lf 3825393685) (lf 3825393685)) (node (lf 69823216705591) (lf 109963645616186) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120901705) (lf 11140382732) (lf 8120901705) (lf 8120901705)) (node (lf 66528440295481) (lf 9003074085033454960744) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 95119098552453) (lf 107214866939962) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840344261) (lf 9371900852629469298742) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 140748629737510) (lf 1990891) (lf 1990891)) (lf 3326211)) (node (node (lf 24741897609229) (lf 8264961087021922041886) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 9371954907919625748556) (lf 15772278987) (lf 15772278987)) (node (lf 1080992019110232232) (lf 1153024869706203172) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3473729)))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 1204363) (lf 1204363)) (node (lf 12819194023) (lf 9371846796239801221150) (lf 12819194023) (lf 12819194023)) (node (lf 129756332400842) (lf 1826828) (lf 129756332400842) (lf 129756332400842)) (node (lf 7315742765) (lf 130853293113386) (lf 7315742765) (lf 7315742765))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 12886417576) (lf 7379517379178834346028) (lf 12886417576) (lf 12886417576)) (node (lf 64327135043605) (lf 104462731952136) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314385) (lf 8560145035292481929272) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12550627475) (lf 13422362659) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866527) (lf 131954818023496) (lf 140200551866527) (lf 140200551866527)) (node (lf 1728667) (lf 855787287454646284) (lf 1728667) (lf 1728667)) (lf 8255348797)) (node (node (lf 15503646887) (lf 1144026468625399884) (lf 15503646887) (lf 15503646887)) (node (lf 15503777927) (lf 9371864826031473524794) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 846777895753318456) (lf 16443613413) (lf 16443613413)) (lf 3490073))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 11289920813158002606098) (lf 100066832859176) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8781650092566125297806) (lf 12617244732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152620) (lf 127555697705016) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 149538950201356) (lf 10940039198) (lf 149538950201356) (lf 149538950201356)) (node (lf 138001528610987) (lf 8265042159511796252716) (lf 138001528610987) (lf 138001528610987)) (node (lf 974931) (lf 8560136001704948105224) (lf 974931) (lf 974931)) (node (lf 9224480056519836713138) (lf 1153025970828460092) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777367054) (lf 16107044899) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691389089) (lf 14228062292) (lf 106115691389089) (lf 106115691389089)) (node (lf 1827023) (lf 1153011674090078222) (lf 1827023) (lf 1827023)) (lf 141304358985919)) (node (node (lf 92919941079177) (lf 7379454321087469649950) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 7600959383852160712768) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 1098992669026058320) (lf 15638257831) (lf 15638257831)) (lf 3162411))) (node (node (node (lf 11208351879) (lf 3228003) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855638) (lf 8264979106917989695528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436448841) (lf 140752455336016) (lf 5436448841) (lf 5436448841)) (node (lf 16175194347) (lf 17181425726) (lf 16175194347) (lf 16175194347))) (node (node (lf 253975) (lf 1144021518340046878) (lf 253975) (lf 253975)) (node (lf 12953559227) (lf 1144008871808794668) (lf 12953559227) (lf 12953559227)) (node (lf 2023623) (lf 1310732) (lf 2023623) (lf 2023623)) (node (lf 8121147495) (lf 8560226103384309628990) (lf 8121147495) (lf 8121147495))) (node (node (lf 319523) (lf 1008913531129298998) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 9371783759039157452854) (lf 1614019) (lf 1614019)) (node (lf 9445746397715736690848) (lf 7231862348601457147924) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 141304291786976)) (node (node (lf 10994736873683535806474) (lf 105563719991326) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262142083443769480) (lf 8855365006862502707272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 103365099356196) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506491))) (node (node (node (lf 900812293645844612) (lf 3457393) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076653868811560468630) (lf 8265096200508301541416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132506252353741) (lf 882793497022201864) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946257) (lf 17181818990) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1261056275651919880) (lf 107213927415852) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 11732696719620923932726) (lf 123157785346106) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 14564368585) (lf 1062942977795899404) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466033208) (lf 1153055660864077932) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1026915284316102818) (lf 954870336271843392) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125908377247941) (lf 7379562422871689527354) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 855777398426681386) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 59926403964941) (lf 7379535385880762466334) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710789) (lf 954876378753957966) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 1153051257985663012) (lf 7315742795) (lf 7315742795)) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 16040583339) (lf 7822347315643144585246) (lf 16040583339) (lf 16040583339)) (node (lf 61028331806735) (lf 122608164274236) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722466349) (lf 1153019372550635562) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480971) (lf 3539325) (lf 10671480971) (lf 10671480971)) (node (lf 34638710399003) (lf 8855256905078282829868) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311307415701) (lf 129751499767816) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731804368) (lf 1153029269094957112) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12684845205) (lf 13691543628) (lf 12684845205) (lf 12684845205)) (node (lf 17114325151) (lf 116561923440716) (lf 17114325151) (lf 17114325151)) (node (lf 1126021966727823514) (lf 936853181466918924) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 1711434936395464764)) (node (node (lf 1384489) (lf 113262784872526) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 927843785873408058) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 140749837697080) (lf 16443547813) (lf 16443547813)) (lf 3440927))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 133602945163411) (lf 112161460944936) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523156041) (lf 15571083368) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994217999302828) (lf 17181376568) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3422724115) (lf 878301993499017246) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 918828890037256236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 581655) (lf 1153035862943596552) (lf 581655) (lf 581655)) (node (lf 7852679253) (lf 1153029269363392572) (lf 7852679253) (lf 7852679253))) (node (node (lf 105014166282383) (lf 1335416) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197728441) (lf 139653010145376) (lf 141300197728441) (lf 141300197728441)) (node (lf 12986944728738600517712) (lf 134149948997646) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204578889919)) (node (node (lf 128105521160357) (lf 6715389548831227346974) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 7600977398250670227520) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 1099008062188847212) (lf 16577781927) (lf 16577781927)) (lf 3326251))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107957911) (lf 7379562412976084877352) (lf 101717107957911) (lf 101717107957911)) (node (lf 62128917192777) (lf 9126903816) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 17181474884) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3691241495) (lf 1080971124227833896) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 112162400469046) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 17181179916) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 1153055658179723332) (lf 8523800631) (lf 8523800631))) (node (node (lf 1368227) (lf 900822190994817082) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 9371846809433940754486) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 17181081620) (lf 1925349) (lf 1925349)) (lf 1157564758318907584)) (node (node (lf 15772000427) (lf 116558836432926) (lf 15772000427) (lf 15772000427)) (node (lf 7181279307) (lf 8855446071655795523656) (lf 7181279307) (lf 7181279307)) (node (lf 128108608430249) (lf 129753378816036) (lf 128108608430249) (lf 128108608430249)) (lf 3277117))) (node (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 3825655849) (lf 100067101294636) (lf 3825655849) (lf 3825655849)) (node (lf 1080978823360118984) (lf 1098966279136378888) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1657386792662171752) (lf 1153024870645727282) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1261056277933621256) (lf 12214255651) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 140200686117051) (lf 109964048269376) (lf 140200686117051) (lf 140200686117051)) (node (lf 761883) (lf 12751192076) (lf 761883) (lf 761883)) (lf 2056315)) (node (node (lf 1368103) (lf 1144019869408149568) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 8855301948771138011194) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 12617777212) (lf 7315726437) (lf 7315726437)) (lf 3408145)) (node (node (lf 59927477723149) (lf 8264979101420431556638) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114947140) (lf 9371954909019137376334) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 127554489745446) (lf 16846266603) (lf 16846266603)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p39511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13a422f853ea117124428f5015861a0b04161823d20294226230908780d2326a842cf490251420e07383191e1142060348c6ea0ff027c010507d897a0ec283dc701202d41e623b854ea0ef01a407b50738a7641ca832c70120ca3c1283ac4e908c21502839c2fd1e2540c63f487f11146213c3cd884d206204ca838d00f01ae214409987a58fea1e92837c2570f9f221c3e7506d81f241ae4249069910e1e4a833c61b1ded419615f9016a0c7034404f80a3019e00827f3cfe7026540868108328a0c3225c44a8720a0bf1fa43f888a3109e1e6c426813309fe150a82ec2e92017402c80c4fe39fc6228282dc53b06263c4a82cc65f0865415e29c830b028614743a3505381b60bb482950558a720c2c7845025a04a1e6a829c4ed0a5a041c81d8132a0a31c34385857aa09f124438586b68f471e8c810832aa09b14e438783170e9912a624684a8a0970db4252504981be4002823c58f0c6d41161ed8418a087031c07c5041891a129281fc84f109940f60618242a0773c7c07c503981ae400281bc539063e40d6330874a80f70e4426e407980f2001403d50338e1e0b72818c4b30a8540be333866d0af540b603483aaa05719843a250298e0e0b3438f50278ca619642bd4ff58a623fd2812c8a310890c0e29d830301ce050a7fac543108a228c3cd88a11fe93fe627384871ff1408e4269021909e1fc27fdcffb105d407e3808f0b202e4076422901b9146228280cc5310dbe0ba439550178a621b7c179872aa02b079c2bd5013861e039c7895011832e09da807c4ed0a854036395900b9142402645187e90651401e1c683d6a00b3d0438f5003912e2252800c53305c6041c099480b905e225c4054831910e20c27ffc5310e023f843958ffd912a3fee44b88a49ff3127407c8ff7905e225c3c84ff5826613043954ff3862a1d1a7f8c71f0a863d067a088949fdf027405c4fed8d721c7a7f5c84f0f453fa6426884f11153f9e1948fe58f363f8e45187e89fc31c0438f463f8a6a18fa0b4c03302d13f7e27b84a69fbb0db42534fdb850e13cc07e4fd98b8216fc26e4fd78e1e3f56373874680bb057c2e0805c9fa7222c7e8c84f0f2d3f3e2ce84a30d9d3f362c785ea9f9707ac31b4fc98ad21b227e3c56f0d9105ae0aa816a9f8b022428f485b82c6216a7e1c05509b91dd626484cb0ee91f7e43687de9f83058c35a82468fff210c3ff47a78f5e1e9a0b6c15502d93efe2cb86c89f7b16a42ec4fbb95da0bc44eb4fb98b6615ea7dbc39100413ed61a8849706d13ece17182e113a53ec63ee82d29f5f13dc26e405d80ba06727a8c03d1ea1218643f88609f5b17f431b41178232045c0104fab8d1218da3b1c76300053ea62cd86369f4f0d442c4849706d53bf60ae8efc9f4b103c28f47c3911e1f0a7d1c0fd0eef1ddc3cc47c78a32105a3ddc7c710fe1eea0bdc15d0b2a05ea7d0c59b1f3f05740bd4f9d80b213721c0c35707013e6e02e84dc82ef05740bb485b81863e023d7c88f0f5d1ece0ae803f0b4205ea3b3c7670f651efe3df87718ab61dc442d4f998c6a3e5e2ff86010a3d066e2bd8021033615ec01086e90f9303a413a47b98f6222443dc4235817e08d23b5c76b0f913e5608782c082fb05740be4f9386ae00fc2d0837c9f2315bc31b4f8f8e7a1d7a7c6c357007e16841bf418382ae060a7c5c15d0b2a05da3dbc88f0f6d1f163d888910f893e2626682749f0f3d240954f8589ee12a27c1c77b0ff721fc3fd4f818d5e09220bac15d02e93dfe0ae803f0b4205e27bec60d011607a242bc76710ae156a31fc4f50aa118ee31d855f0c7d3dee3be8f7991461e6a7bac5930bd12f5e516809d18012f3e7ba8bcf17a611145eb4bcf88ba11445e74f7782c6042c08782489eeb118c22b844b17d13dce0348b189ee301142d48184946b28d42e98aba9edf07340e285950bd13db60868f6b8116147a7b4c32d1ecf221444387ec8eeb14d42a585490e8a146421947739112222c3b98775101e1e5c1d884bf01f53d9643c880e8be31a5c2f7c5f10aba17ba7b1c535091a13d426e4f6181a604927afc53508d20fa421a4141821205027aec5371e653d6e71b867b1c713d667a686709eaf137428f86b10af61c343754f55858a3d4e38987110af50f6608881490227044c01043d387b213241e94f5186ae128c2ce83809e9f05742d0817c9e9b181c302851e9e970fbc28f860508753d26085810d00413d1e4238f45912e20ba7a1c11301193d0644b88469e7f0f742004f3d87e210ea0e5c15d02be072a39fc53909ba1cfc28f4f3b86260c7c5c644bb898212ec3954f398a6e0e341f4846708693cde0ed822e9e6b14d42368f33871a10e2798c38d0a6a11b421a4f2f8e1e1d22796c53508e6153a795c3e908253ca629c86e70e1e1d3411082c29e4f1c3c35a82489e4b322c64981a919393c8e29984f301ae0a1c09b8f2181fa3c7e3cd88a30f1d3c7629981070e1204d478dc72b057f1e8c42788aa85630ac404481e8857b0afc28e82bc9e33168c2fd86508223038408881489e2f05c42f281c69e2b16442f44f13822a050a788c943127e15ea787c4f305021bda786c2e71e093c2e29684e10a42150a784c10902853c1e585827b15d13c1606f81329e0714b423284ed0a893c06291852d08b63bfe276853e9dfb00ec0be4efb8186091a77cc15502d1) (ReplayFast.packedGroup 6 0x20e644888388ff322443fc47db91221f6a3c4c8910f111ea644887a8903b21e440e47c190f21f023c0c8790f01130e44384c29037221c44246a9912e1aa240bc897102d201644b881a8a17228c28547d391461f4a3f3c7e710091dbe3f3876e90831f9c437483f8fce2192400c7e710010e2e421838a8f1721b43c5455b911e156a3b1c88f0ec520f644788668d5321f4354455b90a6156a41dc8590ab520e642a855a8a1720fc28548179082142a261c83b0985205641e84c2900f20e426143e7902a0f9a402c81707cd0e2e402838a9007200c1c5476f900e0e2a001c76f00051da63b480028ecb1d94001514b8daa435e384810721ad061e0ab81868a7f14b429f51498b221b228a3c0df026714cc099514589da15062968540a09713dc825472f8a621cba787c6d91e1d3c362998f0c9e6711bc79950558296415281ec16320793f7e2468fde9f4f00c47d341418a7605027c0c1631f013cbe29c8f2e9e7b14dc79e4f2782c63c9a1bdc35706f50dfe1ab837e8d6f124435b42b182c20ac20bcc15d02f106760af819c8aab14d42aa45538a6a154a2a8c5350aa1153e29a854e895b123425644a7891a129a255c48d09550fce1ad83f286fb0d5c1be44358a6e10d22abc5350aad0e661ac839883d305840f444378a6e10da219c537086510e629b8438887714dc21d474d8a721d323a2c5390e891d2629c87488493058c124424b82c6092a123c163048d090e0b18242848b058c1224efb82c63bea0a3c53b028d3c2629d8f08828714ec0a141458a7605123a3c5390e8d1d2e29c874a9fe713e47f950d1861e4342181c14b0605413e370904e9efb05847be4f2d89f23cb2088c53b0221450e01c8414a283042489fc0e70632052629d8148a06b14e416f9034a27b04c42838422a277186c89cc3dd07fd44de00880d2a26b036c77f513390120eaa77fc4ed0a5a03f48358efea26313b47d18f0aa25f0fa420b4fa39f462142896d0a70ded44ae2b485eaa253149438086d52235448e06d825a875f17541d750798a6e0e3426e500f80c20d741e84ff38a6a11cc2a8484d913a207e427881e901f20d444e47978a6a41e23c9c5390e1e3fca252c52d201e2134424884f110e222c3c990fc875f123403684f30512448c26084bd01fa1e543cb8879109e203c44583af0dfa0d7435c84a4a24f21e425e880f076143f6279828900da175487e45438a5a150a88dc4eb22354496137871ea1bb035c86e5123891a13cc14485d522421bec25f8889111621e4427880f0f2e0ebc07a835d018e129a890c4f3051201b42ea911f81fa3f4c37d511d88d2104a88dc8950e3d446644186f2a22f14cc06b8132a1f7111c87d5115a0d203f27f1cfe30659444e06384a8a2231fa4195480d910e2032887d06b01e9204e3c988870fda0ca23fac64104551e663cc83ab0fea204a87ed0fd01f93cce3318f32a17314c438490b8a21b1bec44088a1914614c4450872aa20314e43309100a05714e4815510b9fd21bea884c7090a620bbc36f872a9feb3fd425984b11e35441e24984dca08b19f4210861120894416275870905e23fd2881c6d90df53f5629d831d1fa9440618f87489013208c4044f338a76029c799449b890e126a31cc4a520960dcc31c50efa1de0cba87fc06b017542de29990b6a1fb130437d4ab98ba2175455c50fb870a0ec287cc685110a221c43a476d8006210c3b650718a6641c287bc0d701f143d603380fc9e0b14cc1798f04a17714e485d5059871a4162879cf650f29438e37d864921c6222241ac84f10691e163fa87849047228c41140ff8b6219c207ac0ff096603d2878c7990a5e10943fa882aa1df03e4876d0690fd9412e246904a9fbb12347ee50eb8baa13bc035838508960ec2874c85121cf1fcc19750e585d20ca2871c68310ef21e443b50e18346324a86fc7e906593c966ff81b31e49437638386d521ad3f9e2998fe6912b1bdc137c26f11293f9617180d706523f9480050dba0061faa86cc311022a3ca486850d785e23c6e2988f1aa18f13cc86350d5a1621bda806c5312019434e03480c701ed434629d80e7022a0522867c5cf07613f5e37385391fad43361f4851e9faf0c447eb870f21921d32865c29704e943263308760a12b14b42928701212920be294882ea18f03e4862cfd30ded09be44b888284db09b426d826e905f1c0436a848709ca1b0c41750c381ae3fe2860d07d0de53c6e78d8132a17f121c361849ca02714ec80950bd859a0ca285dc3111fad42e636a82e5201942de0998fe5065942d67f1832a905f12744178835112e213c44188a5113a1bcc39490b38cea1c6a858cf4511053ffe36a8ffe9fe314b427585251fe13e162468f84a15f0c241a247d5912e1f523e6c8a30f9942b644186f6a157199c852479b8a5a2204442888b1146221c427879b10921e5c09b8545215302bc07e50a7a036220241bc8a3106e130a852c6e10dca15ea804c2e720124122851d023065942862849016a13f1ae437b509d8a6a11e427c854ea0131e6c16690088fe71fd43f95021909a0b34810509b915220a643c8828a13301a407e50658a660bcc83250978a5a1b6438482ef212b1cac80e85429d93173c30d8ec89e2714ec18b8f12a12713bc848c5cf0df5420e29a814d210540567a99014a11f0be4846c2d706890c0e08483028a7f)) (q (ReplayFast.packedGroup 6 0x3d1447188e70a520e6c93f8499093a04c401880c9012e027403f8a891e722a1a952c66f04614a8e41d87ff06cd4a862f2836f079d4a7e0038f86a53b1c3c160407f900a400c03f529b80ce4a44144888b25333f4407e5297844a09d294ac7010daa1c6c37986750e514a4e785884910361bdc2609130a5230a242e886fca45b02749168424a4ff1424083927ea51f04c43efc101025501fe30d87250e361424282870702621014169807f01361f7a946c14b139d4a2e0a589bea513052c4e8528783ce0b0a942c09d01694a0e04e8130a5030c148288746a4ff400c7a285290932127438f871b00620b4c30d86190fba1fec1b35219820e486293ec3eb082949ee1808346a4f3139c2768ac6a4ef186c5434f4b80ce3d2a93ac36702da49ce40087ac8cd7397c24b8d5e8ccb19ac332857aa4e30e6426e51ef81be47ba937c8930e3549b604e91a0903b126440e8408a4d742c43794cdb86be336a934c7070a15205640a888aa4cf0d7420c5235a46a04c2932c395014a3d7a931cf79026949861f68418a4bf1e94446525da07e150a92dc6ad0d914966387874ca4af0e3421952558a0a10128fdc52508b2150442388052006186c8fd83fea4a7227481f9144a4a3146c20b524f813a04d2926c38520e946168c2849ca4970dfc2cc8416a4930524923c09f01460082922c097248711ac1f49190a4830e148f44f2b88d63caa91fc3110e9948f60c6805ea47708f435b52398dbe45e23f3c7e700054676406881b233948de2d08380a46b12fc211523385da041c8a352318cde10ca917c427084a12fc916c507026148ae80d882324531c043248729097a109a913c051038d48961ae86b92081488e26b843aa36301a48d85221863a050a90fc36d1ee143c606b809d21e203e290ed0d50939486e06391b2a4330bc488b52178d6a3bea90ac4992427203c38d521187d2198c219520f8842426c394520d81ae027407b920ba0d246da44fc777113d482623c84f90aa1481e084920581ce0c640a15203870a02748ff91b6a2b3456424e52018cde1f228ffc80d076147f640683aaa3f7141438d47df8fbe1da28fcd115236d47de07386e7063a09c28d9c4f10d7212b41ae83b323660eaa8fac1930dd2170a8f9c03900e947c6373831d0e99427e84f84a8a3df041c8b451ed809a01d28eec7010daa47728f5c0d723d3027444351e7863e47963878746a3c720a43d0407b80aa01ea8f0c7010e51477e26086f6a3bb192439451db8b8a0f528ecc0390835475e1f5857aa3ab141439451d38a121caa8e8c1e50585473e3c791cd9ef2406c850d0a11e09472e373831b0e8d472627a854ea38f15ec1f786550865471638091c38daa1ca28e0d017214e3c3a403c48707ae0f4c1c1835d100e3d1424c51bfa34a3f4c88151bd822a05228ddc03500e946e62b486c690170ecc4058498a36f1e7c4138886a36b46947e98f0ea3270bcc8c99016a36712fc37880fca36313b42e783b3076212fc25e80f7092e1bca8d7c709235b1b5439551ab8d72444a218cf4d08620fca881c281220546a61af918ca34f0fb420a51a581b60a0407e51a38daa42528d0c3850845467e41c885ea33b1b0c8cdc5cf218146662cb8636a32f0d7424c519587d6147a448c0e91121464e4558feb026d46463318436a31f1c0438d518d8a421b0c7858f479e8e12628c5c84523133de40985187a03a150a8c2cf45108e150a8c1c51d0e9946061af849b07fe207640e8832a2ff126c7a288470a813c562c88fc91e29433e1c290cea2fb0384010517b8daa45e6380872aa2ef1b9c0c851758c361a028b9c4ed0a8945c62668140a2df018407b516d8b3a0df28b5d0b109311b3e1f484328d971b3c2b086caa15b139c3618529093a3fe47a284c1215945a638482ed1e350e7e36c84e7090e1b0c2948f0f1102220c41b8f45073e12628b3c3dd084545962838422a2c7148436191618a823d1c24e476d8eda20ea8afc643071620ea8aec6e70e8d456e2c9837ca2b33fdc07b47c9831608c20c8c1910f9144f689e86f2a2af1ae42565155831607328a9c7630f0d45463618f0ea29f453c07e4f4f807e3d3a8a7d069223545367f48544a27b12f41d451358b9e1bf288dc8490a89441609890e59ef243764228544a12f203440d85cf075212f437d507587ba108282fc5050e41416601e837ca08b062c1365031881a147a7b8c38d079d3d2e13f91349e5300d401c84a69e3b03a4451c05309b9225e308871a9123038c010488f8a5e4112443c52f227918e62468638910b149488d487f8a5a417a43ec52d20611dce278877287b314ec1ec4879820e4372437c107220921b613e90e490cf13ac84b48658a6e3d2a42cc30d1e5121561788f1c90a711bc82c484f8a5a41d20b4c58d02d108d60ad8234908706ac7b841358a6604d20c0c157030115162968544846f056c11b423982b608e20c2c157030906260ab818883af05640eb41d382b2074a0ecc15903b107560ac81d486cf0d441b3436986a20da21b2c35106c90dae1a8836a884714bc211449d890e127224cc48709311cae298872a827314cc09c41318a6604c209bc533026d1cb6298872c8e5314c439447318a621cc2214c52f0851109e2978426884314bc21044258a5e10920b3c15502cd205642788148f07213c3c14811909e20423b2c87f0ec9) (q (ReplayFast.packedGroup 6 0x4c8c5944cbda6061d4c2a984cb0aaa4c1c89b935306121d2c21680a8873f2a244de8a8b15022a142978a7f01be0bb41cf8cbca60f052c084930720a6031c145827926ce2a2c9b28a7ea6cf473c981814b02120c2c0a2905509b60384069803b260e4d4c9b1935f067e363a9b2c6d926154d8e0f48221251b1c343a6505385162ba48e78afb2606031c13c8b3720a6036c273814b20aa13349aa833f01f2154c834928d16794c263128720a0a7036c59b89e5020e0bb48298b3d02a21d4c97e93090f3e04ca984c4e720d23dcc07d530785b604a2981d1cf018e0a2c13c9307018e0a2c13c930326c613cc13c80c726061b54985930915c54d8e13c80c70daa4c2c8e78af4a6c31b0c599534fa6c24d3c5755361a6c22bf417689e6a6c30bbc17989d4a69f4d3c56c535fa6be4d8470581f919e14d860f681ef19f94d7e6eb8ce303e637229aec0c101d54d6e7268d0b03e6386289bc005226d4d6601d93578b3e05f29aac10902514d4e003801701a5430e29090c2a6a32b8c4ef905315e94d3e17889d2a69b035c81d9116a69700f41c0520d80d248329a4c4fd0a854d1e80e8540a68b16d42d984dca6871474094534181a6042c094533fa67e10d2602c4e709e613b4602533f844e10ca99ec59f0d994cee4028404a5bf4b7c2a051cfa39e4cd299cc0db266f41b4780532781b603e28e7d1cf264e031c1458279066e0d0c0a58e57215a277c59c82f315c5473e99380c7051609e499a814b239d4cd616b9333821e04a28e7cae9168a2cdc4f280df09ce473c07c53318daa4c2a997c35f0935203e4078fe0a65b1c04896d12d0e554cae81f8540a6531bdc7f48540a64f0b5c087828b05fe1c3c9768efb0d661d1c1a18128a64b13cc40d90690df6130407c5323813a34c2990c70f25da1d1c3598efaa63f0b5c1a5531d81ae27c298dc4710aa94c6627f84fd1e354c5e17d931583b60b0a989c1db04154c460ed82c4a61f078c2bd530795f62ba45a28b3701b644242739306a61b0cfc2a9530b89ca1b0c294921ca613036c8849307914e41a407c530581b6431a981cb3909ca1b0c294921d26031b6457552ff88ee155297ec4f90aa54bee2a98331099a050a97ccf0f214e442297bc6c315d141be36f906f114d4bd638f82c9024d4bce1c6846f07ad4bc62329144a5df0b9c06f887f06514bb6087929ca5d70dd40688fdea5d310e4264854e915f22bc1e752e78dce40da96fc8a11089409681292d0a59b0a2403380f4a577019c519528d90923c2a945c6c30ded4a268d28f1f246549e6801879ca363001c03a518184f20d1a8afc4e3230144c61c2920ca1eb14c480d88370e521924323915e9ff3200400143f987f2142a7d4c06701712b460428020959f215c1f34acb85f20d1a563c5890ed92b06053843a956f156c3fb4ab584361d32556c6031f5117de54181510bed2aae23886630d3d2a76373879a95371c048e04a978cc21d224e5c46b0d3927262f381cc91f30a2487a48f3a39a2112478c46b086d22c677d812a915f00e41c046f986b6147a2fbd27923621be45468a83029614b42fb89c9115e22c49469289090e1484361918d0daa1c047858ff1212a2114423884920363d14801881b0e52127438d86f70de6161c2fa828901de168c479883713820e7414d85d70d52467a2fbca8b0a42121c06b852d1e16211442388491e8a400c40d8a910d86463424e80cb019223cc2fb914b11e117de1a88f7911f217dc55948f385322a4c478c6d51fc220dc37b86f305a60a242c185a7073a214e2eb88610fb91be654191b10df22a0c373830510a62a3a3f3c28b068d17de08387070262142c38d8099013a026c2fb83f70fcd214e3a8879b8cc21d2a37cc14b0df2272c4e4928d25ba4a2a37cd2790a66035c429879b158e2a7455b8ad1090e14a414086d900d21b0c07e878f0f223f4441b8f45111612641ce86f88f37214c06b92790f362b2c55a8a9b0a4a23c23cdd2df25c61e6a478c46100d20a0477f479b81ae4aec966846115761e6c54b485381ae14cc29c927907362aac47888f3159e2b1c54e8ad1090e14a414086d90d863fe406580c925c62ab4083870724661e743cf8f45102e206c83484c309320f6c37c80fd008e214c2c185a700ce2b042eb83e5107e000a555d13115362b2429292e315564af42a15131a5be4b8c89852e587d2214a898c75101ae4aec21e844f226228cc2f3869f0cbe2aa45618a990f370bb4140879b22a144c60339131051209fc55052bba5a221144248f7910364aec8a88a7ea5c71d4417f92e18cc23cba96fca9f15a64b768a892db9fd23c2a96cc49906ba105296bc8510f0a02e296ac6df05e64252969c2fb068d4b462908540a59f197c21952cd954a118455652cb8cbe1d2a93fd0251e1546c65418151151a49fc5458f03109241a4406881b150a46c454852c985a61c82963c3090cde1d2a962c4db029146c623291b0a58701a42e791bea583065401052bfa0a21d1295ec2ed020e21147bc9146a5774a34550923315611f463e887cf1fd64ae645390a0a56f062c51952b5820e0bc43848ff4a5671b5437b52b18316071a957c10f02554ab6063812a8bcb177c2f2857aa5571dbc00152a9831a071293fd27f15154a9e03382891dfd49fe93c8a8d15063c2c2328845108e3de40a589bd24fe1b0c548527f81ae) (ReplayFast.packedGroup 6 0x13dc84f492da1560d0c496828b15ca43d49188b3f0296485c4f052318e1e1d1c370824725d9485e1798e56a1eb000c0088009126a24cc0678f86a15724b41458ae5126a24cc00190ab26662bdc17689e120ff4dfc03f8f090212051406880e520fd430e364859d094d42ae4968d80a13f1b642799233020e1e7c391881b018e427a62cc7010dee429c3944c558cc21d2c3a484cb0dca129c254859d20a124b61458ae5167a1b64183830905f6278459f91ef15ed24ae088892b02920f6428d8395086924ae26c80e5086a20ee1f88020900310e421b84d90a3605223c6c4f71fb91e1e30083f287c70344096439f8586485c15e4113a6fe051c0a280e50225048e852874a8007430c0018b33167a1b2c09183430d8639e2091d0c300062ccc1458ae5167a1b0c09189e1073e3c3c4408f792466414c57b4123a186000c1cf8b3d16660a2c57285290d86052c787888320064df482982c915ee02f6383871e80070a2c276800315d22cdc05e8b450dbe407c4f28123029642541458ae905be0bbc98f8afa8247000c59b828b15d202f45a2901f13ca04241cf8343067e048a05ec28b00062ba459b839f017a0d0c19f87511682119429084ed0a8221147bc83e28ab718746c443e3a6fa27949198afb021e048a05ec539000602f4232846108b6113c5a08b19164a4b9459740bd80062cdc1458ae901b613b41cf92d1108a3de441180bc86cb4144076c74721561d2205ec309017a3cbc3a58afb09b648cc82a89e4817b190405e866f165d02f691689e5029601fe08481248007000c290892b09da0a2c13c83230d864b6c78590ad231a4a4c47f8903108a211c42480cb01920d7403080ed1ef2208c80d88052006206c89a86f7252a1bf456e84bd15d617141e9938b087a41544e991eb15c2119c56f861b00fe011e38d809324a9000e27685250a860a2c57180db0db224b4494892b09da14b413c8845108e21243e6881b20d24244787910316261aec36085c701fa03e43fe8b1f017a14141ed8501106e0e0c02390f51672000c59484672461000e023802501b624b449483e307ca20e43b880030f620d9205ec4ed125624a4496828b15c61b6406d8845108e09e4424881b21223c3c35d86c12206171c83480fd01f21ff401287cd017a156c41c87870f6203341b2c0bf1086096205ec39f200614941458ae301b613b429687050c261c8416480bd09162c7c01280cd0f1a20041b284651076313e1a1812c9077315462c8411189d02f61648025125a24a441b8817008e040405e80cd0f0e049c3b1814b020a277a3fec025100a1494296861b08b220ec1ff83690fee1ff42ad878b0e0a033424580bd102d20ee28083dd07be20dc41d804707152ade202840907be2adc1b4492b89da0a2c9cb8ae32736212440d8f0f1256440a9cdc525188713b42a1492b8b8a4e5c59a828b15c61b64495892f09da067c35d86c127362c4c6218b1f08ea4e7c59c87510d421a7c2fe862d0cb242948288747066e363a621cb13166a14941458ae301b613b42968279033e150c42288471092208c402906901fa4e7c59c87511b1e0cf419b845b1cd211bc59483dd1886347438c840498870f740558c431c9e109438b814b0c82205c4ef8f2f020e2bd29cfc5250a86211480d8b13166a24b4494907b0e021ca44ef85a30bae3ccc42e8b29273b192c2ad539ba72e14941458ae301b613b413c854310924e668349098a72f13b41458279033e1484785884710923d14801881b0d86454437b8499093a1bf447f890309821b4c36b80cb272e0e841d28efea72f160c2eb885d10be156c3fc870506ce185438d53958e1e0bfc9c9c7510e8d4e462eb883f0f594e3e38492dea71b04540a2538b899a13641ea527fa4fe451a96dd2db1e1d4e264ed844113b94e1e1108148a70b1b7c84a51858a4246129c1d27306cd4e0637b826f0e494dfe0708f08a6fb0424093537b88824de61ee8424a6ef1ae486350c382a2430a9bac1db05794dce28c8748a6e3036c06b89d2a63b036c98e517d81ca45f29b7c63b1ded415e3a985530996133482b536d902a1bea86ac6c321a94dae3308698a6d32d0c2e78b1aa62f18ec16a9316a6cf186c38387208aaf13e423c8556a6a3029c0a2516980c20f42861c39f22d2430c3659323067e04b2991c6c31b89435686a8498a6073fdc24c52898ea637128e7c10b07e6147a861c39f239e277c8b490c3073e414c944833f0ea6049c0809303260f21e459c5303a0ca2e9a944d2fd1626154c26f916921860e7c8298af500d24a228b4cb37073e414c8618afb239e279408380db26061d4c5a286df22d14c0e1cf90c309ce414c57d91cf04f24bf497dc9e501b63dcc7909232a5ef1474092520d86121d2a861c28b21862b8a8e7c109024e0cfc97d50c3873e0a2c096833f25ee40ea829c10f05ae049a40ec52706be20721cfd05302a20e7a829d3070516414c4e9828b20a62b8c063827915ca4bdc8615053a0a64c1c14591cf018e09e490693511665483636c8279261540ee3658dc4997b041c176872381be40ec8a3439fa6060c241cf4605870a48321cfd3030ea6154c26587470dfe1d2c3028cbd09be4bf4983905326a6473c063828b0cde19841a582c905b607a411481bb073e4c8c29486c3093a20b44188f7911321c8c30e89e315ce48cc57c532393be)))) (q (q (ReplayFast.packedGroup 6 0xc1c7845043800642ac4968ff909da0a2c13c8ae9206a15144228849203641a488d84cd01aa410c253511b9e12415483982df15d646bc56c50a181b613b42539041018e1ae407c921720d24c3488d50918a461502442c707110940d621e846508b611842278ae715be2b7490f8ae09ff312ac1458ff90296274a7fcc4ab1ff2052c4f24ff9a15624b4255800304f2052c431cfdd10c627627eec4ed08c201a42a2906b2349218e06d84f724ee4a4c4ed88491e010e2e1a985a70716218c2eb4c559ff20da24a0d19f0bad240e0ed817c91ff00ec2564769807600fc25344aba15624b400182790ed213ac25580df0a4a23fc2a1884510923de483480fd11e642840348b1a91ff25040018495215624b4296876909d612ac36c80df04f214942a1884920d203f44228f790f9a477489d802505be23fc9199293099613dc3a3870f15f2424457748ffa15624b4292876909562504275800304f2240c47f8540920710f436c84eb0a86212440d86fb0b8a198434f48ff8db2037c42287cd23ba21248348f7909d614b424a9293227603f42659035004923ce06f86d909d60bcc98c804391e6150a012c025222e04dc28181050206010c26180cd06a6454a3fec78d162d12ae4a08769025e42ac4968003051609e40cf9371229a2b742558fdd15bd12ae56e84f7025e4dc448188ff09d6125413c85230a86211442388491ef2406c40d9069227603f40638061226a12ac57586d50e021bdc37d87290d821aec2e285a30ffa2b9c2eb92f310ba4e7457044ab818e148c27585431092206c4239003108a2b7427b8901120a240c47f849518aa2b643878f2f0e8e1b4437086f70df61ae436086bb09560dcc8138ae70b8e1ff262ac901120a1c1c62a8ae70c361c6c35c84a8a29b42ac496828b025e4dc43b484eb229a21248abc5250a854536855892d09d609e49cc513585be0cc419b91170202049a4a0d0ab125a1da42758003051609e44a0914d23f62b7484bc45f0b9e1514424881b212e4c9489a835d018e455a8fdc28b025e45349b88941215624b43b4800304f23f748fd8ade9fbb13dc480890509d63f74063913b20d221249cb843d0a8947ee27b812f26e213ac2918543109241a489d80c70952129c35c835d23f545364a0833f06720d0c855892d0ed2000c13c914ca5ab14942a192931091428606f84eb09ee49dc94988a7109242842a18523164d453606f8d8105da4532949c81b20d24a4a8a6c6d9212213ac29285431092206c8348f0f22761ae40638f8526662bba848c4eb08be4534848527789ee412c7ee86b9018e485a8eec15702b609628a3c61d24ed3c1631d8d8892830d0c855892d0ed213ac097828b04f2250457393710ea22bac29288790a862b6442490690f1644ea4a0c0df068613ac13c89410a4a150c42288491ef241a4919913b0f162be24a0c34304f21d4406f84eb0a4a150c42288491ef2406c834923320f644ec3c58afc8ed342ac496828b15d213b43b4894116821d4496a8b4492831da41a190ab125a13b4145812f263a2ba413c8f03108a21247bc9069246603e457d878b818e414a3b4d0ab125a13b4145812f263a24f44a08ae90006125413c930d25f6451c78284ff020a040c2a08eff1092019403190690ed203e43c580cca28f13dc276879f1ef241a442280f9228a031c2918fdd16493c169198f05228e04c457d8b4505be02748ee52fb89da04bc7b98eff01fa13fc3c792fb1ef20b7c8a35397a5d613dc1b68fdd234e033c010806f07220f42986c43d08b61194230844f164a2d0458c8b2f243f179c27b921ea157054485552fb93ca2c647b984f101fa4bec3c78afb1ef2208c7829241168a47768ee8b2ea5cb058c0b082bd121114063d088290f3e14cc28052c389e6173c03480fd21e60eca280c09d070a130c2808422a3bb19bc797513b89e603e2855c00309ea0a2c13c85530ea61d54972913b16822d0c06d84f30e024c344f1907b2156470289dc2790516000c27a85530ea61d5497291dd168a4c344f3913b20a62bf4176909ea277031c27980db09ea18fc21e80f92586485c3c88b1b0d7220147f9846d20822c9c598835d0a5644ea8eec2790516000c27a85530ea61d54972833923ba4c344f282f31b014c3627a911326a94776001863f04f213d42a983390ea61d5414592e523ba11b4234930d161e13cc961530d8c3614ac38080030c7e09e427a91130aa60ce43a9875505164b948ee846d08d210f498688811106406c402900322121c6c35c904109520d747c9803d08120df40498599042a4ccc540530d8dbe13d4849891912363c3c35c9041095203441be859920fe27641798daaa3bb13d48ee88a720d2206c06d929389e64a4c78752318a5648c2982c505084147768ee907b124a249c83f89dca157229c35c906921554b965748ae715d61b549868ae123ba4c14453852b25c94c7e7f98adca61b13cc27a863f087a11b456e80690b9e424c3b98889018e3d94253835d07654c1636a91dd2462229c972cadf10363fcc8498adca5b7051c28d84d908754a4e8d580f8a4631c0430d84f50c7e10f41ee91dd114a201480183ff244a1c6a90bc6d92609444e19e930c925b24b487ac33f067a363a855d11301f124b61458ae501b62cf4279800304f242ac4968af70296278491982ed0f3e41a407e8069162a) (q (ReplayFast.packedGroup 6 0xc543878e26a8631b0c582542f831622440ee82289d030b3c9b34e7d845208bc0c6818f1e923d62713c10f05b24c52711c10d0251387670e8e271d020a8475a4e1d9cfa388c14d8e1c9cfb0a8c14e8e7ca85b07a42af817ca39f005c24991ce9c33187c3404de39bc639cc0f88e189a73342c24b8cd0883f38d469c841f1c7550ae2af85670bd950a608683f10119509e0b1815f04e5356e7218e4d092e356aa12c2eb05ca2752a06c2e32819508e18a879321924962a10c5530aa211e43ac541f890e149c40b50e38daa438a37ac6f509621bf2a0ec66324ad506e84d9378a2d7149c27285cf06be45ac37e5269820e49a2909c4e5242522fe0508f3c917b22f445f8020a8330c4c9c654178cc63d72a0ac6e70dc2091aa09c4f908da1542a08c52b06be4352a07c4c90aa14cbe293932ea81b0b8417289f29eb73d6c71a4c598daa31629b3c52b26cd4d8e042936291f313cc47c51b589e646d28d4c4e923514a462799290a37f13cc8df519381be464a4fac2e913e94bee01a8072a2c314848b051a58c064bea8c6c4e12319440e27991028d5313cc8d2448989121aa21f3c35507cd1dbe1a9876e90070d4c401540b8e024062910c04f26b905a6073922082ab05540b4482f8a6220ba8bfc4e10a4245faa04c4f5094d415e0a79056a80f1c2417291aca7bb1924982872c9feb1c041758ff48faf0a943eb87d51fd622949ee54058f4604d241dc439086e0e5441d54038a7e117c42588770d0950063a88346a04f1b943709051204e1d227d7c48d1f5d4ffe7bc85330e0e400408384b90a154ff6246851f0863021c21848958daa22547f053e586ae15d42b193e4a7f70b349b353f99b020c946be53f78d8624ba995d32b11394fd6164812c91eb4fd430d862511e94fd64c9861d11dd4a7616b810f05fe4a72777c5e911be3bba9f9c61b0d863bda9f8c8a527df400c38d511d86ae0d6c88e53ed89ea41029f5c6c31de934861af86251a414fa64708ce4a7cf0c241a653e58d9241029f1c7150a3d4f8627184ef1349484e3619212a7bf0d5c1ad84189e23158c2ba85710ad63c42679c6d5271d237e46f89a899d333a467953dd820e4f6e17893d98e564f5e26081329dff019c77f53d582ca33940fd88e0856b0ad428f53d383e238e29e8c3010695493e178924e9917322c64e8ddd034637fa812d02502654f3e0738274a79b25cc1af8976a797265c4c7835f134d4f26143913aa42714a4909849ca78f11748ba53c588de3dc29e1c6410b8a1a62392c18b061a09d238ec71d09fa1c929e0c61d0d01458e2759162a13f0bb4140909ea77f40748844a6589fa14248384a4d94ca26d41798a4c8caf197432b857aa77b062c13953bb82c60584162484382ae210a9dcc5390a6a1d7a9dbc05100e54ed60b081e90ae200829d9d0e91e1507562fd81d4a7631a9c11c4c29982e30a40fc8c38a75f041c88b53ad8a7214d43ad53ab8b2a070401b8178a74f0b944fc53a18a22143c98a419d83be07749d393a103394ea63488fcca74f15ac0cc8020a73b0144026822ca5830774960511fa73a28425a3c2f1168d30fe06b911e985730a461f81a5185547be36f91ee88f70e6c23d40498f4e01229d2c18f038d4e8e29292b493d30bac17482e513d14c46288850f0a7214ec9888320a74300542bd539f85e229924fac2f305de27d29c8c04527214e761768b82830f01140c353998bf6075a03ec07d186101260249390a72f01440104a5d85d629729c8c5ad03094c963399284a63b18ac2bd5319a28a151427d84af08454b4627092d0986301340544255986230fc0d78c2884a709542608252a61b009c77c52fb8b36081431e402b8b4616149c8802b1df14bce1c2844708454b5605390d0a50b17f431a465b8cb60e4c219521f87d211ac31683770825485e1c18641087547ee1e3859300720dfa8d7c44525092076271881ca08713a422385409c4313a42a24deb99fa375c0fe8e489bd300e42c983c706f9373e2e885cf14d5373643b884a9b970e6c2f44d19948e173c51e4c8b9a3206c40d28c8a9a3733dc7274d19a086320a67bcde503f2343267acde303f2342a55cce471a0a07e46ee4a3594662ae451a8ad299d333a46f481ef1a3133a60f981ed19d133ce7108cf503f23732675c0c3049533966758cf719e607c46724cf783ee372a675cd1b1bd607bc71148e191c207cc0fc8dce91c333dc0f68cea91bf26ac2e7898691bb171400a800d06ae237c470807307aa173c46e519f802600548524cd39bb2394c0fd8e40805f00bc019802b19a538a61508e28a2c313848b051538f0a2142812c4e120494536234854e9b9707f46e5511b80060a4a855c07f0525428657d82ed13c9410e0d58dc69c5b13ac2e8910b0a85374e7038e2d03e2374a81bccf903de374a81ac59b02ed3fe627a8552925b16cc375486389d6150a255c14b26a90cc6265903680ff42ac49684ed0956000c14582791ff20cc457489d3206a15144228849203641a488d80d500fd0cc6855892d0956000c145827910c6036c0018ff9215624b4276827906624c342a2884920d201fe07c80c700fd0cc60018ff920860cc406d90ab125a13b413c92d486630424266849f1e120cc40935043a15624b42558003051609e4821886393ca218c4e95043800642ac4968ff904f2410c8509135899a) (ReplayFast.packedGroup 6 0x41a4406884510463de406b852315ba12940349241146e46cc570807f1e0221147bc884701ae13ac0238a7f05b653049478aeb012e1b5490c909515b20b7c3318f368a173cfc8d48ae286c729e44e983631f0a3f7c1ab837306ba12541cd94930d721b2494089e70a1627521b1c39b298e0d8c38389df13ce1b0c7f882cf29990d8e4ef89e70d863c048c6836310a55296a528892a9c7041c17894e187ee22948bd549b8d862bd29c9cafd29362ce253cd39314f24bac7c28fdf06ae0dcca498f01109241a44239003108a3de435c839b0a461b242bb86e325025384a6acf01108e400c4228f790a465352a70c0d715fa041c9d78bf911f204c416f8a931496025c14594dd831650bc13a52818dc615dc2b487512501505e237941694f34e4c1cd8a7905ae0b6ca6e54df8bce4552a6ecf01108e400c29194dd0d862a2c5fc8af494f329e49c94a9d8b8a455253ccf01108a3de41cd92af29ba1b0c57a9219275e29e416f8a9ca9bb3c044239003108a3de429194c714f2535690c94d494f33c044249069108a3de453c949b15f9535638094d510a7211c80184eb0a461c0438d862510a5536e3a890baa7270e6c79f8f851fbe0dcc9c95027a04e1e6a9c9c52309d6150c4228f790d92496c355939329262b629c9d219275e2bac16f9392a9b30b6c1a34f3f8a4613ac2a18f3f29362b8a79fd4d7108e400c79f82c905ae0b6c38e86251529535e3618ae29e7f211c80184eb0a463cfc380871b0c4a535a79fcad9223651e45754c19860a5002285c7090daa13ac291852d08b63c0496f8ff1108a211c424829f20362014801881b0e521c6c37b86f30bea168c31082890bae217442f883d0f1219441ee8f3f0a16024424580cd1831535e3108852a9ab188438d4bf98e0e2fe2314c6290af53e262658f88a44f489c03a54d38a721d4417f870f1e5e3dac28f86530cbe0fca8c7c52309d6150c4239003231e46a4a664ffda2f61c047fe8bf8a9a30b7c1a254cf86020d12960c231258208ba5fcc2cf261129e65d380d7275e041c47c82df026229e404b809d031653245fc54cd8a4613ac2a188472006211480d852d0d8646348bd87011fc20d8c1fb829f10a7212440d88472006211480d86d50e023f8437b86f30e520b4c14485a310a5532e04b8230a993198c11854c7860a2a763a88a9ca31f1b0c312918ea98b0bfc8f254c38c4a024c20254c186125002a0ec46f283952ee1848346a8f31d4417f8346a83f51e4584941f167613ac0a59355295a52ec44e541f9676507ca5f830328fe031c2759338a83f507c35c8f852939507e275830328fe52fc36c86f7283e222aa5fc30315cd52f627b9292a8f351e4584534b8b324d2aa0fd03f283d52ee81f909108a62c5aa0fc45b21210fde8018f450a561394361849907ee507a7a3c45306be3d1c2a05479a8f2278aa5cc59f0d9151e6a3c8b3aa967043ca5954b78cde52563a68519086e10ec1c68484a51b4a149468634a8f351e4a4a54b591260bc4a52d01b22f551e6275852b0a86211442388491ef23d148019069294a031c85f9478a9671c3c7b592592943147c7a694a2a8f3031ca5680d721ee03dc13c94a100c22cd4a598757159651e2a59c0d1091a24e449d80d7060a1b9c0c8944f1e923dac57c81070262025c8aa818b038a09d42ca942f02f93dae29c870f1ed60b0aa52c52b09d6150c4239003295a035ca5294790a5613ac2a18847200652b495754b180d246caa56c2c905ae0b6ca568af8a95f189438e54ad8a561c1ca538720a9570fd431d86cb293a2a3c3128dbea953366ca53c625151d529618280d70a5613ac2a1884920d221147bc94a5020e04c404b809d11f22cb49008a46a94b4abc57c54a38cde0fcaa50c289148d527e0388040a93b1b0c59a549b8a5613ac2a18487231a1b0ca4cc84720062114299852b020e1c1c28583f787ee1c6aa4ac4eb0a56150c424906928fe5254a4bc0c721ed525629584eb0a8621147bc8ae724662be4a49c2d7255d524606b88f8808f400c402852b0c4a011aa47d25b0d9208f4160548d9f2612b28aac28b22a9522e28e812aa91323cc573548781ae031c947548589e603f437d80610b8a0732a41c16103ce07940cd463989ee18e2a40ca650e5551fe1408ae6a8fb43dca3dd06b188551e657c914b16851c9626584cd0e4951de95680f6a8eb043c16c8128a8e709bc37a547190ee1fba8b5c6c322d551be06b90d6a81b0b9c1718b5693d327a4a068a04a8db0b347f2546ba1b61c72a34d0db0655519e27c846d200d51966cc854d1d29518e1ee809d0262478c21150f9a1f21beaa30d4531ce95106a208d7ca87b50f46cb545f859a51769b3945ba1b60cbaa25cf792036512aa2cc2e7050e3da4787545781ae0a1c450501785d63f9c284900c8e47036c07c87230f1e142480d9016a8ab39e46c6854d1ccd514e6c4854d1cc53a8e7518d9a9d873b0c6d1525589fa4952a28c24904ed513e06780d10041228636a82eb065a42dc3f4850911414cee1ee809d026202dc27f933b0efd513630d871ca8970baca24d1ad0a12445aa23c2e51fc6501aa22cd7f2887393c2a68e449d873b442a68ec2a88338d42a68e3e9d473abc2a68ea2a87f13cc14386fa987f13cc61f543d9d1e1534749543b8de650e6137871aa86f17742f19050a86b198418d8230a867))) (q (ReplayFast.packedGroup 6 0x45be3618b2915ea2c4c06b810729c92f6e29992688c4313942778bda86c7507c1b180b30c422782848c39107ad188631084eb018e0a0499c49038ea24f9a310c6211206274c17c810f05ae13ac06388b71176116c78091631092277c83480d1019e42448b78289080e26ca8b7d06910361b54960490393ce536c8b746219206274c38086d509d6148c06388b71176116c780916325be2114423884913be0b7c80d9003103641a406787292502190484892c1051226cc0c5822b04da07741248621289d4b0637d80f50b8a018403391551365424613c828b01ea019c4d9490393a6279c3a883050dce116c780874b12062114320865f097e208c83a89dc920713ac063890313ce1d441829181266d240e27582db0a460fd494089e7113a1d44182903f0e96424432f938881670d8c05992c112054b8e2209090a583031c8c7c0df1e020a04835913a9207507c1b18903016545be16b875105fe4c8265ec6e11df527262cd817c9207031c1fa89031392043c16b828109e64d8424694d3167e1c8e179872293931b6414080df218d240e063828109e6114e65e8af681670d8ca0f8453016523660ed839e880f101c2f185dd2029101e0c58407231e071a44bd4390ded1f6610886ff112d114e3ec80d709d6031c780884920d203dc87b828904f2211c7a28523217e114c08782d700c213ac4828901146e2b8ca3c8aeb0daa425416f839f03ca01a4a278add031a2722229c4eb018e3c04424906921ee211c7a28523217e035c07b8061051245bc46c8a4329be114a46cc4eb018e3c04424906921ee0b5c14c82f925ca043c14480d701ee240c46c806929aa28f435c865d8cba17842ed90149207034427580c71e02212483490f704f21b54422901b0e021ca432082f901ae03dc030818b22aa08ac0e285e3120546be0f082c2a2df536c430c061149601a4a6f8b1a8fb313ac0638f01109241a487b8279108e400c4228f7901ae148c3ec886122962b62430cad915d64ebc5fc875105be536453f47d99e02211c7a284eb0a46031c85f80d7109241a487b828904f2211480d87d90daa52048a5870105be1ca4320890d121228e457a818b01a2033c136822b0462092404286e3032200823ecc4eb018e3c04424906921ee0a2442288231ef2035c3ec8751060a1b9c3a586410cbe21843f38a4108b648b2430c27902420d323ecc0d709d6031c780884920d203dc03090f70512211c80188451ef2148c9c98afd128e252452580d1019e041c9d78bf902620b7c549809705b64b048aa868d0fcd188637181908167507ca7b92e3283e02cc1b146158e021b5429580d709e614cc24386c3217e4c2c909882d1e8a20c414486210c4a185480d88371106226439485ab0de63f8416987dd0fb2218441e85d7070a194232ec4f720820dcc80a86e9071e065c32e85c2880f1c940c5904104da071c11e85a12906195c11540b3a9ee2cfc57287010daa0bec06b84f3018e02cc13c8289148a1c940c594fb01ee1e3c80d87290c8208ac20381db1519101e06b84f329f603dc3ca87810f22201429586250126484c599916f0d7241041ae8407081246bc1ed84571656507458a54fb80c201a48aa85e7162945be279871b287622742e28fd122de4552059c933126a1c0436a82fb021e0b5c06b84f3018e4c2c07c8b330f1e1e5406880cf20361e04394864101662a340ed822b032e40543178210816724cc49a809319f60a2c5228067235e02cc05d8b2b012e10f441d54f98b3e3e7a603d0ad180d53dea7594cca9eb0a2452254eb8ea20c243cd86e715c953267e890f686c70d8c4f094c906c6507ca4994eaa91b3e14a4654f38b2e1b1a95cc79f257153c63cf906911f153be1ca843aa9d72bdca75887906122cfaa76c17f290953ae12690ab05da0a0474e875110f22cfaa64c36313c20d8ca0f94c915c953a629b838d1f5d3ff61788ffca9cf0c143a8834aa9cb0e14a3154cd967e21e457b489f913e03f2a65c1db0455430e86184a8a993524c57b8879298e2cfa9cac0850461142e052802086c70d8c28593951fba27629cac0db05023c0496e8849297a277a285c363283e5324780884905021b6406f88450f9a47747bc92330a4613ac021850b2526132c7ee8aef272a2c6aa64cf011092206c78786b91f0a13ac1408f0110921b6406f88450f9a47747bc85230086142e275828120d243dc35492331036037c36c852d22a22bd40128b3905be142a913c2ff1e5d142e3a892e086c7142ca0f836313a6524c913528193aa2fe44de522789d6148c4ec845b13aa3c040348707094a46a442288491366277c80d881b101a41a414591b31fe20b2460c89e70daa425439486f305be19042e2818b22aa08c40e3803723d9463e2cf948e9e7f489c0e7485385b604b2285d41f0a160d8c22994c708b6524c4298f01109241a440688472006211480d88231ef2035c275852311f201a492091b31e7e1b5490c90950e023f843948a3905be0b24320818b29964a3a79fc0d715fa292c5988107275e04c416f809703165322429c0d715de452c58d44539e0221443c2884520363de429194c710a61b548c787010e522c4c3208453094a01a4521818b05163cfc90c8af49e7f0be484782310456025c0ed80b5012617da429cb3923522c6a285c36310a6142a53cc0691691214e22d8f011092) (q (ReplayFast.packedGroup 6 0xd8c33994ab0c3612846e04cc79d5e52ac75844a1848a033c068848d06c6186c33983f50eae366c090811b06763b8c97294f50dce06442508cc709ee4f948208ee706e64a349908215042205740ee944e89434b9437394f50322033c068848d09424f94a568ee7a5da3dac0b180209dc714e4246861b0ce60fd47718ead1dce13dc82083731f313b9e33983f5090a45ba771c61b0ce60fd4a558e389b3709141b186730eae186c1fa8d9b25ca0c14a62834505b652a2663c67307ea121458a85cf08aa3b9c6638ee2a98b09146cd83630ce61d5c9728305068a19cca7a875725ca0c1416b94ad90b64112a54c63b1b7d5296385851ea18313bc2e784552181366e6ce824506c619cc30d8d9aa4d300cc2c683690ffe1eac0b5516f88ba3a92740c6030c69366e1fa94ab1b35331e2c785e91593159c31a4363a952331ca4e8323025e0d8c74081511b8a2b24a548323025e0d8c7408cc729c205443a994d89ffb00ec0694cc7864604bc1b181510eaa154c2658555087a4824a54931b198e53148b78323025e0d8c3aa81511d023712663c323025e0d8c0a88755241252a456480031d0237143618b391626290c36a80d722412b26191812f06c6054456482db198e1d4c1a74cc7998e0c8c097836302a22b2416d9332998f0c8c097836302a22b2416d8c09198e52a42998b4315f2538c59a4c098eaa0d3a564d4a91d020c8c097836302a2031c1fa926909e618eca568c090ea60d2418282ff294a3ff43618ac90c4a0a047574ffd85023ac2604c0c7295249a4191812f06c6054474084f3295a4ccc29594df0d862b245d18ffd181152b61fa863b0a560b5ca56949d113a537c41a8753217e3bdc3128ac8a4d352a47408323025e0d8c0a8875524124c6c2aa843d069e0b5c93454a99d020c8c097836302a2034406784f51ff218fc9f693e50ea61d54a5491131c4609e406b90ab12722d0c03f8a4700421b543d98067224230fc58b85c5032a0f0464554a9864604bc1b181511ff21d543a994a9064604bc1b1815105b6536699994d8a9530c8c097836302a23fe43aa8753295251fc84794d8a9530c8c097836302a23fe43aa83f50c7652a2a81c62515a93a0674086caa94b52943838b52aa03132c2668270a9bf14ac2998cc72a02189456a8aaf020e537aa80ccc7242630245d182f11f0152965b68a9f0c4a484a9f4c62527d13a06191812f06c6054427a94a522264ccc74054ff81ae431aa7ec18d03913f1e2af8fc6a9f7027421154aba7123efaa52c323025e0d8c0a88ff90eaa1d4c74086b9211e2d0c54d8ae69d030c8c097836302a23fe43a9875529b1167635687150abe496a122c59d048a529474094aaa9ef013403953078ba23462740ce8102a204b2940c6c3260e2bd27c0c7011f013a060a8905325020fd416d863b0c363a04a5ac7531b813a06a6d86c316722a2c57a94b51d01536e30d8dbea9575294122859d2956054494094e1024e147400190530526536c8aec753060a4572a70c00307ea0b6c889833f293a18ec27c8ef70bde189451a8ef4a95709142ce94aaa9bf0bc4a6f54ab82a252ac829834f0ea6536aa6fcad529c22b22a6dd28129b32be443c8b42a957054494082db295553562af856f0d8d214e0c681cc848b167442994a5048a0d0c9b08e78848b5294191812f0166186c2ce92810a560fd41228a4f29a70d1c9b08eb125ca4ce617c9338848b52944298323025e02cc2ce928107ea0d0419d82450c364d8473942458eae18eca1993890eae091497294f5294f4e249d4c6e71d53062c071c26d04ea038c1244245a6c23a4474d94811cf6091412486e701c609d40cb818b27523aa42e88a44a6df065413a4a4f85b64d849b7485387ea4a042ce8323025e02cc30d94a5149e214c31d54a58b3a1b2a527d3611b7d16762ce8a4ea907035c941459d82a216740964db58a561024426871a998f1c1c3808bb08b3b4a0416d859d0c36529a2cec4f502a212a4a0483f52502167431f8c4f887a51822cec59d27121b22527c323025e02cc30d8c4f149e0fd49408cc71b6a39d2a40c29b15ed36d69f386350c0617fc6da810f20a60cdc16153f18dce1d2a99cc2df26720c149c987070e36224c7bc93aea7270a045a8526f8e0e2f6c9375339a6721424083871b294a2eb299cd33911261c6c383870117594ce67bc91169f034fc48bd4cc7989e0c8c09780b30c36123494083f5198e4e249f386351b6a1b2430085ff021e12a46b0c4c70a3d331e1fa8d611d5e11740798ee9198e12141e08fde9b6b4e249f392850c6a1b242ff84a909961d14a664c4f949e313c9408757149e0c8c09780b31b6a0cec30d83f5267250cc9c9828105122b9452286e7031609d413684cd01c63e04254539387ea4e4c30d8e38a8f31abca5c5393a7ce18d43869392a7cf165c2cc84aca7274e2436492850952132c3a653898ac215bc31a53398c764abc990caf7151a0b3c7244db5825a293e191812f0166186c94083f505b618ec73a928105b60b24191812f01661d5c1a0833f0a720fd431d861b1b6a3e147ef92eb06e61ae41ab86c902fa1c742bb86ab024a22647a4881b07223c3c9488faf01d2016c02781c5149d36d61fa848508ba36d2972c28115c94b0637392f70e994a06191812f0ce60d8c0a892090eaa3fe42aa843d20a64c6c36592699b8a) (ReplayFast.packedGroup 6 0x1d3438580e2a50318bc2cf820e9f9315747e452699122331a92fcb0715ee48de143946ca463158c2ba86c8953f189454f521d8ac615ac2f54ac98aba2b228bbc5750ae20d6c9f1516f8aca15b42f4515b8ac615ac2f45113a68a17a2862c6c3167142c62b2856d02be05742f481c69ea3139490e4f0588761a3c21a4ef18a66041c38383f69dcf09d413686e304913b7601f92369db3019c6404ead80d2320274dc55f0ace17aa748c61f0d093a2637b88811ef2406c8e991169cfb00ec4e44e7b8abe158438a4e3d8186092207dc4f3218a03ea70ec4f5095245b4a044dbb8c3e3a8a6cdc61f0126341a07dc4f301ae03ea663c3911f5d2eb67be851e956b180c0f4445382ba0584105440985b618ea201c40309f610221b1c36305e20bb45b94363975a0bcc5a842459e1e497c91941cf80ea013411841b5848a06d40e7845302a24cd40a883630c36331c1b1867307ea18ec16d8151156a446c940934322b92ad63618ab514860a240a892810ea6367a55acab502a20d8c30d8cc7a96a4a0255ac00302a20d8c33983f50c760b6c1a787532501114e0e793610369073e0da8245039e0fd406881510c7e1ae49f68ceb1ff21d4c1b1861b08a6331c6dd85d110a6504c55a4cc78f660fd4339863b0b320b6c6634ab5949648c452048538ce64c1a229c3f501a2054431f86b927da33ac27a93e5019e0d8c30d867300fe214c2298ab499d70efc8ad4ab587ea0d8c33980d1019e054431f84f527ca01fc429843d1d11214e31d82db10a5114e3788dba839f091406780d1091a0d8c30d80c7126a073c22982d7021e0bfc7738ab505fe13cc03f8ceb21ee45dc9724ceb88ba123408785390e1e147c1ed852b0f222014a6194331519114e12283630c36114c55a4c07832a09da55aca450ba2035c22e88f90d0a21dc3ca4453848a073c4998935019e12341b1861b018e0fd403f8ab50242046c2298e3925ca0c143738191289e14e499082110316022c1368f270a3d114e03f84f30ce64e241248453180e4b92229c07f08a62b94603c30520892ad612281cf06c6186c33983f51e0a01fc27980c705b60d1418292e508a62b920e7c4f3048a0d8c33980c70eae2cfc36a94cd039e2914a7a85d10df6532444541cf85ae01fc96941b5836a2ad40e74ba182a24cd255ac6cb02a2363253bc1511b89293e16d863b1ce5207e27290be8943000c1a241cf836a09141b1861b018e14ac40f81cf14ee1c1c3808ba1094209e41a1911b2176301a250c52b018e186c53b870717421bfc08d867307ea1b2ca7a93171d59073e12281b506c6186c3658e73048a0d8c0da881f0d96000c08d81210c3619cc29583f50c76293c3ab833b09421c3c97682c302c6030c102860303c218d42b1858f038e073c01a9396894319cc1fa861b018e2ad425086e7251a166c2c792b0956b0fd433981211d363a449c494a719d6520473d4a4f8006534a40fc24506c6186c40f8dbf0a5609140638363036a293c30d8a770e0e2e8440f867307ea18eca198ab4974313cc5d08a57217e42c49484a77a4261c6c53b889910364a4255ac67315692dae087870f05852ad63ab8dc4949f06d412283630c3619cc06383f5103e293ca5486730eae000c16d8345060a0bfc2508e3c949f000c527834e903f06d436544a1a7260a04383921316d506d612283630c3612840a884f51ff2207c8898339036a2ad46df80d1266653e410a885b29f23f1c30d8129021a07a49f48e1d15012ad603f881e836b05447fc833909ea444c33983f50c7652ac9f68599250a18d4301820b0f6606d4115481f82a20d8c30d8d9b1b7e366c24680d10a6a05447fc87530c7e10f455a881f06c6186c76c82fb29f2085473e4ed9891a14d40a88ff90ea618fc21e881f068939f6a7c8fc70a5639f47c082f1025204340f493e91501366e24680d10a6a05447fc87530c7e10f455a881f06c619cc1fa863b29563e849f68599198f18d4301820a903f0d8c30d867307ea0b2416b82db023e1c7431d889d103e331c2ce8dbe998f186c295851f07b610146cd8f8105e2024c5404ab5956a05447fc84f527ca18fc06780d106c6186c33983f5198e4fb46df88538b32388c31a837d0ae60efc1e088530041331e21e875306c6186c339852b07ea52ac66382df1f023b64180828115d53b661b18e898c363a8a73ecfc726b204a408681e927d22a4a663c15106892ad60a88ff90ea60d8c30d867307ea0b5c16d83350c7636fc33983f5023e13d49f2853501a212347e3859d26b2147c7be8cc728262ad26cdc0931525331e78a8f3e956b0fcc00c80871cf9128612280d1092a0d8c30d867307ea128455a807f0526331c6cd810f05f23a2477b863b1f424c4a744c6731ea252aca7c948f1dba37dc2c88ef10b9e17449344d9b8ce639e4a558d9b066e37026cdd4ab10b63b6476894811d11331e339812105b618ec6e04ab59b3609141b186730eae14e42508339067e0d0c06780d1091a0fd466382930dce52cc30d867307ea36fc373863b27124a3471182490ac615942cd81291122082c28e8ab504ed3b8e33792589b3709141b1867309420d0c30d83f529563622663c07f094309141b1861b0ce614ac1fa84a1198e4b946cd8ef70c760b6c7714d9b848a0fd41b186730c36128466392e50a56366c0908ee3a6720d1a6cdc24507ea))))) (q (q (q (ReplayFast.packedGroup 6 0x115c186818b104a207454181db045619043318b0307ba0e149074825861a062c136823b0e4a043c35c943109520344203481d812618940348457008e20746da8791160a0d7407b80c728111a9e06b84f316122bfc58686d50e02504458284f508ae01a489080fd14761e3c83487771ef2208c80d931725722234920872905be2b6c37b8b030c82062c35c8471046212a464d80a501a201d2157c82101ae0fd416c8a831f0219cc30f863b0d4e09e4144828114762b6c22e8093061a062c13682af104a52cc320866f0d022c0c4388f79267520963ac8d2a8d4f1a9c41082d907ea3e04339863b1506187c27992c30e1e11747518291296619bc3208b0307ba209487880c726f14b0e3ac91f88d4f208416c8a831f02187c16486a70e1e4b0c1408aff15b614ac2e784550dce0c443a686410cfa21cc40290030e3a1c8435c94310a0a46268c493eca5873e048b5c0d715fe45ac22a92c3160947e60498d2a9f0320848fc8f8116ee2c227c0c4f905b22a0c164942102424de4a6c827905120a0451d8b0d15b614ac31287010daa3f847c0889305be406c0c5872904da1904156822aa9b34de42798b0d0a5622529bcc6b91f0a50c28fcc8210d4e47e41408b09113e2b6a8fcc6a701ae13cc5848aff0eea115c03491f91605227e3a790ba8d4f208416c8a830592227c13c8289050228ec57f8b0d15b614ac31287010126115c0348721113a0c340c5878304da02d415686a6913f208416482d91506035c2798b0d15fe14ac312870100d2227c39052258daa405a8d5c64926f220ac41487a5115204c428491c2915f11b41c684f9115e519a807c4f30dee220c4458f451fa2126480780fc8dfb035c279809d28c604c425e879f103641a437b91ab22750ea640d880d0dfa48941d454d3850e532606b86d905ce531611c94b58fda0cb2a59c6e706361d32a56c069013a0e149058fdaa94f1b9c18d879a9d130a1c27986d505d63a2244bc61b1049208644b828728da208436594a7295a2ddc57c845d15ea1b0ca2a54ad850e51b429580d709e62bbc57a806906be1b0c981d3031fb53cd63a7879a9043225c143946d0a56035c24684f527ca52b49758f3516ee52cc57c8af30c3611741ee88250d7241047c2835d018e0ffc9e48777104152ce1438b7728da242457c8ec308ba0a44a204f35a94e225a45fd2eb09ea4f941c68663117e3cd444880a51ec6513c37194091f0a0dcc36454ad912e0a1ca3680d7295a4a9422e92c315dd52b644b94a70eea1d3c8e4843d050e51b4577828728da52a606b80691fb61e3c7bc882324822bcaa53c28728da515c57e543588e2198c34d52a5850e51b457c512788ba024c30f8404987f30fc89387948eeb1d3c32f847126361dd42a75079831650d225ac53307ba02742229463026212d440b879c998f22443738cc69d871b9c29a9079071a11b407488910a9e3d241f8851f0e6a10ca5bbc74f2139225e76180d70a66512444b943116ee0a241408a3b15da2c1456d81070e0e0fdc3ce911702620b7c04b809d03164a945814b7781ae13cc2998aed160a041c38383f70f3a220c3c881310dfa03f404e85c500c201a4581946715fd225ea2480d709ea4f9444b828115da2b6c08386e716ee2c2430d845d15da1c1c1408adb051228ec13c852b01ae4fa457f92eb294e1e743d0900310ee1c6c3788684a94f2bb4083891101ae445c09882df012e53729f4c4f300d2173c9f486b9208212a41ae80c7076643cc07b53e98e3650ec44e84bd10220ec25bbc74f2392427421e8471294d225e5bb93e916ee13d429580d715da2c24083845d25862bfc44b86b920823e141ae80c722761e3c3c88f79100a04c41ff8097013a0f6c7988b02912f1c1c083852b01ae13cc38d8897104a224c25b8b031ef22f6c09883db012e3cc2961d2c31fa64fbe1ae86b927d946261ae83fe904b14ac06b84f3013a209425e88970dee14248c48880904b02741ee852b28c6108c28493ef10493f4e27980690b9e03f47e986f496ef035c279874f2392427421e847116ee041ca53caff29ca2c0a5bbc0d716ee2dec03491f9813a0e148fc53e98c362c22854c4791dab179c34d4ec395060b7427983f50c4a4f8ca248ec321521b2ca188ecf27d23b52761ca8327c6189416e83f504f20a241408a3b15da2b6c12b88931ef24ebc16f80e30c762c2422e8ec2a1530fd416e8a830c4a4f8ca53863b1d8642a422e8b7ea153035c0838257112622747bc8fd1215204c2a53c2dd0e9e47247498ed10d160a44a40c6e706361d2aa24c0d715da452c58653e98e9e18ea9f1c2cf15d92e0e380870717054e5e36c827d0ded2fe62c785e88d4f025c11442578a562fe211cc287103641a43e791031e1e4f247ed825704b61a9c05f82390f8a210a9c9c6c30e3d3f9e29582d10c4a0ca47f393398fd6142483052e58a3604aa92fc74721921d32746d33925ca06d4148925f15ca4e4c0da8b0705ce035c9cb9433062a2a341688e8ca72f14ac16482d906523f9c54687eb0a1218948305393926206d45839321167d4ce692f81b5160e24c49908fd7167d4c8614380d709e614cc36a82eb0e021cac98b88a7115622043c78feb0dee3f6c07c86c300494c5e7bc901b28914c4e086851ea60f1ae47c2525f836a497a960c66125814b4e2b285770d91038e37386610316) (q (ReplayFast.packedGroup 6 0x1b2c19186c31b7e0a441438d9c9b7f14f43618dc50ec244c46df5309864614f49848dc4a7d30b8c85e5379850a0cb299dc0c70259459e22091669b7f14f4361918d1b6e37141fd875b1b7e1b9c188868924b14bbe275827d25dd4c267eb875aa607197c89052e185c60b9c56c4ee38dce0c447714b4785e62d1a8d5c35f235520ce293835f0b9e20ca37ec3dd0df94b0e1648128a50350cc53f526da3d22bca907c51b086546ae2728527093125fe4bf851ea313343465180ab1a8145d618687c89b6b02741ee8db4a2d71744a0f513d85b204aa898c75b0d1e4486373831124b143c62cc837a906713bc41950c786be3af2860c30d1c4d403e29582d126113a362959028836b06d41068e8c9fcf062c0e44f6985ce5192751c4f908da153a6dac13723c61bf2692c6e706363cd2419c49910663d147b288832279344e2e886f4978f3da437b497f8e1e3dac16188558c1a0fca410cf530a3d2076175917a897302741ee852b0a66041c1718707026a12d43ce84b9102d1bf622284228ccf115c1ee926c855f1b5442a420d841a208415786fd08ba199ca198291178d199e15786fd08ba0a1c410820d0e1e043c29a83f50dce0c4485d874d0c82199c337881d065e0b24161812903ca1534807481d8fde1f6643b93c68dfb0abc10686fd16ee20843ec828707ea0a44a19863b151e024c3128d128fb32ddc38783f50dce0c443a694330cce19bc4bf87d9103925fe143949d1b6a2a3a3ecc2c909f20a1c08780d70a6a12349f2851f07e600644bf87d88dfb083415788211a4a0a4437e845d28662f1e339828707ea3f9c31d8ea28dfb1bf4387810f0a6a0fd418a889725da430454fc8b10d661d3237ec2870e1e043c1fa82d9062a225c31d86fd0cde3cbc58b845728ca3a8c1738a9e8dfb11fc5e786fd293a1b2c5e34d258e1e0a1c087853507ea1b9c18890bb0e9a1d3c3208d2508ba4304164832f0fde21dc8ba4d25a1761d3c38786e706221d34087853507ea3494860c70f0586182433781e508fe2f3c807c3f31876147a692d0bb0e9e1c3c37383110e9a043c1fa82d90cde11fc5e786fd293a1b2c54780931a493f9e1fa91469b77097c26e46fd8a6a123427a863f0a3e048437e84a891431b2c6ce48978e9e1dde18a92e08dfb1b2c7e38e1d000e0fca32ec4f50951185627c838d08da0f42106c20d055e0a1c41080d70cba228427c86730eb2153c236843d050e2cc430a90c5112d185614384f90ce61d642a7846d16620f7421e942101ae185495780c727921e3c3c887771ef2208c402888d23d21bf491684bd09fe431ca1f86b90cea462232ec2af28ae0abc410820d0cba36ea7dbd46b065d36ee143810f218a51646dd8db51526076c575830d057a04ac105823b1ff93e061ac8fb69b6b20941688db49b77431414382c905b22a4c4128db58c4a51aa32ec4f927ca0a1c06b9421021e0a6430a92af018e4f2483487ed104a2a4c32e94d315d519765a189470cba076c1869281291d2096168832e8c2b13e4246828701ae043c29a82c905b204846da8f8528123f1c1b9925b0d92147c357832f050e035c1fa87ed103641a437a8fdb0b8a0184a3383f301160b1c16f86148fb3123408785351f0a50247e38fc906e615ec92d86af0a3e0b1c0f283f2841b0abc4108dbb0fb20a441439457104a083436590c5178e516422b8adc841b043c1fa812b01a20834a2b945915d51f6641082af1b761f6406b84f30a56515c8628b3916360d7c03493028fb3035c08783f50256031c06893c90f1e512c41287d9041b1ae49f68f9306fa076c2cc820c8fb3035c087812b018e4f243c890030f1e512c2958825061a076c3ec8e26904b20941688a929d870b44a574dbb855e0b244124db5850e1ae4254897f818e1a9c9e44825850e035c9128b1b00d23f6c353d0690fda0cba30acfe715250abe4128821055e1a9c30a8b7707ea2c24365943108ba25fc14888bf178f3674752854d1d6125fe087870f0a6a1b9c18890bb0e9a0b0c30481290a9a314c28f8f6b2945209641082af0d4e18545bb83f5103a2c241488825117f0a0456d482588ba2ddc1fa9433150618ec6dd481d821e1c3c29a848d0a3e0d6c97593bb09f21b9c1888ec30e9a3dac161860907e520563be80b88c2b1854353867309f2035c3ac854f087a11b45818b0d013a46aa30ac6a7055e208440a827905120a0440e810f05322c1458692ad0c292076975810f147624544888b0915b64abc067830d080d2056353881d160a035c2998527090e13e42799431161211e458686d5201e1bdc1c18814903b1a9c157882101ae207495780c7227641a458692b915b5207627c93e5021e207435c89110cba2c2240ec82501ae4abc063913b0f1e208c7bc94ff097a1b548f4897f103a2f2a412c43d23921d6427c93e5021e209435c89110cb9209621e91c90eb24abc063844529fe1b544bf881d917e2f1a353c82101ae13cc353870f103a20941408aff15b6173c22a86e706221d3430d86410cfa21ec43a8fd11022206c03480f721820ecc063943106ba5022412d16b103b1a9c1578821021e13cc09580c715fe2c2422b80690eea44c458146a781ae13cc3538aff161a14ac30d85cf08aa1b54380943b286213d49f446a7855e208406b84f30d4e09e41448281147624544888b0915fe2c3456d86d50e02) (ReplayFast.packedGroup 6 0xb6c390861d151551f630182b0a8d745ec7fd83e0a8b304bc0598b22a287146c8a18f48a897146c094540f8ae618daa02ccfb03ee38229b6c0d71e4204c2990c2cf0e414c7e1b68414a6130b7c16483449f8701647e150718a4a41c297acbdb07b6105a977c52528f94a2e272928a90671b0c419524ba496105296cc2e701be42da936c52924bf1b0c814524f8ac60082926c4cb0951477e1bb84aca3531c3c940518f8c36540a89dc4770aa1439e083924ea0c30b44195500985a2439a0b6c58d02d901061bc80409fcb41843f54f3587fe4fbc38d47a386ea01067948769008104ce3d181329e1b10fc9264dada05e52ca6d5c18b0dce0c6c13a4929908a512c78d40259b5a009440e88ab207e207c4989320903f13ac8ab4025804a36b21f0c529103d00961f08025064636c46d589291b6f1b0c744492992524c826d8c91d264136b61f0802506462c9c6d6875b167e36c42759157109241a414380d71fb644ec03480c70f1a2c6a6d6c3e1004a2c9c1918ff31b562c6c36590c51b621d6423b8db7089636b45984db18d9643146e24dafa26e46ea6d6c6631b5136ae31f8ff908ee1d626d3c83507b64b62611c4cf0a3d247e1b6878d234e49a2447c529205121a64348bd30baa29ca434c5d10b9e299a307c31525d915f61438fe487c3183c43483e1246e2bdc56c84eb22ae4bbc42282c91ef23c34080812887c348dc1f086cb0c1e21a43738af715ea13ac29291570d86211c7a29003093a031c2be91a91b5515f637f851d25e90f8691b860f10d20f8457b888f12122434012891f0dce1c9c191831b24be198428c870b1b5a15f48258c2315dd223e1918761063636c21f0c60f10d22bdc2759157109621dc4249069108a208c484890d004a247c373832305be46a437f85190e160f847f886b920962bbc4478c2398462bcc90f846b0cb64142611c44723bd223e484890d15ee1d8457c874b0b9e117c320866f205e2bcc1bb8385111d21a6307802510d2369c8c7926d0d96308c36194d715ea4c248044c239fe637146d78c230e9e1cf46d48f350a662be45778af315b2173c27783850db209f406f936ca4db3fcc31f843d08d249b479ac107059a3cd46b48ae0a4db2bbc579926d15b1463e5788adf1e6b09f48044dab863636ba6d4c469281e1b3a6d3c0250c1e21a418d8d809ad30274a02491fa46e2bc2434c2df05c64b8457886e71fe63cd45778af910d218fc3658af508c61b0c6db4869887a11a4a54457d8ce61b2c36484950afa18b41bb859f0b2236ac6d38d691b5217d401985a30c9e0dac3fc8868923311a42a8460f8c1e0c546c0460f8e1e009419182df05ce246448f86b91fae2b7ca6b89051202508c26586e10dca41041bb80ed205e15ec3078760923f24641738323123e2b94275915728462124368881b189f0a1c37b491fa31e2466173870f0a72009462786b912322b7ca2c94d692330b7c627870f0d721b9c91d9259113e1b0c012891f263e3fcc48c866f28d62ca422491dea8d71c3c29c9459891a18fc9f6840b021e147a98fc6b9127624e498f949c9233246448d8b13263f40bc961c37727d9247e37392590cde1c3c35c923b113e1b0c48f8921163e40bc31f93ed1f6f0dcc23f4c4f850e043c9618c4f021e13bc09280c70d4e43da627c2e7004a313c98f8ade989f0a1c16f889f0e1e313c7f98b171c4e2a14168861d1f6d313e16f889f0e1e00945918b0f09f2389c2a891470c76313a8fed1fd109149a69759269289d183e31383eb03ce183aa25c4ff0a8550ee36593e98a32496c1bb93e8a8430b74a08c631082d4fa62cb8412a6531494960c4eb26514a0633094b2a4c7498c3f4526d813a13bc36c82e701be140409b51df81ae52b23ddd0e71119037625991de804b0374012852b1de21eec08382e3036a21f414393e88f772bdc57e82a589d61b54175909481bb14ac0da84eb0a8621144238f790fa6400c06e852b1de206d4275854310a21fcc4249069004a0a941f0828706590f86164832305be4b8419286e724be1474a4b8126854b14ac0da84eb0a8621443f982a5050e0ca2152c0251de206d49778ad90dce14ac2758543109241a4423900305be46a437f87210c362be414390f7018e4b0206ec10705c60b3438393ff200248cc8148257054a0a9c1ef83e101ba1aec11b87bb03ad46a6191926c804b14ac01281b509d6150c422884720362014801881d021e116c92a8a9305b2049c06391a8a4ab18940499255201d46a614380d7266d009601282c9266500962958ef1036a13ac2a18847100a1c3c29c8025091a4bbc8c7845b021e147c1ed9131a9864a02778c53d036936fe29587210a0a0ffa1d4c5cf09de206c1d484bd212500960128dbf0a5606d42758543108a3de48984dbf8a4e139401281b50a86211c8d48ef11b7e2bba936c2df24bd009601281b4a31f0c8c7eb483388aa20ca6dfc1b50a4613ac2a188451ef200946df9131a0722bd26dfc1b5004a1b2c29184eb0a862124834881b108a208c7bc8847064614f4361918d1de237141ae8761050e035c7ed86f70dea018425e85c507a610f4237926c804b1b2c29184eb0a86212483488451ef20c8c2998dbf22620a449848d9d29ae24a436c82e701b61aa4012918ea61309f457151318a4613ac2a188452036207436583230a7a4c247eb90c49b7f))) (q (ReplayFast.packedGroup 6 0x1b6414094ed04b11bb6a1985f685ef031c9574091851238b2038c0d70122041c3768071064613ac29e812f22ae41c4422884905be0bb47bc9069026223e404b82f7016629cc9008b6085ef024408380d709d6455c4228f79026221248348525108e400c4258877100a41c417682df0dda01c429e846505ed1f7637394b685ef025c47c82f726ce186c16493c70c82525426b843b07b6146c20280ab28ed0bde56f9201147d024603886ed0a7a0244191812f12c9024606b84eb22ae212483488f91036211c8018525083a1c9c19184650ff6025c0488f0f0fba186c023871b0e3a299456782f68fbb2d2c5298403860a4802048c46501ae13ac8ab884920d223e440d88472006201442287cd1ef2149436186bb0d8202447ee86d922060a0435485c723ba01940558af10c36100c1a88ab68123025c1918af10122445c16f8a3924022b62048c5070d821b0c23285250c36101404894030fb91fee06b84eb22ae211c8018805108a3de429287270a6604dc0988503020a040c52a89668fbb141c30d892507fe1f743fd836894ab2124834881b108a1f342758fdd0db2440c14086a9106e171c8ee806300ca0d4c955496786460bdc3f087db15e2249628485070c36449c96446ed80e20c8c275853d025e1bb4083892501662fa4227809d01ae4412492c4eb08ca15144228f79109241a44238525200648cc08380d711f24ebc09882df012e027438389250e36186c58e49258d721b0c58e825716522b844928a41124e2a241458dab285e133406884a88ddb0c8c29e812f0dda25960598b928ddb13ac2328545109241a4292881b108e400c42288231ef21c9c19186ed013a2bca376c0d702621424376871b0c362e3c8f5922d097a2962376c0d70262040c08281370d761b0457991eb245a0d4c1c483870c8a1bb23f1c0692335179625f84268553521c07b40718bca0aa4038866f12d613ac232854501ae212483488f9147201fc3f18aef1fba2b623f1c30929661c2c9d4407181ae13ac2328545109241a4406881b108e400c42288231ef21c9c19185250fc601c45c280690b9e467407b83b11732031c25e91b30de501c627584650a8a212483480d711f20c8c39388451ef2208c4239003103614943f18a5512ce2594184884b10ee29a47878b4d03160a2c6d58b89012e08c432093c1155250bc038816f03892e26787852501ae04c409b85091fe21c6c17b861d159f1f843ed82d294d31ae4361904b17311f8e06b809d23d648b4098813706a612f41c483870c8a1424082810314b21aec36086ed920e184e42b876d0fc6019435482f685530c2427585e508ca15144249069108a3de4299810701ae4ebc098809705520fa4337843b09ae0e0c3a6874b0a3a0d0409580c701ee02ac67e8c13053620dc67c90f70dda216c68544b78c6608542d08418855313ac2328545108a3de408380d7026202749198ae10dce13ac2328545108a3de408380d70262027404b884920d223e418487d30a7a1c1c25b84830c2601fc0c58191216209b41188229046619b40e882a91ede0b248dd8075001a450c095461380f2421c53444b78a4a13ac23285450e0e1b9c4228f79020e035c098809d012e212483488f90612212c43b881b0fa6290403f818b032209b4118822902c608cc32081d105520b2425b85c522aa018403880f7018e249c7c344b79ef2041c06b8131013202741fa867d0c26186438c86f3096e2f6c1aa8923096e1b5c3698acf17b5296685986f28bcb179421e844f08c229645ce8b89174719bc4b54a5989d6041c52c83e90cde10dc04b80d716a7462c8ab4a5989d6520c8ab45e589d6151442490690bca296406b84eb061219bc4b58b891fba01a45a980f70dce52cc063874b0a3a0d040954a5989d615144228f7924661794424906915ce19bc184810701ae23e409880970462062c523496b87d2119c92b45e589d615144249069108a208c7bc8ba30dce0c14a99896d12d62e7406b88f923d649049168a5907062e24320828b0e9a1c3438585e523ea4144373818b04623c5ca9ad363045554ce27585452907041c4228f7901ae04c404e8b2c9747212440d88451ef2520c5a991511fba0a045d192771711520e083923329062d923f3c3010fcd54c603480b8aa5f0fa42358416a43f14dc32d908a9043487c410508b8af63d4c845552d8dce0c143a5552b87ba48d604e9234a5971b9c18292caa323025c8c8552990464b964229144a41b4b3c26b865f24194b3e1f4846b259d47f69728414a087111c8fe9042a807173ca01526ba4d61272a93c39309b9474608b91d1004140461869010a5730a0494992b8aa4b062c0e2516f8faa0a9a0e5d16f0395548e08793baaa430a2451d523f8dce48faa3dd34d21ee13fca3d551f90821ed252ec2e314b945b6253916d095129c60da8a709e6f0c3479b551d8f66085292ed25d0fe1443636a910caa370b8c1758afcaa3300ec0ba551782c6057c13b5515836a2c82a06c2eb2819544e6e68682aa230b8c1758b8caa1f0a446cf550d8d721972a85c3251afd5426a278f84aa0f4fe46d0550582c6058415e5503807653e2a72cf651095538e1c2843f075553861c183d0a9bf16642cb9040905720ac3d28130a9bb2fe42c794a2a9b3166431b54af8e0e2bb2a56c1b5160152a61769070a947159c31b54978592) (q (ReplayFast.packedGroup 6 0x221c23a836d09ee5382309c2f70daa1c042759157108a406c394864101ae212483488f91ef214cc03886730a7a0c8c09780b302e61d2416b82f92a0a24bc521828b031645d413680970c264a3a3a4c0d7229623cc56c80d722961b5429e8323025e19cc05984eb0a6614948ab8701212a05cc422884710920b7c7bc901b20062034834872911f219043a4890d121228e4145818b046208ac04b808510061e3457784610ede4a3c1648fe09007033c06888911dcd1fe61f488f08e93035c8a58af482e713ac8ab88491036211c7a288450d861bcc37b828902e5171e246853707d211ac32d88208b4f14dc86642f78b4e0bdc06b85c685ef169c29e8323025e01c433980b3164e169c27591571092203483482f705920b5c09083410e921e3457e8b1b0e0e1184a588ff08e931b2c8628e7885ef169c038874905ee1fe23fdc66322e91d262759157108a3de43a487f981ae13ac8ab884920d223e443080f68e93031c06b8afd0e92041c598924502611f761f4941c8fb314dc1f4846b0cb63cac316862721151d2604e928e8b4f169c038875109d61984184879b244e1d2426586e10dfe1f643ee8347059204847f890c329351f7613c911b25de031c86147d980e21d4418486610e9214643cd84d70b4e035c275810722ae41c442282ed1ef204c404b809d08762b823dac07f2801169ea6380718b4e01c43da948916851ed606b853d0b4e01c427591570eae21248348b4310f223e457c82d70fce291a3c4c3e908ce4c7a2f2c46100d2453a2e5c56900c23dba2d3c0710a7a1d5c2d3852508ca035c95384eb22ae211480d85c720f621e48bd8a3715b20b7c03f82d7068d171e27591571092206c57591511fba0a0459c94bd1635169e29280710a7a1d5c23280d7254e13ac8ab884920d2203440d88472006211480d85a70e0221e48bd929505be1ae436185c70f12172c16b85e50fce28f22f2c2d70d7213ac7c280c723024bba2e5ca3915de3e1409087e68b8f290ca4b87e68b4f149423280d7254e14f43ab8a4b0b4e1ed4292846501ae4a9c52584eb22ae211c801853d0eae2bf42f28b2726ce0b243f345a78a4a119406b92a714960a2c27591571092203440d90c50d962ce43f191611dda316c7588b1b01e633241e58ef50b8e172c37785a715fa1ed616b87e68b4f14942759157108e3d1424c884529321c1c5938ff10592169a3c4c0690fc6486c07b476f8d72412c57790d32961179606b8f03109241a447c880d103621141808f7908ca13ac57e8a4b020e04c404b809d031608c459886411e722c6c3f194b1018e1792376c78d2096031c9bb464589d6425a309c0c7226e4d4c06180f70042018401d81c48bcb3c0c4258877109241a423284eb21ee1bc434145a79ef20fd406b8533090e14848b08499106e032ca438367013a026c2d3450b8142142a2d3c7f910050e7609583898a3610621a9c5e512c905ce29284eb090e42fc8c688370062160c2d3839d0bae0d9c066c7f910bd01c6191853d06a65164066835309d6455c424881b00e20b5c17f92ed021e05cc1c486130c8204ac65e925887133c3c56f417382e6123417f810f05ae3dac38782c30a72147c30683f306b613ac8ab88491036203423287e325da4eec373923f047a19043328613161e49a41b98fde82e713ac8ab884910363c3c0b98ae302e61c3c91f86410c262c7a0b9c4eb22ae212440d880d08ca1f8c787906901ae23e44238f450a4a0c8c85f918d018e0d740b98adf008e1bb20b9c46509d61c3c17f91571092206c1c4884b10ee21144118f79021e0b5c16192ed27760c8c373923f047a08ec3208965278217dc0f08613147e06440b9461389d6122e8ab87d9109505ce4908b0f163a00843328173293d0e2613c83430dee1b443a340cd86a60c8c29e945906a613ac8ab884b10ee211c402852500e20b5c17f92ed04661c3c08785390a7a11940668389091a147c1ed848b22622b7a245c48d05fe043c16b8f6b0e1e0b0c29c851f0c1a0fcc91f93fd0fb90e26361870f0646535c58f923f0c82386437640cd8d86035c2759157109241a440d88450f9a3de42998fdd0db20a0488186a904b24bbc42185c700c601943d887b50f1203342458103106e04c404e876e86a713ac8ab8849103621144118f7900e2043c387853914a6259c1a98f0f07122db4246851f07d22d9422791eb097a51fc37b438981ae13ac8ab88491036211c801884510463de4292870f021e14e42328613091a147c1f48645013a48b48f58131097a0e22322c81b1e1e2b82309cf0f15c50e262848a5886a701c44b38a530d720d4c5738b351fba412c58b43538d821aec35c84eb22ae212483480d711f2206c42288230f9a3de416b82ff25da08cc387810f053214e4393832308ca1fec246904b0a3e0fa452a809d245a47ac9208389070e191409b813106a6245c08281030c2529565888fdd15c11feea6b911b0ff6290a4b3c4eb22ae211c7a2852500e2043c16b896694a713ac8ab80d7108a208c7bc8071021e0b5c38782ff217648fc1a1864112ca294c5348a550cde2fd252ac4eb22ae212c43b846527822952534d2ed047a1c3c91f86e7021e0b0c9dd8539091a3dac28f835b043609d426680e9289e430a52ac3230dd9294e2759157108e3d142928967a55a42fa4b2c44f2459249604e922e8ff7) (ReplayFast.packedGroup 6 0x14f40a9817306760d0c3a88be322e621147bc92330262025c04e8bf905512f8e232846117c52fe61a0833b09da45cc424906917f219bc90094b30a3a51dc034806714d92fe61f484ed16ba01a433780f70876031c26b918302550aa629e848317b23a7c5b380690dce326c03c819103160aa403a82310b622fe48ec4bf582e62bea52dc66f0ef3488c3a547638ea248322fcc69f08221a621f3c36d25d61e3427b91a7018e033c7c0916901ed0aa618092b122aa064401b80748133121c29284ed01ae212c43b88510f0a2124834884707ea14cc07b82a90192032c04c809b0ec61d943bc94770176040404a8817278217e41f3486589fe3f823c4c4ed1e0615142278c0086f3041c80d8f790e124f6a19ec173153e2bea138c52504e22114621427182e609c454f83792322477c7bc833d198a3ce219ec1730a4a04bc29e8153064630148ab884720060cf416482db0bee1e2495a8c0f0e0e2fd23c4cbb31e562eba19ec53d180a3de490891dd0eae04bc0a980d70bca0c048c0427182e62a7c1bc919123be1e241388845224e3c0c5f1427182e62a7c1bc919123be1e248ee848d0a7a04bc0a98f7914b60cf4090811d0666169c73d925b0952132426584cd04e21ad438a8865198b025c8f58afa94b705cc54f83792322477c3c48f79242213a48ee853d0eae04bc0a98a5b01ae4ebc2f282df2301296e7bc9211175e478c3f380790bde331452d5191813a113c8b988451ef2486c5d9922b175d0de654f8173245a0fa423583790a4a14f46028543108a3de48c88afa86f348b454f81730f120de47bc8845224e2f949d18b8a86f348b43c4846b025e14f40a98a9f02e648442308379068239a2908cbe524322e2a1bcc173153e48b43c4846b07d245cc424906906f24844063922f232346448f5522fa3c6035c27680f6a42311ac9f484a9099248421bcc48d07d211ac2d3810d082a105c1bc86270c6207a44e48ce91562486456b51dda3ba041c9178f79108a449c5ae906517c948be919921916e948b654f817323be113c8b988451ef22bec90dc09d23d7041c06b8130a3c701a45c551df973e4e8c60151dd96aa2e145d9519b813a2cba882c09d089e44142a284ff09f612bc09a91e329f54596259882aa2c313fc8a2482b813a20ac21251518cde42fa1a9c09d089e44148a282df108a1d347bc88230c820d4a8a7d1cd15b5450e8e692e4a27b18c420c5131826a04dc28484baa24f11847105105889e45145c98844a1a718c423a8416a19b18c40ed82d9042142fe18a92588e5f3de480d872d0e5e14249eb50b385d61fa43f8887f203640fc9a484baa16308447d0820a91b30bec46c4cc58ba6331284bc01f001a034a836c0c31ff941ae8368f029fbf41ac07b4b9989462e627a5d35723be05f2795c61d1e2f1c043904e9f88ca3002716c06914d9386601b93569a271cbc25e93dc9a1740fc8ab4cf9a34e513a65ec78f01f92e261f494ee953f2e240b9853d025e054c2928c43109621dc16b82ff25da1c3c0879433152e2a445a0846527821904a598a9e84ff019c13f4c5b88ca3d2a54bc751152d308e0b98b0a982701a45894bf58c3a1c825cec4ed25dd2e265c48b9d025e14f40a981732736212483480d705ae043c276853d0eae1f9c5fa8a48973b05cc5ce4bf580ce51da5cecb45170a2ba25ccd199083109fe13f80fc8553035c4249069108a3de41544b89825e14f40a9817317320b5c17c9505021e2e245978b9d17b7113c8b94b9d908a208c7bc810f05ae0be4a828b8912862cbc06b844f013a490491691e9163219041c18bdb14920a2c5ce4bdb89da035c4249069108a3de403382a8973b11d439285e7254247d480a4b99825e14f40a982d7021e05cc17d950517122d145748b2f0e0202748c94b9390463de404e8137026a12fc8b24b8f81ae04da5c4c66316da146423586cf0cb60d647a9862d0826164c34d4b858a4a13b40214b6d8a6e0fa42358c230d9d2d960638f8496c31b9c18d95171b5929962908b1e9253299406b84eb0daa4c5c4944b4b9d3e0e9475545e18bc22d2a5a6c4cd04ed2d2e2ed857a959f19049e04ab787da0232539c633082e10641b784828df3123c37c4a6983e6386a52cc2851a252956368891e8d9b158c2ba86cc94a714947f04a4189221b3251ec3e9086d259e232854492cb043c89e48f181ae4f22443c7070a4a455c430cf410e411dbe29084988e930fa4611843a8c271c1c30e9320880f0c9472742f785960caa0b9c12f0a7a01c40a940b3832e08aa038c2f700e2184c06b914b0a7a0c8c097867301662bc429e8323025e19cc05980d70a66101c36a8173163d101e27587492926031c203828925dd101ea4980d105ae043c4908407147d1d264798ade8c27035c17b88f30daa14f4191812f00e219cc05984eb0e92043c16b86130ede455c3809095108a212416f8f791046406c83495050e5223e4320888715c228dc227924123d62b741c18860910f11ac2e383590d9d218623a836d09ee210e2f383ce8edf035c47986d50ce614cc0b98ae28c2701c417b874901ae13ac8ab884920d223e4309876f2925101e14582f92a0a062c203823b04d91dbe8ab884920d221144118f7905ae043c06b80c7019e034497780f704f20184034876f10434f9427b891a8edf0be4a8285c7080e290451e844f013a)))) (q (q (ReplayFast.packedGroup 6 0x1372a50c2eb294154de1758379059a4442a9ac3850896109aa61c3dd2985474e8e992d0a6e709f4795532d89ca1b0c36a932ca1db43b407a4779a6e61de2a99c4f508da504c1a1854eaa6311a420a51b3889646823ccc06908960e143cc80f481e346cc06380f501ee1bc4078552b8c223c5aa8bc4452a55181e30383f2a96b41a4a5a550b820e41c2a83c151199d53ee16b84aaa9db512c20c54e182c6057c13654d9822a1c3c18b82c29a970bac06b8db498d731ac1d28d4aa97b05cc0da54b18b1e18d23a4c5370e91528e18f80a70e9a146428e843b09b205227ffc5290d863ffaa50c70105a24b22a4fc18b20f21984a9a510fa21e150a7e2cf7d0c063f140f4549d8902412c24150e388a2438aa4cc2cd05a22ac2a4bc2cd13a952560b18161058d4fd62488248a70304240b4530b8a4e139430d86c326164e0406393f4a9270f844ef54899616521e5809483836a275aa3bc73d045922ce47b80251165516639a822aa81b4fdc4a1540399ae02ac63754018a56530a9e6d3cd12e13e0e7c18094a7fb174c58c53fb8106042405453e9a7d235926e4c1f71b914fe62ae94a2a7d335c40f78cd6a7bb53548cc53dba8622c2a1ccc3bb00a60e629ebc2cd15f54f2636189dea77752745a053a98a721cd4a5053959e9a10ac1f94f2180ce139c79093aea4eb00cc93a51af8042045c8d7478986be1e2232ac65524ad4e1e2288924830f009c0c387a71df14dde32484510e024f1c43890759046406c83a84bd0e514d76685889c8aaf1d542ab52ff8eaa4bfa9a8c30702960d123ebc709020e0bc43eb532f814e0fca70cc18b256238640e651a389d6468a993d25d065546568ca857a947b11a451e5321829a404a98fc14d0aa54c6e18e9300a4b31494276925d24b1474e6738844a16705cc012487d8fd242cc43e901b0962474a980c0e71fe948d618c9234a5cb036c14080f8a0bb09ec82e52c98daa0a1c80652c58182034a955d2c50e994a8e14390b8a5370bac3979110a52718b42bd504389d20e148214e1d9e523872947c3512545365ea8393f92a16365a6bbc2fb03d133960b58da105360a8c6ba416b85360a846bb4049809205aa670c00f000e01ca470cce511c207fc0fa8ce0879b0f3403c527781ce4394938c51d0291496613d8f2aa49f09ec99352458b2617b284cc4f12131490616d84aaa47f1d5498d523b860e4d4291ac0e7014e48be0848148a45b068c700522b99720e9475f5153800e454a911c70f0ead48465248a47149620bc5214fcd95923f328acc2fb22b1454e04290b0816f454c05b4fed9fda19728f2c317022a479479784db270d483636a9300a3d713ac2e7853f1fd21bca68cc15d249e3e7a429c8531a32175458b51e39cde1bc473c51df9cde19e47344139820e037c1768138a3bb0fa42359410a3031ea40b54deb9bd646024bfc70f0a7225fa8ecc4b3097e0ec28ead39503d103c627884bf01e20ec23d1c4f70f45467630581e8a32314ec08486f8a17b355c80e94069aaf13ac2a24ce79046406c85e42bf85d61c0439682bf222d313e2798c4e999f1d4c7fc402f806e05ea014c02f0052333c0188ce6805300a40168d56a30704240a24deba306341c0fc8deaa30707ec0fe8cfca303377c67181ff1bd545a67ec9270a2cb0c8c1438f06a2c31b7c12d515985aa0d12898c8231ef248d2520c48d1481446e2309530a20b42ac14850e58dce1d3285ec427084a12f48ea509b8b1e17b25fbc14d24111cc6422901b280e212436a80db05d208e2214c44f124a21148b08bf6826b04dc09a84bf0982141c284842921361cc2842c1510aa53fd60a68f089fc308144e44f8185d242d4a054f2b85c242f274fd0e925e139ee3a98348998b1b0c7f84c01818e03cc8d94bf985d6406c7bc9130924b208c7bc892497ef45142a284fb22c92f8e2278b93108a44125edc05526b9184e292861297af43949d74b53a2360a424f4d40d13d110c628d84308edf13843b74a978dc648ea310c4eb0c4129ce271932e833b057c0ce4a5b85024a4a458cf7711611a0e228868291bb0d6446e499f89e64a6a4cec4e32339266e2928ff493330a0493b4501889614021f1c3e32109202e22592408f13138c405476389ce456219ec52b27f50aa6a6c8414813313b406b833d020e0aa404c8f39012e2d4a04cc33d04e205cc04c87630f122f6c2278e9e8f1305cc138833d01321d8c7bc8845055213b4097853d02a611d42928541089e267c4cd8309152e19843cd870d0d3a18b48524763820e13b406b853d025e48cc9d7813118020b7c04e8bd7133e266c74f8b670a4a1b9c2a087470e96212c28c870b0e1a190433688770af64f045398ac281330aa419e810709da035c138812f0a7a054c0b9833b0ea20d043c48845108e21244258f79200641a443b92330262025c04e8bd7133e266c4cc899d1d3e2d9c29287070c262b0c3b1864114b603dc063878d01322fda52dc06100ce29d454e86828ec752cc11885190e161c340cb84b70af50aa619e8271025e14f40a9817317f20aa43b18be314b62f6e7bc884522e5296e1f4810701ae4ebc09882df012e296a154c10709da035c5ed9233275e04c460082df012e02745ec85e504f20aa25edcf79108a2f6c8938bd897b73de44228bda9803041c9198131013a529c5b34bf9867a041c06b8271025e) (q (ReplayFast.packedGroup 6 0x14f40a98921122a3c44143892705ee13ac2278545108e214480187f311662334291895c916744f441288b292bb497cabd88ce9243248417b48d585ee2354490c843126923f636c835726e61fb440d939725161ae447b89a091ab3c4448a892711aa241247bc4f7208123569b987f1207e113c6ab488f8d864462421c357001a0d6400a84f9108611e4abe468380c2476a310c70905ca19244a0433191a206d44c842f7928615d42b18331122a0bdc3b086830d8e456c31088df27d62682310c927122a0bdc1988683111e113431085250a82211c801940d2051223e4c489ad1352268c22392d10d86223c42346839276249c34189ab131611347108707059a14944239003067a1c8485e89948d070a1c49a864512350cc629a8299091e23dc1988427821245da198c8f705ee2454493833111a626b44d7940711563fac873433191ee24544938331131626c446a8385089255dc32488a910520274213433191ee245449383311196235ca038649115221dc3414331922a23dc4938331131e501c4558feb243123de48d82f7122a456c006801500ea23dc0a69207063e01a463d8c7505c22b9c2e7895c91ef003400a807522b6249c2ba856324e21b1c19888d511a6233c03485cf0d86330a198d0390f421e0422580691fdd0bde48a89270036005417b891b11ee0cc405485750ac649c436393e1001a005403a83571242235447e844b00d2035c04e847718d6480a490c00d002a01d43a79237119e01a43618cc886631d3c19848f7924e0a642b8857524e21c548c889211e1a0b3447b4f0d932a12e446a492186ae0d6c49048f78afa235c47b88ce924311dc20a48fd870a265446a843f1e8d23de1728ffe85ef246c49a82f7124e0fd448a847d09d24b8c42288231e1a1904424880d108e400c2918707059a1c84308869b0b8a01a487d48eb81ce48ba17bc921124e245449a844709d20a6489e88fd0a8a0bdc424885111ee20343f9937321d623ac519949f86361b9ca4f42f785960a642b8801b227a07a4493844709d2151442887f305ee249c330801b002a08bcabf80a885ef0b7c17b557f8cc20c7c11791910dfe111c2748545108e400c4228823012e4bcc27d8721217b18449ef48fd853244f43ad88fd05960b7472748fd91ee42f447e557d80e60f42abdc4f727c955e63618976a8c750249ac93eca7ab09e46d55277863a49da938c4f527c9446638f900322311a0e2e78682a27b0d5c1ad913c90870d5c1ac84f908f2210a198c331263d3d1e08380d728c5368618e8fd501ce49c26c9c4e11e8d05ae6d0816b1b252b1e0168ac691c34f544705569aad2376225ac0d7096955de17287090c921cb293fc10724fd104e1ab835b082555d638795738a6a55c608786f8aadf4a2c3618883111f400c447556d8a76045437c402f838200baab5c5150a1e137287dc4e921f555a667f81ef1c1902de05b854097630b8c5d8516981ae45a2314c62f0c51559e7cb9046981306f4a7c480985b63022211c38506be0f74a7188090845407638491ad203a218aab2d157096245e2ab1c4ed27095316226864923a552d606d94b4a8e351c4340423984721fb2a5ac06909e209eca5a80fca1bf0ba468990dea60b0a0406d86d905d2511ca62516181ae473413d91609e3b3c747948072a3870e142248649260a470a921c0a72485222603485cf08c6424c444888b1eca3f448ec5561829a26f20d0c1a11c6d4746a9191d091df06d4477555f818e23c2aaec0e71b554ae606b92b8a2c31e3c84c47d181be1f448b0502d86be40b2aadc2e9239a09ec86f511186f2444209ac4510269344e80d88230c921144689413585d604d2aacc4430c361c0478b8649245341d444941358c9248a404e8134a507029ca0c46c5950a1b1427c8ff3150e19cc31d8551087a186ca3050b5850e2a424a0d0b50e591b169048a8e8d7b1b1435e89408a07019c64945018a02130c2819282aaaf140c261507789e241daaaac3851a954fc618e93f0a4170274225838501ae482c84c55538896480a9abc76926ad45a6278806924053e6e7cd9168aaa338d46ed81a11bf9552e4099098aa93145c094534d820e4d329d8c4ed04ff036c13f4ac595aa171c562526382960c1c83f4fb58ad217b2134c26704d25522492d263064d205604e892510293e9e1668a809eef05447fc46878b1e1a1c31b4f198f02212c893403180623ed26d1c1eb1e9d35e6308954a9aeb29744d94cd9817e4ec266acd7919b233540fa8cdc8f4f1e9c9c84d679c7a3ddc0924d639ace358c0fc8d749acf07cc0f78d669af33c646bc81f31b453c660ff81f71ae936f66e28d559b7a1bc46cf483d9f8e18f2364d54b1ae2335c0f78d6503d6166c77e81250c7618f42b785fd1b161b2466b81ef1aca07ac4e48d8d19ae07bc6b281eb0b363bf43398d55000a00fc01b8d8318de024ca0180b11f4e34c46c287f727f61a4c41e841d1e32361aaa7c39b00e9552eaa58cd6aa9b1ad4124554b9b1207dc6b84c3f81ae13cc14385cf08c601a461f909884731b6411c5549832a45a28ecd1d92131551e27c8bf70eb24c7a52dc0db14b51cbe175872ea4531e9445687a1105202749145545914a1e7438484bb200149ce9398154aa87029c5955541896203f2a9fc287288d54f68dd812491ff00fc47f553b80d2112c05a5539a2fa) (ReplayFast.packedGroup 6 0x3bd63a8936a9de70a2c9584ea985163aa2770c10729513b5e1458daa9d83537c34c8e918b2616448204e8789ae1d2a710cfb325c2275270ec4f521850aa6154863a9c17124c9fa4dff88d244ba6f1c21d0e990a5612682949b871344269821b043e09d26dec1c7034228ca6c9c03b025535a60df817a9ac316140d285a90bad354e1cd80789a73145c0954d3595221b0c54544c5898a3582691d51f0ca134060588c9e83ef34040fb8cf103ea33f20fbc1ff03ee382a680cd071c2a07cc7244cc3a80a38e2015c3a7005531ee1418a4897a711842328bd298eb123428f4bd188ba11945e8474389ae1d0c2194c6b8a6e133c217851e8f73206c83490fc830f16b40c342b78bf602049c887b903ad0ad615b82b498131b8c7dc4bcf9a7234025d0ccfb1baa07bc7044b478a4a13ac9a391c4955b1b0c8d5487d85d621f22f2c4f10bc9038e8d480e292f314a44bc41558066055254bc4f325c923f629588fc90130544404460589e218124d8c4f51c3926be2918d929277006c49d436b8b1a0daa343c205155919562fe86868b130fbc32a43cd83860f32018c589006110c62898430934f00dc6044855840e51f2045c08b10a9268688e80028fc713bc3f1419ba9c2066a4c7c4e524d5038e18d80e2930b13b499b497989ca43524abc45d1d21254e276947a929704647b549498a4e457a49dc019253d24d63749010925f0a1ca90492785d62d1a1b5c03306d524860da89e692374b6419684ff0fe240fc978490d832e09d2335c711152d05562c6938302a906be3358e78835737f46ed81a51cc106a60d48f251bf206a60d48c93035638da0d4c1a9034e32720d0c1af034237540d48ddc835f371c6fc81af1bfd06860d281a0828714ec28f84d3028505de0b0800700360214089417582ee05d42af800703d123f622294c291df362c6c486751b0d237650586c3141d23562b0912a8ef33c4c26d904c8d0719bca514071863e19bc053877929461ccc955400391aa1a0c0018f1111ba24d440f884920d201c482980c709d64bbc9728279211e241246ecba10d051816225860491ab1a0c001812f1e22249c2ba801b0ac6005446e88d512f255cc938870f0d8e25dc36181b5015225cc04e8d530eb211dc6a78843089625c246ac8dd126a1a0cab9870f24e2000c0978f11124e006c00a80a90aea158c363809d28ae235469f48dd9e22000c29e8683025e249c00d801502e602a404e8d35084e1d6a469c4f92109000e001890d11a624d445d88dd029a133408a800d003e4f947b048dd9176053482d88ba904f209c45391c291a722ec4698f1100062374477896106063f744a548ef829641cc26693e505fa404c5a9908c91bb2374788957b27ed2376abd83031e22249c46e89550db20a04292844f25812376341814b1e220b5c275933b2309234e45d8683122a23744698f11124e4f9427b88ef0daa13ac22785451092206c83493e509ee0d5c1438c4f0d7212b406380f500d2246a477c4eb131e455c14384470bca01a442484c1101a41a4078932891bb237448a8f110daa249c227828727ee4ca246ec8d31291235e361898491a71c3cab648d18126348a45ec27b21bd22ce0d78c82910b21c49e046cd8c921b7c394468380062432213c70f0a7255c2001c0031e210bde36189a080070bdc14c8003084e1a0c366815124e24bfc006801f110a034c09648858aea158c363800d0ae2006c16d81e90c7a50340be8de311dd21a606b8f208d9b24d4341c003124e1a0c40f44279276249c213844d0006355c341c8451ef2486a213c4271269123e36189a2884f0bdc9388151124e15c42b586cd281a37143a986711b8624ec3248948800722ec00182f7021214ec14c848f22ee052c181905506161d44266834d27ca2d4a001c2f70532123c00185350d06415c213468385ee000c93889270ae215d42b5856311a6233c36386c30d06232c8ad85cf1dea1d4c33888d70c923bca341c1511fe622ca001c8bb05ee0c0c0a58683117a0c2c9f2886900060d14164940d120a24d436c8281110921a62b1856b0bd60bdc45e88d1061641543418299003e15d4181824b06460d5c006801500e64e2c2418413179e21a476b8ee11d0e0a6c47a82db1d8121a6434916b11b923462b88563248218da45ec2f7060622f414982f70ad622f42b185eb0d0615d40a5875727ca1b1c6de48bd917a1a0c9f248bd85ee1d5c001830702960d32341c2f7029644d217bc915124e22f434182f7240e22ea459c8cd11a615c42ba856324e21b1c31a88cf0d86536a17bc2f711a213e44598f11122a249c1ab8359029a234c228828711fa15341e783d1243a070ca2048fd9e5a233446985710aea158c93886c70c6a4fcc46748d1924224d2341c915124e1a0c45ec10705c60b346b44683924222cc78882f7122a003400f801b002a1a0c57388bd12ae05347f98953050e517a341c91505ee3c4449082e104fa1b6419687ed103641a434188d111fa4a2c26f93e51341234627c931f2a8e46440a687371b011a0e1ab835911a213e488186830d512486788891511660bdc29282cd0e0e0d5c7f886b90d8623dc4d182871d3d235636189a6916722cc493891505ee3c4446a892101ce042429d84eb06b2113c2a28847200626bc3738faf0a4a497c49749af8532257624791769167245478889212166))) (q (ReplayFast.packedGroup 6 0x2dfaabdc2eb05e22de28b7d403020e45baabbd57727d94a7e178929eaaef104431f4f918ac23e427dcc60b0e29223e36a8701111d2e063808b7d1f722e02ab9d4df27e12436374890caae3186c580526787b6499a961c06900ce297a7e9c88909823f4a8ebd2c323ad4c3e7a9930e95970b5456548198e021c1c5d9444388862062ab6ca5b114d471e23791c729d14b6e183923b014e4b6aab2ca8114fe448404e866f15113c363748f0caab31714a1f554784de0372a8fc17104294bc664a80ab1a75193e2d681852a3e193a851c5d517bd0ea623183a89f831ae47e04ce78c92339a13ec27d21452f1e36c827d178d2966978913a8f77063c8b54285850a1eec52c46198c324a3aaa2c6d904fa54a63dd86f6a61f4c3c161486d85d221b411cc0db04713d9e1948f67189d549e29595588fa30bcc3e8529fa53e36029cac513272954869e489e49077447441d529f86824a7a9b1c32318f545de0ae91769003029c4005337843a4d8a560c359158124ee38793368cb3003c49d458988de1622218c50d0861194e32c86530cbe000c2bd40f189de03c2a6dd23729a5200ea7088028fc7118c3f14f47888a3d1a41ec5971079500e1789544a2d3112c8b44d31a80634c2a61c6e9238d4bc631892f0a95301a4a51c44b1935064e0c9826ca38f135c37191c69d233a44889548595de48dc4ec547d9e9e518aa3dc6e12055517e18f80eca8a33e949f65441a1764ea489046838dce1a0aa0dc5370dd2549a21fc3dd087d2b062b185751581048e5108385142903b609180eca8230b8c09953ef86da106a932d3ef2899468693281170b4d246e13d82e7123510fe21f91a09fc70ba47f14f1d891a3c72843c463210d501608a83132809413e827902ea80b525492451959ea646529bdc4412a524dea9fbc48d29be3e629fac43500054fce2788812a7e33e5c31b442389c610fc21153eb939e28844268a1aa7a7198c9c153cf85ca0bac501511185d64442560c65706b62b0400153bf967e442457251c384f6470a9c5c41b082e0dbc8eb538388d21b3a98ac11506264c529b5d3bf1e15203e407849ca6af1d3c3cb531d8c664c72088c111048d4d1e373831d279d051e18f814726fe000c0894147863e1a0c05384db028d41369a3904c8e971d843a54f2f862e3cba8f3d1e7268f0c5c26d91bca66f0c5c08a82c6a00b40148ab502f8cde000c81742519c6239041288dfaa49f3f5428e8168902709ec409924ea65711dca0840b980d2112c05c52ff81ae405a978c69b0a9a1a62977d41b23894b962258bc2a0bf1d849f844258d0221c443988232006417c21247938f26132c2a752a192d60e349508664904f118c413880d219f13cc03490cea3ff12f48ff52e387b63c12970c45719354b5e834827ea5a3130495352b18a32146c16052ab8cf2391a94fc33b1c81428e27590a2a1af4af44b344b386f221144b384b30962435a949c519082949ce0349042a4d7189c9494fe99fd24e5a76ac4751da9024647c84c10121339e2268ce6a4bf18ac0ef8210a4bb031c83b52538db20a04a42521d814e08ba901ce4f068635fa8e1c2e909da0ca48e1905ca3b74794a6c51c389fa4972851d0a312cd44560a68554a0eb397c1d28ca29fc7406413d8fe29f370a0c0338f35865640343f684c109624452426c8fd109a403a133c2671f353c5627a8f151d223c8240cc6490e0214ac30d83dd20ea20644498f34a373022c28f51ab8aca4b4c790518b89ea52aca6f8f2086d749cc1b5518582a24bfa7d5c5730aca3eaa8bbc16126be082c4724fa1834206a401b8fa090030c4c3318800a21f13b48875037925e3c1a63dc92f18f62c2a37cc0030a6e1be267accf51c991bae35586ea9f6b15847da4e07a06e381a709c4c90996170a668ccd118be03cc67d4a699c9e29a46864d059c2634140f98e46a2d7195c115511d86b20d6c2198002987338c467d81ff1c710d8e1b189ef13fe0bbc51540498b1a0122617caf5223a2cda32bc6630006195a60bcc39182e07cc61751358aee1b8c89a8020a2bf08fc13b5135847e1ada895c5690dd25142089d2470225446688c8dd4a24b2e14525511d93be2ce44378b329c2b13ac2a04dc9a6ae41020f7c1ef1bc933c68508ae899c738540f8c1f103fa37220f8cce303e233c26ecd11d1bb117b69a285ec83df386c0f78d0ca23b394c0f88e0c9f1706e47c55119a7a638224e5c663139543ae2ae91b8a1cf39d486fc3411b11435608782c2a17b19b437290bea11f01a44db508d88ca4b5c7814fc1a09617ba6c8cff901a535ce15e8fc10585339601d8e3d0ac23e7a0b5c16b19ca364414e8d729bbb119499547418a321d0421d41ad9c6e06b46ee50738eb215523b7c525067a116492944e99092206c4238f4509d21dbc1d286f2a0b33c0406b918aa0af1c3c1634e159bbe38540f78d06a02314a438082871f731b54361912525153ede19587e90fe22eb680d903f2ac90ac61588bac9f670a1c13d8aa09ed704847844f618ec23cba792c0e706324922790d3ed20b21972353c6a701f93c4631f834323913ade216847e84c7098c26e436580060d9433842098b36082477e4e7f89be430c602470da7da4b0c7db41238e161c3481781229803117c60086449b2333946c842a39d6e0a8c73f4e2582be058411542a385463892786c19304e9) (q (ReplayFast.packedGroup 6 0xaac08946ad85920b749ed86cb20260a4456d82812b5e2eea32dc14d059256ac31f82df2b5914c623b95ab05be053489d84c90c7e2fdc164870122f622948019393177201a423b93d325ca326a077c1230eaa275c07782d902461d3c3aa944881df048c3aa80ef0a7a521a077c47702461d543d080ef241244ec50384c900d24f4c64d844b141103be3aa8123118e230c23b82c90a96047409080ef140e01a464d844b14120fa4331952f0cb62db493586ad0cba237465040ef89e61c043c68a0b11ba188c298939301de551a3d0c47702461d543d0863f17ab4f6c3658d8c8f43048c3aa854b023a048423b82c905ba1e845ea9271218615dc2e38bd995fe52a4581486581ae1c0436a93171e36224c4324bd5a7b61b2c650880780d22bfa3d0c4770f1a4f6c27980d7160a14c636a85310a52201c2e2888e83073de404b8b8e82471d3c0c1812316890f766378d83074a361a091c1231ca24824380818305924174840908316b9048e728920903061d3c3aa8bd50c7e10f423b84710d2a1e8450d8a150246288469884f100d20f7404b8c7d18ba46cc1fe91328f430bac6988097171e1e844148b2517b22c625ead20913ca418c23b847105d6429c16c8bd525c32c94aaa8b2ea14f0b748538a90a0c7279483182eb0d961b4c6c682d91a6a429e36482ab1b013fb63ce9003164a403c5484e5183061d542a6814d0242429c97089e505921c0482e82c905d61c04592852b1fda224c1bc8e5115f54b8697089e4a1b7403c86d9060a5c30b24175870120ba3944369cb250da62c647b992e08da72cdc5928afb0da612e41ed941d165d429e090811d214e1e3432e848d28762c647b985a71936112c59750a7829a2794831c2c90e02417417588171ca32ba41868e5119fe02c464b4a79813a2e7a40bd42107b62cdc369c7010a62121c2948afb2806041c40b418394f21b4c0c192090e9e1d54ada847708e2000c08490a7235604948318d30a14f0a1c86286cb214e3672adac63f0d9643146c64a798da6060c9048755059229e480995b3a2ca55161488d7c94f31c0436a8287217221b480682df26020a4453c8c70a15b31c4853d08305213f9e8538c4e9d87400c80749fd8e0227f417292c893fb40444fe492192422c9a369c6d303061d3c01289e6909b1c044de89db109a2772407c52b163d1b4e16487550306009414390b90da61a5c40782d913a9203e01282870da610f4407947d1afa0a5c7f38290901f009436593c928a91b4e31f86cb27923632311c4e50d8614a44074183829a060a2d2c287104a1fb4834881b0fd6400c7a284f30d8614a4856928b2726037438e8ec30932032c36b86d30e0a4264311928e83e30a1c85680cb0a521b0c279832f2b4e54a43f587ed0dae1b4c7a29003103612649c98ec30dea160c1d28705251d060e3a782c903060b640f889e70aff15f457e41f1850e0b2436a8701284a40320c1c54d02421d3c3aa95a913ce2a4c14382c90a7a4a8c27988252b4e1fac3f6806700d2400c40d86732b6254a4aa2871d0dea1694308857f0b8a1a6c2eb841b10ba3d3c3d781f10306086c6fc81c9052d56c635c865d218956a6090854b2b51332e69e80b1199556a6a2b95a8a44b035c91255af80d232baad6d17b0e022294801939316092f0650881b5178156ae0a68ff5099a15429c9c529272545c60a691710aa156a636a82c909e60a1ca9486b909524f22ad3c4f3050e035c35355a597ca115c5f9501781ae0bac19587ed20d2550480b55a398fa31b40fe8c5cab434044509559f80d229ba5ddcbb9177a2eec44ac5290d86139444a559d879255aa2b3c55d0acd3b062658ec08acf159c31e558b8cde000c0b0958aab374b1426e40c5818a090aacbd59719f9566601b8f9ea7eb0d641ad93f4ab1f163cac755979a7602b472251b1801e46c295fcc9519fa02c4722474388661d0c1c992beab1f4294ac755958d5652e26ebcdd7192a06c47235593813a34ea327c5f50c9d3dd61b68f74ab230a0459e558fa86e1d1268bceb30162345aac6c39b0909228e02788a297a3118c5e84a6780d2299a75cd58d1d720e9c659558d87420e8c65b558b843e03b2978d2f119f956268978f92aa7314eca9c5587a2fa0502ac2d17d029129d62148a7484970aec35a824aab0700dc9db4273912209caac0d38309924532abfc03f08313e760428ef98152348c7ce43bf9dba0efc8e44d6191a601e2691c055015111fe09f815286cf0e6c23f40cd8b1a00cc1b380cd1ac10df61cd837c90bf16b469193908f5305847a9919c8b530efc7c940018b0a16a46b0885d10be1ebc3d4818500023be25e9c45b17a53e0e0168f8306cd55f60f589c8aaf707ac31d551182e2082aa39c1fd1a39504614389e48b5f0a1c58c404b8b5e012c0c2522b850e09ec5b84a6b80ce29aa766d22b1d994e9e084807097b3199c5974bd597ca2f545c58bd928de352e25e8d4aa547035c0da8287244a2c9a93cca17142a4a8c4fb508f80ce423a81cc0db04f6552a5e2cbbb24162f12538ca7114f92fbe5f781b5181929ae0348a6a9797041ca084bb18d8651ca5bfc33d24f240e252ec52b1e2d01b603692c314ba0b9403389ba94bb01a44fb406da58629740369510943b4e9c50e4a0d941a2dfc5d88bca972f55ec5e082e3172d28365068a2f05ca28025bfc2eb05e2) (ReplayFast.packedGroup 6 0xb5c3a9897526022d144f5cafb253e27924bac0ef00f60d0416d8ff312ea51fc1408a7f15ba187403485cf193e537464e4975866a0b5c1a087531fe62d1445fcafb15d23dcc1778c96910324646d484c90996133494b8f5e8deb3be46984267917e3c1a03dc07b029a220461093812a8901ee44080e101de2c2403d854b0a9a099c070888105b22a0c08780ef0a6a187437a8a1518c91bd6070888105b22a0c30e8c2101de0b249ed89eb0e3a0a4444d912110ee19049e093c70cfe118c22885c516060994a338bb484cf308444080e1059201ec2a6854b023a048429e94890a6a2c2c37a878d13d64f6c365829709e625d4a57826692eb25dc4ba8835178611447334835a5420fa424894a484cf14a413393928deb14d45768835091a197425390c30d7250ec3708fd318ea3e942d38a0707b60fb45db81071df2114404e86f51a9920d69ed8fd315fd099e5d8889d0b8a20d48cb83d280f7308407780e1110235f4148829704ce1b9c29a8d3117aa123427a8d13282601ec7ce8ef927f6062c65e4d138c7e34c48c58f151d6e23ba133c0e1110230846be8ff305221b9c29a8d3117aa123427a891904ce3be47ce810d197b021c18d94590a3d2ec65d89392979b035ca37806706f212c465e4bc197822f32680c5171f8531fe3248b0298e314d432e9577023e4fda528c9b5273e2942636ca830c3a31967318d011a0d2d662288b029187230c88f8b58984303bc4408758971b2bfc9058b02942b1234ab9492794160bc45be48c3924e230a4facb4313c621e457c488186820cfc6be482b96822d0c44a8b348deb1144898888101ba1bd433a882a900f2c047f9880691434f6c45049eba7b61b2c6578ea5016234523b9c4630b9e01a43b99092924708849c649179fe618ea464c0691429230e4fa89ea8ffb296c3f693728f431b6489141338c3a418409984ff26711c1630d900324ca36fa381c6c3163d1b5e50a8a131192169230cca170cb62e32212c70105d6035c099832b09fe3f92070c0ef0f4203842a687fd02420534164842507ea3044143832f0fd61fb4801880d20d22374a42878d0c32275493689de8c330a1c19787ed101a41a446e881b0fd6400c7a284f30afa569c4838af500ca14a4361939325161c7424c87050e061b5c30c442581de1e84070854d0ffa04840a6854b05b209941648425050e0cbc3f6881b122e1e344618923137a22d42d289de92470a1c19787e910463de406b892308a247a2491c923151207c45944917850e0cbc3f6880d20d223743f59003150a245c30e85a50e3a54345894425864603bc3ac82c915222794597861d08a2027464d8f730f1a2cdc29484250c82448418a916505223da457447fd8242053429e82c90ffa0b641b58287065e1fac801891d036a4d9c4ea491d95e248dc4ed47fd8c76451c3fe832f0fd6400c38e86b90cba34d430f891d164a169458f47fda16a0a1c30f8b2481c30c8c07782c90f4203843fe81090eb205a4ad94c13a2ca35f249bc6cb18e236747b986c318251ff63fe8ff3126e30464f2865b15f524de012908113b11ff61b58025050e276c364d45d13a90dae592828593ca2dfc57d40e1864603bc3ac810f050a05a48b280e0850b0c8c07787590e1e0b6408787a10a6a0b243648ff31a261ff4608851f07da049414286cb226e31fc054952118ca00948cd428587ea125431f947d0816103463693ed18ee568c35c836b050a2a42364c2d90f42451c077863b184231f408785350ffa0e6ca0986c505661b223fecf73004a01a44ec47a1864603bc3ac82c9168224dc14387a1029a04844f194bd0afa2c8c57c82d9151e09942d28b2d166a482c3fe47a186462d0414384f3059200944f1810902d203845738af905c21b644098f67018e330a218cb271fe62c6a112c3ed01510386084814d02d20a4416c870f08621de478983170df252540a18ff30f420394070938d07da08940108125007607142f78dbc9b7f20148018dbe85670acc8dc4265821e14d423483e9225e105415483570ae60992689c3e908d224646d490730e6a1312661c6b90cba4eea482cb6d20263e044828a7f12020c4ca0c861d20fe025c0538ae315c214a43248424947b186c52e49418e02278c54782eb065625043f487eb0c823de480d900322f2403c2608b23026e025c04e8a3d1659328656f952715c131768018a5c972711445c94bbd862a415a5ddd3cf1a2628848888b9e97030c8c3ac4b7983d60b725b6d05d21062b9a132c3e9225e10547c893f9055216648ca85fd099e1b3a131c26504c5234643a86848c3f117430f88d08863042438783170ef2050c218918291bb0a1c2e7806908c64762461c383097a55641eb47a18e1e043c18b814d270256ac8c181430ef20a44206822119851ab607787588cb7035c5e5437386e6471a089c113177914c61f6932a82471a2488e40ef82461d5458581230e9e1d540778b0c82271b0c5568f451062220c44c8f0f27262d648098b8281df048c3a787550a6a0b24077814d17ee0424298811305b22574155863f23561a540a68109024a034406784f52106491cac381dd041e3e4c8208aed15b61ae497c42abab5a4f6c16f930115b60a0497c8b8116f2149c5be41138eaa048c077874f0a6204245fb814d1506196c238869500061ab416e947d2356049467180cf01a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2445f8b0d161656b47dd84e593ae1c049ed82c92382219456d82df160a1c041648895272609e449788930316411480d82ad0fea4712163d21b1ef6156a0ebc14d1fe61ca205fc53503ad02ee05f84e5058e01ec03082c90d5602ec16c8c1081770b2403d8061058e139405f86ab164a02ec548477f93ca1aae14395a7065e1fac3f6881b20d23f6c4ed80dd08ba1c149e440bb88ba024c05d877f100a400c92a42b389ea3ca42be40bf89ca0b1c15980bf00f6018416486ab1822279416c826501ae2a44597813308a22054173864122422ba2355c2872b4e0cbc3f6881b101a41a446e8fdb01ea276406e80c70f1a4f222bec82b00e9139605f82c700f6018416489e32b4e2d02163c14d05664e0415882912702304a15fcb2713ce06d45a242b3857e02fe3a780bf00f61ef44f3874f017e2d1416382b30e9e02fc29e82c9036a2c9c45f857d174d0b1e03d87bd05661d3c05f82b10a7a279c5a280250a9a14a424a82dd218a13940da8b27284218c41ed841b06ba126441693ff15f90ace3e582d90e9e02fc158807b0592241459382b308e2201c16384f50c7e048432e89b1094e20f41e39434858f289c1068c0a85672414087807b0a6a210424684f51e520acc163916d00ea048431f868f27390b1e29a810f120a210424682b309ea1f2c03d92090242197425390c31f8e0ee438886af0d56473c26e82c71056223a482c841117f11dc03d84f50c7e048432e84a721861e3448291f290831f2c16c874f017e01ec03082c91082289cad38c0a90830b24403c945152616945a247cb80f61ef60a68bf70e511dae39382eb05ca283450e952713f51b6e38482a68bf70774a1442bf85621d6211bcafb13ca2c9425c8b2e817f0ac439380bf0eb1075e239891e817f27ac45f8807056201ec164867305ba07ac03ec701279e018482e8f351e0e4d8c4f28afb01ae041ca3787d706f2500c15f84b10db61b743c787d50316190407b82a7017e07442fd8237045a1f2c3b588410f7a19440eb841d00f927ae03d814d0e524824a098ff3059227ac7c09207194127ae3808b6c933b0bac38090610fd2406c39584c10266250248bcec30fd52416355882a917f22fc40382b100f601840c1c2d905922a444f282eb2536405c83086411e0e4d8c3f4818322e922fe16c807b0592053439484f9241205342a8843d0e022412403c917100e1b5439382b100f60b243ac88bf24121c044ba828709ea3ca431f900d00ea47b434782df00a208c24bac70125920bac4fe49178e4e0ac403d8535021e1d6445f92092a7a245c24684f50c7e44ec238868f05664e7248bc07b021e22fc15887270eb248246d78124917f201cad4488f861a03aa415c04f00a63d8a403c727029a0ac403d872924121d62394c1090e520054a9e4729821254f48d8800500260134ac3459d89e60a1c936956f113a130494c455b88a23fba112c9d71606114404e8c531a9e089428f42b18ab61d4c3aa82d705b60cfc1a0807b05921674394853505611ca64fa830328fe20aa2cec7551681156e16d82d70eaa1d4c19f834100f614d4158855b0b3a0b6c16b87550ea60d0403d80610592431436587290c3a293c862861d0e3a226440d889d10223fcc3f18b1a8e531b1423186c515662b344ce870711324e4a2adc59d0ea62d12158c4f528fa0ac448b855a8b3b0b6c16b87550ea60cfc1a0833500f60b242ce8729100e3fcca09840905622c7c9bb8b28900f14d4403888f15ea21e44ef47298e0212549c986cb11261ca480d863b238a3fcc32088071b522ed22cec33506820b5c03d82c9117e25d2158c535091a13d431f947d0ab60e6c1e086c527da3f1c2ce82b119c525d64f5880728262c949bb8b2e917f3fcc40389ea911f13d4a3e855a900f04247fa804f2a791ca627285290d86223c2e786c50c3a39ca2adcf29091a01e403a8f3f009e3a42077c99d113103862958a73129220c428288990e4101ee03d80e101de156c584407b8e5205342ad80e10a7a01eca4446ada95a2c2a03dc6ad0e52048408e814d0a9615342ad807b01c203bc29a82c904ce201c16c826522422a0c32089d7117e285463648bfa7b6187438e8893270e2c0a403c9d7100e1234253865d0f1a0ddc92d85a717b1201e58584f315da2c1438384870a524e4c396861125ea224a396c707090e14a4361939324de369c44e44fb89f62c32210cb0d16b21082394c55b01c203bc58488070ab6038407795711b121ca427a8bd48e5352ac6388bd4896b041c25a46ad8ab61ab227dcb8318fe3eec39688ab1fd613ec504921916f513ee576921b13ad1086380861d18fe4f0443888731046406c80187291e2e12f427d852908422f0a403cff307ea156c03d80e101de22fc3ac826716124e0427989d715fe201c06b84630b9e31e4aa98469160522fe2ad80e11615220656f81b513a5156e16d875306820b5c19a807b01de2204204855b117e51fc98089f4917f451c6c4455b91020b6c3a982d701de156c5698c0f175e2fc412b889320364424a5f83791459156e077888108120b6c1a088bf0736156c36248bf86821d4c5d8833505ae0b2445f930113d522063a9834105ae0cd403d827901de3fcc4ba93011102281c4fa8bb51636279c598936922d12ed65da887913b2209c4ee4bb595de209c5794bb1a1022f92503c2c9066a) (ReplayFast.packedGroup 6 0x2df203ec07d00f63ddc089807d03ae0b6c5928a91166e024c312815100f6234c0eb8cdd21e2336c58c41138306044c03e807b0a7a04dc0a888d3036a43145ee86cb144e01a43948cc88307044c03e807b0a7a0b2409b908505b606d426681831126406c8bd82df1fea277a0c1c52b0e023c5c38f86251a6904de03e807b0d961b0c53b411383ae01f403d81510d964c8c58f407d80fa2c2c03e8183041a01ec212807d030608340eb807b0a7a0b24155813717824c7c0a684f902250aae505931f029a13e43948ead177104de09b807d030608340eb82c90556275a03ec443168a110c09b81d700f60b242aa81eb065618649e78819164a14ac03e8ff90242197435c94690e3d01f659284e513ca5554597836b168201f423886d28c3305343948f7319010cae27c909d1d464c7c5a0876b06562eec3f44555826e0b72221c13703ae01ec16484431ff20534143853d2546279c280d0b913a9110e365853d2546110c86286191b89110e14390b920222bd2210d3ed0cba0d74063844329c504de09b8b0b026e01ec0eb853d030606d421084259ff205344eb44218a7a5224a1886cb029a37120c1c1d7160104de03d81d7026e0b6421082c9030619cc31d8425164e2b5c8c791f8884b19cc2aa8501165e186c751842511921dfa280cabf133a286a0c1c42105b204dc0eb807b03062c9c6018c0f15ae3a8c23880932b4a349a0c1cb2f168201ec84e8471222a2c64034818288430b6409b81d700f60b242808287065e1fac8018421164e1174a26870521891086143832f0fd6400c08f8421147a3a8c58745018a7a4a8c3558b270d5a1cb431d918f0a0228ba396c47116611ab688a89e68d5714f49518287053221b480884210d5611c44a0932115cd1aae38091c9222a2c7c4de86a7922e209230cc14d13cd14060a68dc0826f0b640eb807b0a022d14380841d0aaa4fac06b809d05d63fb409b4555a63e0534266905a8a030b640eb807b0a7a0b242808b27050e06d44f3814d2642543a280c41d08431c0429e92a325920b7c426931f099a3fd20ebc1d70563054403d8d8e83e3089458141d783e20ac403d855500d2118c21081d70d561b2c9ed8e7889f72d4c1338eb0884301ec796846907d2472465f84150072492a0ebc2b103e2075c27d82c905b22a0c210807b1ff2140409087111c39155603d855483af01ec98f84f503ae07c430c80690d964f6c664461980f607c42aacf2d15fd09be3618529251609bc05e41f183e21554158807b0592047c35389e5023e035c32d86191e0e42ec57d46ab80f63fe428081210e163872353c2c9023e19cc4f280d70cb618645a286a705b22bea353c99d2169186603484f10d4d047e03484f1050e047a280c07b0a6a47247fc84f5023a048463a840b094d07c6164807b1e5a15540f882d913b2196c57741f180f63cb42aa85af03e214d416482dd2066043c85d86ad0522367c62581210a92147c2058315094e3a7428082e715b907c62aa807b1e5a0b244ec861905b207c230cc65b0c32515c5c541f180f63cb429a82c905ba043c0f891c91ff213d40908e1d094e15842b485770ade102c9f2908a83e31aac0f8455580f605346c742b180f614d42aa82b11ff213d408e8121094e197420583770ddf496c63a42b1856201ec36593bb1cf11b5e85d86cb27760a448b28eb08aab0ac403d85550242472466186cb1cf11ab603d8792856301ec15884770f2e132c3c994210aff146481545018dae270a158c50105622d0c28082b105921c04584894105b228349648b4089cb49e42d7922516310ac603d82b108ee472479682c909ca1ab458689e70afe2d12356c2c90d5a2c2c7dd95ac8d5b0b244ba881713c9139616c807b23920b242728b0d03e201a44f395a7168907c655e8a1717ba2f944c681f089cb1ab42728b0a8d5b1c0436582c90d5601a40c1901125920bac50f952108963bb2355c7010b5e2c6444a92c905d6284a297c9e91185140603d814d222a11dc98f84f5277640ea221d0f301e90ac603d914d09924f4a132c0d720ed08961c2844b0a5e13cc06b809d241645a48db86ef0a01051e13d80db05c2552a08fc463065e22242e791ff0fd903be8f984148177014c7af407b81760ac429e80ef0d5a02ec158811f044a275c27a807b1e520534394863f07824fb49698146844b047c05d82b1044a275c158807b01de02ec0a6872928262c3458084431605089615886ab01762c2208fc0ef0d5602ec158811f1612275c0a6938104ce2c2c5828b0115b61b64985411f81de03ec35580bb056201ec16489d7160205343949073282610f4584861b08422a0c16c8b83161a2c0c3908c7f245103ee294880e81df1aac05d82b100f6018429a87590fea03bc27a8f2927ca1f2c03a91ed0026014c4158f5f0da21ccc37386e50dc2099c8618bc5018e047c07d8c750d72475a077c0bb05622c2c03d8061056202ec35587f516124f6c1648265044a2bb45828aff0e0e118c0779392844b0ac435587f501764f6c03d8b0904ca1b2c3ac81d70a6a0b2427c8ff308e6047458280d7133e13cc488891515da28ec41a872d00de18443e3822484cb02ec158807b00c20b2416c82651506187438e889d0f06156c58147f580f6075c05d82b113ad1f2e3c681211fe51aae05d82b100f614f43de948900f61ef43a780bb0562)) (q (ReplayFast.packedGroup 6 0x155c089499f94062fba4a2d51513c12506292853d04f213b4033910f1256455c063884920d203f44a0886989da455c424881b0a4a12944e580dc8ba321a40a889eb15ee27ac2e84869833e01f416d89eb0672174421887551ff21b2c57d949b1cf117462769157109241a457d949113a912ae0cf829288632eac2e889fe867318c4a8e94ec80fb0b6c255807c858f0c0c149407d886242ac1458a49128a10c485589eb168201f478881511ff20ce466784f50a6a0a2c0338c6f00f23c7479483c100e60144a9986e929ee23dc1188fc70ce101f613c8afb13ca2cdc0338869058e0bc45978b450ea601f24a2c43121560a2c524843104f22cf42928941967a25144f24883819e0a2c3d994f91a32339482080e909960c0460345d1836a2e4224ed41f164509a61348c8a8863281c0a890ab051627ac13c849d199e3c444418431136621e45254431887a13cc21889e313ce174436a90e321f2277430d846913b510c627a853d036a21e41d78430910728e421e84f31106280450285d10daa438c87c89fb0c3611a44fc488389ea14f40da83af15e23fcc577449d940e0544855828b13d61b2c506849d136621e45218a4b0d864a2224ec9eb0d96281c0a8849d277637143a989f4893b42ac0a882db12824f2494888831e8a277c294933b093925062e881510a7a0a2c06b81b5133e289c4a04a0d93aa2be451c80d72936267a503ca07215609e416d828b141a278413c82db0516283406b81b51642291459d85d112823f044cf4a0d8a4a293c4d989e3141a11949684a07a1560a2c13c82db140e4d844f08a7181ae29144cf8b3a940f293c9e489b313c6281c260899e949f05cc99d8b9c945f06d443c8b62944305447f988d32826286c3a98a2126ee28c2513c1371fe617ba503c5252792281c4f14a1d85de558a509ce291d05283627585d12216259a503c4652581280e90c80d729e127f628d841493e3328c9168de490cb104410a41198232005c432449d89ce12724dcca71137127ae16a81db00fe27a64b290b10076082a4e5c6b927923e144ec49b18a46116c77f499d8daa1c0436194392515263606f82f320de41ea49bc01b001e001c00b893692eb14944a2c067125525066c383431cdd214e4298a4927fa2d020f1d505042208540f081e302de15ec4488f0c926f54148d7492b89da035c7d18c42924713b406b8fdf18850aae22f85cf0c8a13ac155491f8bfa19c243ec37910f924762a18845123a0de48e68b54923b280c3a389f090fb473456c45d393aa274c3a389e6876311941d8453f85f621f21d8c06b0ba614fc90b83b0922f55ac3a649158eae49ea482c30f2a0923ae7998b028a7f14fc22f85d32a25232687a9202918719d473248bf8dda2c5a420c4cb0dc2430a3d0c84102fe1e82447cafb15f2024451c487d85aa0d1a436c067211921960f08d7290af2c6c1ae92731661191e8e292950c8e190c36086bb10ad21860fc8cee816f116c05b484d8436086493b484181b6494a3bcc77912465362212c52508491e26293878880030694000483d80f650f241ad3f512551e8614087a084cf459413343bf877e3e4a416d1a9293d205e0db9582902b15e4560480fa7be4e2a403c3011d511fd6291937a8fc701eca2247cb88c6433a3dec57522691e6e0cf8fa0830f068c0c3470d8e1a52723c9c07b28851e0e0538003248d1c4e38992868eff4d7c55a8dea8ed713dc52d44fd85d613f23a3d18722111d0e33192da8e6747bc5b8472d888e43eca7291448e3f224c5d6889c89fb1fa443e8f79203613fc27e93d88e0b1b0c8f546d79aba397424b8e728da7149480240bd8a4a4d7405e46ad80d203c205bc523012602da355cf011e823c0422d8847100a495231dd023104918662928d7908491556143882489f70c7447544e58d722d92158c66105620fa423587430c5a272a253c5251bba184a221c06908c203c2215c09708051096430881e884719841848e25076b1d4433083090f363b04076436b8bfa4392195c5e31de90ac632f8e87259d08de231806910362034834823685573004079907d23d508de07887e283af1894694407b856201ea09bcb1f0d862c92089c425164901f6337948080f7044c03d807d03ae14d424691c91ff213d40a6811d0242430c253856f0dc21c2c3a287470a3e10ac9ca91cf001e001c8b683b51ec60c6c0754113822608dc09b81d716822c2c211836a826f08dc08981d70a7a108c19582ab088606d409b89de88471b2c03d807d2176108c0eb82d90c7601ec03e90bb0522459436b91471d5d0aae03d84f90a9e10f429e81d70d960cac0da952128a908de03d807d029a0aac97e8729052208dc7838f73196108de0a6807d00f64bf439482ab046d108e9ed84fa822701ec84e807d0eea075c29e81130522108c2aa916509ca2c64597920b13c9139627284248aab275c1338b8c89cb459436581b52a423ac2221c1b513b1109658789db044a2c72211c07b03ae01f40898291213a05343de842322ca24da11bcead046d108e1488267114108de1488aff050e24da089d09d0eea14f485d82ab0656108c0898237084a277c1128b28884b06d409bc9d7026e2752211c9d915de2bfc91b8b1886572c9448e8b00855705349274183a8e20cba09bc0690b39044686881108227275c57f8b0300d20e1404e8f470846) (q (ReplayFast.packedGroup 6 0x34c01a803b042a4c742de85b1038a06a452242c782260b6c0b982c7071212d431891dd042a272c0658301060613ac8ab8845203614944ec89e713ba01a425291c50e5a26cc32085c502de1f248f691548957433425a4389858e1494065830305b612ac3b987650c6208547c68389083604ac21e80c722c630ba3b9c4ab058e13ac8ab88471e8a1494065830305b61d9423a8245018e0f846174765858e12d606582db00fa2452255c4eb0226455c4238f4502e6032c18184b4858f13ac0899157109205cc065830305b614fc16384ab0e47276411b89e289570b6c065811302e60c0c25584eb22ae211c7a284b592ca031ca4942c780fa032c18294e10dce14e408982c7091a412c27b836d0f1a4f9408d92691f920fb493094a526390b1e16d80cb0606044c0b982c7095712ac38384b513bd14fe03e8c18896b13ac8ab884720063d1429286c305ab0b541f044ab822605cc06584998606275216ac4990e36031c1ae861107390b1e03e830529c21b9c29c84eb22ae211c7a2830305aa259421380c724d2524a089c0cb05b62502065d24101962ba408980cb0a7a0b1c440807d10122b9c255815105b651d409680c7096a20bc29f84f512322b744e9822515c114fe4f68879169d12d64f98b5f01ae089483b8b690f2211a47a2863f07c22dba163c11300fa032c25581510a7a3fcc8ac8ad9145e274a065d2410226054416d82c70ea612d429f87230196279406d907b20ca229c8f7810120d22e2c92e81268e4701f40a882db22b24cec3b2453f896a044c0a882db110604b427982810db201f440480c70e4627643b989e2896b044c16387530a7e01f440481512826236425a870122b220645108a2c9033464c8f78a78896b01f45f98c03146214ac8ac8819096a2eca46cc11302a2504c16387530a7e01f4404828109e6220c06588f3018e1c8c46c48f380fa044c404853f02a2504c44180cb058e1d4c16d81270202419446cca0113e9220e08982c70ea614fc29e8920858f054416d82c68a7f0b6c0a8812d018e04a408094751fe60b1c3a9853f0eca41944f2476581b628c45d98be524663c7c83b453f82a201f41408d7c819701f406544ab82a20b6c3a982c6819705448ac40c9819603243b2445381322bc2163c07d069d044e9208113167a0b1c089843189da114a122c24502550b1e0898b3d02262ba4089943315f63b844f24113a48210c408982db058e2dcc4f7887916a2043c46c8964858f044c4f081130862533414084aa8227044c4e9811309d610c416d8173058e24da089c11311060a0416d807d02e60d1416f8953018e049c0809070886314fc572853f13c20b6c03e94c1022614fc06d82810db250cc2189233213e2cec3cf84f7046e2c52218c43117521bb44448b868a7f23cc29f89d291e7044c29f888389d63f748ab88490ed6276229fc2db02e601f485744ab85b60bec29f93750eae08cc866898d11050b1e16f9157108a3de48d189f3275e0bec5ab42458c624942089c2450226052c60282c7167a3014089814b048a0b1c9b08ae513c22a6c59f42c7858e114e2928543108a406c4f28ae920f62d12122d4330226052c16d807d048a53042294245967a4d8457b8ae5048a2782229cc05058e2d044f28ae921ae2bea163c17313be4b744e9411385b601f49a882db141a01f41a7875708a60d1416f82fb022610c44a284ab1451044e602833911e60b1c2e9891d022523ce4798a2715d621e44e94453825218c489e812d08a653b489b803d1e91281695a8afa91e70ce45158a4311e62812521c9e724fe2ce2515c9d511e62bf2513d1a316ad283603e82db215d281e9b08b3c940b1c0427586d525be116c4ed4a038eaa1f9a120c0c109b904660379090822f04647a9811700420b04120930e9403276c9bb89dc83c7547c0f147cfa472229c40d90690f9e1e824ffc9e52346279a1ecc9ff09b20e541ec49ff9e7a10ec28d958493d73fdc83b49cb88ea4fba2d5c07d1595130e2d584c28a7f01f429f47a380f253dc97d87a2937354ac108499f80f639ea4a0c07d299d24de03e834485ff1c3c08b82c285ab0b5417f870f126d220e5f78a2a8e6738bc1508e1a8cbf48647bc8557908a3c0459243398a462992089cbf302262dd219bc9e12a2a2cf2163cba517661384290891c80fb01fc163807c82274af4780407d822642ac14589b300fa42ac16d833702a2155a19bc9eb022642ac145807d0cbe220c16d89b914fa295c19b83388cbf0a2c16d94e70ea254b40a887330c82197c4dc89b302e629d2441c52514724ad452545d18eaa3fe2089c11302a2174403e82791282220c4cf89e512ea2f34606499f82a2267c4f08279103e212483489db136221a696680c710d1267e0b9899e910705440cf82db04f2477431882151106272c51480670a4a443c3d980c70739272e0838099181a2ff4a378067013a12c49b6488382a2067c19b89e1033e0b6c3188215103e212483487b307124ab4966433785b618c410a8337068605444f5817305261ecc20c838907da04aca81803b19ca220c7278e5726c20a6c745494180fa044c1a1819f294e0a4a399c33706860b6c89e863108a6085481385951de912ae3998c0c822717440cf807d05b60ce44a084ab0226067c59e87551ac23b62089d4e7022627842abc75527a1044e0da899f247e) (ReplayFast.packedGroup 6 0x2fe546807b03962a0c0a88a91029e0ddc06380bf28d64cc416f83af84f20d121bbca8d03962a0c0a883768397072c54842dba6fe1e0c8c140bf817e2a4a0e5c0bf15260a1c546814f1b6e072c998932d018e0b7c17482db13824c0454a42db80f6043cab0812683970b9416681ca817f2a34548814f0d860b6c54183af017e01ec277824d0ba20a64087870f0622448416189bd0d960884ab28d3e8ba32a34548814f05b62a0c1d785d1246e2a022e8c28713820b34a2d926c89df2a3454882db15060ebc4de94db14fd10867bc8b8e87c32a4401289bc875f01ec3968109029a4e0436281271f66031c1d78ab11542526417093f2875f053c1f0936510622a5444c926c85b72a340a895070ea60b6a1d4c2cd0cb50b6e3658d351b89072e7ff814f817e2a2a08fc81d1d12229c35c90692abe197205fc11f0d8a053405f89bc823f053ca838a8309ea0a1c0e585cf08c6047c7e983a90e3223420e5c4f515060ebc519828700d2053c277839b017e072c4e693570eea27144e384210d7246d441689be839701ec0a687290e5a3e9c639414f817e26f40e58a8f029a053a134d56d2815053e0a78a83050e01a41cd87292159053e0a785d0839702fc0e582690daa22241438a83029e26f2134c14d13a1072e3398ff90eb2072c1cd91ab09ea4f9405f92631379072e27a8919000619cc7fc8759017e2a2441388fb24c6274205fc4f50a7a02fc54181b502a21b140e58a87123209a42e78069044a46fc54c4269817e2a0c0a881cb0ba2541c27a8ad525722b9a0e5c0bf15060544362839b28fa18fc2e884f5210a14f40da8535091a2a1c48c81cb146601e42f88a3505b601ac1348cac839702fc541828b02a21b141cd947d0c7e174427a93e500f614d4246891906ee0344094944b021a181c3868765002646ec0e54765851622448898f3e8c0f3f1c5cc437780f604b205fc76528ae009419184f50a7a4f940da810f06ee23ec59380d7050e181c55180bf157a482c61f8ac4817f1bb436880be8c0f1d94143829929910dde08784f500f614d4246870f112e0c5428f82c3058228541bb807b091a0c544a590bd112e51f414887730dc21abc85f93ed043636f48a88f750c0d1dce77d8e1c86ef01ec246831512961c3ca91810f217a13d49f29441202a42ec1bb854d08351d9691b853d036a13d49f294570a6a23b45538ab301ae0a1c9ab8aaf187e2a94a6d84730dda295454a472d80f60534391c3170ef11c7e7d48a328cf71fa43f88823207e4c622dec6750cee3b922d5d1df1ced14fe29f8e611cd619dc736453f8a7e19ec33c8e708a7f230c73144fd968a13f44f244c383e6356424b8e0e896b0fac20b444d89d6113467390dc895707fc73a449983e63832215cd6319bd109e145834487ef1644a47436b8a722854a6f851d06d618da1c4cf4f1b910b6e1448a9083fb35ac6e081fd19bd0b1ea3c8fbf19c50a7e29287010e3e1c6a0f1c8b7117600820d4d59115c90646004801f018609ca065cb2d1d462c5a043cbd3032101f603e808701960b6c0a894ce81230c144cf4087810e032c181809113c906465e88bdf08ae2fb2048c091010e2cf2089c6dd09864782048c0910a4a021c0898a051689044e08980cb05b601f417c94e103b64dd411e8191031654448b5419183b627a2089c4b50123021c08980990a4a310c4228f7905b6032c29f83050dce0244a198b2515f6041c90d905908562cba048c5251886212483488451ef250cc5a08a49111e21b490d8097296e2cba043c11301960c0c0d4808701222782043c0870352044c0b9819103c5037614480dd11f1078e2759157109241a4406881b108a406c065830300fa276c4f389ff1176275422d8701238a0b7c32081e3053e1ae416389b303161f24115808510060b4e7c286ad13b10b1e2759157109241a4292828910d24a9a14fc6d5060622ec95986f3051217144d98ef303161f248229479291a08ac042880283c713ac8ab88470a5a4f244ef80bd053e0fda0c8c0cb053213ac0899157108e400c0b98525010e0c0c12682db03d60c8c0ed89e713fe0bd43f087db05a626e2043c0cb0606021c4f081130352021c048d4bd1641021e065811303520b6c29f852502e613ac8ab8847200650cc424906900fa0c14a7086e70a720c0c19181e3058e1c1c4ed88bb093a1c8c30d809125d61c6c4d986b90322201c76b95091e921c2ca17808718e90b1e0b9849883c713ac8ab8847200614949e489d50e0e1c6c4ed861b093906a616380cb060627841c481e303520b1c06582db00fa49ec3ab863123ba272c213887917fe08945f04427973608945c34389835212aa0f1c2c701960c0c4f081a9058e032ca6686cb05b601f417c89650cd6425c9a991370b561d5c318821503c600ec3d98d19083208ec95841a9819606a4a19807d060a538416d853f058e044c16a84270bde01e453594f5071229ec8518cac884f0c143738191208a062c4038ed70ad21abc2668f6f237612a21c4c5ef00f229aca7a8dcf19590b568259231091a1b9c29c904b06da1e34934811b07da498428f870b1f7d06a606582c70606278416d82c7019614fc0d48c050dce4d8416a8a71100e19bc38594b285ab2bdc3838b3316560b543ce921a85ab1b0c2948f4520060b520d4c07d060a538416d929d12ca4484213823d0476)))) (q (q (ReplayFast.packedGroup 6 0x50342ba85630d8e075c23342f783ae104c4d582f70aea158c36384678ec239e2209c2a5066220544c889ab05ee075c2ba85630d8e15c44d486350ec2419a0ebc1d7067226ac17b807d0aea158c36380030ae215ac25982a50c6e104c2338eee8967075c19c89ab05ee01f402185750ac61b1c2b889910c7a024c694433980fa010c30e862513520a944c841d780fa15c42b181d70c6e0ce43ab84e111ea12ca270c5710ac618dc9ef448f891e26b219cc07d03ae006c00685710ac618dc2ba8003003e005419c93b50cde4a748908246896715d42b186c7281a3bda0ebc07d0aea158c001800d0ae2007c2bc8359003600540eb92cf0ca61d4431e9227276a0ce20ebc00306b6507415281d700fa010c2b885630c7a12cc250c357134a12844ca44b380fa00349f08525008615d42b186c7002a11842a08847200612cc58f89970d861c0436a8a5309d21c6c0ff807518c512ce03e8043281a011a0ebc07d008615d42b186c70ae2262c46b82a50c7a260c04981d68943024c69044478006084e2388212884f04240a6831087c307cc66b4331866226aa1d8c00306b60d6478280970a7a003400a807506ae054c465806908c20a9484480b518ee233434a83fd18f90ebe11081f6867301f4021800d0ac605f4671431180f604a2182d433008507de0fb82118422010a17ec00306ae0d6ca9842dd85a23e02155c33922890a96001846b0427198c88e40f78a3611cc20a40d98426238402140bf8a72331a021c2fd01b20b2402180bf15262a0454884ed05ba2a0c292870722ae02f421288490d7234d440d880d20d20a9453f86e7060626f406b94c7151e451c8258a8521fa19141558a3304f203dc403818b0b950a960218a93017e3b8415242dd81b20bf419182dc85fb036416b8305017e036429282d715060b2429e82fd216a2a4474f8a8f23520a2c2238a7e8517043c38786f9062e525416b907f28460484420414f89d63fa440f40d980862a4c0a7810f0532036412680bf062244845b5822121b20ebc19183b1091a252ca20828b013226f2145c14f01b20c441d780bf0a4a414c1a280c704f20a2c95d910e876317dc3658d351a6655944de43af829e036486c8305817e14f4541815307c1072e0878a9f0251053e54080d903962a0c17e80bf09da455c424880d108a3de40a780d72436041c1d78131012e531c05f85250dce0c1429e8ac315a652dc2018ba307d228cc1d88aba875f035c05f84ed01b2072c54182fd22ae2124834830502e623e42138a3283972a040e580bf09da42d4129d02122ad072e0e582e31501072e0e589bd05fa02fc06c84ed22ae0b3442887f304a60cba141c2cd065d072e06c8043156627040e5825384f20a0c95b93468397072c42887f31f4e0cba0e5d39b017d03660e58a8314fe036412983af05ce0b844e043af839629fc06c8253150602fc1d7827b01b602fc276887f0659111e96e8a8a84a70bf418a80bf0a7a072c06c815315060a446cb40d985fa094ca6c91e5063e54140848713053201c400181cb150629fc13d80db017e13b429e91571092214483487f30f0a03f4030876128461984852904d043203642f183e585220732129c1cb150629fc05f92591501056e0ab815b04a50ebe92c89c0854b26f405f84ed20aa13348ab92dd1092296c54541cb864602fc27681cb054a052c2fb89bf139e455c7ee88490ed6270a0e5c0bf03960a9217ec04315250a9654880bf09da455c4249069025a031c54b8a7e80870f9405f8a9100860a945414043817e0f9454886d505fa010c54580d710f22a0482980c7075e53fc4c285e50d722a1c8258a84875f0f9454880bf10f22a0416b892905be0bf41d7436185d60ca217ec36105f903c6276806908c2449c424881b101a41a407892b287cb26f41b0c36100862a2c47283778296042491d800324c50d865418a91050e1b5405f84ed00862a2c8d19157288e0ba442488e911ca29fc540881b101a41a48689235013e313c0518a890d72113ca8486ad150903262768fe30e624d2204ac4eb19e5010e04a80c90086404c1b04043937a010c5418095004a2a4204ac09506c302fc0218a8314fe0ba4ab140d994660a0c05f93b100ce0cb454a80fd05be03548de8097014e1c7c2278a98812b0254064c0bf09c214842a188452036010c5418a81280e2a4204ac2fd246a0ddc8688097017e1384290854310a21e144249069101a2114411804315062a2454288e711c654ec21f8447070a4bcc03483e507560d8485a80952132443c3bd80d901910dde544839b21a2025c05f844f00862a0c05f94c509c214842a188510f0a212440d91d30c96193447388e315221b54a1f8c4f0e3e067c35e42fd817e26f40e5c1731521010e24a83230bee010c05f8521256a4cd454040438086053e18189bc808729fc05f84e10a42010c4de8a7f0396053c17e884920d20b5c24a80bf09424ec451941cb9e1602fa0a7c1cb017e29fc1bb8aaf203e27040a787431551053e05f844f017e14842708541029e2ac21bbca7f26d602fa0e5c0bf06ee2a5425989bf02120c1c0e543778e020ddc05f84e10a42119480f854113822114084901b24761b3455443778dbe02fc270852105de11949c741cba30648ec04b94c51531053e36a8845108e212480d90031036053c13c928a829f1c048bd93092725) (q (ReplayFast.packedGroup 6 0x1f4021816102ba058c88c8dd31bb2093c480409182ba01f4021816103dd01d603e804302c205749af406380c606144f1406382462d0c03a8b410daa018a03ac1d701222c22031c1231686075c584807500c62cec175917928de22ac57c8feb061a2e3c573809d22c2032a0ebc063167601ec0a8933315f2048c5a188791681048e0318b3b02462c243a9818513c62d0484288d309962c5c11292c71659048e0c2812313c5061603184271675048e0918074812301d40488b4302472d0491b831515f102463938b8080eb01d40488b4305d64184021812315f206144b282eb01ae018c59d80c703ae2cb47518b1720ee1e3c98b8b4083af0bac0318b3b013a18145c78b170f4a3cb44568b231a9645e20c2c0911701048e38082eb059a1f5c8f7946d1f3608cc5738279208a291a064ce270085024604880750246032457c4123a46e2d02064c70f1c4e4184021409180ea0b8c57c943316821554021407580c62cec03d807501222c240648b43024605344f182e705c62b9c57c94332242043c021866f10b20b44ac98b2c82470244584806316762d040918025018e021c4f1412380c62cec03a809116120b7c3f69069152e23c4573930113c503260318b3b05d20bac573908313c5024603a80631676054403d842706224ccc4f1851d15f20bc41768b4322ba2b9a03ac063167601d403d87e91ef2021c4f187df222d021e03d814d26f901d603a8b0900c62cec5a08151018e1fb483487e9259a2a5c5238ae7297e01fc4f18091262e2d0a03ac0c700c62cec03a842713c501d63f6906911e22d02031cb410006018c5a1808713c6048c58484ed12720a1c0648ae701ce48d418c922f165a028c04f844f0a8a212440d880d20d24acc35c93bb2a121ab458b406382462c245a0806313c601d4952406382462c245a0828709da14b40848071165a113c2a2884510921f3440d906903ae2b9c06d8a971e1e1aa436c8fdd22064ec406386b900c62c5c2c08f85166a121c41b83870bae21743d787c3030a096412d82e119b1075e091853d0dce0c6c3a5866f165a19045a08b0909da149485991570ec23f5c4f18845108e368457c88232006025c81495350fea1ae49dd8b1720962c8a091c12313c652fc1918b4101b614f424e828125ba1b647ee88bf1669048e091807515f23b84573412380ea2be408380d709da01f40218087168614948ab8845108e3de480181312436095c04b8b2d16463ce42018b17148e12945a0408780ea2be41788929168101d603a8b43010e0b5c29e8b410eae05cc8d182df20a60d240638279173901d629280870e1e4a745a0817320a6030ca0a8074810f2c248598b4080eb0d4c8a88b2c803f000c0b08ad0803740d40fb4015963a2cbc0da89dc801b0b640214003803e2054091800d002a4f9427b8075099a49c4001801b1286054c1988525010e231c4b88fdd00d212944a68c811256236c9ea875a810f006c09192711286000c198881f10a21e140a9800d002a4f9427b8075003e009446583b11d59007e09192710006006c091876127ca048c1ab800d0ad6158c00a84df09ee01d404385e9090a3b9476d8cbf223a237c1d286411306122c4c440038036048c0019271003e054c05381230006006c938801f02a6464408493e5099a14dc1ac81490e820c4c4ae401f9b1e048c938801b00060d643b092cf0eb5006e00d807d024600342b8856b0ac600549f2927103ae0ce427b8331130e0a9403a86370bd2237c0348cc08037075c0918357001a007c00d80150556212483482f7246212b4063826503c50bde41081228557207c4a14213859e02f20ebc12327ca13342b8857529f6415438a91908247503409185630aea1b1c73c412383ae000c10982ab08e2048a155c2130ac615c417b86348427075c4d082ab04260d6c8ad421384260c8c155875903ae268403d85750ac61b1c00188af05fa0ebc4c4898b0c36235caba8ecf059a25821d7c1d713420aac10983230eb20bf4aba821303ae01ec1ab83af059a104c30d8ec91d760d7c4d2441383ae01ec2ba85630d8e0d5c4d1848f218d0ebe4b6896f106625a217ec56303ae000c457821300f615d436384e1132a264c4c185cf1d960b34aba89628427084c17e82ab03ae01f42b885630c6e2684270848f0086000c1d784a10c3e11b44c543af83ae14f436181b5084e233a17ec2132af225f2155c44703ad084e0eb800304260aac2ba85630d8e15c417b89730c6a0eba17bc2fd03ad0aae1fa85750ac61b1c2b882ab0c6a0d6c17b83af80fa23d4739435b8ac615c431a81d700f6000c1ad846d1e620ebc88e42f792fa25dc4b8883312f50aae0eb80030eea11c488e864105560bdc3aa897d12ee26044b891c51ff62ab217bc2ab0006075c23883f50aea158c36383570ae23b7c77683fb1dee18f403e93cc8557210c0ebc00306b6075c17b8467055625f44bb89730d8626bc4b8941d08250aaea0682f708ce104c40a84ef0006198c88e843d0556211c801880506b6507429284e90e36141438083ff09664f2a277c99521662332274c41305ee075c001866306b650742ba85630d8e13a43ad84b3896626944d7898a89d30d5c76f83fd1a5d1386381899489670bdc29284eb223a10f42a088491036211c8018e8d272e12cc4d7896922422552259c96122422542233c2a50827) (ReplayFast.packedGroup 6 0x8f473f863b22ad08d609080e700f60b2413b832f0dc61fc473f8d0a830301ec16b8fd70eb609341648b0b160e2c3444a9129160a1ae40c0920701ce0484926827683030b5c03d8b070a4a0a644eb87df173a36546b78235125601143e281808fbf003416b82c9161a275c2928a9f18862c04423862518b91f6e868870f23e2088482b4167804e059a3eccd3d0156340a3ebc59b1f95159e72085671ca51f3e2cd85fa8f871a146e6854489d3087c27447af8b2a1a6a3d4c5c305b102360ee808c8f3b537c2e5457980f648ac58341eb83d615e20edc1eb03b517ee0f58fac841307ac104401b83d6006a0f6c1eb03d9010e2fd80428eff07ac3bf438983d60e223c8d0d30085045e08b80428f1f4dd40214245848a010a3bdc9e900851de6432804280fb01f4021477383d64fe2298c53100851dae0f58f908a8307ac2a0476583d651f23a9cf3700851d0e52c804289431284021473183d64fc2394d31500851c7e99580428e1b497c021470583d6518a381c1eb1f891be60f59046855307ac15446d783d62ad20bac1eb02e91b360f59566890b121402146c783d65462362c1eb27b919960f58d768cb707ac70c4655a8ea010a329c1eb233919368ee80428c8b454c021463da996010a31cc1eb1e9518de0f591988c674334021463192ca010a25bc4b7008518be0f58e7c8c5707aca16462983d64eaa30fd311008506760ce80428c274e84021460783d640d2302c1eb266d18060f593588bef07ac31c45f183d63bf22f4c1eb1efd17860f58f7c8baf18ac021416f82de010a0bec1eb02f9081e1038042840b081402142038406010a0efc1df008507760ee804282f307ac0bc45d18c62010a2e5c1eb0c7907a60f581e8842b0854021420f841e010a2e3c633008505c60b880428af718bc021420b8416010a0f0c1e1008515e68ea822a8aef4304021457585a2393a165c2cb1795104e1868413061a4dba2b9c2cb065d15c63a7848a8ad729145248173136503ce2b58cd103e638240798d588ad7317c0f98c908acf07d470645658aca356a261d35b0986356a2b2c6d703fe2f3a261c4c3179d158e4f08b3f05e62b9205fc2f30f9d000e00180be822f000c08b450b8006142a1ecc00307b10ac600182b08847000c21143b580060ed21b9c00306e51556001958e8a83000c3d44273800609ca277c0032a7113a6001958489c3000c8ca44df8006530a262c00328bd12ce00191a0894b000ca0244a180064c7224ec0031e49123e00192488917000c81340ed800603b2243c00318111216001862888cf000c8be444780065422209c00323a1102600185e08807000c6d643e380061f621d8c00316c10ebe001908a86d7000c90f435b8006171a1acc003286d0d5e001944e86a7000c448434d80060f8a1a4c00320fd0cfe00186648673000c80a433380064292198c00320a10bfe0018f8685fb000c7a442f780063d4a178c0031ead0bbe0018f5485b3000c2bd402180060082155c00300321b2c2518cf8854b13ac862821315f9096e75c8cb4849f0b3c51c42098aca503a0f7c00305fd07b62b3909a83b705d400d417783b6010a092c92f26c6298a08ec07d023a0d0409290470c060cd402193e90caa07b209cc00300322b6457582f124c6274a092c1ef00fa010c092811d06824fa2092c24f00fa3e4408e834102ee0b5c0f78f4f1392166c1048253006e18dc09292f70bfa18040808109082a10f403e8f9102ee010c30880630a4a04e412d889d207e45ca12dc2c91e2e184c57e41398a4a0cd403d861121ca1d3473f86d1019615041178845108e025c7bc900304b604e44f290a120e104e615295210272526a152c2c90e39096e2928ae915ba1c14571424f80fa3e441278f4f0412094c12d424f80fa3e4408e834105ae359c0f78335008601ec5d095691c0e093c1328ae52a020dac12d426585ae01ec57b8b3f05e20bbc4f0830315c9096e03e8f9129e604741a08d8d04b301ec50341ef80fa180c31b85992332215408e817700f61d5c29c82d7156a3df404291a703de537c63a84c90e6a3cf4a4e41ef80fa0b5c55a811d068221549a98124823b01f47c88fbf05ae047403e804304b20d3409081ef0c06411c31b859927ce38fc0d791e3166d096603e811d1f22010c19981ef0c063df41848217208e18dc38a81a1038e215409280c7098a537c908411d80fa166c31b85ff0c023114623851f023a363a129cfbf095907b67c5822a8337066c6f78ced03fe37da0cdc19b28e63b420cdc1fb0335078e6b581ed1af5075e0448128833707e46954177881201f4031914721be01f48a38e7480eb0b5c03e8109230605dc03a4143830a050c222844f17d90616228845d08ca2f9a0a1cbfb08b62fa2065c4cb09ae0f5420883d680eb3df410e919d0285006600c807512210246087818480eb066c48480cb128e0b9403a84ed0122094a065c19b121201d40eb80cb116d075e0eb80748197032c92c8900833701d40cd88b703af42cc49f419b80ea05840b1893b128e1c042769157108a214480d87f320322404482830f05b253840218279104906160b081631779048e874896681971b9c0af8163063a039c13b4091850e24fa03ac93300f645da00cc07501220cd403e816102be00647d5822a8033000c2b9801d00ea024419f800b003215942bb83350336))) (q (ReplayFast.packedGroup 6 0x13349e0867f162a17140fe4113809601ec0a0811315ed0506025807b00ea2c1c16490d115ca3e0459f876123cd044e03d804b22822b94025807b00ea2c1c12682e102822cf4a23811283fb012c03d843d08a2401c5954141852204e66a280ab1a1d047603d804b0d522cf205ec04b00f601d458391830282039c57282c905be018c2bc83270fd2406c05e8af70fd6400c08e833d1641047603d804b00ea2c1c0a080d501ce15e4164918305be018c19387ed20d2426458a8ae51e722cac45e8113863e2cfa05ec07b009601d4583831728162cfa03ac11d017a0cd41a0804b00f601f41648751167a2cfc38082d704ca46b457b88a520064e4c59988790a5a01d47849569099a0e2205ec11d0592232405e804b00f60b5c57b82651206052c4f082ed29d502f672b804b00f60c1c4f082df05ae2bdc9d787a506120c0445693be809702f411a8b0b046a02f40258b0d05921c047f893db02261aec296404b846a02f4025807b03fa14b408a80711606113c8b98849103604e414594231fae2c143688267251507f611a80bd0da5044e09780bd022504e611a8b0b017b0b5c025c0bd15f60eac025881f109241a40fe852d0296415406a813883fb0eac05e8afb103e2124834804b02e6035c09cc8f9023a28e403f8902823b01f4164811c817b012c1d580bd027207f427e411d80c61874464811d21cd07f603e8107003213b406b84a700c61d44a5383b5220a2ba459b89032142409404c845b164904e61d5807d00960b240a5830b00ea13b409c40bd875602f4296814b00960c2c03a84eb00fa0b2409ccd79110d02f61d58173020e13ac025807d00320b24383881f110e2114308861d1af21f4c03181d10ea20a9c16f81fd09160cac0ba404b875601f4164804b02722d14275881f110e02f442486250d7243144069069164e412c2218b1a8273012c1d58139274613f2025c13915f6012c57e413987560c0c09c8afb168a287457441398756052c181807d059213ac906813915fa1c0484a842505be186209cc3ab00fa006409c8377054904e61d5830309d601f4292901d10ce04e4a6b8212875708d457687210fbe14b21c2c849101a2114411806923660e1493383aa8fbf08d458582c90e0e1f7c5868cc50d762c123efc235161613ac164881f017a212435c93db101a41a43ef844315fd1f7e27b8f8514b604849c08ada8e4308d4369cb0b025e044a2e9c4ed17ad08ee427914515fe113c4754235846a14b411d832300f6174c36982e705d62ba47eb8b448da70b2429284ed264d1aae3558b248ba708ec11a852d15f60b8ca854235846a08ec1648b370ba609e49d9466b877656722e9c5d3064619ac133955d26c519ae11d8235166e0b249d94235847613b42e9872705920c7c33580e7245e1b4c13c8123046a018a369c0a301ce36ac52493630f46140a335c23b0ba601ec1458afb24b22ba22e9c5d304760b2457d8b4505ca3eda2e9c7df04762d143808525001a08ec00c82c9164a13b48e1939b0da62ba442388510d72039c18790d120061fcc3c2866b012e1c84412911b0c22187413c8b1900c624342e947df8d5600321a4cf8515dd08d600c8377059208d4903834904ce0b7c18f8b4515d613ac9068f672072204c35c8b65163508d609082c90a4a08d45a284eb103e0a1c42887f3104a003457e9259017a2bac35c92351f0a215c25642358a4a0484084807b05920c7c038866110821d3437f870b1cfe430c36984f70d7212b41ae82351ee62cbc8218b18846b08d48ab47c58d5a2bfa35dc01906ee13b4164870122ae2124369880d20d21ae435d8adb270a0b7c1a481211f0a2bfc7ee8b0a8d771ae400c83770212481491a812116063e142278aff0d5a2c2a353c0d10081186603a8d788ba711d4407452d89fa01ec29689e089fb01ec4f085d309fa279a2e9c07b13c213b416b89d500fa0064164888704261874a9083b500c514b608989e489fb012c4f242ad85022792089c04b0226207c4249069108a3de411d89d702e6035c47c8a3b055a01ec7eb942305222b6c13384cb14b62282156c0d715da4ebc08382ed24360b7c0988adb1606025c900423b903e08d642887f305920606143832e82272c3485989e6809713ac16481130096455c8d1885105d61fcca08832e82270b5c03e84eb0592044c4ea881f110e084c42486250d725484406906913b6412c22189d882270b5c03e84eb05921494380881f10de1b4c21288490d72526c312880d20d22bc4825844315dd03c639384eb0a4a207c2e9887d1089012e36a872709d614b403d82c91226243c4eb875b0a4a1c0406b817318862e1461286d3084a21144248adb01e21aec360901b106e41a46cf91e1022623e449785f51072062c3d8804b1add03c607882c91192275c9d18aec81e3441416b829704f2067c00682d700f60b247eb818b061a08d45858b07161a06043808895055a08ec58280f10fbe1862078c10f0032127497580f115fd08d603d82d71fae09e400682c9046a2cfc59e8701112a1b542798b3325fe27848689235012e2cac35388252a522c843f786b920961e041b0c0b9162908d603d82d71fae1d6c0c58279001a0b2411a87c5168a279427e83608f8b0b2485989e70e021b549cd8425108a2124308861d2036206c03191e1278650fa11ad207024201ec186800d046a) (q (ReplayFast.packedGroup 6 0x68c0138c9f03f632520d1ce4b03f639c2013c1a3004e19cc9c8885f0f6215648c041898cc602940bd800103b203bc20e86731906378402285ad1bca1d543488ddf0bea194442f886b033e069c3b38dd5052a06220ecc08500f61dfc6f5810f0d2204ac75191ba824b180c348858f2b02172a077c00102f6086407740fb8c0603ec8f9859912d6172a07dc10f08e201ec09583112376152c7b840ef80f6371c4308dfa8057335c6bf81f91ac900060bb80a70002087403e87750a5e099c1488e32800300ac0ef866308e2058409281eb0dc60584331802b024a11c40ef81eb0ac208740bb817b014e08643ba80ef09b20e34217827704ea076435782790e3e3c841bd807b042a1844217871f00fa025c23887750a7a19cc635823502020724030800104b2395412f8bc1124e03ec4ce8b0a84bf546ca4b4259a7b6548412c8f2327ad000603e807b0a7a0004a9093db124a09669ed8b97036a0b8c57d40019d9637b47628ebd0002380a077c21d043205ec11a80ee847b02140b0801f06a6457a11ac47100f60854348854f1f120f34107cd0d1cd2081e0588ca281df198c23884330a320584015812503be07ac10e817b043202940428aab0392071c10380ef04ee1adc1a98f290d95081e248807b0a6a08fc12f801f09ba00d42a5812c824b0e4c09241eb890a0b642f1869a824b17748fa402b82ee01f40bd80a70432087405280850cc611c40b0802b03d615ec26f8125090a0e4c2e186910a9e0a5c7c4412588e215ec26f807d024a1364865412580fa198c23885d10eea01ec33984330a3604ac97d8357269618547da8aab19160a5c092820700da38dc64d8c8519523234000c3a1000107ae03d821482fb0e4c922402b80fa05dc3ba80a70a5e05ec10c821d014a198c2388673051e05f434d879b0ba215ec0f58079206e379c6878ca71d2e3a540158e9883d7519c3d188ae82fb01ec10a807d0d223a8c238828f206e01e411e417b814e086410e80850cc611c43ba807b041e05f40f3869d0d361d5411a84330a3607ac6c9817a83d7198c2388775014a087410c80a7041e05f404281e70d3a1a6c3aa81eb03be05840b781bf0bba070400f82d904b208fc13642598a5e099c11ecd0f194e02c474a42358a6a132426c84cf071a17b40df81c109ae136413a852f04ce081ea328d0f0162329a0f5c4710cc602140be81e70d3a1d5434d8219043a07ac3148589010a079cac4870529aa02140f38dff047a18aa0f3c6d7040905f62388663041e02140bb81e7040e172c0bb866308e21a6c314869d0eaa021410381e7041e087403d8161046a4ac4a3c817d047b01ec01d803f11fe159430a8b1f257e024c681845705a22ee211ac471021e0daa107c59b0f5d05f60be957d0f5d081e0b086cf1bfe0fa426783930b3610542a0803f096503be2658b4c81770e6c1f48469210e03bc02680ba8407156c3be8f791046202a0fec03506a5031607380c483b31ad438a4077873601da0c1c3310e9905a672f83a11cd105060568c5e827302bc3ec4121835a06c46ea411d8d6638f2089d1a706ad03f63db81d8817b1b9c13b40b98cc6487203ac53b021213dc9fb848d1f2e029c051809f07e615ec29d810900321bbc223404ba70e1144442400d809601ec59e804b00f601d4583800d016727840a98024801b01ec02580bd2a8601ec0258075160e02cc03180bd012e03f43f7878101722c540068af70fd6400c19e8b210592188459f8019167a1d8408e926d249e0b5459940fd809601ec03a8b070592044c197400d8166018c03d804b00ea2c1c006861d08a20b2459e8761050e060c32086491e5e2cfa059c04b00f601d458382c901662b942bc80fd02422cf427986d92a520a2c12c412181fa01d403d804b160e02cc2bc8ae505922bdc170831f167a0a446cc86d904de048481c8f6716664c1c58a411d8592012c03d8075160e2b941708579064e1fb48348147162a13cc36c826f152e2f1c2728b3281fb012c03d8075160e02cc5728579167e0ba408e8af70e1203f208ec04b00f601d458382dd001902ce05e8097009601ec03a8b0712620b240738b3d09e60a1c0598b3f21721b5457b800d061e20942d28f6b2a521fbc59986b90f023e141b040b3809601ec59e80bd00ea2c1c0848931059205a418e812125ce02cc00691210fb616941108689047a0b1c5998ce3291a23fc31c40b380ea1b9c18e80e7017a00645bc866123e21c2c059811d040621349a38277052e09241ac81c900121a6c33591ec823b01ec0258075160e0c7459e82870456083c0c58817148a0a5c28140b38032081c0598484817b012c03d8075160e02f4089c287167902f6025807b017a450457240bd80f6012c03a8b07017a2bdc170870701fa0c7c1268f2b0fda41a459e829102721aa207ec04b00f601d458382c920162cfa05ec0bd009601ec03a8b07059243445728f81167e198482640bd809601ec03a8b070592018c05e812122822b942bc80db0226018408e8af7001a187441287eb0fda400c834871d213203f435c8b1509ce3e14599411d809601ec03a8b0705920472089c04b00f601d4583914115ca15e4164811302822bdc08ec2e1064e1fb4834811c8283012c03d8075160e018c8a08ae501b615e4164800d0c3a3e044128b3f0fda1fbc18b904d20d221dc8de86412132) (ReplayFast.packedGroup 6 0x435406c8e670e224cf20fdc019021e43541cf81ed8e22032a092c12505d60c8c0ec811f00f607b418690d52a0a1bfc38890db01960a5c9b18e328197062c065916b090a05c406c41ed824a556c57441eb836a1b549e4912c83b3109c08f81d915f607ac08f942528061f54083807b059a1b6c0e883791126297430881f683d7047c09281d9850e511c29e81b513a9069e36a8fe722f5047e213800113b6000408f8b1f05d62c94143932c823f000421389db023e2c920a0c4710cc64ba2092c42713c90466a358623064a4cc2000c4270001032e2b4855d0f750006065847707d201ec38f84150002368c9af40cb834e11dc03d81ed0282076408c80cb024a0b4472281eb0896568450b41eb9446404450f40cb8196179c27c811903b205040d381ed2822548427989e72566316444686410fe620943a1411988ee032c27a81eb003204620f5c1d90282069c0f6828709e607c40f58069142e511c95989f7111a402431941eb83da050423b81d9050e07c427984f50d4e069c03d81eb0dee4acc3688a170afa528c51141eb911622347e887f301ea20940f541f189e61ae49f6865d13ba27641ae80c70f3104662f38119022507660a0918513ad050603d847703da076410691850ce6050456d8477019607c427c85e7023201ec0f681d9041a461400c81fb0422044c15593db19ea368c01d957d083507c60f68477230a076403d820d03e207b423b918503b201ec1068afe82831c048c9809d0281084643c8aed00f64aba106c81d2942229c12290692abd076623b807b041a0844298865905a2565c04281d8842307b410681a70422031c91b828711e241a43f688250c662bf2108c1ed041a00940d3847700f614d412282d10fc630d4727854b042234ec77c86d1050e13ccad89528842302bcad3420d834e4614586411386da044c3c641ed93ca069c5a2918500f62c2c0f68701041a02747f18b66841b1c048c98ae883f711dc06584f90bce046400c807b0ba214c4122817d215204843e38fcf06de1ef432b41ed8e020bac0f685d10c6608440e88afb059a45ba0f6c2eb05a254dc720830d14f20bac83084210fd10506179917b11563fac453906910361b7c38080df0a6613cc14091c12326440c13f814121321b0404d838a83d7031c12241d983ee18bc9af41ab8e0e0a1ca2d9392834f4d5c26584770e9e47245bb807b024a069c0d581d9249600f4a45902a83b3103c6f541ab88ee1d3c065927d0032198434e85550d3d069e23b8b770e9e47249ab84cb1f1a15fc20a41258ba205f47c68214819711dc06584f909ea04947c681a702fb174420d4125a30a0a5c8c2807b019a06ac06584f900f213d40be8125043a0762092cc7b05a204920ecc4f909ea05f403d8d970a9615d20d5c07b26be03320becc7b0d9601e49ed92c3195d032e23b80cb0ba2106c3d9807b019603362e88214819711dc03d81a71bd6033489d807b08ee069c0be811b029a4614065807918f60a5c64982d12585032e03d879726be45dc34886890c4e18b423b853512d6076420780cb19c24bec1dc805118621dfc11883af056a13442e140cb8f2e1a244b5807b26be1a4423b853507ae032c2678f9d01dd033689d807b08ee1e5c0d3817d0236053406681ab0c5a189c344869112d645dc9af8c3503b2103c0f5877f010a565a0f5c535075e0e3c1eb92fb00a20ad46708c31046107661e983cf00a64bea0d5c07b1bd5033603d8477034e37ac23b8079227601ec3cb81a702fa046c0a69357230a0fd4339862d0c4e1a449af8dd7186a565c0428219043a1dfc0008d230356033468b92c32b3e0bac84741ab80f645dc29a840f1f4a0ebc15d893518f60a44718417d8cb205f409541a78bd2181c20d41a385763ee2066ccb3196e323c12d80cd190d007e026801e8283035c2799557222d04860b7821481df04e464d814118cd000607784710cc600049748755086e0fc4306851b0a3210e41c9839509ae01ec0b0812105221f248ba825d03d207ac35b86cb03130d5c095412180f60004a0b84710cc610e41ca84370a3605ec077917125d21d541f8860d0726135c26c8775024217848ba82670272324a090c16102ee07ac09081398272332a0bdd1bb025504860909525277a05bc11f8020824314bc1908267194d03be077866308e2000497487550ff245c4090412580f6329441e80af1a8504865248a3f041a26ca07dcdd52b2e07e467d40ef8cc611c400092e90eaa505c0cf8297033e31ec03c8502804f0484649400188e208640bd802701de00040cf82972aa103be0a8923e8003198c0bd800101de02940ec8125004e11c464d80a704320874042807b02c203ec2ee85e3038a15040c48c6b0866178419c8290831301ec0bec10f0efd03ee2388161285607a408780fb0d9e05f41f140fb81f6299a092c07b213a1a446f540fb8eea01ec29e908f2b3e07b466982eb036a298a077c02708e2198c000817b014e086405280850a7a058434d8aab0356180c36b810f01f603bc0e494671936423c53381b51c59009e2388663000205ec0538219014a02143ba807b02c2009c34d8aab0c061b5c3aa810f01f60724645946701de172c2cc812503120b4475c418994de26dca2b8a6c824b297c22b8a6081df0fa4316836a804f0624331800101de049433180a502f600040ec841d00f6))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c006910526a10266006875502a20d3c1a58301220901d618687530c7a062c0ca8645015101c64f381731689000e038853d00060c8c3ad807502a6363a03ac0b3064601c429e8003001a01d43ad8319013102de1668af28133101c72b4075816648d40598109227e025c038800309da02dc5a28b31089e19ec2a28845104601d457e857301322c9c291843f0dfa2c6c25f84bd130a4b0406386b91f0a431204cc071089e000c2e88099070a2c6a03ac0b3001a209403a40b780e213b40598109227e027c05180970ce6003400c80b700ea02e478088451092208c80d881b01962bec579890b120e1b5437d86f7087e1fd437e85a30d722bbc32584bf088e26c435e8af48197148c22d82e5280e4e3c59784bd0df902e600680b3016e01d403884ed021244fc051809701722114424901b20d2032c172870909764ab407c40cb80e22bcc578844f0ba20e140654075863200642bb817703da01d2065c09915dd02de03884ed0166042489f80a3012e02dc31d80b98032449c7858545087a113c58e8b2902262c42059c00300e20c8c29e8267220a1d6c71f409980e200342e880cd08ea09140be89cb0f2207dc063803b06ba1ecca25917f1daa026496289df0442087c917409d85d24e1203ac1770ef501c60018071167a2cfc03a89e1066e032ca508b2b013a038a03ac0710166000c191875b167a2cfc0068287288e2bdc189857502ee01d405c8b2a80eb01c40018b3f050e511c57b8313001a1e3c39487110222025c3198b2102121c4c21e8019083a11f420492ef0c821a64308807503d62cca071c2af0c662bda059c00300e22cfc191875b01662cac59e800d050e511c57b8119164215d431940cb800601c459e8b3f13c20cdca50864c8167000c0388b3d167e0a1c059944715ed02ce0388003167e02cc40089e08167515c59e4071800600040658427057d000e0c080e3167a0c8c0598003001a43640018317001a53640c080e3220a2b943308305209a086416882508007038c0c08b3d050e053c0848af7059a003400c807100062c54034859d1666051c57280e7063a48bc04f80a3031105ee026817a8007038c0c08af7167a006423a81ab13320db4975811315ca469c00141ab859a2cf40d58b3280e3038c0c08b3d050e053c57b82cd001a1984038820d0d964d84726420d82122cf400c84f725d61ff457291f1093a1c2c06790c280e32c840848071165611140068b1508fa01a47478c9b220a05ec051927683031d3c2138b77001a06044ec89e5282201a444b89d5292e16747498cb913be441437382b283031dd45bb8001064606045978b25163212e49058afb113e099a0c0c0010e9e038c91b81b50eee2bc20a7c9e128da2bda071c0e3220a060400690d9029d02f6940818b0e1602f471e948a829f0c8c0718181052e0c740738109001a4a040c5870b042a02f2071c20d09da455c42887f301c62bec143825b065d038e07182df0302053c073922f268e13b400682cd110e184410c81f6829f0c8c276915710a21fcc4249069041a099c1418afb029e2b6212dc20d059a06042769157109241a40a78ad923ee096471e870b250109660848235801a04aa0a7c14f152e3f7435c949b018e0d22071c4ed22ae21443f9884920d2206c42287cd041a08d41668afb26f228e407187a115b108d6276915710a21fcc194832304ce038c63d42159c7a04aa108c6e11df62102106c1810a4a14f419184ed0a86508c42887f3001a536419186e704ce20940bb41818a7a0604859820d042208548598afb15d22cbc06f904905963de43268556842b0c8c5979423060a135c96786aa842342cc0068211039608540068b250eee0c1418a862508820b4475a86951d6508561738ae8842338845f1420d830242cc06b939b108a3de480091a915f506064f28181001a198418a91a9217e4bb44e984cb0dc23bec0a790c32791060640f88510fe6525c0c0420b8b12123427b94e928361b8c1b98409278908061f582d883f743b419641f181ae0bac19690b70fd21fb4284901b20d255043954191802e06420f5c5291339076600687b4834701f430f416d8d6a068a050c03302d9010e050804283a3199403e41a7a6be082a0a0c2fd025104ce0b186af05b1047e16881328233111473440cb8232427400080cb1632047c0a091c908e24b820a0c0cb0232427458c811f034e130425884bd00022c941758db508ae05043cf8b37101a40b20d3c001023e0bac08c909d01962c648bc88a9115620a47f58b250cce050608f82eb0232032c5c7809702822cba08fc42713ca032e000853d019606d46d840cb8196109c08f82870a01047e2139496819701ec08c84270aea0c8c0bb82870032047c16f82e921aa274c71f871101960a5a08fc119084e000484e89db050e13cc380853d034e44340f585c5155607c208cc11f03b204640e8870102ee403c168862511361f040498200824b37ac10a41198232049429e811f036a109c4ef8125050e1b540ec8427041a1c0480682d10a7a047c0da84f504d2274c18681fa841b049408c811f0a7a06d40ec8427021e000403d82df0e26277c27a81fb0f3a1d9406c41fb80f608340fd877a841b01ec86a8711021e049c2a590c28233047c29581250daa0764087807b092a1b0c08c80c7024e153414381a712f2267416f861107f6) (q (ReplayFast.packedGroup 6 0x86c0658695087203544f08ae5167e56443e840d5800610c40b98289083e2772065c067000601d403e800d19a61a6c2b1843d086213b46ab817310924b5c4e940b380ea019c001807d001a17143488cd30ac610c4276920d103e0a2488540a3948a28dc89289b28127393c2558d0c80cf02cc03a400380ea0c0c03a8099000601d403e800d0032019c59e80d7298e0c0459f833722961b5457b810f01260d6c5958225162a1bb4825827929ea0fdc32d409381ae01d4a638b3f22962bdc08786d5001a2ccc9b08529255a1d8c7a8898f00c22a74a7a4067800601d403e800d298e0c04033834504e205cc2928b251886024c22d884710a220143c288fd28022cbc28383db20b2507404b8b1921fe032a033c075298e000c13c807f00ce15ac5258a4910f22e743c58a3880cf09e44ba800380ea019c4f0875511a6019c4f080750eaa27647bb8003136601ac4f285d500ce278400089db08ae277ca90878880cf000c4d989e509da019c144852522ae443c42480c720d2028c47c400381aa000c4f040d5801a280c03a400380ea01fc03e800d0006277c18087e7031603547c48da31de6549434685e71e52073a06ac07d0602062c8228f890712410477986af2291000e006807500fe30644f389e50daa13b445a88b9049a01f400184950a423c2c42288471092406c801881b06024114a908233231a45ec38091e104261bcc24482f50e36168c2c187e50c2e1dc2051c0d701aa01d4181801913ca037c4ef80e313ba028c10589d881c701d4181844f01ae130440f932910921ae440682d281bf035c03a830313ca130424a80df089e548499440df8a42125403a830313ca13b44ee80df13ce218c424881b2a424aca06fc751259502f61498346816b01d400687510179028e051846100ea003406f80e301ae0c0478c80f9016a43fc04b80cb068a09e42f240cb80ea0c0c29e8173019615ac3fd8b2e81f301d403e830101ae003404985e504f20d1413881731649038e03a830313ca277489388490f7226cc03a912710a21e1418086630f92025c88d40df814601d406f80e301660372071c0750166274a06fd10500ea003406f8aeb15d224a40b994d081bf04bc06ecfdd0861032e097827102e601c432f8afa814701d40068751014602f688294ba8147531c03ac003001a028c03a8b0100022c1c05e810f16161d6c40f8661235242fc387831510922b6c160881b04224f6c78740bd800601d45808001160e149406589d704762124834881b01460034585875b063e037c78780dd15b628ec07380bc81bf000c585807516020004583852504762124834880d24862c0c22786b927b6412c3e240cb80062bb403a8b0100022c1c292800d256a2c34585881f02e621147bc923315b64d0c94040b9801a4cca03ac00300ea2c2ca418003084e2c1a03ac0031e02212440d906900ea2b6c5858fdd1e1e2a5c57f86b916ca4f6a03ac0a3000601d44eb8109227e025c29e923516061fd478088451046459c1c384bd097e0e0c21f831901ce14ec4249069019628ec0c58b0b01721b9c3ad40b980062bfc2768f01109241a440d8847100a148c22d8913121e19cc7d78275160a09e496086fb01f21af424b85f50171032e00188f9161501d6780884920d2148c00180cb012e038c56d807515da4ad458690791616524451d40758006038c56d80750196025ca0b8aff0cc63c04428878508b61d4c8ba809301bd038e00180cb012e01d40518f01108e20144228f790a46116c8a19233161a2bb48a8830509ae4b8ca0040dfa1fe28ea065c00301962bb408390588197000c7808847100a211422d80df2802038c182830d0195037e001807501463c044228f790a7a141c09880df15b64c0c3ad40e380ea198c7808847100a211422d8003001a500418281770c7a2c348e68adb03161dea03ac12f1e02211c402884510463de4001800d160610a4a8b8641020e2bb447e830500ea032e8a78b0c8147000c00680a3160e00042138b0113ae427457f806908ae032c58182251615032e84e84710cc6153c64d92e90992483c0bd40a38006006405189d701962c343bb94a715da2b6c91982ed1ef22f8c4228b031e020ac458040cb8006149405189d7001a1c9c95a8aed021e032c581844f085245cc8a18641108e2b6c402807511fa2c0413881288197000c065846108b62bfc3ee8b008197000c05189d70a4a1c0407192b515da043c3939173108e20140898b01019650741ed851928020322089c27108d636e2065c00315fe14944eb800d0196049c06380691245032e00180ca81c7000c95a8aed05be0c345f18adb1606450c8c98663087a118404b8f5d15fd028e00181470146149411d88472006038c30881190e35038e051843d0006149411d884920d2203440d8845203613b40018b0b0226038c34c414780061bfc3809101161904660018b0b087a149411d884920d2203442388050d724f6c3568aff08ea3ccc47b8b0116060d7405c411380062c2c2e2910315b6529c58686d50df61bcc49793db0bce1f12051c0030a4a08ec4249069101a206c4239003108a406c08480191616038c34e869f0c22163c2e284c522062c3456d8701246a44fc38d8b030146027c35c93db089e1ab42238afe81c7000c3208661238a2c32066c353220e0082065cc2313ad02e622091388167) (ReplayFast.packedGroup 6 0xc04c40e38be21584363803b1df6030c0698725071102f600692ae8113003403e862f025501fe006807d017a03cc0448da303b601fc015814b05660b040d380e30c5e04940be91fd02661a54163876b03da094c2618b32834f03cc148861d042105f6006807d0c5e196436b4089801a01f40448d1a81e70b3c57b40bd817a0224015814b00fa084430e80f305220b3c4ea8d9b08a503ce006807d042218740018da30d0e18bc3b58253297213b426180f315e9022600681e3050601f4033825b0dae180c0be8c29000e022432c8003034e4d4c36685f71e7d078e006807d03b6019c12d86d70c0605f461480890cb2000c0d393530d9a17dc4298ab8817b003403e80bd059e393a05ec0bd13aa02f40f182c90a4a01f418182b3049e084462d8ad8859300344ea807f060e0d120f1c0bd0296275205ecbf5001a01f4108861d1b82369405e81e303af00340eb86d6837306e42f441ff801a39140ff8d02828f00340a341ed80fa1f5c2ff87cf05821d340f686c4858f41141b142c1867600aa15fc00d08550456006811506260b0a15dc3ed26250ab681782ac857335d452842b3801a393a158c10d156d0abe1cb84dd00b6170a156c3330e950a9e0069354834b16140d28fbc854b00341ce42958e1651ea149c3310eb50a460068e48851f08840fbc00d03ed0a2e00185ea81b3003406c4289801a346a0d3c00d0c02069c30180030c6d03c600680f0850b006416c424589a20912141c3430055066e006819a8503003432c427f801a024a13bc1bd2b3107a619981e884eb39bc73a86751ced01ee72292ab1c95005600a90830422000c1fa807b0a7a186c13a8277036a525ca0886c884ef0a14108427586361b9c087830522a225fcabd8c40802b084413a908300060c8c3ac83f50a7a0afc108827713ca1b5444489d91d464ddc00a4277842214f40da813503e22cbc7518f7284eb420c1fa807b04f20a1ca088275061a09dc5a282eb1cae01ec1fa827904ee19cc5c04277821e062489090bb03ca370c9d44275a106504414383a915f509c66fe8e010a9a35b2137c287164909b69a0812c84d30544015425f844246220face1103ea39120f3ce1103e6340a0d5c18d035501c60068070805701f40068071001a01f4112802b025304a4999810d03cd08966c48d7f03fe335a0e6cedd1fe63e320d5d39d039904ce720849919fd049603e826901f201f4abe80090c5e0034124824705f206ac03e957d006e181c112915481f3003407c81a7024a180c2cb8fc9026503e6033807d001a03e415d86530d6a38f432c40f981f201f412d825f001a030c09540f980fa096c12f80f901c60034094814b02fa30a409585a720624d4c89b80d30152099601a80ee81f3096c03e800d091a019c12f80f9095a410406180d1098e132c2668129068609943818413048e01f4134c0030ed50996793816c81f301f412f860301c61234006840f082230a428f82bb0d6a03e4154425f8a3a144428b82b90e05097678491830e46136c302425b801a0492128c1dd06ad091626784910f5108ee276906a8467088427442258d221a1a10ac10f09c1084e199874c8287050c6c242118006018a106c00d1a39082e001876083f31a6c29f806283db132c1c441eb8dd2170c26c912a83d3562c3a241d9843a08843a541d186a609da0e7c5ff0e2903c60788d02838b142ca778020824f003409341b38abe07a20d5d48b21a906a6285883a832b042424e4189862a2daa0a4c2e905ce26ea088c149022203120c0cdd521c237e20bfc2cd15dd05f660a8c3503f2309a0bdc00d1b4905d628b88a305f9053e0068d38828f305461a81ff188104c628b8235023312342498ffc8227003409440fb985a30540f98c3481f3123403e870308463ee2079c2cf110d03c672281f91bb5038e03e80df800655ea06ec1990b8503560d988b280e301c46bf40cb8892117c59540bf8c063f2a05ac03b0259026608792230a3d01d60968129006a0bf202ec59b007605e200dcc9f03fe317a001c0750132006c03a80b50676000a00dc01b00ba01d4038807c817b18bc096407187c235c200dc0710007003402e801b057a000c86a8711116101c603a805d00fa0034534833b1afd006e038800d00ba01d403e8a6900ea01f400d862f017a003419d812c817b006c02e807500fa003403886070c5e55f403f8037068e1a5407992be80e30174033c00d034d006e05e805d00ce000c03a807d001a03642b3801b00fe07641a2836300e203c421840bd80ba01d403e800d016a0cec66a40b580ea017403e80b3801a29a2051c00d00550176033800300ea01f400680b500ba01fc051802b024a180c06583470d221a540e3821901f602cc05f80bd066d032e10b81d1038a071c2f391b0817f019c0018019017e274c4f089e509da4dc49cd80dd25ba21244ec89df20d211d41f340bf80ea01fc001827115ca2cfc05f8b3c814701d403e800d01463f843178007255e1b5a051c067001a01d402e807f0146000c05a807d187202cc0d480bd82e610c2059c2ad13a5028e03e8345043a0bec698803703ae18aa02ec07500fa003402e81750d8e4aba02ec0750006003409286030146074402e80bc814701d4006812500fa021467080ef25e21a5467b405d8006019c05a80a300ea00341498345016606840bf805d0432))) (q (ReplayFast.packedGroup 6 0x32c21d2ce59074a39821eac5ab00c50f3614c8e3c855b23541948e9b05590cfe28a850f0a3a1cc2192c3d50095076619f83cd0366076419283e7887a1f8a1e6c3cd03650cfe0d9833f079b000c11282b30a9a048a19fd57b03661a5415941d988221a4c34a81d8860311d402541d988ea0c04025417d8e6a0ca2095c12b079a05f2022c0450c9e1c9c13441b38256052c058813280bb000c02e8341052e0de46cf414384b6165c1d540f7867e10ea052c695065101e600c8d310a1612040a1406d8666076202ec3110366096c02e812d006a01b403c83e7014a0eaa03cc41101ee01e21f3d20900f101b62a884f900f1017618881b300ce0434213806d07ce01740338d31015208840018da907550f9e10e8d3080bb06cc12d858f00ce0c4402e817919160bcc165833b059207fc00a8a3e82f30864698406d8366096c002806d014b165c2cc817880db0c4402e810b000a06cc28b810f0a3a109c086812d1b22019c29a8d31043a3604052822104b6180c1f28ef90e9a13e40368c6e87cb132c8cf855107121a5431a43e383be0f868cf832a836704b405a95031f3e02d42d08179a7da09b202ec10f021a04b417780b500ba05e40d981f687b70ccc13443cd874a093a1c3c2d1070d073631f81cc876b1234a2843ab84b63a04033439fa8ce012a037c06f00950e760638234871b0e34025439780060c920bfc61d02fd0e4e27c804a8717088403343898ba20caa015c02b08fd0a4e0158292855b00ac156420b8056082a1c3c02b27c50e160158a4c83b300ac0ec4383805652221bcc02b18f50ae601582b884cf00ac133406d805601b21bbc02b0e950dce015905e86d700ac839436380563e3a1b0c02b27710d6e01593da86b300ac9d6434f805623121a6c02b1181054e0158152869700ac5df434980562c021a3c02b16050d160158a08868700ac5e4434180561d8219dc02b14750ce601589b4866f00ac576429780560a5a19ac02b16090cbe0158b0a865700ac3ac432980561d7a193c02b141d0c8e0158a0a864300ac50843198056275a18ac02b06410bee0158b0c80b700ac027805b07c90b6e36587bc857f1b2c3de8b528523368c12d427d9a8202b4734425d83ba07da0bfc2d10521049e1e9804a824700ac3b080b304fe1a1c144411f87d2041e92b804a813b07dc03380918b3618d2025c211024e02440258305023e2bba048c11f024e02444af404b820e00ac0938673013a0534025876105f5012e193809d029a2c54025817f023e2e2c27582d102450276015811f024e19cc04e84271e760b6c12e8761016a0afa08fc107023e109c58a417f84f60c9a08fc32700960b8408f4107820e276208fc27d1631012e0258adc820f00ac1938127009619cc0838b1508ca3c0c0bf884b10ee246c5a48315060a2b3c7b04107864e012c08f831917162d74083827b25b10c66193804b246e534c5a4411f81ae0c9c093811f064e0c8c2798287024e035c025867305ce253c18282d10c3a0c64877829116b6031c3b58e1c86470c9c0258b5d05ce035c08f81268097012c093c09d1635012e1938b19024e48dc57783231622049c890864100960c12191cee315dd049e19189d9029a049a191d38113b105fe17185d2824f19cc19786830906052c1958322813b00ac194817f021e027409380c700061c9c19387591ff216bc58993311631027604e832682ff05fc213802b0e4e000c3ac832913b20c9c012833702f505fe193817f06690cde19382cd17150cd601580030e4e1d74194817a865f2c54227923516210cae166832686532c6419489d928ae0c9a194c327029a0272193c02b15fd027658c8b15013a42cc4ec409daa7e2c540848211013a3c0c9828845169244fc91a8097064d027604e90d1012e4b542268b10813b13ac04e8adc864f339c588432580561d84159432386461c3c577432380563f5486491f0823f047c182431985a2169206ec39701b90c5e2e8825a861b0774033430b838e086c033409f813e07747a14283821e0a0a175c02b160d0a360158ada83ff00ac146415183fe398a07cc2eb167e0bac8598b4480ff0064007800726a60af203ec51b046901ee063812c805701ec03e80f90056054403f929d04d3000c3ab407d80f601f20f9c6710b5501f6144807c811307cc70b407b84d20222006c00d00f50c2600691fc8253003409441f5801a07d2112c00d044909b6006826c84bb003412e4307801a341207dc00d01f50c0e0068c16828300340a04189801a062203ac00d00e904860068120816b003405a4301801a3b3217fc00d0e510bee00691da85f3003471141ef801a07ba17ac00d0c1d072e00681ca85e70034a2542ef801a1dfa08bc00d022d0ba6006877885cb0034acb42dd801a1c32151c00d05450b5e0068ce882d700340b542d5801a5522169c00d29d90b3e006948a8597003425b42c9801a365a163c00d2a09068e00681a2858b003430942c3801a0e7a160c00d06990af600682fe850700341774253801a3afa127c00d1c8507b60068ed283c7003461941db801a307a096c00d0259069e00682c282fb0034723414b801a39120a3c00d1afd04ce0068cfc8257003464a4125801a0b12079c00d0579038e0068e308133003461b4093801a3b1a044c00d00fa01fc0878089028e024c14182c1017a038c9588f950a1e) (q (ReplayFast.packedGroup 6 0x153c2778152844707e4001866d065508060fb81f903b708840774191872613d41bf40af815e106a0b3ce3907a638d20abccab0156351a036c1df00d9051e1828064822f05dc03240ff814e0e72046c4930a26145c046802081d3087c06c40db825a18fc056c03d04d9028e056841e81070e3c025407185a20d1a022c29903b1008e1d1805d0146008c038822502e205bc022842300020df41ee86971b1d011603880db18de03a40418d8b004636246b68673008a363a038c02303220e8a011c11700ba31bc1d18d8f07ce018c0a380831b1603a4051843d1a62006403881f7044a23bc042817102de06fc60e8d6d19ae514c0ab85ad004617d407f8ceb1b060ff42c38167251e1c6435194b91b19059e21e8dcb1f920874a2a904105920d6a07fc5351b5210846e585b50b6613bc77c40718d0e01c406d80fe828f0e8c0a3808302ce076c0fb84cb1a62363c194821d06ed076e02e83a30106059c051822502e205bc0ed8d8f01d21a5c69881f71c26006414984cb1bc609a20edc5471ff209b20b3c3a302ce064634a8d8e82cf0e8c08b81478a8e363a08bc3411b1d03fe6b88d6d056e335a041c0e9014601741d18d310032045c2cd868b0bf605bc1028d8f044e36040b380cd01060e4c1a04083844e1a2c2fd85fd085a020c162814701fe19c42dd8324819b1a2c2cd84112509020e06680650106076c14e8c1a810710b40c88083002e0c72041ce0b0d16092401086b5010640c494241919c16004402c80550486098477341679a621a2c2cd85fb0bfa10b41cd85350a8e0fcc09883e51f85051e39a8739032234040d34117851e34c2074cd3100ba028c07482190b3601c40b781471ae234c402b80190446063c0c58d81022e0802051cd3100ce0864698806701b608846c58d6d1aca028c63787a701b6059a18ed37f01510a0626684d9079d09960258127039210ac76e423988ca2c82101c3411b71080614e806483fb000c3434179872615420b5c8a300ed03a60bc81f681b7067c02e40cd82d602ee0798065866e033405d80db0a7a000c0328062819b033405dc0bb15b1033619b80db084e275205dc33703fa03a406680bb1a4a018a05dc0bb019907f6066842715ee000c031840106e50336108833715fa2bec066867306561b5438082871112515c7f181fd029a2bdc2328b470c922bcc91a8ad883fb054c1c9854f084210244fc937713f50336339832b1b1d02ee18e833701d2033405d833703fa2e541008024819b0cdc05d831d13f2005407440bb863a275419b8673019a009405d83410806044a05dc0d7040601a405d4203872610842a84201863a2bc406689d483fb005419b40cd866e0c7406680e9865a2bda066c0d7066e03340348c3f0177080c05d8b9e819b0e4c21082390236033400c841507d2144c20d91a725260cdc18e81fd072203a405482d105c907f6373853907a207f426e40e9a34e0e3c1c884a106ae02a413282da819b08e429c836d007a0dbc0748019019a133c1c783310a3e0aec16d8200819b01fc3738539019903a61b786e70a7203a41c8956b09ba12441d842398dce14e41408019046a053c184810b06e200841a98238880714748e5431d8dce19cc18e842706ee2bdc200c4ed22ae212c43b842715ee119427d82210c821a0430881f6873b0fa421a43878a524852196cafb2166275218ac235025a0b9e084815284f717440314239872213720ecc38703b107ee30d821081b72bdc00180da82b71b9c18d840303161abc0e840af8f66096a04bc38f079d019613d82e7065a08e45d582e704f60cb43f48f79171e026c04b87cd02b61fb483487eb100a2e4c11c92d9020a040c28384ff020252d4097824d073a43dc0fd84e700ca02bc0558401172a108468f84450629100620284010b0e0d4462a4445973e19bc221c38d087108ee2338021072248f206dc0db00c609ec11d80c70a7a110c0a9812c8887018c13d80db0476031c12c41878b16061a135c26b0d66091a220c393263d027e1f6809e886b0e3421a41758a2205d21dac5350769016e074805a84670584119426f84de0d2205bc0b7068d07be39982b283230b1c0f7401d803a06421cdc39b09050dee1cd837a86ff0e6c1bf43d7873617ba025c3d700950f3e1e7804a87a30f44025437586ea012a21fc46f00950f061e0804a86db0db4025437186e2012a1e1c3c300950eee1dd804a87730ee402543b7876e012a21bc5e7009510c62ef804a885f176c025436f86de012a1dec3bd00950f1e1e3804a87970f2c02543c98792012a1e2c3c5009510ae27b804a87230e44025438f871e012a11ec6e3047910a60bb8124884b19cc1a0442388f2012a210c473009502b62108c61015a31a2210c0af0162333220fcd491a3e02ac65d43d38cee38ea1d3c54d02590e96288823484c309846dd425184a20af20f3c1e702950e8e6378d850162335a1d0c3d300960e8c1d083a519350e861d083a719310e8e1e983a300951076a3b83148747398464e83a31cb5006e00d81d883eb07d473144139e5a012a204c46d009509ce0ef8066847f1b8c01b8017047e09dc139440789e227ac24d433985be4d3c82282b8835b55ec0cd40d5865616aa013c02701aa06b464e42ed821e0492170c2e105da0ce21fdc27504210fde15e825d06ad0fce0ae80b502810fc614b83791696) (ReplayFast.packedGroup 6 0x54c004823a812707dc0278edd007e0574128407f809e3b742d0803f06fa1ecc0ae806f07ed013e3d9803f0b4201fc049812d046a0424057806f00a6013c0a9837f1ec6565432e40af815e036c20880ee81b7024c11a8109025a054c057812d046a146c20b80cb8a9a4622057c093046a04241d2812d000601fc2d0803f026205740a981911f8602bc1bf9595095102be210841324a2175c0794093800601fc2d0803f0f6644dc251849f06da024c0578411022602e4011819f02ba09dc026817503ee047406583e30aa5032e153815d07362e24827821f07c60ce472b40af80fe024c89b836d0006018c2318d848127046c03f913706da127c001800f0b4200fc098815d018a036c0a68467027204fc049840b0736147c1ca8b8902c61372049c00300c601fc89b836d08c6127c2d0813102ba024c1f483eb081e02bc065806307b60ccc7748f591b9616f4775409382ba03bc451809302f9036e001807f226e031408d849f0b4204c40ae815302ce153c06d8187033605f40c9419b800601fc2d0813102ba0fac07981939f8603ba0c3c54f02ba20ac0be83eb01e505f620b81930a3d059e0a980c5023601fc89b849f0006018c2d087b302620574208840b0a9a147c0b381c1105609d40b1c6b102c5059e0ae81f70c1646247e186b1066605dc7dc413b89ba147c15a873f017501fe2d0803f02ba0af403f837f06ae04ec2e8825c827700fc03f81672a9e421c0314009827600220b3c15d007e168415e807f06fe0d5c208825c81070c7c194407f87e600fc0ae82bd06da4b140c3807f08420f040a983410012462203fc3f3018a00fc0ae82bd07e60db496282fd030e059c2eb817d20da01fc09880831f49064e35884a0810700fc2d0815d07e6020c0774009827e0022041c36d0d96064c0c8814d0826020c054832b076e413c9c141938682083a041c0630106012c198838d065607ca0bec0630f661684098815d03820f141dc80c51f4a1374358816306660352062c53b0189059e01f85a102ba0af41b6818700c6034c03f87b302fa1f1c0b381c1036e08fc0c9416780c608046b481f701de0b6c110826702cd061e1b6906d0b421ecc0ae80010ba20c0421b81f70d4207e40be87c70c120f6c7e786b682fb02bc20b83eb0509058e7a685b905b105161d684af07650446110827481e70ccc19540e785060192062c53502a502ee3588fb8814f00d40ba408b818a022c03280bb02c2002426d84d909a6133405381e509dd029e0b680352311022e04580a70012039c0888299207a03ca088c08b0012136426980e50176109c26d84cd02c214ec12d803b09de20d41ec8f6d0d1e05f2072c0bb02c2022c00480e509b2029c088814523121a2434a8438828b00d4aa7843f10690446004808b0176029c0b084270d0e4e9c19482892312077401a846681e70504159408b811602ee05d800909a6042429d800300ce07dc2cd8f988117002407980bb0116002407380c109b6136426984cd021214ec28f824b018a058415991891c5e395c01a829b09de01940f080032af609fa062c427041502ee00480e70182134c084853b0176058c21382a702760514233803b006a031408882c30ac2070c0bb8003017e066a0a2c2bb04960ac205dc00909b6136426984cd028a072c153813b056602ec8c48e2f1cae00d414d84ef03ca019205dc187017507ae2cc8fca8387096c077869506810516084816d028a053410541ad82ba082406c416d801203ce09d82a681db022c3c381f6801300247fa820a8013042491780f3000e002401d80ed02da070c00181ad02ed070e079803b00cd05b629d81eb056605b40e1851f049215bc99741ebaa9a0acc0e1c14100c9061e0f58a1281db03cc01a803b001248bc08480ed00cd05b60328e0b038503b60e5853b04b60a242e382b3044205dc10c80ed00ca050442d816d0486382c126903102ae061a079d22f044601940e58227040e03ca113c17704fe18bc14442238566395c0e5829b1c5e081e06187828397058c0b082c700ca0a8c0e581eb853a0a6c70f41cb82c60584163806514260a8a0e1cc49053631320c9d10504ce3d6a0abc2071a19050672b829b1c5d04e608480cf01a2006424740db8006024a065c8a301dd024e113849f06da088c06880cf091a02bc00c806301260d841a0832b01b6109c372811b076a118c39a870f0e6e3c9c06583d7268a05040df81c3220a019c64d8139010a0d4a0a0c19304ce48845ed81568197118c15780cb03d6099c8828ea128ca173c67840cb9fb2065c0754093844e127c2a7806306da024c2da85b10d9e032c7344093844e127c031836d01a2123400c8261028216ac2a780630b7216ec049910508c6315c26e80e702a5024e2dd85b90a9e018c13684631dca024c62b8ea70b9e13741978b3d01ce504416681cb00c909b61338eab1d4e173c22f8b3c84c3018c2d585b908c6349c62b88a31f86326c0558d50844f088c820842b27da000c0318341044b118c73441879dda381465f8eeb030e37ca111c0af0ad23efa057c41b015e096a0abc1571a2102be11185b1015e0064218800300c615746d18131037e05bc0b3837f24a2105c13382350a1a0fb424f83532689088e12d8da3015e05bc098855d24a2105c089823507da088c0fc85b90b76089424f837f078a076c0fb42258032)))) (q (q (ReplayFast.packedGroup 6 0x2ce2e8805a815b1be40f581268113022468440a381e21a1c0f340798a26105202dc05b083501de0b48e6e80bf0a4420d40578532525c18c4051817e02ca025c0130072061c1bf40418bae12d201ec8a32a9d009e05e8064800b02bc00780050016009c01c80a31915009e0058005033e003c139803d0082065c02581ff004d012e0078005001600f41398041032e01440cc819f009601dc1e24051833e07fc12a404b815e002c0988005033e00f42b4800f04e601040cb804b0b7e06642e0856d09ba019c0ce80c10579012e0078493033a019a020c56d033e02bc098800f1856322c0d08e13048a01042e1816b071d010637481fe807b002c002819f001e00f40d081ff001e002c002803d191602bc0988273050a124403380410462013411e4041801e002c00281a1191630ac05781f902620c6c06d838106fa10ac1dc8262807b003c057800b0006018c098827302be032409c80d4801700140cf80af02620a2c00580af0262012c1be8de9007a00140cf800f0ada0102025c005033e003c025831707ad012e0078005033e02bc098804b062e17aa025c3c70032003c01e8005033e02bc09880418b6e10bc4f881630559002e01e8005033e02bc098800f001600e4051825b02c627c434882ac807b003c002819f007a010400083d708260e2412d4041801e00140208de90b6e067c1bc829703010106002819f015e04c4145403d803200140cf80af0262003c139803d009601042db82d90bd61d3c14a404b87ae00041be4041815e04c4002819f007a0f1c1db8163015e04c40c8800f04e60ccc11582310426245c0ee851900aa119c21980a8807b003c13983330072096c0b18571251a0f5c1b8401f8d3e0f52002c05100ae08ac05780051c4a003c139813103ba007c01e83330272084c06e8357059d007e02b80af000a04c4712800f04e6007c1678213007b02b405780db03f1007e0288057045602bc00281f90262389411881dd001e09cc122801f0c7a01949a585d10306018a00fc0af001e071c0e48039009a007c17e82bd0096030c03c910526960744062840f0dd205f2002c14100a2015c11581dd0c7a08c471280af0262003c1398193007a0edc002848d03360db41ba804b004206a402a80ed008213542d9848703460bc408d84a8808301542468f631f8614440884005815e0f1c0d983b70262064c007825b00ca00149a585d10d9e02a402a80412ad61d34007825b269602bc1c4820e80830ccc243892d01e6017a002c0af036604c40c9800f04b60e940a7807d086602a40028fc307020ccc243892d0712017a01ec00f04b6050402880570456077411880af026200f41bd816d0ba216d46e5403d815e04c40288057046208ac0ee81410326003c12d8e2504e6066c01e83a5095208d428d81a305fa02a402084330b6a0b640e1c0032711068e24680551f864d1419984870dd500f624680af007a0d5c08d837d00aa016408880c50ba2137407991c883370b040268022832713241e1816d093e059c096416d86f60dfc36780050151059e27a81528283014402b823102da096202fc6b30281015e02880af001e09cc02f830d00ae059c0b1848d026200e46f4837d03f210ac1dc86350d3e109c00c83db09dd059e2468109001e0c3429d80af054e019c00c8235027a04fc12d80ef06ae127c20780530275017e028805f00af003c1398163001e019c0b080af026200e48fd837f070207e412283c50772174402b85350a9e03cc0ba84dd258a08d202bc1f9007204c402b80f3065205d429c87371f49017e0b18039001e0c34057813104e60064033804b02ee0874010806502ce37a41be805f019a0b920b3c019001e096c05781310ba2059c8e4818781e620aa0b3c00f04b61744057816683070334006416780c60db423181530405058e0078067015e08740774051801e02bc05180510193085c03340a38072019c10c80ee80a303240af80af001e019c10c80a3057a014407740a3801e019c10c825b015e04c4186815f02c6063c0c6835700420bf4046837f269601e4060840f014603141dc83c502fa13720b1c00f00ce086405793b70145036e1c4805681930b7c0648109011608d2064c0c9032e063c51b82e101b60192064c2df02be02bc098800f04e604e4064818b269e05260bb806681930b7c15c82f7019104e61998182826316642c981f881b70c1406d40ab9a6e32240558cec823b04240898009046904460a9811281b705241c240cd859a0cea057c00f05d2096c2cc80ad80060eaa049c51b0216071203fc08b02a501e6056812c80b7003c12d40578bf20f5201fc45d0471003e02b800f009e46940ae803f0b423b741be87b30262000c025805b00fe01e403782c080ff1e0c0a9405ba50a4e24116822f031a062c17e824703463e6202bc057001e16840278edd0262000c02d405f872201bc0c6826480b714d49c48f990236387202bc04f1dba168401f837d0a6a003c8d2842b0f6604c40ae82c1039a154c0378695019a34c402b8fc304561cec195404b8022033c15e400f80fe013c76e85a1007e0df421587b302ba07dc049800f00220e440258063015e036c69880ef0b52153413a821b00b6017a06dc53500c6013c76e85a1007e0df4215813102ba3f0c0ef80f3077e0442057c00f002202ba025c4370096108c057c3150046) (q (ReplayFast.packedGroup 6 0x118c000841b06da47ec000801b01de02c41108d070cee3422052c12503ee163c06680d501f60c0c08640498002012461e8c3b014a0b5c0fa815d0b2a033406a810c814b012400081510107163c05f4049827604f401bc0a5010600a4000815d040a013c01d841500f24a4c8d3850d009200dc01780c301de008413580091f86059c836413d822e019a09dc0010836003c08b80d882730e4c1e740038ce6000a015c673005502ce339891e80c702cc03140ad8ce602b2051c6730145012e339804a81e719cc07941318ce65632095c67308f504a63398366824b19cc0d641238ce61202032c42900c904861768064823319cc0a1411585321072088c673067d043e3968064821b0854032409d8ce60272048c6730121042e08a8064817f19cc05f40f783120192078c6730f9d03b617f806481d719ccabd40e3a506019206ec6730bf5036e17a806481ab19cc3b940cd8ce61daa065c4a500c9032633993f6817302e403240c58ce60daa060c67306c502ee33986f8816f19cc15440b58ce63e62055c6730d99029e33994b0814b195403240858ce63f32041c63100c901d61d7806480df0b1c032406b8ce62b2202ec6732955016685d806480ab0a642f040518ce619c2024c1a700c900de09280648053043c03240178ce60caa009c6730651001e18980648007004c07988a28003000c00b800100a202bc00c82dd000e15342a3811305a604b42e380f3014d001e02880030842005c6a982dd003211a40008535188a363c2a4800703ee019c2e38037038206f4aa7803d03560ccc2dc891e800f000c21080171aa601442348d8f0a92311416e8019000214d4003825b024207040b8803d07f6087c2dc8364800f01440bb8003002e363c2a48c4505ba006420685c7000e015428e81e8800f01440578003002e10846a9801905ba11a42138007188a05dc20c82cb00aa154c08d810b040a10f402c805d031e00a4a04817700ca067c8758e792a420d6c1718e57043e012202ec003084211a42138017000e354c0288c450a6a228c057802905ba067c000843d0ce20e6426e80eb031601266a08e5f1bca09c40248e7680b3354c02c86e3220a03b202cc4a10b661ba488293a480ab108429a8113046a40c42a48035007a0ccc05d4007809a553c00380a8802f000c02a80170002108402880af07ae0fc202ac0030a9a005c02e402b81520f8477c40178006109c23480010a6a01440578019002e15342a382d305f20b542e385d701e61bd200bc017005601440a4402b802e000c000842708d21084028825b00ce46242e38085043a086405492a929fa004402a91052256372a00bc0030002109c234842100a202bc21e815d005615342a48017054a18c40a785c700b205bc15e80630a6a01ac6e591890b663f0a035c06500d6173c3c9806d859a0cba035c0650256015c8b480b680b3014400b863100ca000c2108379052e038c649806b0199005e01d80030056152421080010a6a014405780170832144c02c85951b964d147e490412589016600b81f70056000c2a6800100c6097c13a40178006109c23480590022005c0548003019600aa02cc0030a6a00ac08d8051023240c42e3803b015e034c92d93ec80570574001800100a202bc08982d3025a02d408582fd0b8e175c698805500b2364489b80f31ec5000e001801900560174037802280570c5403a80030602054c062808b027a00ac04183c907760294622805100060c040368075062a054c062811b011604f4015808307920eec052831f09ba07dc2e3903104ee1ac471f81cf061e099a052c3290e76046426e4083a3120c04041407580da030418a800301b201d40a9808b0056032405280aa81930c0402880af07ea0f2c1a08df119da37446fa80810b063e0a03ac003060203041a08d6a80db030400c80030602014405780c905a604a42e3805d00de34c46b5806d071101be037807481930c54001830102a6031408d808b027a00ac18f821f01aa0ca48c483cb07f503060608153019103060b283150006036c06080d881b70a9c18a808b005604f4084853b0006036c06ac40d01aa029618f80a481b7059412d40d5a3120f241dd8c45027503260288003060202bc1fa805d033e05541a08db28183014406083f50a760424045831f0192163493a40c9814a019402880af18a2094c71590310542073c35a8e848183030432a40958b2a096a001c051015e000c1cd83e90832171c21e80c901aa054c0848235011600d416f813f2a9e004c1ca80db014a037403282b3059a0bac17d8525012a0cba06ec051015e000c1cd83e90832171c06a8153021208d4045813f019200d4aa78013072a036c0528537061e0374033827701db099c71f40dd988a0ad206dc3e90e8203dc24885a681ab032402880af00060e6c1f48419025a00d4aa78395009a10ec6c7866f014903260118051015e000c1cd83e90832054c0848235011604fc06480a50e6e1cf43a440c982a6042411a808b027e4622028c00300a103060a983130115014606a80510192030413f832907364e9c08840d581820c0409140c980a2096c06481f68183014412d81f70182032628d810d021e55fc31540c180a2044c2a6827e80a3000c00c80510182153418880b903b204340eb807505de1f3c9ce40c18006048a028c2890b36014205ec0030655) (ReplayFast.packedGroup 6 0x168c12f8e76803f1664057804d003d003e02f8e6f00a6017c007803d0b3607f4048804d04ee17cc00f8c4720ea0acc73c8d0d188a386c72f808100c6008c0378d5f035e00c419a87f7059a03f203ec0530c2200f2031d04127da0004215405f80a600f4031860300fa017a037c11b00dd01f60df806680a7014c2c88fc9051606fc051405380fa14d414b8053017a028c0ae859f1482496c3658fc7220a027427a8f6d0ed2056a029c0a3134e014c7e3809d231208841fd407d815a04b4167807d074a1b2c1738c74815b082c00c86cb019e03448828d8f032a054a055c3690d861762000c00102620842054c211000204aa053c211000204a2052c2110002048a051c2110002046204ec001013a0842048c2110002024204fc00104dd025e0008382812b1f0c108408d8002037a044c6470421021611b82108107000409b407f91ba084203cca3d042101de5bf821080eb084400080c880e7031410840718ede0842037c211000202d2035c13504210196419821080c70004053821080bf0844000808480bb255c108405b8422000403540558002070a029c21100020172028d3c70421013e19e8210809b0844000932480974d9c1084049a52a0842022c643042101060008b26807f00041a4403b8002286a01cc455042100de22c8210806b1174108402f80a20842015c681042100862e48210803b1734108401b80022c8200bc6850421004e0008b24802300044ed4005800a0034000821108ba0d22006c001042203ac0bf400584220004008800d000a06149d38152800b08440008011001a118c21e814d0726005c1c6866f000a041c221813907a20fbc05380950036004c10e802f01b1006e00c83328027004c3a6401784220004228845d069628645f59237028d004e28c810680230844000803f0422118c21e8393002e153a006c211000210f4232846308ba05e4590400b806a44dcaa7400981160b3a001c0c7004d000602480090002003400783a10006003401080010092003c184803b0836171c03c80410021000e006801300420004024800f061200ec20d85c7252601e44fe85a7234e02940ae80410a6a084400484130726049c14080f3000600ac005827706ae06dc00e906d04520454032400d8002012401080410a6a084403381610036003400280390716016c2e381910a9e03cc0ba8235008a0ee40258037011a0902025c00d008a0db40248021003600e4000806700b6171c0c88161008208442a780f302ea44dc11a404580420004006801b0072012402d85c70322153c02082110096553a006c01b009200040108041083601e418485c7006a0034008d54f0022011427a80d2808b008429a82110002000c2a7400d801a0004010801b061200d402480670836171c03c929303ba05840208535042200242098393012e000c00584a106ae0afc185400d8042000400d8309006a0124033841b0b8e01e49498161008214d41088009001a104c1c9809701e6000c250803701860aac35b400d80120004108804900ce003420a83e900360c2401a811703ba354c026954f031a08c416f82cd000201240098309003600d4aa7800900ce354c0c681c704f210541f480c700c2045c10884f101ea4d343ca8345064e3d943e5401b809200240008045000a0e82005c00b0002012401080410a6a084403c801b0611002e01082110826354c00540218026082c0a98d8e802701240098005001e00841538427009e030413d80e8802700840248001083609ec2138013063e039418440218092008400780530002002403b4053800200240248021003e0574007841b0b8e131403180ff016615a40248021014a0004007929302160c241e681ee8043012408e8427013e042418a9189006a0084119806680430024000801e803b0074a138020809f01fc18a404d809a02a4084954f006a08d2024c2110012000402780a30092019c18380f10cf20224006404980020124027c00100bd0126051846308a2035400480bf0c06166405680b7234e4a4c1848281006a0fa417980550092004402980cb0272054a024c0190012000401080c300e2036c028800c808b00040ed8066807b39e415987191ce900de1868020803700d400180728017000484340098422002c0048001044a104a004c01b001608440008e6908c6055c1e38d8f061200240a9401b8016000413e8d0c8017006c10880370b1e002c04180bb01ba0004033822d037249f200dc211007a00dc005808301f6006a01ec5350a72004a00dc0370422163c005811101ba006c00080ab0576042401e811f08c6028a01ec0a9009a0112005c0370b1e08440008041003203cc0058067009e27f48d380792526105418481130b4e1434037803d01de002477c400b80ea0004024841503b6002a03ac001009210541ae80370c2208442e28061078e118c0a2880d10ea19f432080048093084401b858f0032000402080f30a2614341f683e905e601f4024803d00df152c212403d806a03cc01e8003077a0d5cacd4049800203bc00484250a963be201bc00100b6006c00081f700aa105a00dc211006e16c400d804908c60004058853707d219a41c6933f00de00a416580748163006c058803701ee16c4000804100a100de058801b0002001420d803700cd02c600d8116814b000400782050835006e02480a50106))) (q (ReplayFast.packedGroup 5 0xa40028ef11ff2154c1918065072500063938001001e0e4c05e8552800300140008039001602a46c2400b80021c9c053807280030c64000800b001f00a40024001801e001401c80011b09003e393800f068602f47fc400f800a035c293835f00f6101a005c40902f1002629e8096800b002c002803f001a0024008400b8016003c00d81730025002e009803f001e05341438011003e515c0204005801e00fc166802500560534002803b050e002c41e402b807e0b341cb4025875200fa007c07b004a0044007809f1739003e007801a804b003c01f80051b0a0294012826902f60b340714025800a36149d380a4801f009400786cb0106027c6ce4025807e3fe401580bd0026043c0128010805700fc31f800f087a0b3404f883c805300a459e81fb0416002c0168eaf00aa00ac00680291f7e3ac401a93611d4e02bc031402d80522cf4143802b85d600a6014802b1e02211c8018052805700f410594bd1b1d00a601e802b005252f4089402b865e003478088452036011c015940b028e2d12015c02b008e00f47808847100a211480d800d006e14ac0fd895912b6051c07c8b7513362fe48bc872f053e141c082810301361b74352804507fe2b1c202402b808e00f4105805901f23c044258877108e2014422901b006e14ac0fd802b002e168c5a2899b17f245e4022829f0a0e0414081809b0d4a16041ff840506a200b449e876c808f42cc01ec03d009214ac01b805f1c2a212c43b88470016082c0238008809300f4295803700be3854423900303f61c1c02782570e361ae429d8e151092082c084835b010a10ac8208075015e3ba201ec52b006e017c70a8847200600f402b804a807b14ac01b805f1c2a212c43b88491036211c8018845203613ac005820b008e01740308049272e00f2030c05f09d600dc105800b03f602542e281531aa90176295834d069e051c190807901123ec2023c1fb011a017402386f11d5d017e4f2832f001a01c4004c0ed000e0022029c06d009500f64f3805913a5002e005800f041500ce1ac80290172045c2a6809d03ee001461d8f9680633f8c03581f115c20184034839e804700444f387011fc600544e9400f801e002c13c80bd220a4c6c00f80150021007e006946d028d003e005820b0a7a002c88280bd2636025a005c00b011a09fa005c00f04b6003c029805f00fa007c0118e5f1bca02843d587ad0ffe20fc6f282b31cbe001473480630062002c0d78027059a0cd2018c033056639e438b8e6f0b0200c41b48297242606ec0d28e008047017c00f800f00a639bc73c8e5f194641d46f28581006606c498687ab0f5a1ffc41f80ab00ce) (q (ReplayFast.packedGroup 4 0x40078393001a154c005814701790026000800f0012008a005c001001e003405783110002001402788930e0e0b342958101000a093c0f1809907f204ca001c0a700020014008800d015e003c0fd801300360d7c00182cd01c2094c06383a6800700040028011001e003405780130036138c1af81fb022e000c4398017003a008401380c7129202e4282835507be15341c38e2b0d7e05643df800a800700147a2800314e5006e00280010036003c0068077028e2ce400a955b15c5006e00489de802700040068043001e14d427a940901a2006404980748023000400680af00b6003c320804d0bfa165c9f680130022006c00f800500020144438800918161cbc512401f800a0004028887b10223f4403f401b8cde029a009c00500021904007800d08120144017814710e6400c0274011800a0004320805110e63d148018a73009e000a005c001000a003400582cd041a07b4047939880170004002800d03aa074c0478d2c8013109c0074007800a00d47344001800a000429e802880030004097809680030c6400393a70001001e007853d012e003c043808b063e053403980bd014e1102000c2fb000a00a4000814d0011000600384270001001e00092070002001c17580050a5613b43a3828c800f001c045812c800300143938001017a) (ReplayFast.packedGroup 2 0x5006a0004002800f03f65182000c009000600041668001001e003401980068013052c001c00f0006002c3c98001059a009c0028001001a0b340a38117001e015402d853d003200540048efb036a048407386ff0b1e099c0188b448017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39511 : (runProg 6 (evenMask 217) (s39511,get4 s39511 0) p39511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [40] 0 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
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
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h26 h62 h64 h70 h76 h78 h87 h88 h90 h110 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s39511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1119 u24 24),Z5264,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1965,(R Z5847 u124 124),Z1965,Z1965⟩,⟨(R u113 Z2713 113),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3858,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u12 Z1423 12),(R (R Z5432 u26 26) u90 90),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2099 u72 72),(R (R Z6778 u16 16) u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7708,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4422 u26 26) u90 90),Z618,Z618⟩,⟨(R u87 Z1603 87),(R (R Z5609 u26 26) u90 90),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2306 45),(R (R (R Z6975 u24 24) u70 70) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R Z957 u23 23),Z4588,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1782,(R Z5714 u124 124),Z1782,Z1782⟩,⟨(R u49 Z2524 49),(R (R (R Z7335 u16 16) u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3679,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1190 87),(R Z5295 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,(R Z6278 u16 16),Z2017,Z2017⟩,⟨(R u62 Z2751 62),Z7599,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u87 Z342 87),Z3880,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1471,(R Z5451 u124 124),Z1471,Z1471⟩,⟨Z2197,(R (R Z6827 u24 24) u88 88),Z2197,Z2197⟩,⟨(R Z2892 u88 88),Z7754,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z4440 u26 26) u90 90),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1621,(R (R Z5627 u26 26) u90 90),Z1621,Z1621⟩,⟨(R u45 Z2330 45),(R Z7018 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨Z991,Z4676,Z991,Z991⟩,⟨Z1849,Z5738,Z1849,Z1849⟩,⟨(R u113 Z2558 113),(R Z7362 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3464⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3735,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1299,(R (R Z5345 u26 26) u90 90),Z1299,Z1299⟩,⟨Z2051,(R (R Z6478 u24 24) u88 88),Z2051,Z2051⟩,⟨Z2787,(R (R Z7652 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4213,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1515,Z5489,Z1515,Z1515⟩,⟨(R u43 Z2224 43),Z6874,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 Z2957 62),Z7782,(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨Z772,(R (R (R Z4459 u26 26) u90 90) u124 124),Z772,Z772⟩,⟨Z1667,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1667,Z1667⟩,⟨(R Z2457 u16 16),(R (R (R Z7117 u24 24) u64 64) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3252⟩,⟨⟨Z1031,Z5211,Z1031,Z1031⟩,⟨Z1876,Z5767,Z1876,Z1876⟩,⟨(R u113 Z2617 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3531⟩⟩,⟨⟨⟨Z141,Z3795,Z141,Z141⟩,⟨Z1390,Z5374,Z1390,Z1390⟩,⟨(R u8 Z2067 8),(R Z6723 u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2822 87),(R (R Z7673 u24 24) u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4304 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1573,(R (R Z5591 u26 26) u90 90),Z1573,Z1573⟩,⟨(R u43 Z2243 43),(R Z6933 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3037 107),Z7833,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4520,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1746,Z5683,Z1746,Z1746⟩,⟨(R u113 Z2508 113),(R Z7289 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z1076,(R (R Z5242 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u45 Z1899 45),Z5810,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2666,(R (R Z7431 u24 24) u88 88),Z2666,Z2666⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1139,Z5270,Z1139,Z1139⟩,⟨Z1969,Z5859,Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3862,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u12 Z1433 12),(R (R Z5436 u26 26) u90 90),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6792 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2868,(R Z7729 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4426 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u87 Z1607 87),(R (R Z5613 u26 26) u90 90),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2311 45),(R (R (R Z6979 u24 24) u70 70) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z962 u23 23),Z4608,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u43 Z1802 43),Z5721,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2530 49),(R (R (R Z7339 u16 16) u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5304 u124 124),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2022,(R (R Z6304 u24 24) u88 88),Z2022,Z2022⟩,⟨Z2764,(R Z7611 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R Z348 u72 72),Z3884,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1491,Z5457,Z1491,Z1491⟩,⟨(R Z2204 u110 110),Z6841,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2916,Z7761,Z2916,Z2916⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u110 110),(R (R Z4445 u26 26) u90 90),(R (R u78 (R Z721 u70 70) 78) u110 110),(R (R u78 (R Z721 u70 70) 78) u110 110)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5632 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7032 u70 70),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R Z3232 u64 64)⟩,⟨⟨Z998,Z4696,Z998,Z998⟩,⟨Z1858,Z5743,Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R Z7372 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1305 u90 90),(R (R (R Z5349 u26 26) u90 90) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2055,(R Z6530 u64 64),Z2055,Z2055⟩,⟨Z2795,(R (R Z7656 u24 24) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u12 Z463 12),Z4217,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1519,Z5495,Z1519,Z1519⟩,⟨(R u107 Z2228 107),(R Z6883 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7787,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z776,(R (R Z4468 u26 26) u90 90),Z776,Z776⟩,⟨Z1674,Z5654,Z1674,Z1674⟩,⟨Z2479,Z7146,Z2479,Z2479⟩,Z3261⟩,⟨⟨(R Z1038 u88 88),Z5216,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1881,(R Z5776 u124 124),Z1881,Z1881⟩,⟨Z2634,(R (R Z7411 u24 24) u88 88),Z2634,Z2634⟩,Z3559⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3820,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1395,Z5383,Z1395,Z1395⟩,⟨Z2077,Z6740,Z2077,Z2077⟩,⟨(R u87 Z2829 87),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4320 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1579,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1579,Z1579⟩,⟨(R u43 Z2247 43),(R Z6940 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3045 107),(R Z7839 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z906,Z4532,Z906,Z906⟩,⟨Z1755,Z5692,Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R Z7299 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3323⟩,⟨⟨Z1093,Z5247,Z1093,Z1093⟩,⟨(R u109 Z1918 109),Z5819,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2675 u124 124),Z7455,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5276,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1981,(R Z5966 u16 16),Z1981,Z1981⟩,⟨Z2734,(R (R Z7572 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z260 8),Z3868,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z5440 u26 26) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6806 u24 24) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2877,Z7739,Z2877,Z2877⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4430 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1611,(R (R Z5618 u26 26) u90 90),Z1611,Z1611⟩,⟨(R u109 Z2321 109),(R Z6995 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z970,Z4632,Z970,Z970⟩,⟨(R u107 Z1819 107),Z5727,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),(R Z7344 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5311 u124 124),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2038,(R (R Z6456 u24 24) u88 88),Z2038,Z2038⟩,⟨Z2776,(R (R Z7643 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z366 8),Z4195,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1500,(R Z5461 u124 124),Z1500,Z1500⟩,⟨(R u43 Z2213 43),(R Z6847 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2930 113),(R Z7768 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4449 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1652,(R (R Z5637 u26 26) u90 90),Z1652,Z1652⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7056 u16 16) u24 24) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3237⟩,⟨⟨Z1005,(R Z4728 u124 124),Z1005,Z1005⟩,⟨Z1862,Z5749,Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1365,Z5363,Z1365,Z1365⟩,⟨(R u8 Z2059 8),(R Z6650 u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2810 u23 23),(R (R Z7661 u24 24) u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u78 Z503 78),Z4236,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u62 Z1534 62),(R Z5500 u124 124),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u107 Z2233 107),(R (R (R Z6905 u24 24) u70 70) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2999,(R Z7793 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z819 78),Z4480,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5658,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2483 u110 110),(R Z7162 u64 64),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3299⟩,⟨⟨Z1042,Z5221,Z1042,Z1042⟩,⟨Z1885,Z5791,Z1885,Z1885⟩,⟨Z2646,(R Z7422 u64 64),Z2646,Z2646⟩,Z3578⟩⟩,⟨⟨⟨Z183,Z3826,Z183,Z183⟩,⟨Z1409,Z5392,Z1409,Z1409⟩,⟨Z2083,(R Z6769 u16 16),Z2083,Z2083⟩,⟨Z2834,(R (R Z7682 u24 24) u88 88),Z2834,Z2834⟩⟩,⟨⟨(R u12 Z573 12),Z4349,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1588,(R (R Z5600 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R (R Z6959 u24 24) u70 70) u88 88),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3067,(R Z7845 u64 64),Z3067,Z3067⟩⟩,⟨⟨Z922,Z4556,Z922,Z922⟩,⟨Z1770,(R Z5699 u124 124),Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R (R (R Z7320 u16 16) u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3328⟩,⟨⟨Z1102,(R Z5255 u124 124),Z1102,Z1102⟩,⟨(R u109 Z1931 109),(R Z5832 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2680 u124 124),(R Z7473 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3671,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1186 87),Z5285,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R (R Z1994 u70 70) u110 110),(R (R Z6185 u24 24) u88 88),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u62 Z2745 62),(R (R Z7576 u24 24) u88 88),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u8 Z302 8),Z3876,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1466,Z5447,Z1466,Z1466⟩,⟨Z2176,(R (R Z6822 u24 24) u88 88),Z2176,Z2176⟩,⟨(R Z2888 u88 88),Z7745,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4434 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1615 87),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2325 109),(R Z7003 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u62 Z3176 62)⟩,⟨⟨(R u87 Z981 87),(R Z4661 u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1833,Z5732,Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R Z7354 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1279 u26 26),(R (R Z5341 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2047,(R (R Z6460 u24 24) u88 88),Z2047,Z2047⟩,⟨Z2783,(R (R Z7648 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R Z4203 u26 26) u90 90),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1509,Z5477,Z1509,Z1509⟩,⟨(R u43 Z2218 43),(R Z6855 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2946,Z7777,Z2946,Z2946⟩⟩,⟨⟨Z750,(R (R Z4454 u26 26) u90 90),Z750,Z750⟩,⟨Z1658,(R (R Z5642 u26 26) u90 90),Z1658,Z1658⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7108 u24 24) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3242⟩,⟨⟨Z1019,Z5203,Z1019,Z1019⟩,⟨Z1867,Z5755,Z1867,Z1867⟩,⟨(R u113 Z2612 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1384,Z5369,Z1384,Z1384⟩,⟨Z2063,(R Z6697 u64 64),Z2063,Z2063⟩,⟨Z2818,(R (R Z7667 u24 24) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R (R Z4264 u26 26) u90 90),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u78 Z1553 78),(R (R Z5587 u26 26) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2239 107),(R (R Z6923 u16 16) u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3009 43),(R Z7814 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4501 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5671,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z7215 u24 24) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z1067,(R (R Z5238 u26 26) u90 90),Z1067,Z1067⟩,⟨Z1889,(R Z5799 u124 124),Z1889,Z1889⟩,⟨Z2652,(R (R Z7426 u24 24) u88 88),Z2652,Z2652⟩,Z3598⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3830,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1413,Z5407,Z1413,Z1413⟩,⟨Z2092,(R Z6773 u16 16),Z2092,Z2092⟩,⟨Z2846,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4365,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1599,(R (R Z5604 u26 26) u90 90),Z1599,Z1599⟩,⟨(R u107 Z2273 107),(R (R (R Z6971 u24 24) u70 70) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3076⟩,⟨⟨Z932,Z4572,Z932,Z932⟩,⟨Z1775,Z5709,Z1775,Z1775⟩,⟨(R u113 Z2520 113),(R Z7328 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3372⟩,⟨⟨Z1112,Z5260,Z1112,Z1112⟩,⟨Z1950,Z5842,Z1950,Z1950⟩,⟨(R u49 Z2693 49),(R (R Z7502 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1126,(R Z5265 u124 124),Z1126,Z1126⟩,⟨Z1966,(R Z5851 u124 124),Z1966,Z1966⟩,⟨(R u113 Z2714 113),Z7537,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3859,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u12 Z1430 12),(R (R Z5433 u26 26) u90 90),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R Z2100 u72 72),(R (R Z6781 u24 24) u88 88),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7711 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4423 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1604,(R (R Z5610 u26 26) u90 90),Z1604,Z1604⟩,⟨(R u45 Z2308 45),(R (R (R Z6976 u24 24) u70 70) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨(R Z958 u23 23),Z4592,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1784,Z5716,Z1784,Z1784⟩,⟨(R u49 Z2525 49),(R (R (R Z7336 u16 16) u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1191 87),Z5297,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2018,(R Z6285 u16 16),Z2018,Z2018⟩,⟨(R u62 Z2752 62),Z7601,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u87 Z343 87),Z3881,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1477,Z5453,Z1477,Z1477⟩,⟨Z2201,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2201,Z2201⟩,⟨Z2893,Z7755,Z2893,Z2893⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R (R Z4441 u26 26) u90 90),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1625,(R (R Z5628 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u45 Z2331 45),(R Z7023 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u62 Z3183 62)⟩,⟨⟨Z992,Z4680,Z992,Z992⟩,⟨Z1850,Z5739,Z1850,Z1850⟩,⟨(R u49 Z2576 49),(R Z7366 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1301 u90 90),(R (R Z5346 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2052,(R (R (R Z6489 u24 24) u64 64) u88 88),Z2052,Z2052⟩,⟨Z2789,(R (R Z7653 u24 24) u88 88),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z440 65),Z4214,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1516,(R Z5491 u124 124),Z1516,Z1516⟩,⟨(R u43 Z2225 43),Z6876,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 Z2958 62),Z7783,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z773,(R (R (R Z4460 u26 26) u90 90) u124 124),Z773,Z773⟩,⟨Z1670,(R (R Z5649 u26 26) u90 90),Z1670,Z1670⟩,⟨(R (R Z2458 u16 16) u64 64),Z7128,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3255⟩,⟨⟨Z1035,Z5213,Z1035,Z1035⟩,⟨Z1877,Z5768,Z1877,Z1877⟩,⟨Z2626,(R Z7395 u16 16),Z2626,Z2626⟩,Z3553⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3799,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1392,(R Z5379 u124 124),Z1392,Z1392⟩,⟨(R u8 Z2068 8),(R Z6729 u70 70),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2823 87),(R (R Z7674 u24 24) u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4317 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1575,(R (R Z5592 u26 26) u90 90),Z1575,Z1575⟩,⟨(R u43 Z2244 43),(R (R (R Z6934 u24 24) u70 70) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3041 107),Z7835,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4524,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1748,Z5686,Z1748,Z1748⟩,⟨(R u113 Z2509 113),(R Z7294 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3317⟩,⟨⟨Z1077,(R (R Z5243 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u45 Z1904 45),(R Z5811 u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2667,(R (R Z7432 u24 24) u88 88),Z2667,Z2667⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z5271,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1970,(R Z5861 u124 124),Z1970,Z1970⟩,⟨(R u113 Z2725 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1444,(R (R Z5437 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6794 u24 24) u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2869,(R Z7732 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4427 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1608,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1608,Z1608⟩,⟨(R u45 Z2312 45),(R (R (R Z6980 u24 24) u70 70) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u87 Z967 87),(R Z4612 u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1807,(R Z5722 u124 124),Z1807,Z1807⟩,⟨(R u49 Z2531 49),(R (R (R Z7340 u16 16) u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5306,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2025,(R (R Z6356 u24 24) u88 88),Z2025,Z2025⟩,⟨Z2770,(R Z7617 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z354 8),Z3885,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1494,Z5458,Z1494,Z1494⟩,⟨Z2205,Z6842,Z2205,Z2205⟩,⟨(R u113 Z2921 113),(R Z7762 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R Z4446 u26 26) u90 90),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z5633 u26 26) u90 90),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7033 u64 64) u70 70),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R Z3234 u64 64)⟩,⟨⟨Z999,(R Z4700 u124 124),Z999,Z999⟩,⟨Z1859,(R Z5744 u124 124),Z1859,Z1859⟩,⟨(R u49 Z2587 49),(R Z7373 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1306,(R (R Z5351 u26 26) u90 90),Z1306,Z1306⟩,⟨(R u8 Z2056 8),(R Z6566 u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2801,(R (R Z7657 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u12 Z474 12),Z4220,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1521,(R Z5496 u124 124),Z1521,Z1521⟩,⟨(R u107 Z2229 107),(R (R (R Z6889 u24 24) u70 70) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7789,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z806 78),Z4472,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1675 u88 88),Z5655,(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨Z2480,Z7152,Z2480,Z2480⟩,Z3262⟩,⟨⟨Z1039,Z5217,Z1039,Z1039⟩,⟨Z1882,Z5785,Z1882,Z1882⟩,⟨Z2639,Z7414,Z2639,Z2639⟩,Z3561⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3821,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1399,Z5385,Z1399,Z1399⟩,⟨Z2078,Z6742,Z2078,Z2078⟩,⟨Z2830,(R (R Z7678 u24 24) u88 88),Z2830,Z2830⟩⟩,⟨⟨(R Z559 u76 76),Z4324,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1582,(R (R Z5597 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u43 Z2248 43),(R Z6942 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3047 u124 124),(R Z7841 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z907 u26 26),Z4538,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1756,Z5693,Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3324⟩,⟨⟨Z1095,Z5248,Z1095,Z1095⟩,⟨(R u109 Z1924 109),(R Z5820 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2676 u124 124),Z7457,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3660,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1146 u70 70),Z5279,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1990 u110 110),(R (R (R Z6053 u24 24) u70 70) u88 88),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u62 Z2736 62),(R (R Z7573 u24 24) u88 88),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u8 Z263 8),Z3873,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R Z5442 u26 26) u90 90),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6819 u24 24) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2878,(R Z7740 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4431 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1612 87),(R (R Z5619 u26 26) u90 90),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2322 109),(R Z6997 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z971,Z4636,Z971,Z971⟩,⟨(R u107 Z1827 107),Z5728,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R Z7345 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1254,(R (R Z5314 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2043,(R (R Z6457 u24 24) u88 88),Z2043,Z2043⟩,⟨Z2779,(R (R Z7644 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4196,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1501,Z5463,Z1501,Z1501⟩,⟨(R u43 Z2214 43),Z6849,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2934 113),Z7770,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4450 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1654,(R (R Z5638 u26 26) u90 90),Z1654,Z1654⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7066 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3238⟩,⟨⟨Z1009,(R (R Z5195 u26 26) u90 90),Z1009,Z1009⟩,⟨Z1863,(R Z5751 u124 124),Z1863,Z1863⟩,⟨(R u113 Z2603 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1381,Z5365,Z1381,Z1381⟩,⟨Z2060,Z6666,Z2060,Z2060⟩,⟨Z2815,(R (R Z7663 u24 24) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4240,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5503 u124 124),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2234 107),(R Z6910 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3002 43),(R Z7795 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z4484,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5659,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2484 u110 110),(R Z7172 u64 64),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3300⟩,⟨⟨(R Z1063 u23 23),(R (R Z5235 u26 26) u90 90),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1886,Z5792,Z1886,Z1886⟩,⟨Z2647,(R (R Z7423 u24 24) u88 88),Z2647,Z2647⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3827,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1410,Z5393,Z1410,Z1410⟩,⟨Z2086,(R Z6770 u16 16),Z2086,Z2086⟩,⟨Z2840,(R (R Z7683 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z579 12),Z4351,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1591,(R (R Z5601 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6962 u70 70),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R Z3073 u64 64),Z7846,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z925,Z4560,Z925,Z925⟩,⟨Z1771,Z5701,Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R Z7321 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3335⟩,⟨⟨Z1103,Z5257,Z1103,Z1103⟩,⟨Z1939,(R Z5836 u124 124),Z1939,Z1939⟩,⟨Z2681,(R Z7478 u64 64),Z2681,Z2681⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1187 87),(R Z5289 u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z6244 u16 16),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u62 Z2748 62),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u8 Z305 8),Z3877,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1467,Z5448,Z1467,Z1467⟩,⟨Z2177,(R (R Z6823 u24 24) u88 88),Z2177,Z2177⟩,⟨(R Z2889 u88 88),Z7746,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4436 u26 26) u90 90),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u87 Z1616 87),(R (R Z5624 u26 26) u90 90),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2326 109),(R Z7005 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z982,(R Z4662 u124 124),Z982,Z982⟩,⟨Z1837,Z5733,Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R Z7358 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1292,(R (R Z5342 u26 26) u90 90),Z1292,Z1292⟩,⟨Z2048,(R (R Z6470 u24 24) u88 88),Z2048,Z2048⟩,⟨(R Z2784 u126 126),(R (R Z7649 u24 24) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z4204 u26 26) u90 90),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1510,(R Z5478 u124 124),Z1510,Z1510⟩,⟨(R u43 Z2221 43),Z6857,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u62 Z2947 62),Z7778,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z755,(R (R Z4456 u26 26) u90 90),Z755,Z755⟩,⟨Z1661,(R (R Z5643 u26 26) u90 90),Z1661,Z1661⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7109 u24 24) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3244⟩,⟨⟨Z1023,Z5207,Z1023,Z1023⟩,⟨Z1870,(R Z5758 u124 124),Z1870,Z1870⟩,⟨(R u113 Z2613 113),(R Z7388 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1385,(R Z5370 u124 124),Z1385,Z1385⟩,⟨(R u8 Z2064 8),(R Z6709 u64 64),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2819,(R (R Z7668 u24 24) u88 88),Z2819,Z2819⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4276,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u78 Z1559 78),(R (R Z5588 u26 26) u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2240 107),(R (R Z6925 u16 16) u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3011 43),(R Z7822 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4503 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5674,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z7229 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u87 Z1070 87),(R (R Z5239 u26 26) u90 90),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1890,Z5802,Z1890,Z1890⟩,⟨Z2660,(R (R Z7428 u24 24) u88 88),Z2660,Z2660⟩,Z3599⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3831,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u12 Z1419 12),Z5408,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2096,(R Z6774 u16 16),Z2096,Z2096⟩,⟨Z2852,Z7695,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z589 12),Z4366,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u87 Z1600 87),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2299 45),(R (R (R Z6972 u24 24) u70 70) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z933 u90 90),Z4576,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1778,Z5710,Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3375⟩,⟨⟨Z1113,Z5261,Z1113,Z1113⟩,⟨Z1955,Z5843,Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R (R Z7503 u24 24) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1128,Z5267,Z1128,Z1128⟩,⟨Z1967,(R Z5854 u124 124),Z1967,Z1967⟩,⟨(R u113 Z2718 113),(R Z7556 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1431,(R (R Z5434 u26 26) u90 90),Z1431,Z1431⟩,⟨(R Z2101 u72 72),Z6783,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7717 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4424 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1605,(R (R Z5611 u26 26) u90 90),Z1605,Z1605⟩,⟨(R u45 Z2309 45),(R (R (R Z6977 u24 24) u70 70) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R Z959 u23 23),Z4600,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z1789 43),Z5718,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),(R (R (R Z7337 u16 16) u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3682,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1193 87),(R Z5300 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2020,(R (R Z6289 u16 16) u64 64),Z2020,Z2020⟩,⟨(R u62 Z2754 62),(R Z7604 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u87 Z345 87),Z3882,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1489,Z5455,Z1489,Z1489⟩,⟨(R Z2202 u110 110),Z6839,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u49 Z2895 49),Z7757,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R Z4442 u26 26) u90 90),(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1626,(R (R (R Z5629 u26 26) u90 90) u124 124),Z1626,Z1626⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7025 u70 70),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R (R u62 Z3184 62) u64 64)⟩,⟨⟨Z993,(R Z4684 u124 124),Z993,Z993⟩,⟨Z1853,(R Z5740 u124 124),Z1853,Z1853⟩,⟨(R u49 Z2577 49),(R (R Z7369 u16 16) u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1302 u90 90),(R (R Z5347 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2053 8),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2790,(R (R Z7654 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z446 65),Z4215,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1517,Z5493,Z1517,Z1517⟩,⟨(R u107 Z2226 107),(R Z6877 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2960,Z7785,Z2960,Z2960⟩⟩,⟨⟨Z774,(R (R Z4465 u26 26) u90 90),Z774,Z774⟩,⟨(R Z1672 u88 88),(R (R (R Z5651 u26 26) u90 90) u124 124),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7129,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3258⟩,⟨⟨(R Z1036 u88 88),Z5214,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1878,(R Z5771 u124 124),Z1878,Z1878⟩,⟨Z2628,(R (R Z7397 u16 16) u64 64),Z2628,Z2628⟩,Z3555⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3800,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1393,Z5381,Z1393,Z1393⟩,⟨(R u8 Z2069 8),(R Z6732 u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2827,(R (R Z7675 u24 24) u88 88),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4318 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1576,(R (R Z5593 u26 26) u90 90),Z1576,Z1576⟩,⟨(R u43 Z2245 43),(R Z6937 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3042 107),(R Z7836 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z883,Z4526,Z883,Z883⟩,⟨Z1753,Z5689,Z1753,Z1753⟩,⟨(R u113 Z2510 113),(R (R (R Z7295 u16 16) u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3321⟩,⟨⟨(R u87 Z1082 87),(R (R (R Z5244 u26 26) u90 90) u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z1905 45),(R Z5815 u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2670,(R (R (R Z7433 u24 24) u64 64) u88 88),Z2670,Z2670⟩,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1143 u88 88),Z5273,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1972,(R Z5867 u124 124),Z1972,Z1972⟩,⟨(R u113 Z2726 113),(R (R Z7570 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3864,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R Z5438 u26 26) u90 90),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6796,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2871,Z7733,Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4428 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1609 87),(R (R Z5616 u26 26) u90 90),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2319 109),(R (R (R (R Z6981 u24 24) u64 64) u70 70) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u87 Z968 87),Z4617,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1815 107),Z5724,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),(R (R (R Z7341 u16 16) u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5307 u124 124),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2032,(R (R Z6402 u24 24) u88 88),Z2032,Z2032⟩,⟨Z2772,(R (R Z7639 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z357 8),Z3886,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1497,Z5459,Z1497,Z1497⟩,⟨(R Z2206 u110 110),Z6843,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u113 Z2924 113),Z7764,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u110 110),(R (R Z4447 u26 26) u90 90),(R (R u78 (R Z723 u70 70) 78) u110 110),(R (R u78 (R Z723 u70 70) 78) u110 110)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5634 u26 26) u90 90),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7035 u64 64) u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1003,(R Z4712 u124 124),Z1003,Z1003⟩,⟨Z1860,Z5746,Z1860,Z1860⟩,⟨(R u49 Z2588 49),(R Z7374 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1360,Z5353,Z1360,Z1360⟩,⟨Z2057,(R Z6626 u64 64),Z2057,Z2057⟩,⟨Z2804,(R (R Z7658 u24 24) u88 88),Z2804,Z2804⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4224,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u62 Z1523 62),Z5498,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u107 Z2230 107),(R Z6893 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7790 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u78 Z807 78),Z4476,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1676 u88 88),Z5656,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨Z2481,Z7159,Z2481,Z2481⟩,Z3263⟩,⟨⟨(R Z1040 u88 88),Z5218,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1883,(R Z5787 u124 124),Z1883,Z1883⟩,⟨Z2640,Z7417,Z2640,Z2640⟩,Z3572⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3823,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1407,(R Z5387 u124 124),Z1407,Z1407⟩,⟨Z2080,(R Z6764 u16 16),Z2080,Z2080⟩,⟨(R u87 Z2831 87),(R (R Z7679 u24 24) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u12 Z567 12),Z4326,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1584,(R (R Z5598 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z6945 u64 64) u70 70),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3056,(R Z7842 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R Z908 u26 26),Z4540,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1768,Z5694,Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R (R (R Z7308 u16 16) u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3325⟩,⟨⟨Z1100,Z5252,Z1100,Z1100⟩,⟨(R u109 Z1925 109),Z5828,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2678 u124 124),Z7459,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5282 u124 124),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R (R Z1991 u70 70) u110 110),(R (R (R Z6054 u24 24) u70 70) u88 88),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u62 Z2742 62),(R (R Z7574 u24 24) u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z272 u14 14),Z3874,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5443,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2155,(R (R Z6820 u24 24) u88 88),Z2155,Z2155⟩,⟨Z2880,Z7742,Z2880,Z2880⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4432 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1613 87),(R (R Z5620 u26 26) u90 90),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2323 109),(R Z6999 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u87 Z979 87),(R Z4640 u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1828 107),(R Z5729 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1275 u26 26),(R Z5324 u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2044,(R (R Z6458 u24 24) u88 88),Z2044,Z2044⟩,⟨(R Z2781 u126 126),(R (R Z7646 u24 24) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4201 u26 26) u90 90),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1506,Z5475,Z1506,Z1506⟩,⟨(R u43 Z2216 43),Z6850,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2937 113),Z7772,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4452 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1655,(R (R Z5639 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7067 u16 16) u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3239⟩,⟨⟨Z1017,Z5198,Z1017,Z1017⟩,⟨Z1864,Z5753,Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R Z7384 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1382,Z5366,Z1382,Z1382⟩,⟨Z2061,(R Z6669 u64 64),Z2061,Z2061⟩,⟨Z2816,(R (R Z7665 u24 24) u88 88),Z2816,Z2816⟩⟩,⟨⟨Z512,(R Z4244 u124 124),Z512,Z512⟩,⟨Z1547,Z5505,Z1547,Z1547⟩,⟨(R u107 Z2236 107),(R (R Z6919 u16 16) u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3005 43),(R Z7796 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4492,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5660 u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2485 u110 110),(R (R (R Z7176 u16 16) u24 24) u88 88),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3310⟩,⟨⟨(R Z1064 u23 23),(R (R Z5236 u26 26) u90 90),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1887,(R Z5793 u124 124),Z1887,Z1887⟩,⟨Z2648,(R (R Z7424 u24 24) u88 88),Z2648,Z2648⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3828,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1411,(R Z5400 u124 124),Z1411,Z1411⟩,⟨Z2087,(R Z6771 u16 16),Z2087,Z2087⟩,⟨Z2841,(R (R (R Z7684 u24 24) u64 64) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4356,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R Z1593 u23 23),(R (R Z5602 u26 26) u90 90),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u107 Z2269 107),(R Z6965 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3074 u64 64),(R Z7848 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z930 u90 90),Z4566,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1772,(R Z5706 u124 124),Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R Z7323 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3337⟩,⟨⟨Z1104,Z5258,Z1104,Z1104⟩,⟨Z1943,Z5839,Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R Z7482 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1188 87),Z5291,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1996,(R (R (R Z6246 u16 16) u24 24) u88 88),Z1996,Z1996⟩,⟨(R u62 Z2749 62),Z7584,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u8 Z309 8),Z3878,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1468,Z5449,Z1468,Z1468⟩,⟨Z2178,(R (R Z6824 u24 24) u88 88),Z2178,Z2178⟩,⟨(R Z2890 u88 88),(R Z7747 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4437 u26 26) u90 90),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1617,(R (R Z5625 u26 26) u90 90),Z1617,Z1617⟩,⟨(R u109 Z2327 109),(R (R Z7008 u64 64) u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R u62 Z3180 62) u64 64)⟩,⟨⟨Z986,(R Z4663 u124 124),Z986,Z986⟩,⟨Z1840,Z5734,Z1840,Z1840⟩,⟨(R u113 Z2556 113),(R Z7360 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1293,(R (R Z5343 u26 26) u90 90),Z1293,Z1293⟩,⟨Z2049,(R (R Z6472 u24 24) u88 88),Z2049,Z2049⟩,⟨(R Z2785 u126 126),(R (R Z7650 u24 24) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z411 1),Z4206,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1513,Z5480,Z1513,Z1513⟩,⟨(R u43 Z2222 43),(R Z6862 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2949,Z7780,Z2949,Z2949⟩⟩,⟨⟨Z756,(R (R (R Z4457 u26 26) u90 90) u124 124),Z756,Z756⟩,⟨Z1663,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1663,Z1663⟩,⟨Z2435,(R (R Z7112 u24 24) u88 88),Z2435,Z2435⟩,Z3246⟩,⟨⟨Z1029,(R (R Z5209 u26 26) u90 90),Z1029,Z1029⟩,⟨Z1873,Z5760,Z1873,Z1873⟩,⟨(R u113 Z2614 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1387,Z5372,Z1387,Z1387⟩,⟨(R u8 Z2065 8),(R (R Z6715 u16 16) u70 70),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2820 87),(R (R Z7669 u24 24) u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u43 Z525 43),Z4280,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5589 u26 26) u90 90),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u107 Z2241 107),(R (R Z6928 u16 16) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3016 43),(R Z7829 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4504 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,(R Z5677 u124 124),Z1731,Z1731⟩,⟨(R u113 Z2506 113),(R (R Z7234 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3314 u126 126)⟩,⟨⟨(R u87 Z1071 87),(R (R Z5240 u26 26) u90 90),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 Z1892 45),Z5806,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2661,(R (R Z7429 u24 24) u88 88),Z2661,Z2661⟩,Z3601⟩⟩,⟨⟨⟨Z194,Z3835,Z194,Z194⟩,⟨Z1420,(R Z5409 u124 124),Z1420,Z1420⟩,⟨(R Z2097 u72 72),(R Z6775 u16 16),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2861 u64 64),Z7701,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4368,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1601,(R (R Z5607 u26 26) u90 90),Z1601,Z1601⟩,⟨(R u45 Z2300 45),(R (R (R Z6973 u24 24) u70 70) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z934 u90 90),(R Z4580 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1780,Z5711,Z1780,Z1780⟩,⟨Z2522,(R (R (R Z7333 u16 16) u24 24) u88 88),Z2522,Z2522⟩,Z3392⟩,⟨⟨Z1114,Z5262,Z1114,Z1114⟩,⟨Z1962,(R Z5844 u124 124),Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1130,Z5268,Z1130,Z1130⟩,⟨Z1968,Z5856,Z1968,Z1968⟩,⟨(R u113 Z2719 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u12 Z1432 12),(R (R Z5435 u26 26) u90 90),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6784,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2867,Z7718,Z2867,Z2867⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4425 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1606 87),(R (R Z5612 u26 26) u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2310 45),(R (R (R Z6978 u24 24) u70 70) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z960,Z4604,Z960,Z960⟩,⟨(R u43 Z1801 43),Z5720,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2528 49),(R (R (R Z7338 u16 16) u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3683,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1194 87),Z5302,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2021,(R (R Z6302 u24 24) u88 88),Z2021,Z2021⟩,⟨Z2763,Z7608,Z2763,Z2763⟩⟩,⟨⟨(R u87 Z346 87),Z3883,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1490,Z5456,Z1490,Z1490⟩,⟨(R Z2203 u110 110),Z6840,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u49 Z2902 49),(R Z7758 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u78 Z720 78) u110 110),(R (R Z4444 u26 26) u90 90),(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z5631 u26 26) u90 90),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u45 Z2334 45),(R (R Z7026 u64 64) u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3211⟩,⟨⟨Z997,Z4692,Z997,Z997⟩,⟨Z1856,Z5742,Z1856,Z1856⟩,⟨(R u49 Z2578 49),(R Z7370 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1304 u90 90),(R (R Z5348 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2054,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2054,Z2054⟩,⟨Z2792,(R (R Z7655 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z459,Z4216,Z459,Z459⟩,⟨Z1518,Z5494,Z1518,Z1518⟩,⟨(R u107 Z2227 107),(R Z6880 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7786 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z775,(R (R Z4466 u26 26) u90 90),Z775,Z775⟩,⟨(R Z1673 u88 88),Z5653,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨Z2478,Z7131,Z2478,Z2478⟩,Z3260⟩,⟨⟨(R Z1037 u88 88),Z5215,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1879,Z5773,Z1879,Z1879⟩,⟨Z2633,(R (R Z7399 u24 24) u88 88),Z2633,Z2633⟩,Z3557⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3818,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1394,Z5382,Z1394,Z1394⟩,⟨Z2076,(R (R Z6736 u24 24) u88 88),Z2076,Z2076⟩,⟨(R u87 Z2828 87),(R (R Z7676 u24 24) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4319 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1578,(R (R Z5594 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6939 u70 70),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u107 Z3044 107),Z7838,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z904 u26 26),Z4528,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1754,(R Z5690 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R Z7298 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3322⟩,⟨⟨(R u87 Z1083 87),(R (R Z5246 u26 26) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1913,Z5818,Z1913,Z1913⟩,⟨Z2673,Z7445,Z2673,Z2673⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z5274 u124 124),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1975,(R Z5870 u124 124),Z1975,Z1975⟩,⟨Z2731,(R (R Z7571 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z251 8),Z3866,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5439 u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6797,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2874,Z7735,Z2874,Z2874⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4429 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1610,(R (R Z5617 u26 26) u90 90),Z1610,Z1610⟩,⟨(R u109 Z2320 109),(R Z6993 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u87 Z969 87),Z4620,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1818 107),Z5725,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5309,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2035,(R (R Z6404 u24 24) u88 88),Z2035,Z2035⟩,⟨Z2773,(R (R (R Z7642 u24 24) u64 64) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z360 8),Z4193,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1499,Z5460,Z1499,Z1499⟩,⟨(R u43 Z2212 43),Z6846,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2928 113),(R Z7765 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,(R (R Z4448 u26 26) u90 90),Z724,Z724⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z5635 u26 26) u90 90) u124 124),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7036 u64 64) u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z1004,Z4720,Z1004,Z1004⟩,⟨Z1861,(R Z5747 u124 124),Z1861,Z1861⟩,⟨(R u49 Z2591 49),(R Z7375 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1361,Z5358,Z1361,Z1361⟩,⟨(R u8 Z2058 8),(R Z6649 u64 64),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2809 u23 23),(R (R (R Z7659 u24 24) u64 64) u88 88),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z492 78),Z4232,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u62 Z1528 62),Z5499,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u107 Z2232 107),(R Z6902 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7792,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z813,Z4477,Z813,Z813⟩,⟨(R Z1677 u88 88),Z5657,(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R Z2482 u110 110),Z7161,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3298⟩,⟨⟨(R Z1041 u88 88),(R Z5219 u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1884,Z5789,Z1884,Z1884⟩,⟨Z2645,Z7419,Z2645,Z2645⟩,Z3575⟩⟩,⟨⟨⟨Z177,Z3825,Z177,Z177⟩,⟨Z1408,Z5389,Z1408,Z1408⟩,⟨Z2081,(R (R (R Z6767 u16 16) u24 24) u88 88),Z2081,Z2081⟩,⟨(R u87 Z2833 87),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u12 Z568 12),Z4340,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1585,(R (R Z5599 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u43 Z2250 43),(R (R (R Z6947 u24 24) u70 70) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3061,Z7844,Z3061,Z3061⟩⟩,⟨⟨Z921,(R Z4544 u124 124),Z921,Z921⟩,⟨Z1769,Z5697,Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3327⟩,⟨⟨Z1101,Z5253,Z1101,Z1101⟩,⟨(R u109 Z1930 109),Z5831,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2679 u124 124),(R Z7460 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1185 87),Z5284,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R (R Z1993 u70 70) u110 110),(R (R (R Z6056 u24 24) u70 70) u88 88),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u62 Z2743 62),(R (R Z7575 u24 24) u88 88),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),Z5445,(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨Z2175,(R (R Z6821 u24 24) u88 88),Z2175,Z2175⟩,⟨Z2883,Z7743,Z2883,Z2883⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4433 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1614,(R (R Z5621 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u109 Z2324 109),(R Z7001 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u62 Z3165 62)⟩,⟨⟨(R u87 Z980 87),Z4648,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1830 107),Z5731,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2553 113),(R Z7353 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1278 u26 26),(R (R Z5340 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2046,(R (R Z6459 u24 24) u88 88),Z2046,Z2046⟩,⟨(R Z2782 u126 126),(R (R Z7647 u24 24) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z4202 u26 26) u90 90),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1507,Z5476,Z1507,Z1507⟩,⟨(R u43 Z2217 43),Z6851,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2942,(R Z7775 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4453 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1657,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1657,Z1657⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7081 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3241⟩,⟨⟨Z1018,Z5199,Z1018,Z1018⟩,⟨Z1866,Z5754,Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R Z7386 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1383,Z5368,Z1383,Z1383⟩,⟨(R u8 Z2062 8),(R Z6672 u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u87 Z2817 87),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4252,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u78 Z1548 78),(R Z5507 u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2238 107),(R (R (R (R Z6920 u16 16) u24 24) u70 70) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3007 43),Z7803,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4496,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5662,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2486,Z7195,Z2486,Z2486⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R Z1065 u23 23),(R (R Z5237 u26 26) u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1888,Z5798,Z1888,Z1888⟩,⟨Z2651,(R (R Z7425 u24 24) u88 88),Z2651,Z2651⟩,Z3595⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3829,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1412,Z5403,Z1412,Z1412⟩,⟨Z2089,(R Z6772 u16 16),Z2089,Z2089⟩,⟨Z2843,(R (R (R Z7686 u24 24) u64 64) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4360 u124 124),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1594 u23 23),(R (R Z5603 u26 26) u90 90),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u107 Z2270 107),(R Z6967 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3075 u64 64),(R Z7851 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z931 u90 90),Z4568,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1774,Z5708,Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R Z7324 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3339⟩,⟨⟨Z1105,Z5259,Z1105,Z1105⟩,⟨Z1949,(R Z5840 u124 124),Z1949,Z1949⟩,⟨(R u49 Z2687 49),(R Z7485 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1189 87),Z5292,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2006,(R Z6260 u16 16),Z2006,Z2006⟩,⟨Z2750,(R Z7587 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u87 Z340 87),Z3879,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1469,Z5450,Z1469,Z1469⟩,⟨Z2196,(R (R Z6825 u24 24) u88 88),Z2196,Z2196⟩,⟨(R Z2891 u88 88),(R Z7753 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4438 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u87 Z1618 87),(R (R Z5626 u26 26) u90 90),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7010 u70 70),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(R (R u62 Z3181 62) u64 64)⟩,⟨⟨Z989,(R Z4664 u124 124),Z989,Z989⟩,⟨Z1841,(R Z5735 u124 124),Z1841,Z1841⟩,⟨(R u113 Z2557 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1296,(R (R Z5344 u26 26) u90 90),Z1296,Z1296⟩,⟨Z2050,(R (R Z6476 u24 24) u88 88),Z2050,Z2050⟩,⟨(R Z2786 u126 126),(R (R (R Z7651 u24 24) u64 64) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4208,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1514,(R Z5485 u124 124),Z1514,Z1514⟩,⟨(R u43 Z2223 43),(R Z6873 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 Z2952 62),(R Z7781 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z758,(R (R (R Z4458 u26 26) u90 90) u124 124),Z758,Z758⟩,⟨Z1664,(R (R Z5646 u26 26) u90 90),Z1664,Z1664⟩,⟨(R Z2456 u64 64),(R (R Z7116 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3250⟩,⟨⟨Z1030,Z5210,Z1030,Z1030⟩,⟨Z1875,Z5761,Z1875,Z1875⟩,⟨(R u113 Z2616 113),(R Z7393 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3525⟩⟩,⟨⟨⟨Z139,Z3794,Z139,Z139⟩,⟨Z1389,Z5373,Z1389,Z1389⟩,⟨Z2066,(R (R (R Z6719 u24 24) u70 70) u88 88),Z2066,Z2066⟩,⟨Z2821,(R (R (R Z7672 u24 24) u64 64) u88 88),Z2821,Z2821⟩⟩,⟨⟨(R u43 Z531 43),Z4300,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1572,(R (R Z5590 u26 26) u90 90),Z1572,Z1572⟩,⟨Z2242,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2242,Z2242⟩,⟨(R u43 Z3018 43),(R Z7832 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4518,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1742,Z5679,Z1742,Z1742⟩,⟨(R u113 Z2507 113),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u87 Z1072 87),(R (R Z5241 u26 26) u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 Z1898 45),Z5807,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2664,(R (R Z7430 u24 24) u88 88),Z2664,Z2664⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3854,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u12 Z1421 12),(R (R Z5431 u26 26) u90 90),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R Z2098 u72 72),(R Z6777 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7704 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4421 u26 26) u90 90),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1602,(R (R Z5608 u26 26) u90 90),Z1602,Z1602⟩,⟨(R u45 Z2301 45),(R (R (R Z6974 u24 24) u70 70) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3105⟩,⟨⟨Z936,Z4586,Z936,Z936⟩,⟨Z1781,Z5713,Z1781,Z1781⟩,⟨(R u49 Z2523 49),(R (R (R Z7334 u16 16) u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3393⟩,⟨⟨Z1115,Z5263,Z1115,Z1115⟩,⟨Z1964,Z5846,Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39511 ok39511)
