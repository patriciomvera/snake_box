import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s26048 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109964249595934) (lf 90117) (lf 90117)) (node (lf 34637770743847) (lf 13422362670) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898132676) (lf 6124985639985762959368) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438291535) (lf 855787287454646308) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13624500363) (lf 139651063988320) (lf 13624500363) (lf 13624500363)) (node (lf 105015777091751) (lf 116560715481146) (lf 105015777091751) (lf 105015777091751)) (node (lf 729159) (lf 1071934784021839884) (lf 729159) (lf 729159)) (node (lf 8121147447) (lf 7010609518202224869418) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 1080956277062172702) (lf 12550627467) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 9371900865823608832078) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810637) (lf 1098992666072973324) (lf 1810637) (lf 1810637)) (node (lf 3293449) (lf 7674728341350577111096) (lf 3293449) (lf 3293449))) (node (node (lf 128105521160359) (lf 837761896110571560) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412634141899923931268) (lf 1004399485067329574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642313) (lf 96766955749396) (lf 66528037642313) (lf 66528037642313)) (lf 3490127))) (node (node (node (lf 872488965) (lf 112163272884270) (lf 872488965) (lf 872488965)) (node (lf 11216124826914795126824) (lf 139646433230894) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 131405666967755) (lf 7674593206973476683784) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 1071971067906097188) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 1116985074618007576) (lf 13892706439) (lf 13892706439)) (node (lf 4362543159) (lf 927853678659469376) (lf 4362543159) (lf 4362543159)) (node (lf 1827015) (lf 127550328438796) (lf 1827015) (lf 1827015)) (node (lf 13872496542763149099064) (lf 9002812845468741419056) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 352291) (lf 102258876825630) (lf 352291) (lf 352291)) (node (lf 69823350956087) (lf 16643981408) (lf 69823350956087) (lf 69823350956087)) (node (lf 876611) (lf 91268994875406) (lf 876611) (lf 876611)) (node (lf 3359007) (lf 107764756545596) (lf 3359007) (lf 3359007))) (node (node (lf 129205167038635) (lf 9371873823335123632168) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120437257) (lf 1044951123838697520) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 127553281785876) (lf 136904835899593) (lf 136904835899593)) (lf 3342691))) (node (node (node (lf 2617319431) (lf 12483584058) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376418857106) (lf 12214337590) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62127843418185) (lf 9002803816279254106120) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107217) (lf 96768163708966) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10134659219) (lf 12214255640) (lf 10134659219) (lf 10134659219)) (node (lf 66524279021593) (lf 1144046255204073536) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564368585) (lf 11408850956) (lf 14564368585) (lf 14564368585)) (node (lf 17114816699) (lf 107763951239216) (lf 17114816699) (lf 17114816699))) (node (node (lf 127004935774343) (lf 13422362654) (lf 127004935774343) (lf 127004935774343)) (node (lf 139650796044470) (lf 122606955347980) (lf 139650796044470) (lf 139650796044470)) (node (lf 8929278100447367282850) (lf 8781532962685419290638) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 129755123646526) (lf 3309867) (lf 3309867))) (node (node (lf 59927477723179) (lf 109962706092076) (lf 59927477723179) (lf 59927477723179)) (node (lf 119310502109321) (lf 1062965523153518652) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 828755793682972708) (lf 16040960235) (lf 16040960235)) (lf 3408249))) (node (node (node (lf 9740061028098481635332) (lf 1144024269602144328) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7852204069) (lf 139650191573046) (lf 7852204069) (lf 7852204069)) (node (lf 1728707) (lf 7674701293364533772296) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 8707908129171172032550) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 13825064984) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559987) (lf 1144024264971386952) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827019) (lf 12348489740) (lf 1827019) (lf 1827019)) (node (lf 1148553160883421374) (lf 9002839868166017318962) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 57728185999399) (lf 17046683678) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 122606686879780) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 801722100888141844) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 129757942218856) (lf 3350935) (lf 3350935))) (node (node (lf 103365905588394) (lf 102258876825646) (lf 103365905588394) (lf 103365905588394)) (node (lf 15772278987) (lf 15973736558) (lf 15772278987) (lf 15772278987)) (node (lf 132507057823949) (lf 1098975073886666788) (lf 132507057823949) (lf 132507057823949)) (lf 13086605347)))) (node (node (node (node (lf 1138821) (lf 1335326) (lf 1138821) (lf 1138821)) (node (lf 61026049810447) (lf 1117004865827602478) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970472097464516) (lf 792708304429416456) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192090831) (lf 1098981670956531748) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9887797121270128132100) (lf 17046986878) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669479) (lf 1144016568389992506) (lf 135802102669479) (lf 135802102669479)) (node (lf 974919) (lf 882786895388639244) (lf 974919) (lf 974919)) (node (lf 16712130803) (lf 8707718980185845383210) (lf 16712130803) (lf 16712130803))) (node (node (lf 1548437) (lf 11543085086) (lf 1548437) (lf 1548437)) (node (lf 35738222026797) (lf 1144027563506270286) (lf 35738222026797) (lf 35738222026797)) (node (lf 778271) (lf 1071986461069115404) (lf 778271) (lf 778271)) (node (lf 3293453) (lf 114361557975096) (lf 3293453) (lf 3293453))) (node (node (lf 128104984289417) (lf 92365419708456) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302198343) (lf 14161330214) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205487820840) (lf 9002812830075578630164) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3473749))) (node (node (node (lf 1409392645) (lf 136352529055790) (lf 1409392645) (lf 1409392645)) (node (lf 16174686381) (lf 17046683694) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 91268592222216) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913489) (lf 15570108452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026924169) (lf 11543085080) (lf 14026924169) (lf 14026924169)) (node (lf 35737953558553) (lf 13690830912) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 294924) (lf 1630359) (lf 1630359)) (node (lf 136905641238713) (lf 8560118009296671146032) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1466531) (lf 1144016568389681182) (lf 1466531) (lf 1466531)) (node (lf 34638576148527) (lf 139654083887216) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990885) (lf 8560081961807954444302) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 8707908141265799938108) (lf 3490079) (lf 3490079))) (node (node (lf 1053936882281627786) (lf 11275075624) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135164195684672269221896) (lf 14161412144) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803241) (lf 134150351650836) (lf 136905372803241) (lf 136905372803241)) (lf 3342697))) (node (node (node (lf 11208302727) (lf 131954482479168) (lf 11208302727) (lf 11208302727)) (node (lf 3825623061) (lf 109963377180726) (lf 3825623061) (lf 3825623061)) (node (lf 132505178595533) (lf 8707664918298619166728) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507191877809) (lf 6936804525309719674918) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 102261024309272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 7600977402648716738632) (lf 16644513974) (lf 16644513974)) (node (lf 761939) (lf 936845484885409804) (lf 761939) (lf 761939)) (node (lf 2089087) (lf 9002947953457562779696) (lf 2089087) (lf 2089087))) (node (node (lf 1035920284480454790) (lf 113256140750878) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 139650796044470) (lf 122608163454988) (lf 139650796044470) (lf 139650796044470)) (node (lf 7047258149) (lf 8707800029585975410702) (lf 7047258149) (lf 7047258149)) (node (lf 3211569) (lf 114362363281476) (lf 3211569) (lf 3211569))) (node (node (lf 59926672416805) (lf 927836087681400876) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906121) (lf 1044957721847988286) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846282987) (lf 936842186350477348) (lf 16846282987) (lf 16846282987)) (lf 3539321))) (node (node (node (lf 13490004103) (lf 13691805772) (lf 13490004103) (lf 13490004103)) (node (lf 7852236821) (lf 1144016568389730362) (lf 7852236821) (lf 7852236821)) (node (lf 64327135043605) (lf 107761266884616) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 129753513033766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330428896601853558792) (lf 786456) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001394393267) (lf 927853679867445324) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056403) (lf 1044938474622779404) (lf 2056403) (lf 2056403)) (node (lf 3227907) (lf 104465550524466) (lf 3227907) (lf 3227907))) (node (node (lf 57727649128485) (lf 92363272077352) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 116010422517796) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 882786895388770324) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 130857722298476) (lf 3506497) (lf 3506497))) (node (node (lf 129754989961386) (lf 1116994970222805038) (lf 129754989961386) (lf 129754989961386)) (node (lf 59928820162629) (lf 792708304429219848) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152652) (lf 855781789896425508) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 13086752792)))) (node (node (node (node (lf 1204359) (lf 918841537642201128) (lf 1204359) (lf 1204359)) (node (lf 35737416622125) (lf 13825065006) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028331806735) (lf 936823494652755976) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773485263) (lf 12751192100) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1171471) (lf 112155286552600) (lf 1171471) (lf 1171471)) (node (lf 105015642742935) (lf 139650460008506) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777875) (lf 93461307228172) (lf 1777875) (lf 1777875)) (node (lf 17114783987) (lf 107763548586026) (lf 17114783987) (lf 17114783987))) (node (node (lf 120958896783508) (lf 109955994992670) (lf 120958896783508) (lf 120958896783508)) (node (lf 12685099180) (lf 14227865684) (lf 12685099180) (lf 12685099180)) (node (lf 12986944728738600517712) (lf 8707529813608332689422) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244303) (lf 129754720993336) (lf 3244303) (lf 3244303))) (node (node (lf 1044936279962468488) (lf 7527172394363048755240) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15503843527) (lf 14161362986) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803303) (lf 7674674278363839266836) (lf 136905372803303) (lf 136905372803303)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 918841538581725238) (lf 4630683653) (lf 4630683653)) (node (lf 3959873587) (lf 8855274924974350483510) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 93467615510536) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 15972810788) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1450121) (lf 837769590141796376) (lf 1450121) (lf 1450121)) (node (lf 4362543129) (lf 1144027563506122816) (lf 4362543129) (lf 4362543129)) (node (lf 6510288981) (lf 792726996127137804) (lf 6510288981) (lf 6510288981)) (node (lf 1121531563521933496) (lf 7674692308155511570480) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1368103) (lf 6442975262) (lf 1368103) (lf 1368103)) (node (lf 69823216705583) (lf 950362884595482632) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990887) (lf 7674674275065304383502) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 130854501072956) (lf 3227941) (lf 3227941))) (node (node (lf 26941055131685) (lf 11543101484) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 14966734898) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063144) (lf 846767993437601828) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342703))) (node (node (node (lf 13355835527) (lf 139651063988288) (lf 13355835527) (lf 13355835527)) (node (lf 7852236851) (lf 113261912113206) (lf 7852236851) (lf 7852236851)) (node (lf 16174948559) (lf 8560117987306438590472) (lf 16174948559) (lf 16174948559)) (node (lf 132506789224625) (lf 101166210285606) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1677893637) (lf 136347495432216) (lf 1677893637) (lf 1677893637)) (node (lf 34638710399027) (lf 9371864833728054919240) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007691) (lf 11811553292) (lf 1007691) (lf 1007691)) (node (lf 14093884494345342271550) (lf 8781713125362212110384) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 26940786663461) (lf 14227767326) (lf 26940786663461) (lf 26940786663461)) (node (lf 11806208975238779568176) (lf 1826828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 8781695092272004923406) (lf 7852564517) (lf 7852564517)) (node (lf 3391797) (lf 130855037943876) (lf 3391797) (lf 3391797))) (node (node (lf 33538124849165) (lf 136350985551916) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262138234951729288) (lf 14161576004) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 11408850980) (lf 15772246187) (lf 15772246187)) (lf 3359103))) (node (node (node (lf 900812293645844612) (lf 14227767331) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93694038668630720082395158) (lf 109963645616186) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771141) (lf 8781695088973470040072) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641205973) (lf 6936768498711723900970) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269787) (lf 17046683672) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 116561923440716) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056347) (lf 1062953972912341004) (lf 2056347) (lf 2056347)) (node (lf 3293443) (lf 130853829984306) (lf 3293443) (lf 3293443))) (node (node (lf 31339370061833) (lf 11274666024) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111747322053) (lf 122608297689124) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 9932406804) (lf 16577847527) (lf 16577847527)) (lf 3227973)) (node (node (lf 26941189349391) (lf 113254932676654) (lf 26941189349391) (lf 26941189349391)) (node (lf 59929625468941) (lf 1062924286097981448) (lf 59929625468941) (lf 59929625468941)) (node (lf 1067481769849749676) (lf 11945787428) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 136352529055768)))) (node (node (node (node (lf 1597579) (lf 11543273516) (lf 1597579) (lf 1597579)) (node (lf 62126769446957) (lf 1144030862041055278) (lf 62126769446957) (lf 62126769446957)) (node (lf 100948774286038799349235726) (lf 9127100424) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080995317913796814) (lf 1071964470836232228) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 43433863667727) (lf 92362064068632) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076626847213796245654) (lf 109957605818432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777815) (lf 103358119837708) (lf 1777815) (lf 1777815)) (node (lf 16577781943) (lf 127554758180906) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613777367054) (lf 837769590141796382) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244511) (lf 139652204838996) (lf 35738356244511) (lf 35738356244511)) (node (lf 843877) (lf 936826793187639310) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 9002866895261339729980) (lf 3408153) (lf 3408153))) (node (node (lf 90068884478223274941366282) (lf 112161460944936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 1004406082808283184) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 9002857866071852417044) (lf 136904835915945) (lf 136904835915945)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 900827140340645946) (lf 13221666949) (lf 13221666949)) (node (lf 133603213598867) (lf 954863182198341686) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750412361) (lf 7231916385199915925512) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510795824) (lf 6936768496512700645414) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 114361021612168) (lf 954863182198259736) (lf 114361021612168) (lf 114361021612168)) (node (lf 8120639513) (lf 136347495694400) (lf 8120639513) (lf 8120639513)) (node (lf 8120967257) (lf 855777391849848844) (lf 8120967257) (lf 8120967257)) (node (lf 1121530463204868280) (lf 104465416306736) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88859811084653856798556166) (lf 918844280247222302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216672799) (lf 14966390792) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925315) (lf 8560136005003482988558) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 107764890763326) (lf 3211559) (lf 3211559))) (node (node (lf 33538124898341) (lf 102266124582956) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147913) (lf 14161477688) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052578913616040) (lf 1071947978161569828) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3482023))) (node (node (node (lf 1122313) (lf 954873085252239432) (lf 1122313) (lf 1122313)) (node (lf 4094107685) (lf 1116992771199860790) (lf 4094107685) (lf 4094107685)) (node (lf 16174948553) (lf 7674692286165279014920) (lf 16174948553) (lf 16174948553)) (node (lf 1085498367919390896) (lf 8707745999584586399782) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 116558232961156) (lf 13422362648) (lf 116558232961156) (lf 116558232961156)) (node (lf 94902964506261946789871642) (lf 8855392028460266979400) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810643) (lf 936849882931986444) (lf 1810643) (lf 1810643)) (node (lf 140204310388927) (lf 6936804531906789441586) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 31339370061863) (lf 139646433230878) (lf 31339370061863) (lf 31339370061863)) (node (lf 1441187619047669808) (lf 116008409137172) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241477) (lf 130851414065166) (lf 15638241477) (lf 15638241477)) (node (lf 3506487) (lf 8781713142954398154832) (lf 3506487) (lf 3506487))) (node (node (lf 103915728511147) (lf 954863182198259758) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302231115) (lf 15570985064) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 882802288551657508) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3473791))) (node (node (node (lf 2885804043) (lf 786467) (lf 2885804043) (lf 2885804043)) (node (lf 105015777091763) (lf 927843784262795322) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406084) (lf 134149546344456) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706416615636) (lf 97867943788586) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1269907) (lf 92363272028190) (lf 1269907) (lf 1269907)) (node (lf 7010609527555859234970) (lf 131955086458956) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321741) (lf 1098986069003108364) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 9002857885863061717048) (lf 3547567) (lf 3547567))) (node (node (lf 101716705222823) (lf 9150404808059149271080) (lf 101716705222823) (lf 101716705222823)) (node (lf 125908377247941) (lf 134154579509284) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 93468420816916) (lf 15503777959) (lf 15503777959)) (lf 3391821)) (node (node (lf 61026184060967) (lf 139646432968750) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871749) (lf 6936615357632695353352) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574767) (lf 1044936275599491108) (lf 69826572574767) (lf 69826572574767)) (lf 92369915805726))))) (node (node (node (node (node (lf 90119) (lf 112163272884254) (lf 90119) (lf 90119)) (node (lf 25841409253391) (lf 1144024264971190318) (lf 25841409253391) (lf 25841409253391)) (node (lf 990906280989769924) (lf 6493920521460625080328) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438094895) (lf 936852081955274788) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 909820593553129611) (lf 16107462768) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015777091735) (lf 1080966172667281466) (lf 105015777091735) (lf 105015777091735)) (node (lf 974937) (lf 81366276538380) (lf 974937) (lf 974937)) (node (lf 8523800691) (lf 7674692304856976687146) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269909) (lf 11274616862) (lf 1269909) (lf 1269909)) (node (lf 9224227823600260169882) (lf 1080977167783559246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 13959299084) (lf 794719) (lf 794719)) (node (lf 3178765) (lf 8560172056890246201400) (lf 3178765) (lf 3178765))) (node (node (lf 128104447402121) (lf 102265856147496) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670170696942895236) (lf 1004403883113906214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642281) (lf 6789203541226405904404) (lf 66528037642281) (lf 66528037642281)) (lf 3539279))) (node (node (node (lf 1409359877) (lf 6442827811) (lf 1409359877) (lf 1409359877)) (node (lf 11216124835161333661736) (lf 16107044910) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 131405666967695) (lf 8560036922513145774088) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946281) (lf 13959299108) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113259295359110) (lf 11274616856) (lf 113259295359110) (lf 113259295359110)) (node (lf 3825655849) (lf 112156629106752) (lf 3825655849) (lf 3825655849)) (node (lf 2023647) (lf 129749620129804) (lf 2023647) (lf 2023647)) (node (lf 136905775554745) (lf 97868346441776) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 417827) (lf 102261024309278) (lf 417827) (lf 417827)) (node (lf 35738356146207) (lf 1144050653250650208) (lf 35738356146207) (lf 35738356146207)) (node (lf 106994141370981130044981282) (lf 6936768483318561112078) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 8560226102284798001212) (lf 3408159) (lf 3408159))) (node (node (lf 129204227498123) (lf 116559507521576) (lf 129204227498123) (lf 129204227498123)) (node (lf 57729259970569) (lf 1044957720908464176) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 8781713109969049321492) (lf 136904835899561) (lf 136904835899561)) (lf 3211625))) (node (node (node (lf 2617368583) (lf 109964249595968) (lf 2617368583) (lf 2617368583)) (node (lf 8929061901273685835922) (lf 1144014369366474806) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192781) (lf 96766150443016) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107185) (lf 8560090982201348735014) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013707411) (lf 900822184887795736) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297257) (lf 16643981376) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711885013) (lf 801737494051029004) (lf 16711885013) (lf 16711885013)) (node (lf 16846315707) (lf 8560226095687728234544) (lf 16846315707) (lf 16846315707))) (node (node (lf 127005875298439) (lf 1144024264971190302) (lf 127005875298439) (lf 127005875298439)) (node (lf 139650796044470) (lf 116010288283660) (lf 139650796044470) (lf 139650796044470)) (node (lf 1876069) (lf 9002893891570336563214) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 130854635290686) (lf 3326251) (lf 3326251))) (node (node (lf 59926403964941) (lf 9371846803936382615596) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 1062972120223285308) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 846770192460890148) (lf 16846266603) (lf 16846266603)) (lf 3424633))) (node (node (node (lf 9740205143286557491204) (lf 927853686511222860) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7852204053) (lf 102261024358458) (lf 7852204053) (lf 7852204053)) (node (lf 1990867) (lf 8560145008904202862600) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 8781695105466144456742) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 116554675683352) (lf 12282159239) (lf 12282159239)) (node (lf 105016045559979) (lf 9372026963314640552008) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056415) (lf 855787287454646284) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 101167015591986) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727112241161) (lf 94569274638376) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 122606955348004) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 828743699055018004) (lf 7449944167) (lf 7449944167)) (node (lf 3375425) (lf 130857453863016) (lf 3375425) (lf 3375425))) (node (node (lf 1062952877965025450) (lf 900822184887795758) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 13893197963) (lf 16376291444) (lf 13893197963) (lf 13893197963)) (node (lf 132507057823917) (lf 11811553316) (lf 132507057823917) (lf 132507057823917)) (lf 13086474264)))) (node (node (node (node (lf 1204357) (lf 1597470) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 13690830894) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472298815684) (lf 828737101985251336) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 140203907735783) (lf 12616957988) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1207006484530044938) (lf 17047249022) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 105015642841255) (lf 131953878499386) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 1098959680723648524) (lf 581655) (lf 581655)) (node (lf 17114800375) (lf 104465013653546) (lf 17114800375) (lf 17114800375))) (node (node (lf 1810581) (lf 100059182383134) (lf 1810581) (lf 1810581)) (node (lf 4094124077) (lf 131955220676686) (lf 4094124077) (lf 4094124077)) (node (lf 1827023) (lf 15838576652) (lf 1827023) (lf 1827023)) (node (lf 3326221) (lf 8707908139066776682552) (lf 3326221) (lf 3326221))) (node (node (lf 828759099802173576) (lf 1080956277062369320) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13893181639) (lf 14966636582) (lf 13893181639) (lf 13893181639)) (node (lf 108807456308923179341512744) (lf 97866467393556) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 1335342) (lf 2483134469) (lf 2483134469)) (node (lf 16174686377) (lf 837769590544482358) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297806) (lf 7231889363602151653384) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913457) (lf 1071986461069115428) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1450127) (lf 6442827800) (lf 1450127) (lf 1450127)) (node (lf 66524816023607) (lf 113256140750912) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 846767993437601804) (lf 2023575) (lf 2023575)) (node (lf 136905641107641) (lf 9002839867066505691184) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3020234789) (lf 109955995140126) (lf 3020234789) (lf 3020234789)) (node (lf 34638576148511) (lf 122604673597448) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876163) (lf 8707655914397899292686) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 127555966140476) (lf 3522847) (lf 3522847))) (node (node (lf 8633913990596238000266) (lf 131952670539816) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754491495030974873608) (lf 14966718512) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 132506789159081) (lf 765703198936973348) (lf 132506789159081) (lf 132506789159081)) (lf 3244397))) (node (node (node (lf 13355786375) (lf 136352529055808) (lf 13355786375) (lf 13355786375)) (node (lf 7852204083) (lf 918834385984782390) (lf 7852204083) (lf 7852204083)) (node (lf 14027448525) (lf 6936804508817045258248) (lf 14027448525) (lf 14027448525)) (node (lf 132507057856721) (lf 8560118003799113007142) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 12482723864) (lf 1220629) (lf 1220629)) (node (lf 136351858475176) (lf 8855355999663247949896) (lf 136351858475176) (lf 136351858475176)) (node (lf 761931) (lf 1062946276330831884) (lf 761931) (lf 761931)) (node (lf 14093884496544902529118) (lf 114361021104176) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8486322021408760414342) (lf 1080977167783411742) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356260921) (lf 122608297689100) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 8781587005880947834894) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 127556503011396) (lf 3244337) (lf 3244337))) (node (node (lf 33538393350157) (lf 113261241024556) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769540) (lf 1099000917376532542) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 1044928579017981988) (lf 16040943819) (lf 16040943819)) (lf 3187075))) (node (node (node (lf 11342520453) (lf 1144026468625399884) (lf 11342520453) (lf 11342520453)) (node (lf 7852040213) (lf 7600959380553625829434) (lf 7852040213) (lf 7852040213)) (node (lf 102762974726248130400632900) (lf 8560226073697495678984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 130853024677926) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988180) (lf 16107044888) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 103916399583387) (lf 8855365009061525962828) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728667) (lf 1062952873400696844) (lf 1728667) (lf 1728667)) (node (lf 3252619) (lf 114361155321906) (lf 3252619) (lf 3252619))) (node (node (lf 31338833158153) (lf 927833887449923624) (lf 31338833158153) (lf 31338833158153)) (node (lf 55530505183301) (lf 122607894986788) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577798375) (lf 936830091722522644) (lf 16577798375) (lf 16577798375)) (node (lf 3522881) (lf 134156257230956) (lf 3522881) (lf 3522881))) (node (node (lf 129754989985965) (lf 12482723886) (lf 129754989985965) (lf 129754989985965)) (node (lf 44535388872717) (lf 846751500762972168) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152620) (lf 936846584397053988) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 109964249595928)))) (node (node (node (node (lf 1597575) (lf 1144021519011135528) (lf 1597575) (lf 1597575)) (node (lf 35737416622121) (lf 116554675683374) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028197556239) (lf 1044909887320260616) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452495) (lf 936856480001851428) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 43432789794827) (lf 116553869934616) (lf 43432789794827) (lf 43432789794827)) (node (lf 7010591510958326464662) (lf 918844280247222336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827033) (lf 96760244764684) (lf 1827033) (lf 1827033)) (node (lf 16577880247) (lf 8560226092389193351210) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960965571011592206) (lf 6442827806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 131955623329876) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 81373390077966) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293455) (lf 130854232637496) (lf 3293455) (lf 3293455))) (node (node (lf 1044936280432255112) (lf 8855337967672552390696) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 13893165191) (lf 14966669354) (lf 13893165191) (lf 13893165191)) (node (lf 132506789404873) (lf 8707691946493453205524) (lf 132506789404873) (lf 132506789404873)) (lf 3440993))) (node (node (node (lf 4630814725) (lf 12215148598) (lf 4630814725) (lf 4630814725)) (node (lf 92487031319406406267060242) (lf 102266795671606) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 44535523156041) (lf 6567833598545164107784) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722499121) (lf 16375513124) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1712265) (lf 100059853537304) (lf 1712265) (lf 1712265)) (node (lf 8120705081) (lf 116554675683392) (lf 8120705081) (lf 8120705081)) (node (lf 5973385289) (lf 801734195516096524) (lf 5973385289) (lf 5973385289)) (node (lf 1121531563521802424) (lf 8560136023695180660784) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 30239724216359) (lf 131948912050206) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705567) (lf 1004407179635572744) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892547) (lf 101164599672846) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 134153036005436) (lf 3309861) (lf 3309861))) (node (node (lf 33538393350187) (lf 7379517379178834346028) (lf 33538393350187) (lf 33538393350187)) (node (lf 110514274869385) (lf 1004407182856798264) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855486620552901755048) (lf 936839987327189028) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375473))) (node (node (node (lf 11208417415) (lf 918844286085726280) (lf 11208417415) (lf 11208417415)) (node (lf 3422855189) (lf 954863183003811894) (lf 3422855189) (lf 3422855189)) (node (lf 132505178579145) (lf 8707691939896383438856) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919587536) (lf 8560136018197622521894) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5704458261) (lf 524312) (lf 5704458261) (lf 5704458261)) (node (lf 34638710399019) (lf 7822347338732888768584) (lf 34638710399019) (lf 34638710399019)) (node (lf 614427) (lf 1098976173398310924) (lf 614427) (lf 614427)) (node (lf 115457101795695841518534718) (lf 129754184122416) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 31338833174565) (lf 131948912312350) (lf 31338833174565) (lf 31338833174565)) (node (lf 11806208975238779568176) (lf 1004407180038225934) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 127552879132686) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 134153572876356) (lf 3359031) (lf 3359031))) (node (node (lf 59927477723173) (lf 139649520484396) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443769480) (lf 14966882372) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 801737494051029028) (lf 1941613) (lf 1941613)) (lf 3383707))) (node (node (node (lf 1138699) (lf 14227767363) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855654) (lf 9371846811632964010042) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 127552476479496) (lf 119311307415701) (lf 119311307415701)) (node (lf 1117027414004498644) (lf 8707655929791062081578) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 2080595987) (lf 92362064068638) (lf 2080595987) (lf 2080595987)) (node (lf 138001528610987) (lf 1080976068271931468) (lf 138001528610987) (lf 138001528610987)) (node (lf 9224371956932425629850) (lf 1098982770468175884) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326211) (lf 134152364916786) (lf 3326211) (lf 3326211))) (node (node (lf 57728186064937) (lf 1144006672784932904) (lf 57728186064937) (lf 57728186064937)) (node (lf 125907840344261) (lf 127558314950692) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 8560036929110215540756) (lf 16040911047) (lf 16040911047)) (lf 3342661)) (node (node (lf 61026184060971) (lf 6442975278) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947140) (lf 9126903816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994217999302828) (lf 846777889042399268) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1335320)))) (node (node (node (node (lf 1335443) (lf 107214866432046) (lf 1335443) (lf 1335443)) (node (lf 62126769446953) (lf 131948912312366) (lf 62126769446953) (lf 62126769446953)) (node (lf 100949364644900102929465358) (lf 6494001586253917896712) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144046262788374734) (lf 13153894436) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 9961593097067773902854) (lf 819747494782369816) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9076653869361651826838) (lf 1080973869248479296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728711) (lf 104457765683212) (lf 1728711) (lf 1728711)) (node (lf 2039929) (lf 129753781469226) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572064459407374) (lf 100059853537310) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956091) (lf 1117024657037197408) (lf 69823350956091) (lf 69823350956091)) (node (lf 876645) (lf 1062927584633061390) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 104466221613116) (lf 3424537) (lf 3424537))) (node (node (lf 90068884532266470469812234) (lf 927833888658145320) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874311) (lf 1004407182319927344) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608430249) (lf 103364025614356) (lf 128108608430249) (lf 128108608430249)) (lf 3539297))) (node (node (node (lf 107762072748165) (lf 918841538850160698) (lf 107762072748165) (lf 107762072748165)) (node (lf 837769598262853778) (lf 100062001102902) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843434569) (lf 7674638242969750470664) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 7674638259462424887334) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1204243) (lf 100062001020952) (lf 1204243) (lf 1204243)) (node (lf 35737953443865) (lf 786496) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288921) (lf 936842186350477324) (lf 6510288921) (lf 6510288921)) (node (lf 8523833403) (lf 7674728336952530599984) (lf 8523833403) (lf 8523833403))) (node (node (lf 88859811120682653817520134) (lf 927851479636181022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216607263) (lf 116008409006092) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925283) (lf 103363622961166) (lf 1925283) (lf 1925283)) (node (lf 3227943) (lf 8560226103384309628990) (lf 3227943) (lf 3227943))) (node (node (lf 24741897609229) (lf 11543248940) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 14966784056) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 11140382756) (lf 7449976939) (lf 7449976939)) (lf 3506545))) (node (node (node (lf 22541666164743) (lf 109962102308936) (lf 22541666164743) (lf 22541666164743)) (node (lf 4094107669) (lf 12214599734) (lf 4094107669) (lf 4094107669)) (node (lf 1080978823360118984) (lf 8560136001704948105224) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1085498367650955440) (lf 107763280150566) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2080579607) (lf 112156629106712) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550665770) (lf 116561655005256) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810635) (lf 1044936275599491084) (lf 1810635) (lf 1810635)) (node (lf 1148555360443678942) (lf 7010591508201761865778) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 26940786663433) (lf 16107044894) (lf 26940786663433) (lf 26940786663433)) (node (lf 1441187618913452080) (lf 1004407180440879124) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443613413) (lf 134149948997646) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 129756331606096) (lf 3359035) (lf 3359035))) (node (node (lf 130304007577771) (lf 100062001020974) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893214411) (lf 15571083368) (lf 13893214411) (lf 13893214411)) (node (lf 132507057873101) (lf 936845484885409828) (lf 132507057873101) (lf 132507057873101)) (lf 3506559))) (node (node (node (lf 11476787339) (lf 1335392) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957927) (lf 8855364999165921312826) (lf 101717107957927) (lf 101717107957927)) (node (lf 8117540287063797563540) (lf 78067741605900) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136355885383892) (lf 8560118005998136262698) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1269899) (lf 918826688060915742) (lf 1269899) (lf 1269899)) (node (lf 9224227824150620029098) (lf 136353133035596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820749) (lf 13153894412) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 103366441533496) (lf 3178761) (lf 3178761))) (node (node (lf 97318121824393) (lf 100066832859176) (lf 97318121824393) (lf 97318121824393)) (node (lf 117111747289221) (lf 1728548) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 6567833605142233874452) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457357)) (node (node (lf 34637904994319) (lf 918844280247222318) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323589) (lf 8781289765007005958152) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856700463) (lf 1062950674377408548) (lf 62129856700463) (lf 62129856700463)) (lf 13086605342))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131954482479134) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 112156629106734) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062963875027697860) (lf 81372987424776) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 110620845065368920025317422) (lf 1044938474622779428) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1206988890263601156) (lf 1144046259834699888) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 135802505339063) (lf 1116994970223116346) (lf 135802505339063) (lf 135802505339063)) (node (lf 729111) (lf 765693303332175884) (lf 729111) (lf 729111)) (node (lf 8523800679) (lf 8707709972986590625834) (lf 8523800679) (lf 8523800679))) (node (node (lf 1548443) (lf 1144006672784883742) (lf 1548443) (lf 1548443)) (node (lf 1548349) (lf 1117005965339394126) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 1062977062656868364) (lf 778319) (lf 778319)) (node (lf 3195149) (lf 107764488110136) (lf 3195149) (lf 3195149))) (node (node (lf 101716705222793) (lf 9371783751342576058408) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670172895966150788) (lf 1044957720237375526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129453998121) (lf 7010564470111323176980) (lf 62129453998121) (lf 62129453998121)) (lf 3375445))) (node (node (node (lf 2483101701) (lf 6442999854) (lf 2483101701) (lf 2483101701)) (node (lf 11879686313) (lf 1144046255204073518) (lf 11879686313) (lf 11879686313)) (node (lf 131405532717199) (lf 8707610875103090622472) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946257) (lf 1062977062656868388) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171593) (lf 819749693805658136) (lf 1171593) (lf 1171593)) (node (lf 3825655833) (lf 1080976068271767616) (lf 3825655833) (lf 3825655833)) (node (lf 1826967) (lf 130849265975308) (lf 1826967) (lf 1826967)) (node (lf 136905775456441) (lf 6936804530807277813808) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1368227) (lf 1080966172666970142) (lf 1368227) (lf 1368227)) (node (lf 69823350956079) (lf 17046683744) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892581) (lf 7231916388498450808846) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 8707800054874742849596) (lf 3440927) (lf 3440927))) (node (node (lf 837764100167843978) (lf 1080956277062631464) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729796874249) (lf 1062965522348212272) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 129752305074196) (lf 128108474212521) (lf 128108474212521)) (lf 3228009))) (node (node (node (lf 9597689991) (lf 112163272884288) (lf 9597689991) (lf 9597689991)) (node (lf 4094107699) (lf 7527172402059630149686) (lf 4094107699) (lf 4094107699)) (node (lf 62128917192777) (lf 6789203534629336137736) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 8707664934791293583398) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 918836583665713176) (lf 12013723795) (lf 12013723795)) (node (lf 12416630952) (lf 1144050653250650176) (lf 12416630952) (lf 12416630952)) (node (lf 16711885001) (lf 846773490995822604) (lf 16711885001) (lf 16711885001)) (node (lf 16846250171) (lf 8707800048277673082928) (lf 16846250171) (lf 16846250171))) (node (node (lf 819747502366670982) (lf 112156629106718) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 17047216314) (lf 122607358050316) (lf 17047216314) (lf 17047216314)) (node (lf 7315726437) (lf 107761669537806) (lf 7315726437) (lf 7315726437)) (node (lf 3522863) (lf 134153170223166) (lf 3522863) (lf 3522863))) (node (node (lf 33538393350181) (lf 8855355984270085161004) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668971721) (lf 14161510460) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726091) (lf 855777391849848868) (lf 15906726091) (lf 15906726091)) (lf 3449251))) (node (node (node (lf 9740205152082650513412) (lf 1080976073842098252) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4093943829) (lf 1080966172667019322) (lf 4093943829) (lf 4093943829)) (node (lf 1728659) (lf 104462731952136) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 127554489745446) (lf 16577880243) (lf 16577880243))) (node (node (lf 100065692762246) (lf 14227767320) (lf 100065692762246) (lf 100065692762246)) (node (lf 103916399648939) (lf 136352864600136) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826971) (lf 882808885621522444) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 9002857882564526833714) (lf 3162371) (lf 3162371))) (node (node (lf 31339370061861) (lf 819747494782418984) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663171) (lf 116010288283684) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 846758097832935444) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 134155988795496) (lf 3408193) (lf 3408193))) (node (node (lf 129754184655018) (lf 927843783054671918) (lf 129754184655018) (lf 129754184655018)) (node (lf 8634004080183119200394) (lf 16376389748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057627309) (lf 828760191729549348) (lf 132507057627309) (lf 132507057627309)) (lf 13086605336)))) (node (node (node (node (lf 1597573) (lf 139651063988254) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122169870) (lf 954876376337989678) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1695823) (lf 846751500763168776) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 1062953972912341028) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9887797121270128132100) (lf 100059182252056) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015642841239) (lf 9372026955618059157562) (lf 105015642841239) (lf 105015642841239)) (node (lf 974871) (lf 9932275724) (lf 974871) (lf 974871)) (node (lf 16712130791) (lf 7674728333653995716650) (lf 16712130791) (lf 16712130791))) (node (node (lf 1810621) (lf 102258474074142) (lf 1810621) (lf 1810621)) (node (lf 4362575917) (lf 136353267253326) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 15972810764) (lf 2089183) (lf 2089183)) (node (lf 3162383) (lf 8781695115361749106744) (lf 3162383) (lf 3162383))) (node (node (lf 1044936280432255142) (lf 1116985074618204200) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 15503794375) (lf 1004399485335765034) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487591464) (lf 6936804515414115024916) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 1597486) (lf 4630618117) (lf 4630618117)) (node (lf 131953275011240) (lf 7379535399074901999670) (lf 131953275011240) (lf 131953275011240)) (node (lf 8781650092566125265038) (lf 7674611221371986198536) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856716849) (lf 1099008059235991588) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1712271) (lf 376856) (lf 1712271) (lf 1712271)) (node (lf 66524279136281) (lf 1080977167783411776) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002143725928598) (lf 1062940778772611084) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136904835801273) (lf 101166881374256) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6778363941) (lf 112155286831134) (lf 6778363941) (lf 6778363941)) (node (lf 69823216705591) (lf 950356287525617672) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876131) (lf 96766553096206) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 8781713131959281877052) (lf 3178789) (lf 3178789))) (node (node (lf 1053944578863022218) (lf 9372026945722454507560) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527527676485877768) (lf 1004407182454145074) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835670185) (lf 792724797103849508) (lf 136904835670185) (lf 136904835670185)) (lf 3309933))) (node (node (node (lf 10134610055) (lf 1335360) (lf 10134610055) (lf 10134610055)) (node (lf 4094058533) (lf 112162400469046) (lf 4094058533) (lf 4094058533)) (node (lf 132505178595529) (lf 7010591485112017682440) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856689) (lf 8707691956389057855526) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1677893651) (lf 113254932676632) (lf 1677893651) (lf 1677893651)) (node (lf 16644513960) (lf 9150503904843137646664) (lf 16644513960) (lf 16644513960)) (node (lf 1007709) (lf 1071953475719790604) (lf 1007709) (lf 1007709)) (node (lf 14093884496544902398014) (lf 9003056039848619868208) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1035927981061849222) (lf 13825064990) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738356260913) (lf 134154579509260) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693605) (lf 9002947934765865107470) (lf 7315693605) (lf 7315693605)) (node (lf 3309873) (lf 8781713136357328388164) (lf 3309873) (lf 3309873))) (node (node (lf 59927477755949) (lf 116559775957036) (lf 59927477755949) (lf 59927477755949)) (node (lf 7969930299079227113608) (lf 14161526846) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943787) (lf 1062942977795899428) (lf 16040943787) (lf 16040943787)) (lf 3219847))) (node (node (node (lf 13490004101) (lf 13826023502) (lf 13490004101) (lf 13490004101)) (node (lf 11363716799950966112292) (lf 900822186498523194) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 102762089264516544363790356) (lf 114358336749576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131093) (lf 134151559610406) (lf 8121131093) (lf 8121131093))) (node (node (lf 10330573028832560988168) (lf 16643981336) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001394393259) (lf 9150512914241415659596) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056395) (lf 1071960072789655564) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 127555295051826) (lf 3260675) (lf 3260675))) (node (node (lf 57728185999397) (lf 92365419561000) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 116011093688356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 1062930883167944724) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 26941189349415) (lf 1144016568389681198) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162573) (lf 882780298318807048) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 1062947375842476068) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 112163272884248)))) (node (node (node (node (lf 1204363) (lf 11543085091) (lf 1204363) (lf 1204363)) (node (lf 62125695688745) (lf 1080980466318344238) (lf 62125695688745) (lf 62125695688745)) (node (lf 61028197523471) (lf 1062924286098178056) (lf 61028197523471) (lf 61028197523471)) (node (lf 9372026984762366017742) (lf 1044942872669356068) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 25840603750407) (lf 6442696728) (lf 25840603750407) (lf 25840603750407)) (node (lf 9076653869361651925158) (lf 927851479636181056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777863) (lf 97859890610188) (lf 1777863) (lf 1777863)) (node (lf 17114783975) (lf 8707800044979138199594) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777399830) (lf 376862) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244535) (lf 9372026969911710318676) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348688) (lf 765690004797423630) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326223) (lf 134152767569976) (lf 3326223) (lf 3326223))) (node (node (lf 1400875) (lf 918826689403387944) (lf 1400875) (lf 1400875)) (node (lf 15503777927) (lf 1004403883784994864) (lf 15503777927) (lf 15503777927)) (node (lf 132506789404841) (lf 9002839851673342902292) (lf 132506789404841) (lf 132506789404841)) (lf 3473761))) (node (node (node (lf 10000343173) (lf 13087719478) (lf 10000343173) (lf 10000343173)) (node (lf 102816619585683) (lf 9371783759039157452854) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412365) (lf 6789194527430081380360) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 93469628776486) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202697) (lf 900819985864507416) (lf 14027202697) (lf 14027202697)) (node (lf 3825541145) (lf 14227767360) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 828755793682972684) (lf 5973385241) (lf 5973385241)) (node (lf 9187586568371679461560) (lf 8707709976285125509168) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88858040197222780681601030) (lf 524318) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638307647519) (lf 1044957718224109576) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892515) (lf 7231970431693979353102) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 7674728344649111994430) (lf 3326245) (lf 3326245))) (node (node (lf 26941055131661) (lf 819749696624312364) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035271) (lf 1062965522885083192) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150634525732254580904) (lf 1044926379994693668) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3441009))) (node (node (node (lf 13356032135) (lf 918844288233209928) (lf 13356032135) (lf 13356032135)) (node (lf 7852154917) (lf 8855392018564662329398) (lf 7852154917) (lf 7852154917)) (node (lf 14027432137) (lf 101164197019656) (lf 14027432137) (lf 14027432137)) (node (lf 1085498367919587504) (lf 103365233573926) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14295408787) (lf 918844280247222296) (lf 14295408787) (lf 14295408787)) (node (lf 33539064487979) (lf 8855365006862502707272) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007643) (lf 11945787404) (lf 1007643) (lf 1007643)) (node (lf 140204578889967) (lf 130853695766576) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 22542605918217) (lf 136347495694366) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702584) (lf 14161133582) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 9003074035555431710734) (lf 15906709733) (lf 15906709733)) (node (lf 3408183) (lf 8707908152260916215888) (lf 3408183) (lf 3408183))) (node (node (lf 59926403915789) (lf 837769590141796398) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 13959323728) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 828759092217905188) (lf 62129722466349) (lf 62129722466349)) (lf 3408255))) (node (node (node (lf 1006739467) (lf 131954482479200) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 918836585008037946) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771093) (lf 129751499767816) (lf 134704738771093) (lf 134704738771093)) (node (lf 136355885498596) (lf 9002803834970951778346) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 2080595979) (lf 819747494782369822) (lf 2080595979) (lf 2080595979)) (node (lf 102816351084699) (lf 13690994764) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 12751192076) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 7010609525898806263864) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128457) (lf 819747495453573160) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713432342661) (lf 129756532932644) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 91269397528596) (lf 16040911015) (lf 16040911015)) (lf 3424585)) (node (node (lf 34637904994343) (lf 131948912050222) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344237589254090412032012) (lf 639585916293333000) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 855785088431357988) (lf 1957999) (lf 1957999)) (lf 1597464)))) (node (node (node (node (lf 1597587) (lf 13086752814) (lf 1597587) (lf 1597587)) (node (lf 11215908654132681343016) (lf 136347495694382) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100949364644900102929432590) (lf 6567788562548890320904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788341966) (lf 1044949469739221028) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 9961593105863866925062) (lf 92363272028184) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076653868811560468630) (lf 13422362688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 107756703219724) (lf 2023635) (lf 2023635)) (node (lf 13872496543863466033208) (lf 130853293113386) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 303139) (lf 100062001020958) (lf 303139) (lf 303139)) (node (lf 35738356211759) (lf 16107044960) (lf 35738356211759) (lf 35738356211759)) (node (lf 876647) (lf 1071934784022020110) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 7674728343549600366652) (lf 3490073) (lf 3490073))) (node (node (lf 90068884532267569981440010) (lf 8855364989270316662824) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259986953) (lf 950367285326413872) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 104463537258516) (lf 136905372803301) (lf 136905372803301)) (lf 3195235))) (node (node (node (lf 1105927) (lf 1080971125435793466) (lf 1105927) (lf 1105927)) (node (lf 1089973376620322978) (lf 1080963973643763766) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62128917192783) (lf 8560081958509419560968) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 8560081975002093977638) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3422724115) (lf 1080963973643681816) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023593) (lf 139646433230912) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973286937) (lf 1062942977795899404) (lf 5973286937) (lf 5973286937)) (node (lf 17114816755) (lf 8560172052492199690288) (lf 17114816755) (lf 17114816755))) (node (node (lf 100616656707719) (lf 109957605818398) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551866551) (lf 14160265228) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990851) (lf 104463134605326) (lf 1990851) (lf 1990851)) (node (lf 3162411) (lf 114361960628286) (lf 3162411) (lf 3162411))) (node (node (lf 59926403964965) (lf 7527172396562072010796) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 950367286131720252) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 792726996127137828) (lf 7315742763) (lf 7315742763)) (lf 3252619))) (node (node (node (lf 40133852209157) (lf 109964249792584) (lf 40133852209157) (lf 40133852209157)) (node (lf 7852236857) (lf 131953610063926) (lf 7852236857) (lf 7852236857)) (node (lf 696403) (lf 103363220307976) (lf 696403) (lf 696403)) (node (lf 1085497268139327664) (lf 8560226090190170095654) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3691192343) (lf 13690830872) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 1117002666804510792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056413) (lf 1062950674377408524) (lf 2056413) (lf 2056413)) (node (lf 1148555360443547838) (lf 7674674294856513683506) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 57727649128487) (lf 1144046255204073502) (lf 57727649128487) (lf 57727649128487)) (node (lf 1597507) (lf 14161182740) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 765693303332306964) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 130855843250256) (lf 3391803) (lf 3391803))) (node (node (lf 130304812884139) (lf 12214255662) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772262603) (lf 15839518828) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 1044931877552914468) (lf 132507057873069) (lf 132507057873069)) (lf 3539327))) (node (node (node (lf 13624270987) (lf 786499) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957911) (lf 954865382027067450) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406036) (lf 747675606019325964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 8707691958588081111082) (lf 2023543) (lf 2023543))) (node (node (lf 1532059) (lf 954855485616750622) (lf 1532059) (lf 1532059)) (node (lf 9224227824150620029082) (lf 8855392031758801862734) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 1044949469739221004) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 9002866893062316474424) (lf 3211529) (lf 3211529))) (node (node (lf 128104984289447) (lf 9371765736944066543656) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670172896167502018) (lf 1826852) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 7674638249566820237332) (lf 1908841) (lf 1908841)) (lf 3359055)) (node (node (lf 61027123601455) (lf 109957605818414) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306960662733) (lf 9002650693891923230728) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826438324303) (lf 1098979471933243428) (lf 69826438324303) (lf 69826438324303)) (lf 107214866432030))))) (node (node (node (node (node (lf 1106053) (lf 136352529055774) (lf 1106053) (lf 1106053)) (node (lf 61027123585067) (lf 1080976068271767598) (lf 61027123585067) (lf 61027123585067)) (node (lf 1062970472298815690) (lf 747672307484622856) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203907735787) (lf 1062952873400696868) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1207006482449645572) (lf 16644595832) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101717107859607) (lf 12483035194) (lf 101717107859607) (lf 101717107859607)) (node (lf 778263) (lf 792714901499052044) (lf 778263) (lf 778263)) (node (lf 8523800631) (lf 103365502009386) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684845205) (lf 94564442800158) (lf 12684845205) (lf 12684845205)) (node (lf 4362575931) (lf 13825212494) (lf 4362575931) (lf 4362575931)) (node (lf 1040479) (lf 15570108428) (lf 1040479) (lf 1040479)) (node (lf 3244301) (lf 8560226100085774745656) (lf 3244301) (lf 3244301))) (node (node (lf 128105521225897) (lf 927833887450071080) (lf 128105521225897) (lf 128105521225897)) (node (lf 1630279) (lf 1062965521677123622) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 7674647256766074994708) (lf 66527500509225) (lf 66527500509225)) (lf 3391829))) (node (node (node (lf 4630585349) (lf 131954482479150) (lf 4630585349) (lf 4630585349)) (node (lf 132503030833321) (lf 16643981358) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297862) (lf 8781397851398063046664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946225) (lf 1071984262045827108) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11879440521) (lf 94564442800152) (lf 11879440521) (lf 11879440521)) (node (lf 8120639543) (lf 1117004865827602496) (lf 8120639543) (lf 8120639543)) (node (lf 2023623) (lf 134148203511820) (lf 2023623) (lf 2023623)) (node (lf 136905641238745) (lf 7674674293757002055728) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1400995) (lf 12482723870) (lf 1400995) (lf 1400995)) (node (lf 69823350956063) (lf 136355548954736) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 7674638246268285353998) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 114361826410556) (lf 3473695) (lf 3473695))) (node (node (lf 1053944578930204834) (lf 1116985074618466344) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135754527527676485877828) (lf 1062972119417978928) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803273) (lf 130851816718356) (lf 136905372803273) (lf 136905372803273)) (lf 3309929))) (node (node (node (lf 10134560903) (lf 13087014976) (lf 10134560903) (lf 10134560903)) (node (lf 3825623077) (lf 8855337975369133785142) (lf 3825623077) (lf 3825623077)) (node (lf 114912858317001) (lf 8560090965708674318344) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192074417) (lf 97867675353126) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013756563) (lf 954865381221548056) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475176) (lf 17046683712) (lf 136351858475176) (lf 136351858475176)) (node (lf 136354006204616) (lf 882802288551657484) (lf 136354006204616) (lf 136354006204616)) (node (lf 1144052310303654074) (lf 8781587024572645507120) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1035927981128999074) (lf 13690830878) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 17047216310) (lf 116010422517772) (lf 17047216310) (lf 17047216310)) (node (lf 7047258181) (lf 8560226076996030562318) (lf 7047258181) (lf 7047258181)) (node (lf 3178801) (lf 9002947964452679057476) (lf 3178801) (lf 3178801))) (node (node (lf 26941055082509) (lf 112161729380396) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 14966816828) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 882798990016725028) (lf 15906726059) (lf 15906726059)) (lf 3506553))) (node (node (node (lf 11342520455) (lf 1117004870861127756) (lf 11342520455) (lf 11342520455)) (node (lf 7852236837) (lf 12482773050) (lf 7852236837) (lf 7852236837)) (node (lf 1744981) (lf 8707745983091911983112) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 9003074048749571244070) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759285257) (lf 136347495694360) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648923) (lf 139651399532616) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728715) (lf 936852081955274764) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 103366038880306) (lf 3195139) (lf 3195139))) (node (node (lf 26940786647049) (lf 837761893560336424) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 122607358050340) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 855765297221894164) (lf 7449927719) (lf 7449927719)) (node (lf 3440961) (lf 9003083094431732973676) (lf 3440961) (lf 3440961))) (node (node (lf 1062952877965025450) (lf 102261024309294) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1679437) (lf 74769206706184) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 846774590507466788) (lf 130307497500845) (lf 130307497500845)) (lf 107214866432024)))) (node (node (node (node (lf 1138823) (lf 900827139132686376) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 113256140750894) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 882780298319003656) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203907735759) (lf 1098982770468175908) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1207006484530044932) (lf 109955994861592) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 135802505322675) (lf 136351925076026) (lf 135802505322675) (lf 135802505322675)) (node (lf 103367511432038938879508502) (lf 91262015537164) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130743) (lf 8560172049193664806954) (lf 16712130743) (lf 16712130743))) (node (node (lf 14832607381) (lf 4295344158) (lf 14832607381) (lf 14832607381)) (node (lf 12685107373) (lf 139651802185806) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738600517712) (lf 16375513100) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211535) (lf 127555697705016) (lf 3211535) (lf 3211535))) (node (node (lf 1044931881915957384) (lf 11274813480) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13490512007) (lf 1004407181917274154) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205353373736) (lf 7010591491709087449108) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375457))) (node (node (node (lf 2483200005) (lf 139651063988270) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 7822257256844736544822) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 8560054936911655288840) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 15838576676) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14027202703) (lf 139646432821272) (lf 14027202703) (lf 14027202703)) (node (lf 4362543145) (lf 13825065024) (lf 4362543145) (lf 4362543145)) (node (lf 1777753) (lf 11140382732) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 7231970450385677025328) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274378863047984037892) (lf 113254932676638) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576082975) (lf 1004399483054063624) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925351) (lf 97866064740366) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 129754989428796) (lf 3195173) (lf 3195173))) (node (node (lf 1417261) (lf 139649252048936) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 14161428530) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052579048063176) (lf 828753594659684388) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342701))) (node (node (node (lf 11208351879) (lf 1597504) (lf 11208351879) (lf 11208351879)) (node (lf 4094058517) (lf 8855364996966898057270) (lf 4094058517) (lf 4094058517)) (node (lf 14027448521) (lf 7674674271766769500168) (lf 14027448521) (lf 14027448521)) (node (lf 132507057660081) (lf 9002839861568947552294) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5704425491) (lf 6442975256) (lf 5704425491) (lf 5704425491)) (node (lf 1531963) (lf 112163608428616) (lf 1531963) (lf 1531963)) (node (lf 761883) (lf 1098975073886666764) (lf 761883) (lf 761883)) (node (lf 14093884496544365527102) (lf 127555160834096) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1384489) (lf 116554675683358) (lf 1384489) (lf 1384489)) (node (lf 35738222010417) (lf 1728524) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564549) (lf 114358739402766) (lf 7852564549) (lf 7852564549)) (node (lf 3277107) (lf 129755526299716) (lf 3277107) (lf 3277107))) (node (node (lf 59926672416781) (lf 11543511084) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560226109437932765320) (lf 14966833214) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846250155) (lf 1098971775351734308) (lf 16846250155) (lf 16846250155)) (lf 3416479))) (node (node (node (lf 13490266249) (lf 1080980471888609364) (lf 13490266249) (lf 13490266249)) (node (lf 1499191) (lf 8855337977568157040698) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 8707908112678497615880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641320661) (lf 6567833617236861780010) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10330573028832560971784) (lf 1144050653250650136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015911276715) (lf 113263388508236) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 12616957964) (lf 1663131) (lf 1663131)) (node (lf 3285391) (lf 129754318340146) (lf 3285391) (lf 3285391))) (node (node (lf 57727112224777) (lf 1080956277062221864) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 122608163455012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 1098959680723779604) (lf 15638257831) (lf 15638257831)) (lf 3195205)) (node (node (lf 34637904994347) (lf 109955995140142) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928551661581) (lf 936823494652559368) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218401956012) (lf 1098976173398310948) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 131954482479128)))) (node (node (node (node (lf 1335435) (lf 11544059948) (lf 1335435) (lf 1335435)) (node (lf 62126769446959) (lf 14227767342) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644900102929465414) (lf 1071931485487136776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788374758) (lf 1062957271447273508) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 43432789794823) (lf 245784) (lf 43432789794823) (lf 43432789794823)) (node (lf 9076653869361651925142) (lf 954873077803057216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023641) (lf 101158828146700) (lf 2023641) (lf 2023641)) (node (lf 17114783927) (lf 114360618450986) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960982613777399822) (lf 139646432821278) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244527) (lf 136353669906516) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457315920) (lf 828740400520134670) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375385) (lf 8707718990081450033212) (lf 3375385) (lf 3375385))) (node (node (lf 32438747504683) (lf 9150503887250951602216) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486430125394151096454) (lf 950362887279837232) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 101165002326036) (lf 136904835915977) (lf 136904835915977)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 107214866481210) (lf 13221568645) (lf 13221568645)) (node (lf 133603213631667) (lf 900819985864589366) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434573) (lf 6936768480020026228744) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 6789194543922755797030) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1712305) (lf 918834384642424856) (lf 1712305) (lf 1712305)) (node (lf 8120639529) (lf 131948912312384) (lf 8120639529) (lf 8120639529)) (node (lf 6510288969) (lf 846770192460890124) (lf 6510288969) (lf 6510288969)) (node (lf 1121531562716496056) (lf 103365904662576) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88859811120685952419553314) (lf 139646432968734) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823216672815) (lf 14161084424) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990891) (lf 7674692289463813898254) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 8560172060188781084734) (lf 3162407) (lf 3162407))) (node (node (lf 59926672416811) (lf 100067101294636) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614601) (lf 1062972119954849848) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579047833768) (lf 1062940778772611108) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 927851487487967304) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852154901) (lf 116560447045686) (lf 7852154901) (lf 7852154901)) (node (lf 16174948557) (lf 7231970428395444469768) (lf 16174948557) (lf 16174948557)) (node (lf 8892402629997261095088) (lf 104464745218086) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14295408773) (lf 109957605818392) (lf 14295408773) (lf 14295408773)) (node (lf 34638576115755) (lf 113263120072776) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827037) (lf 846777889042399244) (lf 1827037) (lf 1827037)) (node (lf 140204578824383) (lf 134152230699056) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727112241189) (lf 786462) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702576) (lf 14966439950) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443580645) (lf 129751902421006) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 127557308317776) (lf 3424567) (lf 3424567))) (node (node (lf 59927477723149) (lf 100059853537326) (lf 59927477723149) (lf 59927477723149)) (node (lf 1663051) (lf 14966980688) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 846773490995822628) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3441023))) (node (node (node (lf 2885787659) (lf 136352529055840) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407757334) (lf 112162668904506) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 130851011411976) (lf 134704470204565) (lf 134704470204565)) (node (lf 136355885498580) (lf 96768432144426) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 3959676955) (lf 837761893560287262) (lf 3959676955) (lf 3959676955)) (node (lf 138001260109995) (lf 1144026463994642508) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321749) (lf 1062957271447273484) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 8707709980683172020280) (lf 3514795) (lf 3514795))) (node (node (lf 57728185999369) (lf 819747497601056808) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111478853765) (lf 129757338239012) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 6494019607249497178132) (lf 16577781927) (lf 16577781927)) (lf 3457353)) (node (node (lf 26941189316623) (lf 524334) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323595) (lf 6493893499862860808200) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574799) (lf 936849882931986468) (lf 69826572574799) (lf 69826572574799)) (lf 139651063988248)))) (node (node (node (node (lf 7158066364012550996100) (lf 109964249595950) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91882494649641645491191848) (lf 786478) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 100949364644899552838074382) (lf 6936723444023752441864) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144045712696983758) (lf 1062963868517138468) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 13892706443) (lf 92365419511832) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 1144024264971190336) (lf 1515577) (lf 1515577)) (node (lf 1728663) (lf 114354578292748) (lf 1728663) (lf 1728663)) (node (lf 13872496543862660726840) (lf 134151828045866) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 319523) (lf 1144014369366392862) (lf 319523) (lf 319523)) (node (lf 35738356211743) (lf 1144046255204073568) (lf 35738356211743) (lf 35738356211743)) (node (lf 843843) (lf 9529753614) (lf 843843) (lf 843843)) (node (lf 3522841) (lf 8560172059089269456956) (lf 3522841) (lf 3522841))) (node (node (lf 102815948431499) (lf 113260972589096) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874309) (lf 1004410480854859824) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 114359142055956) (lf 132506789388457) (lf 132506789388457)) (lf 3309923))) (node (node (node (lf 1006706695) (lf 1116999922454822970) (lf 1006706695) (lf 1006706695)) (node (lf 1089971177395601554) (lf 1116992771199598646) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750395977) (lf 8707655911099364409352) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 9002803832771928522790) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422773267) (lf 1116992771199516696) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023577) (lf 16107044928) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901657) (lf 1098971775351734284) (lf 8120901657) (lf 8120901657)) (node (lf 17114816747) (lf 8707746005082144538672) (lf 17114816747) (lf 17114816747))) (node (node (lf 127005875314855) (lf 1080973869248479262) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819316918) (lf 14965571596) (lf 12819316918) (lf 12819316918)) (node (lf 1990819) (lf 8707745986390446866446) (lf 1990819) (lf 1990819)) (node (lf 3195179) (lf 127556100358206) (lf 3195179) (lf 3195179))) (node (node (lf 33538124898317) (lf 8855337969871575646252) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107668906181) (lf 1044951124644003900) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960491) (lf 801734195516096548) (lf 7449960491) (lf 7449960491)) (lf 3375481))) (node (node (node (lf 40134926082057) (lf 13423370312) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825508373) (lf 9372026953419035902006) (lf 3825508373) (lf 3825508373)) (node (lf 1745107) (lf 7231979435594699227144) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 114360350015526) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691241495) (lf 113256140750872) (lf 3691241495) (lf 3691241495)) (node (lf 94905178124558541550600218) (lf 13422559304) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810587) (lf 1098979471933243404) (lf 1810587) (lf 1810587)) (node (lf 1148555359906676926) (lf 8707691962986127622194) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 31338833174537) (lf 16643981342) (lf 31338833174537) (lf 31338833174537)) (node (lf 565315) (lf 14966489108) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 792714901499183124) (lf 16443547845) (lf 16443547845)) (node (lf 3506491) (lf 134154378182736) (lf 3506491) (lf 3506491))) (node (node (lf 130304812916909) (lf 1144014369366392878) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 15973638254) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 1062946276330831908) (lf 130307900154029) (lf 130307900154029)) (lf 107213658325027))) (node (node (node (lf 11476885643) (lf 1597536) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669491) (lf 8855392020763685584954) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002017000365523092) (lf 792711602964119564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523817079) (lf 101166478721066) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550627475) (lf 92365419511838) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 116562057658446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810645) (lf 1062963868517138444) (lf 1810645) (lf 1810645)) (node (lf 3227913) (lf 104465953177656) (lf 3227913) (lf 3227913))) (node (node (lf 101716168335497) (lf 837761893963087912) (lf 101716168335497) (lf 101716168335497)) (node (lf 7822338331541218279556) (lf 950356289538883622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454227529) (lf 9002803822876323872788) (lf 62129454227529) (lf 62129454227529)) (lf 3457359)) (node (node (lf 61026184060943) (lf 1080973869248479278) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 78074452492296) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324271) (lf 12348489764) (lf 69826438324271) (lf 69826438324271)) (lf 13086752798))))))
set_option maxRecDepth 524288 in
private def p26048 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xce47b950098a1a4022613c17718311df66388c1702ae309a3a7c7d30ef903be093874e81d303bc24280e8a0b71abc82d9040a13f03ac842876684ef1214241827688f3117c23c503188be40c23dbc7b90f6d427634685910d5d1db6109832506b11d163b687449f2b11347ca50398a1240e284dc31901b642661aa9037208d425e1998f878a0e3e1a14ac4bf05291f063e0869ca09b141c826471d87b613ca14ac0eb0e3a1a72149c29309560a527c3cf870229425626e84df05f9402619e9008a093045481b83588f83163c3e0475581ee09d416e87550ebb1f3c3ae478b8f1609d23a9c7d30ea53f8622e84f71eea19b4824478b9fc21d4a247c7d30f16123a849c6910d2a1502848d05d06b13ee622f8fb8a11f1354829476b8eda1daa846c7d90eff1ee43bf4f7b8d020a9c7bd506b8b021a7a287c4b7088a143a3ccc46309e51e5e2b785b28e431d8c3b487d30f321c843cb906b0229413e82780db0f360454395c76d0e55422e1338df08eaf1f143ab508981d6421e3c990858f8a1c6a841c68d0d1215023e8c7d30fa140e681c8114a1031d8c3b487d30f321c843cb8115099e144a82ac2510fa61d4c13a504b8642412c82a50618a0603dc288878f0fa6036c1979060a0c7418c390507f8846186283ec6bf0d7a150282dc4630d7a19a2394c72920b60d5a23ec45f09fa11f283dc45f08f911e61b88478a0f3140422583db080541de2aa85eaa0eb117c23c50738f321e5a838c0c304753e2e7c580eaa0df036c823506d8d820c42820c59d20813fa62b485551fd141ae2428512a0d3085c1ac50678c0e182c2a05065854a09d2821c5072085418e3e9878e8fa3141c3e850618e420452821c5130f1e1f4c3e8c7210fa2410a38cc4b508ba1c6282fcf7506aa41763cb905b8f321da282cc4c50b4e1ada82bc7d30fa14156283868706421b32829c5070d0e0ce436650518b4e196a827c4bb0a254136366904b8fa21f4c3b18354a0931e0423750478a120c6407b8114a08b1174258846f0f0f1e047ba471988de03ac3c387cf0e31410e08a848d0d994106345850d0b22150435f86070db540fe22f86710b92150281ec7990e5140ee3cb87990f8d40e61aa90378e421f4c3b1503589861aca097c033025d40ce26084ff08f540c627e837108f540be15f84bf01d91cde03287370f961bea816c5790aee12b2815c5cd0c2d402636086970db93f9609285791fc93e6e0928f9b051212b42bc90089f3704940a382c70d1a3e6a814c5370a76031c120471d8f8e1e6438e4fe78abe3f9a813c5550b6140962aa85eca047077418850218ab617c280fc07f09e5407626284aca037171c0d350198a6e17aa80bc64d0aaa15bc0be85b08f5f04a43d750158b8207a2809c5bf041201e40cc50118ade05f47eb500f809a12b2806c5690c2d402e03c82030331402602a8148a00f01ec0d4500586be0fbc1b750038e821c263c687090109400639e872c9fff04a4331823e9ffb1cec3964c2182ae30827fdc1df0ab619d433c86ab09fe11ec2798fdd0b8a17c27fcc38f003d3fde03b808c9feb04a4008823e848704a42978537029a00441214ff38252003c00a814d0a62090a7f8c07501093fbe31085e89fdb13042564feb9f3e16ca7f4c63f0b653f9e23b867a9fcb01540a54f9b8af212b235cc0391f351ac635884970d711e963de87a49fc717042f540ff820203fc00f47058f9a1c127f0c7d30f7d1b9637280048dcf1b9c0024fdf8b9e13ca7eec3ff07f213ca38fc0ed0df31be438f4fdb89da101a1c2c36107093f662b485b09faf013c0a44fd58e0a1f343a447af81863ed237ac6f50f5d1cee3e587368dd71bac39d47a18a461bd43d04fd38bd23f462e185c509e53f3e08784f2843f087c3a3c7370f961d1a7e6c541003e050c2a0801f0d32038c14d4fcb802a067c1204fc98cc619d27e3c7390e7f1f3439f474f8b8e06a2377c6ef0e9d3f1607e82fc9f871c0c39ec7cb0e79102e2e385ec880b102c26d84049f830d841c2801f0a020f7c2034fbf9f3204427dec7ad1f771e343844fb989fe11f27dbc7070ee31ef43b84fb58cc609027d9c7ab0e631ef43984fb18ba202040d545f38b9a06a22f7c5ef0a4e17ca7d7c1210086080c09c4fad8fa61c821a5cf091e4e0d2c79e4fab825203e407e82409f5301042b281389f4f124c2488fa581f63e8e04084f28eef01ec2e381ac8b731ee43bb45b78b7214942db4fa182ba05446094f958a163e526d5c11f023a04846d54f9f877e0ec42564b9f8b9a18625cecb9f173a12b27cec30107ab1b143618540879f0f5424a83ce9f370d8423b855f070917262e585c909e53e6607c80fb003d1e063c8858f8f9e1e1a2c6c58f0a3216321fac3d907e91bde37b8780890f123424386cc9f2f142c1c583db088e10a27cac38b08593e4e36086de9f230f6c2004f8f8d82199c120461d8b9a06b230dc61d0a5e186a7c6c0ed1f171c843e987169f131a5c1a24f878d9a3e1639487990fb53e0e0d281a901fa173c17dc5d109e50be617d84f105f13e062b185bf0c093dfe2ab85ae9efb0acc18383549ef708c413a4f79897e0ab434e4f77863e3dca7bac503096213dc28948bf917e0ac41528a3e917f234415088be9ee7037c08a4f718976143a7b7c0c3047d3db608e812e97db3db4015802517d93db664e8021181d) (q (ReplayFast.packedGroup 6 0x1f028c7c36908d9463625f879d210a1a7c24680eaa317198c7b7518996fa2f1c1268bb0a30f133c2668f86a30b09347795183834215028c0d08501d545fe06e8294a2fb19b4472517b8e7e1d228bcc31f01be45de2818354a2af03f48ab503386ee035c8195175898a169c1e5517388ae02e23bdc4b30ef545c603d801ea2df43fc20e516d81a60a940754f739ee61e3a8b5c2750ea61c5a8b4c4490855459e1b284f2a2cb13dc28851638c1e109a8b0cf850da1457e2b4907ca2bb41f436d515b8ba202040d4504381ee0ccc35d90428b4b166c2d28540a2b3156c2e08540a2ab00248aa51578d820bf28aac5011f7d454e7db836ca2a316b435b514f8a0213ca8a6c1671d59452e3b98734a29316a435851478c2618442a051458aba0e028a1c5fb0c7145062ab8f7f227f14c433a513d8abe0df289dd0730a2544e63308674a26f1b043715135854e1a72899c38b084d44c622b8406a25f1a24334512d89de101a895c389218144a627b84b1087e0da487051278142007a892c3830aba101a891c04f02993e462248f90a2430cf4371511f8d161ada88ec68b0db5446e11b86688b47168c2a051198efe1e5288bc43521814456048820f0171444e19580f7219d44462fb841d0836122c26981129ef70cac7bd510f8b8217b2886c5690c311f063e0845ca2170d9c065847aa213122c0765107827e1a642bd51058d1e1ada881c6c10db9108607e86c10841440636e86db062617d408c841b21ff1dfc39350fd857203ac246869ca1f70f742a046cb8e9e415c20b84d10d95423e26a85069ee73eb482b908f1ee543e61f08609084d43de17b84f2a1eb14c433950f380f617ca878c67f0a0d10962e4842507c943be1ef8402a1db0e2420c46f38b121bcc3d150eb8ab617aa874c3dd09e51f3607187cca1cf40f408c47818f0211aa872c06f098a16b485f478988da163c3c885128ef70da423683f30ef61e22210c6db084213ca871c131031d4386236858f0f22144237bc6f70f75437e25d8232a1bb0f6c213467b8bf6107233bc67b0a5219da86dc3d9083143662a48f6ca1af14443c0845ca1ab15d40a650d18b921862291c6f10a451a863ce90d10d420d9c335847ea18b036c862503ba07608ca350c5810d41434e7d6878f04654346858879d0b020e9c244869ea1830f6420b50818cda1172830c4c30d6241d483d85a3208b00e41c0503f87ee13ca80dc55906f9402e3748706a00b1ccc7e5cfbb011d3f0634786b49f530e2c1e54fa180e23e0e01a803708f5012e02584ac8fa70de483a47cf8ab6157435784a707951f36070801e8f9700e47e047c58cde40fa282c5052181140e28190808e43140c39047c3824e3e0a3dec4bb20c11ee627b90448f6b09a43da412f8aa604ba3d8c12720351ea608f900a8f3f152c80246cd82b63e8228bc0171f9511be0b18fa8822f142408b4135823e04d2119c5030a2d066609182328273047c09c4137823e04da090c1210331066e090819a833b04840ce436d86be0db21b7c35f06dd1066282841888bb1174237446b88ba11aa28ac5030a29141e28386cc8237142408d41138a12044a08cc50902311b3e28386ce8d97141c36546d38a0e1b4a20fc505083d1076282841c882f141420b441b8a0a106a374c7bd0dd11bfe3de86fe8de71f3437946e78f9a1b9a3b7c7cd0edd1cbe3e6872e8ef71ee43bd479d8f8a1f0a3bcc7cf0ef11d463e787508eb71f4c3ad47618ec21ec23c6c7610f511dce3b087728e271e3438947018f1a1c02372c7cb0dc91c363e5870c8a471e7c29146f38f3a148a002c6f300091bb637680048dd31ba400250978cfe1aec07b90968277047c09d450f8a06143a867c0df022b142408a50cd897614462818510a1970bbc0d38537034a005412050c98cc6031413e823e88f3130427e84788da3141c3684f798d023de27bbc5091eed41c60949070a067117c81950138242404a803c127200d3f5e0928fd68eef049c3bb4fb582523ed2863c575173d3e4e2868f929f1f04a47c7461d824e18721bec36106f90e0e1b083828cd3118c33440c988ca03220a5c12502950536092814c834b049c0d24149824a05220a3c125028d0516092814488ff117c23f447b88be11ea1f2c36507c90dfe1b0837e87030d841c044298a1610a21cbc363072d06b609381ac834f049c0d341ab824e06aa0d4c127035110ae285842a884f142c213442d8a1610b2217c50b085d1b8e28686e28db7143436d46df8a1a1b7a120c129048108fe094823e847704a411d423d825208f27b7c1291edd1b7628686dc8dc314343705011824a40427d8c1271f61431606980eaa1870e3425650c18226134c20c50bf8716113c1e950bd806a01c485dc01101b142e606e8f718976140c07690871ee142ae1ed84068e3f1c7c3cd471981a61c623dac26304d637ca3bac7b50ee9161e0998e54858312fc160805f0b0e42aa289c5030a2542de28480db022942d621c90a8a1671d8c1ab50b18f8a1dd2857c4bd01d91c6e38d87c50ece0d52855d0ab01d942b635d8507065a1a1c3665043a08612142418f8688db1174236509fa13e0d6a38cc66d0e3141262849048a157123434f50a987120eb23dac7c50f69429e34586b2a14b0da41d346f1800a1e34378504f8a12413a2f9c1270be5428e2aa8540a143036c0754f738a12) (ReplayFast.packedGroup 6 0x7245b7526d972606ec5a8526b85020d1a933c56f028d2d269338b451692071459f5267a4ce2d9c0e58b6ea4d3003c0d45267838e07445cc52658ade0a040a3526383aa2f72926c0f7216d49260c19262a2f701945b9c7010e652cd60da917a96572cac59a816716e52cae0b48b2aa47f00b47f84ba396ce2cbc0b78ba2972b49245e34b818a1a49345c09245170748fc49b4b81a49a143448d8a4316d70ccc5154b6196c22e545b3815317012d865b58b6102ca2e0a5b5c15902a22daa931c56f0092052a930c07724bf16f40904a69a46e29a419d8331124129a62868937065e29a2595c175165549762fb8a109617180c58552558aea051a027c04f028948de91b9254a4b70cec53452598b76176292bc3270672275a92ac50d24aa27b4193890ca4ab143418c831b122d3e062088f80a4a715bc9234b85809205224d6c04902892686024899d8ade05224bec97d133a2d840b48b84933b05740a88b7292fb2d9c5d18157170125ae285850d12d625cc285850d12f925ae2fc85f712d525be285850d135a25bc301899c92fb17ec4d048f5807e018219bc337120a0cd44be433786760cdc47a52518a1a0bbc1a24a97896e2a5a926d24d249f0c9c190831b123149362869237122e0c7c4ef49a18bf22682925c7090e6549265dd834f1755491e0a480130a81491619c832d1241490e28689e1121e0ccc4fc52418082489291fc32b14d148f60bd8049247715d40a452398a1a0d1291bc50d064a0c8c18b8928a46b010409d52338a16143430d52318e5a1cec09b522f8b7e0482916c62b0ac6162a915c2ef068548a6021820b2449489e024801e92cf259c4b9833311e548962b38138a447188490152218bbe150290fc50b0a1a486e2e6921aa43b01ec30e51658962459290dc5750c3d4866285850d0c42186a90bc5751fad4856285921380f6013c051427384b6097c704427184e612341384c3582d205bc61a5211898a01c2907c02d06da3edc043520d804a3db2905c055009e10a2803c5c703b6401a904c54d240e3ecc2ec51b58ac646d28bdc07722f546d62a491b5240d41fe2e085750c8241fa903c02b1ed945ee2df81f3044245ec0905205808615943a3c1f704421d1c09c4edd80ee07b40904deb8c061b3a6c8c389087210626c3c5fb087a106a6b5c4ab0db61b742ba829102992bae6b58d911bee094c76e4ad595aa2b2c21c8aea9ad735ac6c3825f1bd535ae12382491ad53b7e76f825f049237b276fcdfb04a63b7a564c443087a11145644ad5886a10fc56a52038b8217a2900cd9f1c46097c78451eb808e47aa200c60d0722109a1bcc4fd07b611242f08379080147fe1e18559006e0e0a8fec5550ab61aba8fdc4b704651b2e25b83890872180c11986cb0f1d47e6240848b0a22418c08a51f78a0204428fac7d90fb61dfc83984170902144275accc51bae075475a51f383d6069a8f8c0370ab20f0c1c051ef814602e28f6c2a7057222ea721c1ad03c135863db87948b5f0e642d74c1b983605a40ae8175180d306e6b0816f02ae306a623cc471c863ada6b0cd611811390e6f181d119a1311e6238e0b038e33ba623c1c5039632a260ecc4702de055c60e4c479c86055462351eb806a01c28f4d1e91ba233040e88e86a3d347a40df81b9195147a68f08e0aa3cf479c70181bb19cd479e0df81b9193d3a0e7418cbb03a237226e1d1e71b8632dc0de8c989b87070c6e151e799d6381c0dd8e84a3cb47940df81d11b99479665e81b91945478e0ab815d1bad409e31f9026991300bc019802b19110b5616a8e8aa1af12c486b51e199de06ec74351df832e3a1a6e1c1d51b8539be7518ead048e378a6dfc2551b5136266f18ca9039e38ba6c1c5cd034d35860b18dac9987330c6c18def04c635826c1c26104be3622661cee11b0609ac6f24c959b7e32540d88cc29b7f06ec0da8dd2996732cc73781c71b7d448e2ba9122a3bb469c7b651db883647662658510a3af032c8e051d58dbe1b8434a907ca3a713e428851d18a6614e430c51cf8a4e18628e6c4ff20e9461e30784510cb545fe1b891a2a0d7461c7b9cf730a2540ee25c8445207641aa818c4c108f240c433580cb22fd472e25f80eaa2ff1a048bf51c98cc6471e2ad8674a38b19d42af847aa38740b40a651c1898240c28dfc1a90b9a171c32c51bd8aaa063a8ddd0930dc146e60358067003d46de25d8512a36b162c8d9c78d0e6946c61c980a10851468e03791a2a35f418c866514ba2960db2889c8c10462232a3d3c7010f4d433e1ec841aa0ab19ac14a4f7b9ef6433c8894b01a0aa1c5a50ccb010bf628628d6c79d0d3d3dee06f8f7aa35703e41f284f2a2df03e411d50cfa07a1d6208dd16f02353e2e06f8f8b219d39d635f86e2999f333c0dd8e74a35306948cf51a78e621c1a8d2c1e10eee07aa8d1c5ab08b20f3a8cfd19f234a468c73881d1196146960d881c7038a32da8d1c1b9037633128cfd19f1bae324c0df8dbca33f467c64881cb1b8546860dc81bd1d69467e0da81b3193132fe0d881c7197d467606080e4a177001c85d519b8012005406c519981b63e2c85b519780720e121e2c4cd0a250ed61e283b5095946562b6856b0959461627b845ca11746148ca908b1dcd465612882551c15461671991851e650d262868348a32703740755191818603623e0c66d09f6))) (q (q (ReplayFast.packedGroup 6 0x133c289534d86224d2e2f28406a6930c8c18f89dca0930c8c10b9048a68f133c81c51ad891a46b29a2c32313d54d0e10d835aa6830c647be50db886a436a99fc4b9055645e25b5c33916d54cf650d860f141d4cee34b833d226d4ce62ae837ca66f0cfc36e53359dd236741298e10a6671bac3835331860a037c82948af864e22ba997c5d107c94cb681b8118a6570f5427948af864622ba994c2bf05294c9e1878110a64b09f4256532387963fe61b18ff8a6430864186835aa63f0c8c1088358a6370e2455753198e0a1bf298ac36915014c4615f92a0a6131a5c36d51ed865e27e27d1cfa30f85472e34082ab0d3945ae10b8eb8823f047c0208736934b269450d821b12d92696109821713493de626e931096030c9c98d478b89de044238cc71911d10a5618f80db262a0a541aa4719a63247b438c9308852b1a0406d829504d209448b591ca852b1a0406d8f790f160a5238cc0fd15761c6406d931d1622296c27f8681262a0d54182811101962c048e5531d86460c7c4ed5319a63223a298dc32314414c6655d93092536402459252979f5a415c94b5317957a0cec4f94b0196020a5298ac681097e1d8c3b387530f3a421413a8f7904ae03aa952c43701324a92989c61d25e203ec27952c98c1e4b22988c4f102214c2e191831913cd4c269859308a61f0cbc4f9513f8a4a44fa986c7cd1fd94c2e15982b9119d4c264748a8725422aea983c66d16254b9629292e498e314cc1b1853906ca31c2982c1db0bdd1e2e127878aa6072df45af825317614c0682b86d0a5ff0dfc1be80370ab2064a97ec6410db5231e1b488c6a5f7149c29486c6a5f3030c12052f385724bca97bc145028e014c81652f58292014c14b52f3856e228a978c08103593fb61c78feca5df25ac5f052ed824e07827e6c24d1bf93b7e0c985a51dbd3dfe09482351f993b7e0c9818b0ade3dfa6c9cedf1b254bae07e86c105fd4ba62ae85c50bd14b9e2e385e8a5cb14bc2f452e38b8e06b2970c49709320a5a96fc6610d8d0a5606d8294a5bb149c29b8674a5b74b2c8e352d98cc21b1c29391389e173c2c6fd816f18a54b5e77c82651bf94b56149829b01c20902969c18d2556064a146c28f051a12b2968c6970dc14b3e24984f2a59b156c2ae847ea59714a429b85e8a3eb0f6421a860323ea1b42961cf7b1195474e21a91d29f170ce47c55127813e449a544ca8906660cec4f34a89a5862a22964c451085519ce2ad8672a58f13fc27952c58a160e2c7f651c5a38a3ee2961c32f14414b061328e22a56b12e427c92b4a57f0cbc92652bd86ce468a95cc33325714aee2ee8540a57319fc87885070d76232a95bc43515594ad63368780a1fb12e428987930f3a421487e52b38aba465a958c38b209d44d634091348f0310fc1b487810a21480e2ad8e75a40639d42f452af8572428238cc2b90e314ab615690a0a55701240a652a9a27219d411b82fca54f0c2c0cb82de8a0f2ddc283525389f246da927c4bb09f24284843d087236d28d618f831914691f06927925312511bde2fd92a50dee18e238cc7c1091a1c62952c5fb219d4a8e87f8418a5430c1c84d529b81b619fc193929b25333eb482b9298a0a70c9c81c84d520993e2e06e80eb1f161c5c26a905720a54a7e184909aa5370afc3b1929b06a91c6627d8718a53b035406b801ea5370afc25f87bf0e2e1a7413490a8a5330c9c94bd0f109aa42da94acfad20ae045c26a90f0a52716542cf907ca343377c8d08e72a52319b455a51ab802a11948d5528f8baa18e2946c0fb07c6020a93bc129024a0a62929c31924a5495e404880b003d1f0625f80d30f81463e27d918ea4a70c5418d891ea48f04949235245824a494a904c1d5241148160ae920480fb136c03e47cf8aaa1f3a921c5c724ed25be190924492d725ac4b74edd8676495a534ca6924852b560da8edc95932b2456a4c3582da30d286bc4f721ad09ce1318272a34306c48d051318a0244c216dc55f05b5409e2b490269ad7014c6b5528b8a0243ba097c11d025d1e7e016879ea50b034c25d84f708ba1e147d690b6a1c3199429b85310c32199c37147d5896213dc870475f85ba1d7c3ae903d0faa4a12944c50f088a1e543db863c8dbf1a54348907d20ce1b7a7f6c45f1fd94a1e21c8389082d1096279807d80fa109293ec3d91b211dd602f8774a3cf0d841b2850108ae100a6dcc4c32399308e28091e68efb308c3be816302de36e28f3c36106ca1022731c4550805389e6618d95048e35ba638c617085d308e6388e6302aa389a366cc1b24fa1b346da816718453a0e8f38e82a50b03dc19992838a0e4a06246811490c7370c0e991e485e30bc427941e3a3e6078a42bc863086a10fc42b486390c610e442a527f88a20d941b19162a4fb306c61e8ddd02aa38f28bac36106c645d293dc4c309fe11ea93cc4c308f549de0ed85eca1530afc8e54775887642a43ba863ca09f027c1f184289f53480c2f485c30db52e9e2268fa885b711dc1c142d985b6135416c45a38b32168a5bbc4cd09aa413a5b7cb6f16ee07140e98ba696ef2d9c0e68b76a4eb2e4c0dc8bc6a4e7142c938c0070012028a415c82b105a15025d1c129024e0c023a3c6690a8111be0218746823f047c2374b2b96562e8a937c4e509c6143493582fca0d71a1c8354bc38a060d625b7cbc31732) (ReplayFast.packedGroup 6 0x46c41bd913120fa3e647ee439b855a0e6c25c8ac7157e19fc9c988bc873712e415685130992133c1198f750a02479c1cd8109020a234c55a8ac701b6470484b840f14cd0e6e8f384b911a62ad456380db057219fc84b839b14cd14262b98618891f374471781c319510e761858a668583157c20442ad852a0e742478793210a1e743c7874f1f5a140425c884f11a621349d082b901b60b0455a80ed0d42263c02c8abf0456115c15680b914ce024407e86c12242044c87c85f509a64a1c557448f8f26421425c8a9d11a64e8415c91d715690e76563867f13661e4c842879d0f1e12e428488d301b60ae481d80ed0d3e2afc1ce83a508ae2f5424749b38cfe22f654e88d305724e8406d9055156922e60ff81188f8f0f6c21542ad953e234a14ac7c70f7e1f1c14a82ad1eea2ad414a84b90f8e0ab4119843d27262a748c688cd057240c2156c4b90f261e7484288b9055a12e445e80cb255a234a45ed1c1153922e634082a720750a5614a8abe914b4e4c54e47c7852a12e445280cb0212040c52088bd0f8e27643c887930b1e42147f088b909ee42023e3c295114a042408180cb148222f406a8467056614041f384b911824a64350938f27721f1c53083131ffe455a45ec2b30196140425c88bd14aa26cc94d8fe1271e117c06a8a5f210a0c4c28686c10f26455c27982331ffe0f6c23c8a4f0872291a452c2950a0228dc452850111620acc9dc92c2936722f49508a30916303f499348a58a0228dc159869b05922974452869b0cee3dec78a48a5897247049ca91c108ce14043c9879b145a1dac45888a501fa1be2452c9b3114a0acc99049b3857e1a841ad8219136528de51e88b305724e8451c91c10d4228da9cad3931491276625c85131eea133c45c80db057e41244ec4fe181b642a2516c79b0ed61e3c7d68319272a493445248b1897222c415f8a2c94ab12e47f08a549ef719b452b446b89ee11aa4eac31913a90a5614a88c10f7e234a156d29122690a5615682b91ef60a549dcd2a114653dee5208f7b14cd4dbe08885e526dd0ab68f3845701b6140425c80fd055a1a0415c8a4126924ca6281938f06aa1f2606586f9860a0442156c0fd0a0212e4156932905724edc0658111060a45e49d08ab4855b03f406d850109720ae482a82ad0a2608cc26784c907360c14207933f1066292487c843914a1103e4268a9d21f210e4557439b81b6415407e85010a12044406590a123321c5c37c83131f5a123c3e4937d02261a7c87c840f07362b5a156c0db01fa0ae482a850109721e4c3cd879d210a1dac15680cb02220c149dc934906a94ee615c80ed0d3e1a7434d82c9153a0e941358df6a65312e415690850f263dd455a932914ad0ab606d90a921420ab452053b7a742295a8b4c3db22d143e622f850b07b6112420090f88e3b142c38e53b586f611ea961d2c3118146361ed844726d141568e0847901964152350c4b90b024e4c2228793231a1a8295cc8f12572232a3b7c76f0f454e662e38408a3b31c9c7d6877f0f1e476420c532b8a1610043cc445389da101c22984f109da4e64088441b8db61b742fa831323b6045c26784d30a22446420d50f986f24caa7c8c44907b61004285838b21f21e642f083731f211e662a083d50f314ece2678510a6d314049b453b18e9e4ebe3c790cca75b03dc08b8113065e036c45651db8e4e3eb43bf878f23b5475e8eb90a0a2c711448b1478b8f16100a064c23501914e7e222939ea75731ac70e81551cb94ea62c09288a74f10f454a53a58c0627d29d1c391095947d627c91f4a56f110c95b46df8dbe1b729d0c4f701a619b487e539f88722ab29cec55d07094e6e07e8ba291c70da447151218d2e44829ccc40905b700e416d5397a4a61c629cac30904320d5a9c8c44527214e4e2228232a7231e3c8fd538fa33242842679086a71b0c341aa4f7d81ee0c647be538b871247ec3c7874f222d4e2638c8994a35b44ec3b44f7d860e3df481c91ad0ecd231e10988aa918b231c462538781be0c7c08c5385a64241747ba49d5863e27529c1c21306b128d61938a34a703358431d537f82b649027bbc79b0ed64d023dfc2b309720c7c8bc87bf04a23dda2c1c583043618ea9bec129024e0be2834c32320d116e62dc8794a6f7179411481eaa6f315742ad9074a6ef101c9bac55d0bd54dce7d68a9fa49a0cbc4fb49ef953e0cec4f753718cfe0cec28350cf886a02648674a7ba0fa13ca537c52f0bd529ae5358445087229ea535ca6b087a29ba569cad3088a10e457e4ad395b210f4569536f89de44c233dc3890cf54db628084ef1f320dec201536b88aa4da61b88402a01f0144807536781b6037c460531594e24c5453b536588222382892d12508054d8e10c88ea935726ac10b821b12e126ae511821313554d86545821713d5413e225904e945f084445649d586462752516ca2f23824d74516535f87b6112c203535d888a1a828c6c0cb23194d3e0cf83008e531ca408a512b886644aa94cc4b9064e19fc06d929916ee1e3c9a78f86a6b70c1c5435359893613ca9abc37109823fe67fc80690799472e1b891c12516472a9aac21706a54d4e15f9198a6a30afc84d530d8e42085c1ab51cba0664c3494e4f778d02037c13a875920e640f47bb47c7949a295c23c8a488f7f472c3df87c71f5a41cc7bbcf77269f)) (q (ReplayFast.packedGroup 6 0x4cac2ae913093cb4a2c94e49e389760aa48bc49d98fb6026487346f98e2e42147d687930df1106688c841893870e442144987887a02642fd91db023125a62808fa308ca117c273919b01b206a401c9398917b25a404c8986914b22949cf8a9a914b11149d3479d867617e45bb86cf0fb61c8e839903d0df346dc26790b68d0312ec06d83390d0e3dcc5bb84cf1f0d11f6261847c8cff3dd455a4609867637aa25cc6c50c1212e233ec0db023112e628583db08924d6486e439b85720a9c4594379a0ba08ca15fcf0507463c3a15ec0930c02148a156c44f25610a5614a82bd01960ab41cd84b9057e144c27c88dd05661a0215fcf7706f10ab615e80cb052a0ab425c87bf057e237446084f90a261e3c3cd876b0cfa4024478467da0ae0acc33f8327252a1b441ac81ff11590afe25c80db057e42a49c7908506461e4c37c42ad819612e41568793210a234c25c92ae857b0a5425c839b057a19f446e88cb09f23ddc289467d857e1a049cb878f0f363ddc7d6876b27422a044f584ff064642dc33e83548d034a8453b440f86ae4d8c45442bd87360a5425c840f11ba22b427c82b30646144c3c8879b0b1e1dac834931f057a23ac45488a3116213fc472917d256a11ac95e88d8881f103c80486808df3494c505469d86460462340c2bf01b61efc25c934913ba4edc28184ff263e22c44db440fa5320afc06d84b914520c8c9d0850316324c7c27f88b113a50e6e14a84b9055a1e3c3c98fad0ea6415c3ce908511a627dc06d9371158e4afc53382b9214240245208681226a0cd412b827485bf0cbc51542bd857a4e0a156c51309f22aa214ac29507361a5c28682ad0a0212e416f80cb021240241bc80f706324d4c7bb87f3115a1fd42898f7504664d04266869d08621d8c8e5875b081e4a9c39188a886f312e446582bf268a4e3a16fc39b055a0de416f8f771eea103c8e0869da6222392207c4b905664a847be88eb0b02236216fc2cf0a020b7c08883050df24d4447088ad268202643b18fad27590de61cd82ad0a020de427684f10d82044418288bd0d3a103c7ba8a808d3b12e48e0840f04662a2c2228a70881f0acc3cd876b268a0d521bcc29507361a5c156850109720de480486dd062627ac20780f1099e044428983050f361dac452440f8566232c54580db20910de61cd82ad052a140425c845723ce103c18281050d3a144c7ba8233099e0de406d82bf20720c8c80489ea8d3b103c22b87910b1e270c80483110bca10141b3869d1501270e207830508ae1434280845f238213cc1eb83db20120c4411488cb0f361dac3c990850f1e1d3c25c80db057e03b41aa8059064602e44f189e501223642207c4570d2e140408880f101fa103c3918313137227ac108830d1196036c39448bd88ae4d3240bc3df01051c8e2f2840707ba4bc40f446f987b611249a6469d89721a72365c46122cd1a868e088d88803238404c88ac86f31fcc28688e50d3e117c1ed8379080229ea34fc8e511c2470421c88d885bf479c22b831901ee12e427791310bca1a7c3918fad0eba1d8c3c785130466133416f8f750d410b7e18482df06aa065c15f88ac8d4313bc4e6881723824db44e091b10872272a34fc0f7249a045c456809101324b24470467d81e21be2207c4f10db90e6e156840f07361a7c47893a10cf91a7e94c867f064e19f44758f750a0a4c043c7439b8d3e23c434f840f055a140425c82bf0d9608cc594843d0d422c3c8c6839a8d970ab415f80db0d3e103c28084b90f1e1e4c3cd8fad210a1dac8238fe10196470436580fd11620444182835506b60c8c45e935d144922f6571821913851b2e54686a114e51a7e20782ad09724a6433f832711d6141436887db20e608cc9c9843d0736463447045058bf222b2207c2ad081e3dd4282867d91ca4a6458c4505855a1404282869f0e2e19f44788a91057e3f8494f909b0196274c182936e8cfb1a7c3b192992682232a282c4b9081e08cc8f38457055a0a5428080fd0a0a222447890f901b60afc587843907360dc48e0903326d24154945929d0f9a138433e8fec8a0b140407e84b9081e144c266823323ce0ab494c8327136643c421c87d707364214282469d8cda11aa207c40f0f1e0ab434f869d13b2415c94c867f064e4a5436880910bea45a447086cb11591a7628082ad08ae0e6c207879b0ed61e4c3c791e701fa1a7445e89d996324e8447848bda0ae4a6433f8327252a1fcc3688f9126c91a7607e82ad052a140425c869d060a042445e8d9f1632034c478440f8f2642143c791e7055a1404207869f01fa14141cd843913664a6444490f9161d26ce3f990f911c1141622b869b22fe0dc48e092f3059a101406581091df633846ff85e51fc20744454440f8f361dac3c990850f1e1d3c7d691e708ae0ab414a85010972103c1cd869f01fa1a7418288bd111223c487c80db057e40bc587835b00b20e2488a8504917b0c9c452c2b306a91a76842879d1e4e04440658fe111e219fc19382b30d3a3cf4784825104f23baa34fd0571f5a4ae406d9299208e2a42207c4570d3645fc16682b31e110e6e573929911b10ab61cd84b9055a3dd414a840f156a1a5c28684c9846610c4427884d157e472c452440f852a0e6c25c82ad04663dd455a91e70d2e1434218845f109a472c54e8439155e41e41ed840106f2) (ReplayFast.packedGroup 6 0x33aa75ace071996074475a4e0783a607540e48cc4947b381c51e8c9303ae3ad251ec1cd1479381e6ef8ca30396381a7b9c2b3117d36a62e781a69b2b198497d86789b231ecc3dd874f20e6145411984cb0902105a6c6cda91e2a097c7194d8788be118c33c4c998d2e1b8a5eac27b031d2d268048697035a173c36d46d38232045c245848d09a6135420f908d0da52b8e36086da95a71aa42ab913f0b692a7e1d1836c95370bbc30e4a7b809a014425690bb09860b22534cd8d1b2a099c6b14a6185620d52349c2930a621a4c97a4a5f81ee0c6408b4487864e121a51ac2a106a1121e82b8fad090d28c608c8117090a4eca4efc72723b61dfc240841c8fa719c426187d29367434c926498785624a823e0ca350f8101f6277807c8f9f13143e7446b896211aa4b4c69322351f461fc92e8896712cc8c747c9a46e29a22e8c5d125e1090e14582ef1fe6090c0d644218a161082365d37508051a8633186788cff15d48154611864e1f42243c11702321354243441b81fa0c3c8fb440f863e0c8c4ef429b8b2e0e341e541918132106a08dc0d321ad044e14a811302360a6c33f833d11ca3dd43cd876b0f22163c27b84b10d82448446986110a0203f428686cb11d623b420780cb021211b48ab82ff06ce030c11b85cd20f2036486380350a0a1fcc14f82af1146168c0c8440f8a02103c19188ac8cff0a6c08988d30c2223ac9b388e5118212c418f82a10a06141683488ac82270a6c308850101fa046c360850d0d96036c25d86a1067a448428280cb02122e8c8ab82ff018608dc2e680d9006a00e483c8113056203ac84287931eea08cc2188ad3080a0f3c2aa85690a8114163609121097614044588505022619fc7ba8233162610f457f467f856212ec3c9879b210a1dac85080d316264c844e6411381b619fc55f8113155d1a8625d80db01fa25a406586a105621f2407590850f263dd452b46a181b61a824b4c0db01fa22c435082b10f92295c4db938514b91a8625d8ab50cfe29040698793054a460214dc11b20120a5408d86110536234c47684c30d421b0428080fd0a1a117c27983db11d62384460936713660c7c25b898711591a8607e850102221a8418288c10fb312dc34fc2a122f10a6e08d850101fa184414d82b10f92297c1899009056212ec360850101fa143422f84f307b61a7c084915721c23dba34fc501116247044db8a4914ba4c8482e9392853712ec06d811b0d82140407e850d08be13cc1ed83df0c221b2c34f80cb0212035c06a8ba3003e1f643e68697067a44847f682ff218e229414d8233053e42223ecc0cb09762afc5578a41087a0a9484482328d3f1b0428080fd0a1a117c27983db23822afc5578a9d2726044e3c7811313ed184608d86c101fa140414a84570c2223b43f988d30d164474305860f0c0e402447087d9115a4d9c9a483d7013204648808fad08721e3c46c8f75098a23944d9869e8c2303f425d8969158618443458ab52012440c0698a4106260a949c7496981fa0ac452f900926911846360850d0d962134561911d0986182c8048a308a0b1404225907907b618449bb44c981be026499683548237132453088f112d213245308327023623ac47285051eea1e3c539cfad20ae1b3c36884d52501046e2648a61052a23b4261811b096e1a844d9c0d501ae1fcc3fa88d908aa0dc49458ff92539046e14a84c914c225a44768501064e0f1420784c311d629cc34788ad20d2046c14f88e10d6611dc83c440f81fa04444588305081d25a62648a6111e21324530896911ca12c42648a6112d2140453d80cb11ca3dd43c8858f09ee0c9c22b83c508da0d9c20285e511520c344d94a7b864e03f408888b1060a22a447284b1078a26ce517835692d31324193845714c2140414a89b30212035c06a88ed0fe6130c4b484b711b2169c9b5837107be4c8a4b4c32714e60f149bd88a912d24e321e2c3270ec61da4281905720e60f14243496991521a3c26187f323ce03f414f82af114616a4115818d0d6a2d248cf813f0ce20f544b44a7391824d9c83549b3a3ce03f4280811123820c1447689b311b249e41c484b708720d9c11987930f3642c43b583a707520d541ab857d02ea016414f820f0326228a530c50101fa0ac452f8327064628a252fc4bb01b64ca2264c4c911a5291e2c29288947b073c64c49d9852a23b2264c9d9147a295408480cb09762b1c3408a4109922ad433f87910f26163c8429185148e4282264c68f157e032c25d80db098613243c78793210a428414f86b308ee27dc83c8113155d132655f823309924e4c21884e126d22a7252ac2951585293e2d18192948f09741308e0a947b2b1c4ec84bb01b6140414a8681157e2b0c5208a3d156a19fc06987910f26163c8429185214209846b84a3d8d1e12ec8e084c324f22a741b3844527261e4c8589085147a0a7c16180ed00be263a51ec6b7240215f4225931b074d28e62ad867882271d3c7d680990226134c6c34a25846e3dfa4ecc0db01fa140422b91e7109a2b1c4fb833b16ee27645128aae946f4b0479347d98a1a1b043658407080615743cc411b8bf2026421e811b0fb21f6c3bf903d2221046e36786d109aa1234244811a8f93278c3e484bb05520c7c9c74a318f8a28b634590a70d5e16a4162469d81321a724ecc9d91bd5289683c83db0972)))) (q (q (ReplayFast.packedGroup 6 0x20e453591fb0f1e20a406d87fc90533eb44dc886d0ffa1a7440d48059052201241fc09923e92016436836106ca479c61185010ba6100c0898431101a1ffc40285f71b2218e410b87fa900f13f493c47f1900e1fc44dc883f022621da414c6c10a1a0d9423080fd229d1fc6433886d10ee1fc425d91d31096201c3c780db1f5a1a7441449d3852a202a437ce2f1a1606ec74d478189621e0242cc86f138221624e8c389087247624d8c9b11986092c12a8d62939f0d841b285011cc527363c791d290c7218c6e149cb9bde272c6f28de6939737bc12e8de6938f041c7e749b9909e26e43fa49c188b245d2454c389087222a407683a90a8e0aec37949b9930e202a4dbc2bb268526c66618e270492094c6fe490989d2138c25648a9896e42d22ebc5bb0a9a175c7d9920c9033325c65a81bd19b9205655885fb13f11f5e18c8a8c8ec3178c95d47438ec21d0a302c5bb0c091d667e890768eaf17bc2e085eb0a4a157483c861887eb0594720432d845616a432e4115a15a1f5c3ab832d0d0e0452127c1531d51016e34785a905861ada011c9cf115226ec011805b13a1045606e823120c9016e14a89088047273c158805b0d16008c189910313720c5c4d8405b856226c44e989cf064a008e48484bb271e034c4e684ff01964af493c8367004626ec95a8dfe804712ec9c780d3139a130c06d86f901da0164066802301961c8c3ac850310322054354824f12c6017c02d89c1238242fc4e389cb09f2494c21a878f0f223eb43bc811507ea03d48058084849f0b0c4dd89b706aa0d64127820f21c609c295ec0cb01a6273495cc4c31f714ad606d84bb0df24284281826506a9431615890c4a1330a8484c43038d1e12b217dc2fb06054ac60c189a0a55f1a342c886b6a2b319748ac865a953f009c54f52ad89861ada71bce4b02d238da60fca69183d4a9e19a9046a2bf1a2c82e915f0db942be02f90aea33312f407b9198a5470a0492a52a1806a036294fc03906fd43e627e90f88eab08c43aa44b381a612ca94dd3b122551c562aa863f0bd51c4e170823c8bdb170432190ea8823170432185ec833b01e410484110e260672302c6250ace104404e86050ec21c5209dc0410aca058c09d479782fa1e5a0c3c18725331aa4166529585d20c427fecffd248140963269024a52306141665281806e451291bc5370ab60c4433c84ff01fa3f4291ac4a70d5d480601083eb153d47e629b86788edf1dbc2c651518cce0902859c32714e51e16262868f05864542259c7850965416e26890b28f071a2c82d47458e8a1e0a3c2c7850e9e44aa87bc68b22050bd617a90f6a3eb0cec08b4faf86a240dc8374985864a47d2482c5250ad219e435748f791ee0cbc198890491ef23dc19d8984953f151c54f41398ace16fc10281388a3b1cec39e8faf0a3a1ea28f2d1e51b66058c9d551e582de4eaa6a8cd511a820e8c5fd4e8d98ee3d8c1d18f50985b3a341d18c2ca3b705bc8ebc3a31c252fb60138beca15317e48549068a3270a5438c518f8aaa17a2329d0410ca546367988e87040a39528c2c307124d46062de8077011a45fe7e1812093ab118c120491993aa45fc48c8317121545fe18a831d12193ede7db808ca2fb070c6de4a6f8a4a29ba8bcd291158545a69838b268cdb19b450b49d793c2243c19589d68a1312b42e48508a2cf03f41798fa2a27712f48245135a01236a46c186daa26315ac8ca8f9f0706130c2db501d8b6616c4347901ca2433bec70581531ca9446e32390409f1b3e349264a6982d6057c6d847b594d21ed496b4de584ce379276cc2511bdd379e76c824b04c2379a76ccdf304aa3b6288ac025246a3ff47b6511181fa0bb47d14f9b9f364bda880c54d03aa481a878c4430a29439e292856f0cf21ad2870c17d13391d7e35d80f706661d7a5e6cbcd25ee395a86bd1ad06ad434e241913a94c312ec289879b0ed62982859c489083d42a65398762a14f43a42a0509b80aa052284cc31d06a240dc8235041a0821af488e5097860e42621e2c763078a1c8482b908f8906423a846c4b7088a18f43dd90732725412e154904a86f30ac425d837906a9422606080d8a1030c9c53990b2a0d71554358505d8d161b827ebc56f1fad3f961f483a106d9052e24c828702953e6e1438f9a833701dc2de819a82973f940a58053095911be2b3815108dd370e6e191e503ae070464850558c4a49625b9c02716e60192389c09d0e261d0209cc13900060482824c2a92325411e04c80df023140f6307909322b940ee22a903323820dc494580d526ae4a72818c0990646045c8fc92a2a05f09e411d4ff99ff2097c1298ee29ff3365c1238d8a9fe705540b38e409fdb3fb47f98d71049e37c27f9c265049a362a7f6ce0b1b36094c7734fcd98ba0e8c7904fcb8c5618c47b44f9180f607825b9cb73025d3e1e75c8e5702a238427bfcf7f1d9e18a47654f7f8c5a18ac7ab4ef98cc608f2224c50107b611249a54ee5807e3b8601080649c0f01ec0d64a3d9c0e28f21d6c48509160eb2704c5cf035537be7048def1dca09647704e099efe38241238ef89eff09147e64f7d8cf249e433a4f7b8bb23f2c3d64f77805202126b4c169240d322602181f7027100c66448d69190600c464e4d69805200b46b44eb59baa37e40ae8dae9ac7358c12b8dfc9c0f381c75a81c5038e) (q (ReplayFast.packedGroup 6 0x246a6e1cdc31b9a37140e18c9a9b9b07540de8cb89b8733c470681bb1d1136fe40c81c303aa3702390c0f706321c841aa4db58cc61c4a1d4c4bd2162421488483a89407188c92c49438a9600b41b6491192860c9419389109287280c19189429b5f1bf438280869b5b15240b78f6c9b3301040aa8064840b058c102811e902701dc0aa81bb1025047e010811e9b23130c1c145cb8b96101a3a3c12715361d1a6bbc4fd0e3935be26184ac9ad33a5467f81bb1c3d20be70882471dd109ce13992f9105d0b5e78d82d71dcd359635e86bf20ce46ea16bc2d71d0d358e6ff82491be133ae2618cc50ce21aba662c5590aae41d2661c25f1bd132d68918e5499230c8c18b89268d971b2c2f749d588ca27524b9c6bb06360d5482690d30ed10ce64b9833911e504de0fc8136990f07fc1104c719faa0882611c6270b760fbc2ec4461824e118c23085c72145302613d9254949f05745274bed82ba4ccc5274b6ba002497a2b3c51d0e0504de2b381368a4314840904ab183e648ba535c7730e16023a527c565191127e601b939c93af15240ab85650b15273e05a81e4939b00e444249cb8aaa192c2d949b983f24dfa4d0c64312d3170430c48f5807e0192454c17b13412216273845f09b244941bf487789224b3a436c4fd080d219e0d98cea838346844338cb103823312433c1d7038639c2431c863038e073c0da8dcc90c7218c65181b11979218e0db81c9192121662ad8d8690af1494293861683d307a4431802290a3117c963428585060a144844849890e1e3a41dc295157520e68c98aa2906f14048924835894e1b6421343e987d233ec7a483ed1e9d20c6273842690433c9c12e8f5e87d30fa47ad83eb1a150fa61f483ef1a051ed6280840684e71ed441082731aca09846cc482f905e379c6f7482f9db2272a413c61720564052410c7b504e6096412e8d6e903f0cfc9848344903b3e2419f48138b7e0814409481b8d1e1a2c1a34813a4823f1c09042f185e60bc2302c043041601d430244ab864e42a21e2c3270789052e255814a902324644eb45238066148a407c02111e9202e34b9134900b152c7f247fd838e35a23fdc9cf20751e0627c8780802f006400b436f8aa60dba288c1b70a211fc627c887e8e2b170438a471384f21c4a3f4c05917d91f9e0c092648fcb31c402e407d89ce01f2040c081265d1f4e27e87d28fc349fc02e47df949e3b7a3bdc5cd2625114e26e84528def10dc37b477989764e3a27dc4fb0ef5005e00b91548de712dc9c946c989764282308c32716d50dbe019836e8c03060c5c245fda55a19e229ec6c312d114ce6bb81bb190d0e1628084ff0709148e2a9914b025d14662a68f6c8a2307c403c925e811302248d39100811300ac1f68088818f0b9c0638fb48a0f094c12b8e32849f13f49da417382e6093c6ed815d1c39093e0ab81511d8505ce72e8e3b02d236ca0b0c173049e3ad40ac81611bb905ce0b98e3702ca05b471e41739b5e36b40b98db4849f05440ab824e882b31540aa8dfe8827149c8fc43f39b7e35c21d3cda5072f094c777436b8a9a48321aecf6d0a32322215ec399072d045e04c8323022d06467ab8f5b0c463d7202ec87f13a6017204bc603064a1b4202ec05d10fd024e21a84f9090612242889119218101763f387f100ba202c049882110da219421e89b9107617ec40291d110d60264345933b226e20c418981908127017440589b910da13e421a8097012614543c7874f254a206a049c7f100ba025c049880b0d1621b421a91d1267644dc189882d106a02642fd819193be411a04bc09310da10d427c880b137220f442485150f1e3eb48e88827267602649c38a5c812721b421a880b012622144028826812721b421a84f91016024c28a878f0e9e4a9441740938a7a14ac29c853310da10d441b405d8fce1fc44dc886d1382215c364819100ba1ff441486f31019017643689b90fe21f9c4e088570d9206443f48829138218841ae87e50976036c3fd8093029e148c40286010bfa0c9c5bb82330e461be43c787910f261f6c24386110ef242c42838097082a104c26780f30d06207c3f0882111520fcc02e83a706d60af2291c86b23a61e3c7d6869d105d024e06d809310d6218440984f900be0aec7b8409381b612ec1ae88050c0217f41938b7704661c8c37c878f0f221e4c3ed84870c221de48588507012e024c20a8413099e03cc341881d1022203c3ef83f311520174291836b074d207615d80ed00be207a401c17302da30223fdc851100a20723f2c8290fee20143f247e9938220ec41c84b723a61e3c3a7927d0132206a0c8c9c110ce1fa440184b727161fec0c84803938220a44308805103d1fa64e087e88d93270442b89b910da17d443386c90fd3200c9c588008d9327043f48855096e215c43685390a660644364861e832321ac34586c103222082421d1fb21661e3a3f4c9c110ae21b42fa89c110b20d8427c84ff24f2032c43b884325361fa243bc4f910ee1e3c3c9874f210a44ac88b87eb09020ac48504877a19a1fd242cc62110ee1d3c3c791d322ca12dc42c48778bea270489590cf103d219e41d8839109712dc895874f139920de402882a90531a2c57147fb900a2082379c6030ff50fce37985470a8a0fca402c0990c060cec4ef86d28fcf20144dc8837100a26e43f391e7139e) (ReplayFast.packedGroup 6 0x241a8aac1511c15253e826894e8e5303dc3944a8594ea1c645424839a6a220e289bd13711b5453e0dd8cee94f348f472a41f383da07c40f98a78a29b171c2e8914ba03e06b288ad02909e5430616f9114942b202c8ef48918bde2854797488f9122224c1b4888ea14b25041b489509507255c55d88e9214a261c54150a581b62a1c07b90a492bb3cbc99c8f20924b47f47e947d7924a452c3eb8ac09267430447849259266257418d8924a2970c9c1998a64a2430ccc1938a669fbf17447ef4fc39df6382c890816b247a317250acb1d142a2bd2558cfc3156144de38c88e6955b0d1455650198a52406277bc5cf0d8d335e66b8df303aa3bda89ac9890256382a898d37920a544960ad8dba8bef17dc507440b835e102a88cc33b107e180c8b05117957e1754554440b947a467c9bc840a955b070478d49f1955a17e42fb89f0955b4e94556511187aa4442816c45f205940563e692c492b32c0480a895895e72bcc10b8a04996b04f40c74a799e6232d469d49e793ce026453c4ea39d46094c6f148b787de3cba45ac8b506d222da88ac33f1e35247e08b8099123e1c9a888d18305fd114e2f28452a213055488a4a038a8a280a5b5c1bd16d5022603a80889f0318a47c0414b893e052a6d6c0251b59250e1f78942900b009c40247fd8a921ff200bc00f002d01f6270807c9ff7182c303860f00ba15023aac8591ff50cae1958754a1cf14c487350fb8a4a44c25e6cbcf1799194e4338652a1eb0c3c8884f8184123e02876c05923c943a61d291da923f1dfc48f50e384523ada4e8c4b713a1434e28586992745247e1ec891e885f0d8c1b2842ea19f1c74868472986321ca24aac8e712aa261c54247df9f061f7a860c987152142fe15886c8a16b324448a50ad80ba11444335001896e144a243d001090d42a606d82b12071247e21990ec8643247c190831d122d429e191930ca14b0c643948217143d2c2e5858a22a147183c88e502da05a117c3e984fd07aa429a833c68d21060f5487449858d1e130c22f9067052d024e30180931309426e22f93791fa5419e14e82c31f3541960ad8e548267281452581331329416e214805c9c87177c721429b88aa0a6a829cfd10bd541361b48f20a0970c8c10890d6a08f0c9418d890ca07710fc85250318d1a1a243b05015864a0c9c489490b864a242a4bbc2a1055e25da806c2bb0ed9402e2d384c5174d37ae1619148812f0c94301809720b637aa800c1ff2165242e1908edd12153fe67e782989c6f0aa471b4fe59dde1014203837321f53f3e256902d2135038e07187cd01fe4d3a7e3c13f03193ece2aa87969f13085c86b491f923e0c944854f7187b210d48184f298c1e3e52777c5e72441167e292859f25a519ee21d867a9dc732544b14edf8fc20cfc36f4edb854222ea4e8c09913a2045a754c5311d5123ce10b821b11e53b6683e911c9d6b16b44fe4ea98a6e1862744c5850c752c562fd928695fb085c221863a8e370aa438d90489433036c82946578bca195a3efc1e103421f7a50ac5d50045283650c8a1515fa17e45064a1994322c5250ac6030bee2852742c5350a76186273ec68b23fa3ea2739c13f2055359627684ef05f91b7e6b286de9ce336a488e4e639f6a3cca72ec4dd09da100a0acc15902c119ee04c867a9c7b0144051442f885e017271bc32109760d5471b904a94e70cec2fc8a729c773c9c78482591c4538de26691ac9c4f3b041d18c4286b70ac41ad4dfd8bf2085c8404d059a0a37f470281d7194137f60e981d519d134166828e2503a23ca26dfc1eb03c24de49734d8f81020bc265eccbd161e17ec5144cbd8bf2497265bc2131d6d32ce21f91fa992b3174705816f1e55226e64a82b10542226a64ac975054a22725bccd8f1bea094c76d48a1a5e60ac415788a0903336fc73e8819037637ea194c3291dc637c41308ef296d309ac7504b5996b22da412b8b7886530ca46ff82551e292a2664a8cb29187125424b857a83970d940e543f58c1a028a0fac1f51cae07bc71a41f583da07d4745415982b2230c92483f51d5a054472843f582a60fd20accdff1bc605c40ac8c19249236ea462c8c31bfe378c0b88c189187230c62a81651885230e0b5914c90cf0d8c1b2842700b9218e24a923484832314461419d8b7e06720e5c363048201720e0c8631512244c1988958836f07040db81cb036a219a0e5c1b71d0a072c65e41b7839a073c0db8cb68483114421441a7834a069c00780150a5e14dc0a482410525218e54489229023218c4084def8362071c6604dcf9bde378a658c5c10c7e4032408c811196207548be4cb1992606f46584ca7994e06d46e74b6b80ee2dac8804d639ff2358c6b84def9cee06ec6684d979da607546684d8d9952378c0da8dd09b0b27546f74d679b1a098e6b3826104c635c26b3cd9704d637fa661cd67198636126b3c2470492359a0d5c23d047614dc00a81aa9bdf031c2794de9841e36240e481c71a15379e29290f492cf03f417f496581963fb247bc68b0db90ce647b8966866f0cdc19c89649bcb13b436b842e9bbf13f426190749b9b37340b581711bb9373675481671bf1246614a890c9023218c6ef8e730376332a19accd51be206ec73c4329848e092c71941018352456c0d3810109e502260ea808885bf246440882df06520cd449042df85be))) (q (q (ReplayFast.packedGroup 6 0x1ff470544c984d6398c7f640b5816a3c9a207c39f099109de0478fbd20a909c60588cef178a2f1c62e827704e23cbc326864f023e3cac79383a5045208ac2648f21267245147058ee309fe002420744c987d6151c907440f83761f0c74342718c4231741388f270ca219247988c5d1c1632540ea85d684e30fb4207822904e226f2207c3ed0c4200841d28f2b0c8e3cc470585bb03aa15347bd427784ee103a1bfc1af0bdd09de677837f023e13247958c5d012a10c456483a50b0e110c1f582771e4213fc2ae904502220c742778993015610ac112910e8b0f0e940108acb010e18a43838f310e621dc49008f210aba382c88781af1b59047e03b8075023e3a1a264cc5d0042155492187971d0e395403b804109923c9c22d80af081a34ec101809d0e1e1c147f881bb1c1513262aa92431d0e02542648443087e382c18e81bb132608944df44c998ba15543cb8e5524863a1c03b8021010e1c0c705831d0376108628e8417815634ea1bfcc5d19de0dfc207c0b71e4d0dfe79783ed06fe3cac31783a515950dfe797827107da008404787071c161cc43b8854d240e20140aa8f211caa15643cb435387da0fac79792811e410c861f683ef1e4e0ef4790431d98ba382c64a81550aaa1e5c72a42ab815234ea148c27b211509c60ea8e0a845f27bc4954197915e225a05ec90b081e0c8204ac197017a02520f6c2b11db504ce25a90c4817b0c744ab8133017a206c0f6878500b60b0c6f584c31df644f479088a7056224720f6c1ed045e3adc1388efb05621ca2138ca15135108be8048bc5178e08a41178efb20b209c4155835309fe130c8b386b70c8e46341488fce86a702dc793827719dd0aae4ca82bb11b509de1f683eb12b909c64b682bb115508be10782811caa287c05580b71a763c9c677820b1e624204321890715ed07b64c4822f142a438c0f6422f9df60ad446741eda26a26ea05ec1332012255c18e9155164602f40f6822b1d6e08bc77d82b1226d08be189829f050239540fc81f386aa42cc3b141ed817a45548b08cb722aa083c0f688e31df507b68aa8313053e0a041a98e550ec63eb489b9297210219f41058a1c8267255c18e8621068e04cc414860b0c1e07b4491822b0b523cac969869b063a0c4c14f81f3140a292c2648ae883e70a7c75b831d062607cc1aa87631f5a287c10889b5254e27220f9c29f1d6e0c741a38313178a2f1c0d7822f03e63a1c6c784ff02160d546cd87631f5a09c452980d3117509c69538b06845f3adc0a785f5267a08841aa874b0ec61e943a7912b0b1907b61a388290c1e27cc55580991a76161c891822b0b52395475b81ed1d0e43cc0cf81f18146019c0c7413392ae29648aa82c91df60aa415588e6823f401c69d40bd940a1c6450e4095832e224409992ed1d6e33bc3f2889f023e1c6404a81f1015a3c9c1f583ed045e3c8479780bd06c21574161878506fa0e0427f84c320c219bc3ef41f1a0123adc3f28d3b04e207dc0f881ff1caa3a1c7398f3084e33adc3f289f3143a22ac16188c8812b04cc75b889f023e1c643f28197063a33bc1a38095015a3c9c1f583ed1e423cbc2ae822f017a206c7d4422f9436287431a84411d6a3caa08fcaf3154502f68aa8217163502560cb86c11d6e1f944488cef035e2f1469d8075023e07dc0f981ff012a39547438f3121aa0bbc86386d9000e019c7738c5d0172048c0108421089e3fc427f810b06fe1c1c6cd8f21017a0d7c374411f8fca0c4c50d8a0513e6276c455871901be0aa450e903906aa447426980f30ec61d9c2fa87530e9e421408f827104ee08bc4b29048823f0aa403a814f00861c4450784372256105c4fe84810b5a03b408f8f2a8e23208c412840d21ca02744fe871122760344374489f92a6244c10b89308fcb26944c48ab7042a27ca099c0ab032e224418e822519de06bc07e8bc5178e34ec03a81332012227c3f2840d016e02c462e803f00420214381870d013a253c798842d0416125425484a71f9e39524a7d00904de215c4a78e55024a0a2c2ba902b1f39253e0d782031d0e076c8158f2f1c1615842a69108923b2a8c5598369153104ce448831d1a7608946778bc5178e0d1c4a780b71e4e2474099820307da3a1c0ed8f2e929f224411289f3124725dc1628efa923b395492a92f7092e2b8a18ecf1b063a24748048959262d247698e8edd22aa43dc55e431d922624c44ac831d20122472483c3ed1e5d238e15982af134d23261588efa8b0f28ec4f9804f0b0e2622463cfcd1e5522de79088b719dd173e2e78e06913f227c30d8f310bef231c2fc85f6918f2c242fd8a20913f2c0c58f861b1e62180c50d41979506065c5564839942a3bec0b28e0a832f20e44838abb21824c2c78d819714ea232444f8eb7124626043c282c300b629b426192ff209a29f244fc22b015602c44c08d3b18ba017c4f38f2914d9065e0cb8eb7113e1e14161805b09864bfc7908af515be0da458848a791b6238c46b489f930e1ca6463889e832f083c11487291016036c74388ab032e229a483c9071559248e15d8a151df5241e4a2892312624304489890704523adc10988ff0f0a0b0c02d9149127a130c89e894e9073255c5429155226e20e44aa5161a712269a591caf70e322c8a52cca4b0e3229628aacaa30e322ae250ac28122aa3952483c913142a) (ReplayFast.packedGroup 6 0x60c72a815106b9060e2b48600808b049c5e28bc7008a48740c18cb11caa1b040a8812f1e420d8401b80ff1fb9048e6238eb7012a0f9c70583bd1c16048c7938eb71e6218b42068d3b064211bc72a440d82463c9c75b8f310c5a02541f3840d1caa05440fc8cef005631c4047440d8306026a043d2292666021a1dac07715620232091c243012a311c7058cef07f63c840168eb707ce048c1da8f2a8247090c04a8c4719de0fec790802d01363adc1e381230e663eec7f880a51a75060e0c18fd684873cbc75b809507ce382c0e48243077b3cac1ddccef00560ed680287fc84873cbc75b82431e4e18cc70581c90a9a026c04a83e719de07ac202802b23fe023c13b84fd0e163cc420386f507be17642de85f31d0d090e7978eb71c16072404a83e719de07ac01582431caa0c84795863102d21ff490487330b7616f47dd8f311d0e023403985f2848700ac75b81c901360544121851886434ac404d42ab804201d46d78ee483fb3e5c30c409b98ba3adc04a83e71c1600940b382ab19de311c04d8f21011e0ffc1fd83f90e0e3eec79387310e9a1ff49068f2b0aa23ccc19081fd0e2a3cc20fec62d166a07f4743432187f63c9c1fc83ff06c23adc6238e0b02ce4bb40f081fd1e6215a477786631dce3fb41238fe70d523bea0fecbc5178e18b464382211a7607f43bb82f11e350aae62e8eb71c16059c012809507ce3cbc0e485190e663eec0478cee851300949258dac82970a0478d409d851212b204ac09d1e42052c2ae8cef1c1602540d781bb1d0e171c2f84095813a3c8415591f11e561524677802b012a0ef4793814b13f213fc01b855d06c20e645e380b11d6e05a431a87fd236a1ccc39a8f311f761e342e08ff1010a275c2c58d3b00e601dc72a8561008a01f474381250c3a3e643cc42ab99de3174010809d1e42052c2ae80950732382c1908eb7188e059c1558e0b1eda154479986b91fda198c7d5811109fe19e2196cff1263223d2190ccef18ba15741b083990642382c62e81af037610447438f310b8e401c92190251a7618847958c950a92158c77287a70b150c86677811f1c16008404287070e061cc437f873d1b5a3cac1908d3b2022366472a43218c9a490c7438e0b19de3b94809814f02aa05ac7988e551df63f642b48411024a4a8c8af882682970274790809519de3cbc0a583bd23e20c847958f2f1e4e18bc6778e0b03aa0cb40f5865d13890cb61968353814e34ea196c1d500561514044827702ae29e4798414b9e5e0274790809519de317401083991c1607540a58eb702ce0dac155c7331f761c040428271800601920a5ce0b03aa3174010814b1e4e0eec7958dad0e663eec7f880af1a75052e70581d50a9a31740108bc5178e0fb413b808f1e621c1c3988f6d029e32540aa8fc30ab2191c7ec85691caa052c3528f9e82e301d4207409d813a33bc01680950732382c2a981711d6e311c0e78f27078e3cac3fe82438e663eec7f882aa839f00b41f59153011d05c66778095013a05c47978e0b023e073c0d781bb1d0e171c8128f2b081e3c9c3279304839f33bc04a809d02e23cbc08f8e0b0aa60e640e783eb0169073e0168fb706d905c6705802d07320c844a181d514d5027604a839918ba02746778eb7005a382c6238167025e2dcc39980030e11027662e8cef005a02541cc8e0b0aa60274797811f017e3c9c327837f02e23cac6d687331f763fc420b4171823e2f145e380850e0e1cc4906814f02aa05ac72a8efb202e15bc0a586a5076902fe1f5920e813b382c62e802d07de250c0ea85230ee632540aa870b1caa3fc48088d3a812b33bc1388eb7012a027479091f11c16311c795802b017e1ff204ec09d19de00b404a82711d6e311c05f81239c1604bc3fe814f02ca05447958efb1caa1554924856f0b6a09ec354908a817f1ccc7dd8ff11a7602fc0548f26817f0d4c047409d813a3c9c0598094813b33bc79783ef0a9609c475b81cf005a025413b808f1e621c1c398877112860e7c795856919de3adc79781cf1c1604bc0a78151170a395204ac0951e42132462e82711d6e382c0b38c47065a3c9c67780211e5e0dac3998fbb1fe202b469d4095865a3c9c62e82711d6e33bc04a8f2f013a192c3208f2b0b0e3cc204eccef04e23adc62e832d012a3cbc1b38cef18ba008475b8e0b188e059c2a98f6d0e663eec3808085000601dc0328e871f9a171c8c78f2a813733bc0108eb71c16311c0b3855323ba023a04ac35f1e4e008404a81cf0a960fbc04787070e061c2c3b886ff0e7a1c3437a8a9f0f3e308c79591651e621e3c3228fad08b610342118d3b007e01d4288809b013a3a1c0fb81fb1caa3c6c3f382431df63b9c0b88123101e1b9405f90b6865b33bc62e82711d6e025421880b90b1a0cb47908e0b02ce175c264d3390aba451427f90450016044407e8d9b0992382a2ebce0b0c4210c46778f2f0cb207ac1f6920921e616f4743432d8c4210c475b83a107d62a4c49c88d5052a278c5668a45065a175c79581750ede48022ebc85510a618fc2d4904113222b4441c83271e350cb675b8659065a485c83289908b1b3adc6778bc5178e16342eb8f212672157427f90451ef2044407e914d03c217ba2ebc3a107d62a4c4fd82171595163675b8cef1e5e073c31983ed03d627122c3c1750746151c91687a30e5e)) (q (ReplayFast.packedGroup 6 0x1c4628090ce8e1f170464c470d9a2634bc1298d1e8e1732444f5470986323eba37acecb1d820fac66846e9a27a406c35846e598d22fcc1f78c748db3055c61441f385620c9c0f946018f821802353d277244e022a352cb4303762d922ebc4b50bad1926193904687370e6c45f464798a23c3466d8e7b1bf2204c725461193e22052300c6011706290a199c611158d0cc619983308c8b117c8984611a24224d2300c6110c01181615690148c0325bc48d45fda0d240dc34e45ef862e245a188c1af062117660698a168baf034c84f43318662243a2dfc3a507463c022dec3a31e8d067601f819c8b1700940b783a522f636b220bc4170b150276143809c886710cc21f8435152916ee24a84a723f916d603a828888c7118c35e82770db9163684484ac84ef143436b82768b173c8c62c83a31e391626280878a8b0f130c33786ae86cb0d8c1b2905a8ac7171c093909315c61dda2a5c3c3006e16cc44291eb21f5109e213883507224572219ca9908662aaa0a5d093029515162ad906a8a33380474081bb19c5111e2239266809f013c6eb8c3702de3aca223c56f133a015422344238aea108c81545118a4a149c934814889931d0c7c0446f835e06a2025c1bd0095087e1b5804122f5012e28e872d06d5011e023804a83ef07dc10f8a4e88cf13747ed445b89be44b2223c0532039108e2ba92550292003c804861c8843108460f8e48884310840aa8a691be5108660681531895105e20b8f1f074a315a20bc39f0742316a208c2790681103e97988a1056a2342206c5650a9216248d99206878f075467143bd905239c21ddc68f05021ada1c0c45f1add0dbe7928e0303aa339a1b6c5cd22190d7e35384ac86bb15a48154353801e0024038432b8cde40d2190c0811b1e452a18ec5310ae22412148c017083606b213bc2f10ef5090e4288676811f0b0c882408b8f9a0a62043c075010d00060458001011d081e34782c483fb127427486da83071b0435f907d237604fc19f417b81be0caa0b3d0bb2421052e2bd915c82731ac488e868b0d7a17f204ac73d027102364dc81f9043d013e0278c0d02ea3812027c16902ce316a022c1f92449010e1cc83808067013c0228043012a0f9c705808d029e052c62e923d1caa055c7958fe907320f1c1e18f271e4205ec019855306da3a1c3b9870b19de05f60dd81828297382c2e0864300b2055464a831d1caa15a480881fc811b382c021804f008a02541f3808d18ba052c793817b1d0e33bc01581bb03061c1c3988f6d025e15247908f2b03120f0c7f4417b8086013c0228095178a2f1c0ed80ef019e33bc03983ff0e2a3c842078f2a8297010c0278045012a0f9c5e28bc707f60ff47908cef019e3a1c0dd811d8306469c09740cf8b82190c0ed87b102021b0442b85ea811b382c022809507ce01640468e55019e3a1c67781bb0306108438140cf8086013c02281db200e34ec67787150295026e8d3920c811b382c02c804f008617040228643012a15d44d0861707b602349058149029a05e48048efb04c2097c1238f331b361ebc773408d808a010c02785751342190c04a907f088e33bc69d8fb30295010e0218f2b009e0114705811d192a055c53c404382f60254022809b1caa33bc79783e71c1607540aa8c5d00863a1c2de81830e061cf43d483528087026c72a817b1c16055462e8095008a013c677802b1e5e07540a785690c8e0f9c5cf80a71a763e5c02180750b6602342ac8707019e3c820bdce0b023b02546778f2f07ce075401590052201033e01980ce8137013c2b480450c8e02545e28bc702fa49540a4805500a64074293861907b6112c90540878042021a027ce0b009e478408e809b008a401c69d8cef0162052e795809507ce317464a82ab074a3f341fd8f26823b013c705811d23c1013e705809507ce0a44795854906423a1c0278e5502ae33bc08fc183234e481a027c09b0486317479885bf04ee011404a83e702f6258c0b68efb19de047c0c187030e7a404c0908d3b040e052c0274243812a0f9c6d682430e650c86705829104ee026c7058f2b0a92011404a83e701de33bc039802b011a1c1c3988f6d01623252148ce0b01363cc4022809507ce047474385bf05224634677811f22fe060a148c0451e6202541f390111a76404c3a082439f76090a08ec0450136193470582770b8e41da067c771023a0d7c1b786e908ce02ec06792a11b3509de04d8f31008a02541f381af03b633bc743811f0b7e060c38387030e621cf40909013231a34ec8088f2b1b5a029c62e409b9c163cbc04d80b583aa33ba04dcf2f01363cac05a8f30848733bc0c1c02b1fed02d604a83e714061eac39887ad1f76382c6d68c5d008a02541f38cef0056023403a8352813701147988f2f0136317467788a91caa029c69d86050169048e28087c28137382c2a68f3119de048c04d8e54824701140aa920d0e5a1cec91484168137382c012854d008a02541f38bc5178e40440be856f1a7605249338ff100aa014c38382770e623c9c880865102d6407477d8557052101166238e0b1d6e0114795809507ce0eea022ce0b0486048c02281af0e29011675b80950136048c0c18e5502a20f9c0228e8719de00ac04787070e061cc439e8f6d0a362b52022c1230486026c75b809507ce33bc015808f0e0e1cc437580451a76) (ReplayFast.packedGroup 6 0xdbc29c81d303ae327a3e1c7c3100e05b40b78c54900f309c6ff4805943627fc21f8a0690030ca47b78d66856f3a9475582671ba90a8e15182b7147d1ffe0e981d7192d17ce2f981e88fef226c15182af056a22ca3fac3990b651fce18d91ed126d1336266825d04b2383a3f8c30d131d1c8e4528a99155610ec55b430f9ac619bc7d5927b0fa213fc12287f3061e3be47da868f01c21adc39187f121351c8e006845f1dde15a48ca84e30e451fce32280228fe32eec5be825f16bd1fbe2ad86a08fdb4bcc450898c8a9f153c5dd47eb97762df41238bb08a9f2df41308be4817f37447198ca91c36388c60c80770a9e02fa3f3cde31d5a098476b46b38d662cfa3f1c1091acd1f865be8b51038e2eaa3edce330376343a322d3790c8a17ac2e388348f0b341c71481bb1d311d0627e8807238e11fa359c1b516cd10564ea9114845f124c25186b2843f15d44d0416b922208ba0afc02502aa087a0a9c16b082a057c0a9472387ce21448fb8b7d16a22f840ee81df00562e4c1da8baa8e13003495787608d9f2d045b181c7171914fe6ae81b5190514ee29d81b9229d14ee70581bf195102d605a8e0b1952075c71740b58a7602d4797453b83a6074468545399c3e074467f452d8a6e4b7493d86788a57256c283c5d5128d10be3c28ccf1bc10d6e345868f0681091642687f3056221ec2838841048a0c1440489e3106640244578888848b09142838840848b091443d842f273613749be83130a7e14ec29a852d10120f141ad8023061a0d5c108882a86b722c4114835a885f10bc44442458a0e21ec4208809110614fc29d85350a5a04a4415852b060a10bc4448617095617e41228ef08a57085c19183570ed21c8c3f945078a0e2022287c1091361141e4c387f2885f1b049cd43f3860e1c221b0c50707e50d6e0848239824e4bb48cf802283971d9c842876320ae3eb485b908f214106a629291ce80bb00340939170803b0c3c011400d90fe274c006888680330c4c36e869705bd00363f38869003202dc1b0852b0fce003429c85e907d100664278019001a20b400e87ef001a0ac443a84bb0fce21943f883050a261e6c3b5835b06aa084418b8023061e20f200ec82d00321f9c43f8869042e0c143f8801d0a1e1e6c3b5835b0fe2007425b83050e821f8a00ec4430fe2145410b83050f361e543b587b7003a0d6c3f5401d80ba13142278805047217d42be8afc8033006400687e70a7214ac2f4401983d614e400c81a880270e8c75f400d803a1fd4009800d105a072c04887e7108e1ffc422833b0fe210fc8d7867c803b1f8444540139382217a006c7e11382003442e880110c210bc3f5400d8fc200343fb800d00261f9c3f64013801a21fc85685f5087e210c3f1400d8d9e21fc006801d0032004c21792568d9f20b40e580910fc2220440687e7064619f44358fad0fe210fc9d7442f89760c9c3918b770fb61b3c2fa8867085e10c404888490465079e1cf8c62835306a40dbc1b703ce008a3bbcdd31bc2095c6af475b8eb624344f6832713c11d6e464832324b517be2f7875b0eee2326494832512411dde14a832306762b123adc91913d117be18d8777062b0c642f742dd862a08c41aa87630ed21d6c83982dd0a2522fe27f87c51f7103763c9908501ba45b2457c3c5064e0d52455c2b10ef122a625884f70a261e4c84281328da74a5c38b8fe0899b37d41338efc85bb133c26682dc8c1318247c286d2914f298c9878930913f31cc0aa8e64912318a43128e251cc20554637488596fa2f6c0b78b3890ab3dfc76a8f630c6a3d723cfc79f0c5e18a4768479f8f3e3b12429d0ed275630846084839925a0a5455343e58a5e434c1f24835a4da2df2413cb7d24c62d42412c3dd080d0d9605980a506ca46e2387c50d0c8a4de4278870f0bd5195e22b865688f313f423c4823842a3a2240dc66f0a792056539939085370dc414d481380160074061808a901f390c0f5480580ba113c43347e786c241e402e47df988a0934605416b9ca230a40b58dba86c73f7c0d642fd9aca100a11cc36306c20f2a07fc3d501fe007c17e823922211e5e262879682a7054c60c47c39c523c3c0b58c728d7713e427b8af083c7149c0f1417b8d761a1c0bd42d585aa3ba23e0c7c30f823fcc89247c38f8230640a88c288f83310c7f98de28f5b0fec0f54147a126440a0a2c147028a14c47fa47ab92ae2bd438c8b208f53458447f47a7a10e1b22349c2370d251c7e25d80db0e3e46da23cc37108f20a6c22a866f1fc91e969c085128f171e2c0a447a38a1e11142c293808f3f188c76347978d1a430a308c45f1aed103621a8aae83c7178c0f141f78c4218420adc157081902360ad808c82bb05740fb440f829e103a05fc3a1017d0ed60da83b487373dcc1cd404b82aa012a344c0211fe10a6e262829a8b0f1a242c3432b8d120caa24ec49d20cd1d1e2e687468d8b13e47b842fb8d8a0bea3c6c859246d1e2e34690e68f0b32fc6534745997a2c2c594441d88722a82106c20d0e8a10721e2c32707891dde49b8295158905660a381588ee737a46cb8d888ee3373c6f78d8c866315d432d431b86360cc23b7ccc103aa37421e2c763078a3eb482b84cf099a4a0a3a5c44311b91d0e82f8a7e8e830c8c7c4473589622a5a1decd8307791ca626186ae8e2b2ad47ba93730f1d))))) (q (q (q (ReplayFast.packedGroup 6 0x261c47288ad000a0b3c18882b3055e261c0f68249025a03dc12288ed1146130c112848311ba11e4127827511b212a43e689d1209e2382241c005130e0c1407b81ed025a091427c86c5214e1126470892d11d509d634b850d0702130c27f845f08f21f4c12788d913a223848698393101a201c38e426d800a261c09680f706320c14390903906aa13e424287630ed23eb483982330862239400282cf062204b44c3824903da1a5c28680f7048a22b408b88dd11c2211c22488d90de623aa0f6c005059e0d140968319060a04246ce893303da22ba124c00504ea261c46041f38cde130c22f824526be18442ef8867061e4b7c869861305064b420f6c2490ebd04b609688e8833309e43c1412d930e0012079c98711d103b60958dfe800b1d2c00280ed025a1a7c19180f3142d04b647280f381da007418284b109ee412c45488ac81db09d418280ed1176294c0f689db01b6034c25a801d0422427a076d009164a2564474830505620d540e580d3162100163a5870f0ff600148048b00800b1d2c3fd87530e1e001438788e8800b001418282b106aa1d8c7d6867d215203c412287ab10862c1c04c8a1e800b0c1415883550ec63eb433e8767210a1d943a890a901e603d406d82750986402443e8879164a007427f81f31432072c24186850d06032c06880ed20f600fc33580050dda1bbc0cc826d025a1e842ff8a1e8ff71c3c13a8a5a8ea71c3c13a8a5b0e1e2c741829009164a37f450f470f852a0c1438782b1115e1a7c189832314521b0447b8a268e1f276427f801d0ff623c413a88c1067a143422f84c30ea61c3c45690f50646370a3fdc305064e0f141ab8a2f00391e1e7e8855d0be11d4e27f80fd003a4024477474b91962a1c9a2869f860a12ec06d82b122ed1a1e19191768a2b0914345933709ba33ac76f42758d0e145400e82a101be0c7c137830513c61a7c1aa84830ec61d4c88982748d0f0a8406f831f212e145400e8a868a2b0c1434389e30d0e0a8418f83050e96417c28a474b860a0a8434388af11e1145649b88e5062203f4443826f09fe23bc34382a101be0c7c1378245060a23ac81c8355099e1da43c390730ff61d2c28a49378d0e0c144f148ef898609142868905223a28b430587c4910f221c1828687267e0a844f188af11dd221e18882a101be0c7c1829039099e0c1434382a1063e0d543b490730a2a1a1c18f82a1060a0d543b18fad270e024434f84b7110e4cfc49b893902262bb49538a08927310d458649379e522b92443c3050d0e4cfc5938939060a1a1c99f82a1264224dc34f87630ed212dc7d69073110e4e1c28a809108863e5c57d4939860a0a8406f831f268d24de1828687267e0a84990876920e6145421e8b0c910f0c14343933f15c91a1e3438a1f04220c145928905062203f418f81092132221c4748b070ece42140998b110c221eac12284c31f7219c4337882d22391a1e34382a1266124b6307884d230d24ae25d89b2849f035c127436d8c7e0db217dc2fb0201248e31e8d610465248643283808fb3372464f81b51bb51e1e46988c10fb22362235c3670f0e11aa2f9c4c3213506be0d785f28e1306bc7f140238e12008a322c1af0c8924760d791a88caf195c011447988f2008a407c80f00451c3e0d7870e81ff03fc01141e383c6008a48dd1a500451eb63d68022877b06bc1de4919835e29ba288c1af0a21244e0d79018824706bc09142918522008a434c8690045219e433802281c7038c0114911835e414a077c1af01dd069e0d781a6820306bc08041ab835e06aa365c1af0d95243e4e780228eb306bc3ac47618ec2008a3abc1af0ead242e0d792948f1b06bc3c64907835e40822f6c1af0bd9114e2298022901706bc4054905835e41b2473c1af1c11238e0d78da88893112401148db9f22008a46ac1af22b523469bd8022919306bc875441b8836008a458c8b1004522fe0d78fa28f6306bc3d848b3835e43ca452c1af237d22860d790ca8a2f145c011489b835e3ec22efc5df0045077e0ef802283bb077401141db83b6008a0d0c1a1004507660ec80228347068c011422d835e08b20d2c1af034917762ee8022845308a40114227844e008a2f2c5e5004517c60d785f083d707ac01141e583ca008a2f3c5e70045178e2f1802283c3078401145eb835e17aa112c2250045067e0cf80228817102c6df8022911712d4069871a911320cc7dc4887861a28d2441cec91afa09ac6ed488190ca1ad243fc4950952129c7fc40958e760252006c00d117d11e6006847881ff003407f4147801a051a353c00d0d4d181600686048ac700342b1414b801a052a213c00d084d060e006818290eb00348ea408b801a022a437c00d1db121ae006902c90d300348184867801a3bba071c00d01c51276006849c90cb00348414747801a1d1a36fc00d0dbd1d86006876090c300348af485f801a456242ec00d224d1e0e0068782909f003488d484d801a4102424c00d2079211e00691ca8f3300343cc4845801a4caa421c00d21f121060068a24907b00349494833801a4a723e6c00d0f99168e00685a28b4b00342d2482d801a451a3e2c00d0f8920ae0069092901b003483e4809801a3efa403c00d1f310f5600683d48edf00347ce4541801a150200fc00d003d14e600682450cee11dc4f2448f90de123c0de876e86df) (q (ReplayFast.packedGroup 6 0x2f245cd807900521d4a15cc05b0516198c00e92f885370b0c7e3428b803a008c00585e3048a042436f8249823a14aa0fac0150022028a0b5ce1102d63cfa011c05b0046002c170902f0bba1c4c33381f50a1a179412285e30a62212408691aa8047002c011805a828b0a2c0a24213873201c20fac05b05c20d0413c800b0047008c3f141ef80b607bc10981f505c210420fac213001609140fa876103de18fc02d862103ba077c124829b05720b9e16285a905910ae611b811c85373ae47a18cf5166a3a2a124c14f058a09ec11b811d1f0d084e005805b048a07d43b086630fc507d6005805b0bc614c42ca85910cea007497c82cd1acd07ce17486c683df002c31f805b0bc61774122882b109a1b7c0be86db2392199c97c87131acd05f64158ae282c3053c162816082f71cb4903417387460e7c627416b9cae056c67a416582ca30f208dc6ab08ea19da02dc1090016016c2f2801d02d607ba04ac0552385016e00583610bca077c122886900b600740bd405b8ec602542188361000a002c33585e5060a24544a3801d09f2324449388970562046c866897312a21e6c4b084c30ed6145402d83510426240a04ac3610016178c2f281df048a007404a886902f600143b1894709f200144938245060a225c158897312c21b7c496833f129a10d457586a905860a040b9890282f72aec3358245060a2aa44fb8a67126a13e419780f702fa0d145638cc302f6290446987bd250a10fc21a8ab5153a2abc819860482fb13e449a8a6713ee0914469892d081a1ef204ac01d02fa0d1404a933482fb002c98183610cee178c89c801d0bca077c082885102fa01640f7800514aa001455c88cf14c6229c15c84bf01b63e320f7c957060a24d444b8915192207064a384f914c105f68e3865f017201f436d416b800a295455c8719049104763ad87f306360c5c0028916817f1ddc05f8d7b04aa35fa05fc25316d1002e0058109023a02fc99a801d05bd047608e8109003a002c0ef869f017e07bc99a83610ab607cc0be91c7227219dc242865f0dba47043eb81c1088a05aa0f9c1ef0a024cd41b0855b048a0b0c0f988f725a213c435e880d076a20b47be829b04da0fec24241f38eb61f5c19c821b0fe507be1b092cb0d0628e205fc11d0212007400580bf020a0d8435586a30ab621649818245067e0d1414183b50d2e12b493d866f2382177c1fd8541090a0e4413640bf801604241b088592606007408e824502fa4b6c8e38677090a140432f91c1017e13bc201833f04da11c41bd8283095a0e4c40340bf8212002c1b092db0ab644e489f885926060074388881e80170074084811d03ba077c4ea800b020a472405f82790e260d041a485310cca199c96587110db502fe387873d0a5607bc4fb8005122902562f781c080170434082801d023a0424173827908f2077c0ee82c304fe09ec4ea8fd10bd2002c3f78fb5002200540f9400b83be077408e8109003a0b9c13c827b04fe0b0c23c89d51fa217a42f383e704fa0914387852b03ea002c35784ad232a16cc4308cb1076219b41dc8095017d002e23e870f098a1ab43a8875f086218d413687d707b6002a2f4c5e9231e156c8fe87510ebe1c3c262863503ea201223cc7c9179d07ce08e810924f613fc35582c3003a077c122847907f607cc7d091ee85cf27541738ef9047a199c96585010e3a3aa488e834105be14aa3b1c00512ad1d7e22481730d0b02cc342427584ea2afa3a9d24b0ff91d467148da104d63d923a5d24b1ed91cf66e88d7904d63a7a391c27b02891c3e6f18d8104d63b5a0bec11d02fa4b6a377d23325dd15164ea85448ddb124442c86ae8cdb131422a89248a8b2ebc5bd825517c5146e286847b8f920d145e7400b8a0221dc41b800b1f1d0ff66e6854502de3752187c1730891047608e8109061e358a08ec3fd003a07740ef86771ace0ca43f3854f020e275497c866708f64b2c7ee8f151d3e38cc7a98d0f07ce059408e43fd89fe04246b38d63259a3f221dac68b1f52091442c8a390a1a14c4330871110dd037606e90cc82fb0fec1f381dd03be05f433b83b507fa11ec7a98e9f1c660474687447ba2d245e410b866d144d0ff66f18cd11cee047476043b5829e0b320bec3f707fa0fec2f3810908fe11ec89c810510ed04865f0862b17b502563e0809518ee310c6188bf300560ed204ac7e902fa048467d8d0d195e04bc04a872c82fb3a4474e8e351ffa04ba090c07702fa1c1c38187310e7a3db428d81208d8b0ff481f42e785ce45ba342c18f0d09008e2f182450d42198c7e484c300451a7e7518d808d2f4b6c3558e7c8d0b1b34224468389fe117c0848105259a4c0c7e9467d82120d82309c4f70f4d184614082c48893240c002898e86c30d846f884491de517fe7a28e1104aa3ba22a2c1751b990c3e6b385450d42130c187452b9e8a38441358d9c890b388c6cf82531dd5120e7118f5f04d6367a224c26b1b1509d6002895a849f09d42248249086e093a224d2b7087a2a8213acb1d256e2a92136c723000a09b458e893f0872252a136c26d049e10ec49e426d888a10f449d424f929200145554249928a001455141ed9cf2094c6bc412da22e14ac002c005025a09247ba878f1f5a13dc18283190962435c107905f0566261c0f680f7048a22b447690a7022e1122124c26d000a) (ReplayFast.packedGroup 6 0xa2c0b542df867e0b7c99a47518ec630743a8825302ae36823a8cc1d04a635cc0b78c008e83002c6ca826c8e6f36ec1358e6c8e333d3c3188f4a8e2b2abc5548abb10962a720f3c1e718c23cd41d18f3a83cf079c62f83a51e6d079e1d081e68933234c49a8a4115761a0456341c591361262091cb6f038a048a371c8d30e2a299a35fc66f25711ace87a85d08d4b104c0d64687920200144c541c993aa0722328c5170359184e06980050c262aea0efc2df03bd19161018b6a8c4b001485a4615893e129487a45d98016079229fcfdd0f0d14de261857300190b766288c35181504ee25d82dc822b299408a8ac0804f009c1d180410e6e04ea299c5330c5e18a471545339c3e188c71041f38a1a2e041a181f288d304246b38d630aae3f22217c5591fd5102629b801503590b0681481ac84db3e940f2425790561b8a04ac095095908661a2811d16e22ecc1308bca836b140420441b1836222b40d88a23043224540da8257130e27aa12bc0cb116213fc2ec41b58362245450f82b10ef21e9c18c84f926c2044c50541b1842e23ac0da8217042206c20dac217163a12ec158895b01b61a1a0d8cb1d060e0d341a793610362032c475877912b506c6458895b09fe23ac4548b12834f09e4915412d89fe1dea05fc12d06fe0f9c0d5831101fa0424086826d0582185421781a70eb224442a1855d259a02fc17486c50362220c0da8c931bba36f46ec8077073e483a0dac26b0a6506c608481b5038e06c41358c84836b04240d587d9036a320c64e8ca108d218d458941b5836a35746e58dc708d218d40b8839f1a2a2b6405283ce817f10bc05f8a8904aa095c29f461583560c4407e810d04da042417280bf0c2a2d640e386be8c2b0c4408481ab01fa043417688bf05830c4435982e5260509b61bf82c10ab6152c48885c70d6506ae084810d025a06ac13683978b92152a136c109021a04b40d5831101fa0e5c482826d09e61d5c0fe426d821a04b408481ab062203f4273875906fe0f6c1fb83f9090609b405883ce872f244c1bf8919062203f41b082e505d21cf43ed839709ce0fe42e283f707b61d6448887410c2a120c3a8875f04da18a43e79168872f13cc34b826b16b906ae18880fd09261384271869716be06ac1358be4825b04b408683110212123c172930306c20b0487a41d59ad218940ea8718825b0dfc096831102123694717848f05ca0e5a312cc9f19fe06f465d402380463b4c76a86251d950b062738d8710b20b020d5c55b1226191433c41a797221a940d881b51679043e3288819176e2ed40d38d93021e43d40d241a785ca06ac45081a685f70b8c17282fa8f971aa44be47c9848a19bc3388921072a150228cc31319320b7a0f0c1e1229a07aa181c00316e5015602a805306064bda0dfc1bf0a3107260e484f28f7b3fec32a440da55e150219dc33b08191e8609587628f1b20e455147839a0e32a40ab8cae8eef388c0e88d028ed324d441d8ac28ecf249c14a8a8e8cbf20ac36d43c7861a0e72159c16f02ae30920e9c65f0566075c0e98c9a85670f1c70042a783a22d3a151c2a3055e0acc150897885470a8c4c682a712e91d5648587548ec738a46dd81631831081e35782070d611d7e7188e9d037634323a9cdb71c4a058c60a47199b92070c64f4711953a0c1c538470f860e232a2f4c70f0bd1107e3bf841e8e1f17342e081b68d9f13ac02388068d8f173432a406380c60aec77046bf96762d3412b8b46837f06fc6e281d10d7d1ace36786b3037606c45a241bf8a3206fc35fc519197206e464d469796f62df42794691982606e4617468382ee200a336c0c3003d197e7068cf103a23c5a32bc62f0c52195a0b9c3a502e63c0224cc8e709e5015e24a849900ad19463288cd68caf342479681d11c5519463ff8cdd03a237ea0d2c8d511c6407c0d244b98ca2192c0f5437ba15612e41bd4653857642ba319c2a92121109e85184ed0c1e109a2ddd0a309da183c2288427a2c6194c2dd842687b3116482842b987b210d4191809905720464518848b0831183627c90f080f31afc03c4609896e40ea08fc1bb023d1816250887e8a5b091444045278a4e14b22f7c0151025078e11381e28b3f089c2cf45e9a3e606da14dc5990535178611486568b931e3400541c98cce07222d9c81103c9152e464800a8a2b241c00544bfa33e078224ec1290cc61502092c12510d511f612287ca88e348cc3884183824a060a0acc14f02b1118e3488462884f109c43a441189461272207d33903d5103604c86030c110d46306835083d728f40f543fb846a0b221f2c5e508090cc62b78330876b0e7c1d28c2b0372303a0e6c65f0ce9072617b8ef6838b07145b28b75039a2db20e2c1c9038a074c5d241c9978207245cb437b87b61784422435187221654883434994ba0a944754341965e2cb427942dd860e0b7219cc40f0fd90c6e46a840685f70bac17d42e18ab2152a15ccfad0f1e1c9c3bf91d30902436a145c131179907ce5b88bad048e2eca0f7c82f1dfd077e6618b7883bb02c40f240798a1a172488e405b8c3a2d22011c0230c5a18cc7b440239eb6189c7ae400b8572002c2ee805b0516198c12285e30046472436f81f30ec21fbc261885903de17940ee81df003a13fc77c8fb5023a004400a80e107ca434c6c280a316a62e3c5ad8b4b16e2))) (q (q (ReplayFast.packedGroup 6 0x140ee4031806200143b8848f031219341164031800a01c40398031000a002c0f2890f1c5e3d840538f5b0a92355c03f8f69247a39a40ab851d02f501fe264901280e700c40028e9b001601c60588770806300142e9848f03b90016127801d00e60014018895b00e601c412781d9000a2454312916a80e701cc3b4407980ea0212039cabb00e61b8c49a407380e200c41278073022a093c0ec807f00f2047475c407f89fe117c2e8847b0b9e381c08e89c7082a4cd203cc24f00160d7408e8f431e8234f431381ff13e901ce27f845f00e2093c28688f709e20b94084807e80e301e4469807300f22ad4038807914820a94309893480f30c4c0398071000a01e452d888d060a0ac482f8a5680f300c4189807300e201e40ca83050542041c0868a7d04620b643ae8a130eca4d52086c313020e23a4182888a820f0a84189830520be0c4c0398107000a224a083c2a1060a04ec82f8a8080f30c1458e8a5d11d60d2455f813b0e8501c6039824f0212041c209807104fa358c294865080e3093c084807903b209e4038407980e619dc03c8109020f1d646b3407980e619dc03c810906c208ec204871280ff093c0ec807080e70d140848031049e01fc22f84ff2472174413b881f09e20b9435e85cf00e60c4c00581d9060a0d848e281ef0cea157c24a84c1163a23ac0da8de515920de455f407f849e117c27f92390ba209dc40f84f105ca0cfc5a4881d00e600c400581d9048a130c0478ceb0d6e0eec40682830f2e0d4c3668687021207ba039c24f2472174427f845f03b201cc1ad834504ee1b6c27882e5021201c2039c469059a0d14127846900620b2413c85d109fe117c122827716924c240d186bd0b4a450433e4031849e002c0ec8245034e043422f84ff025a041c286824904da00c436b8655107a0b32018c107049e043422f850d09fe069c096824900fe0b9403d80730c42091436f810900610216015874a8063150c12781d906c21a7c14593350abe0b34018814f010a1c1c7dd87310e9a481c11081fb1a3d041e0ef80f9020e0b7a0efc24f068a069c086845f09fe11ec08e8e110ba2214417292d91dd209547a2412d821a117c0d3824f0016076423486550b9a077c096850d094608640f9921f05260d1a0efc24f03b2002c0d384690caa187403f810d09fe117c27182e503be4b6419441df849e076400581a708d2195408684ff08be17442318277047a143c08491c525c2167c0ef42498c3a2d24164410d834e19dc14b810d0582093c2a282490a9e0b92160c07f0581092612785450ba2092417284e3061d0b962e881c906c613cc35e8516849341c497c82790cce092214bc1a70cee19f20d3c109034d092623c84f2834f093c00581d9034e117c27f92b90d7e19c41248d630d5208f408a4249849e031c28b836324a211e20d3c24f001607641728655052e167413e86a906c2069c12442e58c3a174412781d905ca043403884630a2d0b9630e801505bf0d1408e852b1f6a4cd214bc24f00160764122822f909a19520f9c4a3094a124c16f822f0d6e4abc2ab849d052e07ca16fc50b09461434127800b03b211a42a787eb0caa486c30a424f85be0bac2e3831105ca0bb4127851510b2152c280864d0c9e0bec07784930946003c1a1853926050d0e35b8275065708ac162430f97ca1a5c1358b5e85d70c4412788d506220bb417582e5104e2144209846f23361f4c08682fa85bf0b7c3f087730b8e408c28a885905da140417d42df849e0c42156c2450656130c206427585860a72127c2e50cf901e61948d6705ca41c2038c01d05be002c0f2810d1ac60d8435487d32606007403881150e821a92038cd6305860d8435587d326063e6c08287d3021a01e400e8d6306c20b0c00581e50d3e0a2c3549303035a1acc703826d0cc209d4338823d00e202cc3a8898f0d0e001447940718d3e002c004800f090a02e42038071055a26ac1274275801619e434285430abe197418787e504ea11140e78718851733546548253191909f66b186a11acd08f612287bc83df1bb43ec8eed04a638a208ac115003a0d1208ac01d09861a6c22f81150d1e023c35b8479023a3e6c0b586210986045434786af0d6e00741a181d909fe002c1228f411e7e2f3c31786231e7a3d0c05781ef266a031c13e87c483df09143d780d7130a186c94687cc822b00742c3800b047a1f5c7a08f3f022a18c475c81ef044f08941624115803a0c141138b1d069223ac52e81151c6e04ec54642278fae130c34d877b044e0a2a3ebc01d0c010d0e27f858706860074005845f020a16cc77b86b310a10d0e3bd801d0986002c2518bdb17ba2eac35b86310fae2f3c084834304f24c0a3bdc01d08f6002c32a858708be13fc00e81e51dee1dea3e2c3810ae61f123eccfcb1da6188c3188ed48fa72ebc5bd825316b91e1e5ef91948eb309e41b046ed9b4a369c3118da0837f1ec40df46c7861a2ad20dbc6c7036d0a4e1a282930c2b198c96a8ef8899b13347008f1904c23bd229bc5c70bd5077e1628ef903bd14468eb8c1082cf130c0b3429d803a08b43478109021a1bb414e42e3894214da14ec0fd003a123c17282ed05c6235430a930306c213cc14e85111b0d1bb600e80b1016e02ac086868f0c9a1bb43218757025611223abc2cf16fa347c7118c191c6243d40ce8dd08517) (ReplayFast.packedGroup 6 0x188c1234005800a105a206c0050b11102e00288b6824700140914409800a13320dfc005037d06de00281b683c300140f043fd800a17a21f6c0051f890eee00284b8874f001432b4397800a103a1bcc005118d0dbe002896686d7001446841af800a06ba1b1c00506dd0d86002853a856f001415b435d800a208211cc00504710d6e002891c84e700141394353800a203a1a5c00508410d2600292ea81ff001407f41e3800a078a17ec00505f90d0e002891a866b00143d6404f800a013a148c0050521038e00280e2862300146b2430f800a3412185c00523110c16002840a8603001471d42d7800a0b5a17fc00508a50bee0028fec85f3001446d42ed800a3de2175c005146d0ba600291f685cb00149be42e3800a2e8a16fc00525510b760028b9485b7001493742d9800a3a0a160c00521150ab60029156802f001400b42a5800a425214ec00506950a5e0028808852700143b7428b800a32aa13ec0051b6109de0028ce884eb00145df426d800a394a135c0051c09098e0028ce484c3001469a425f800a3c8212ac0051d5d094e0028bbc849f001469b4249800a33b2123c0051e6108f60028e0a847700145cb4231800a2e62113c005178d08860028d9a843300145984205800a2f12088c0050221080e00282fe8403001475941f3800a38e20f7c0051d6107b60028ce683d700145f541e9800a30da0f2c0051a71077e002830083bb001417c41d9800a3a1a0ebc00517f1074e0028d22837b001467741bb800a3c9a0dac0051e5506ce0028e548357001477d41a7800a31720d2c0051dcd068e0028d3a8337001475b418986162a1a0c2c00503a505ee0eb8f5a82cf17dc58e4153800a3c8c74981b91c3905461ed89c2826f001425f4135800a139493a869680ff01fc5c84131800a47a2096c0fb102d04ae3be889110a504761ca84ad00a615ea08ac005188e1792087c10f022a0e7c76781b31d31045676081b31d21043e76581b31d2d00ce0028032821b00148f18eb302a23812084d0ff0d39041e3758136820b00140f440e787320b6a06ec00503d5031e0028f2e8177001462340b5848a150203fc00516f606e45e24061861a1fc455d8aa9153a04ac21f8e1d21d23042025c43315261074551403189be13ac07e81a4805f001405a402b88720372014c03502cd00761fe82dc800b0424002400b8aa60212002c107001600a4018802f000a01fc00e8e9f18f238cc1b08f6b018e39b402580ab1ab5007603f8029003a1f4c981802b00c202ec6dd4061805601fc00e93030fa600a403080bb82f23e6c03bc6ab0599018672382531ae900ae083807f003a0a2c005813100c202ac3868077005619141d34077805e00146e88c190a3a1c0c3444061803a00a4017814f25321d42015c00503d900760828107001600a400e802f000a36d477c827b04fe00ac6e88ca918322df47178e111b76008403b82010abe46041f78e1a805700a400e8ef904fe09ec6da8105020e002c017800500c230c459c8bf318ea31946148077005608042af86e5230101860028029003a3be413d8dab1f6a02ec13f826f1b6a0414083807f0016018471a8b8b1cd232bc2a680770aae157c7328e5b02de0fbc08f40778cc643246da82451f9219e4354811507020b8c82e4061804a041c0058005008205540308e9b1a163d0403b8201026a1ce439f85210dcd01860aa8041004a041c014854d06d64424399851f0aca1bc40c380051d3201dc6834029803a0c44005801d005e00146b38d6300fe3ed400880291af235c46d2810d191900a66b1801d1ace3ed4008810f005e097c6548c190052039c08e8d1f007e1a2438386ff00c2053c0a9899d0f850476055807e821f00c478a810719c2002c788802f000a39fc00e8d631bfe3ed4008807f021b153403b808502a643843e140318062042413140318cd604241b0807f0062031e0bc8722806319ac083800b00fe0424002873d0062031c086822704de043c0aa8ca91c5e00848c083ed016e120a087c041026a1ce4397873f021e1544906410f99524984717410d80fe001433581090e7a080c0558d1304d6347a083c01d0621031e39b8d74817f0e6482240719fba4e7200ec10900e200740028d791ae206ec646407180fe01c405f86770196007400280c7053a0b143fb8d631bfe39fc3f781bd021d031e00e822b035502fe00e80050ee2031c065801d005e02fc326822b08920d846b387230f41031e00e8005091d01c6065801d01fa001422f84ff00e241ec23f849306c20ba4063407189fe117c065801d01fa00bc00280bf020e49ec338883500fe123c3268fd10c9e17b429f80710f0a1d7c1748275066a0a2c24282c504a605e46e88c191b760e941024107803a13fc05f845f005e001403f848f0c864724327833504a602ac3ab40c78a7e123a039c0770042400c0cd4031805e3064602826b18f100be018802f19c22d440028ca904c2097c1238d0f191a33540618fb500e6123c00e40738b92156c0398396805f00c40848c8d16a20014654828b04d6343c33180c700fe00bc3aa848e805f00c4084828b191a32a41358d0f005e041c03f86630e2633d4654800519820b140c3826f04f6341c65787830aca4364100923080ff001403f4107800a061403fc7710bb101ce8e482ad0d4101c613e8d63055a4722018c0310016)) (q (ReplayFast.packedGroup 6 0x179451c92b30a6208a4015900b0c3e0f62015c413233608a409b81ad01fa42ec51c8531029219842ad8d870bca4acc3f790bd0056024c18586410172042c212402b812228e429889cb15a61f0401583011cde263c1a787df07423c12049c6cd0cb6263c22889af133226a44b88093133d071611480dc82330f3c04841178646026421e85fb13be046408b8a310916134c20c41b78676135404c833b107e446426887270912107a0dac3db036744cc04841a788864a3c6b0860c8213042433d411f8b0a15fc08f419b8bf610e441187a30f66132c3a78b14812f18cc86f40919282025c52488d915be2a74154831f0ef202444f14097812e066c57341a5863224aa04bc8d912822a7404b898714e1025e54e8adf0a1a1b0404b80fd067a080c56788a9056213e456d87a7034713fc42880cb11aa22c20cdc941153a2364158832715be066645780910ef10506065841a826b0abc3b6409781fa044c280885b11ae025c0898135163904e619386d2812f115c1bd8ad713fa036c07e85010222032c34e80990e4a1c9c39590850efe1f747f08add001a025c57041358226235c158811313fa044c07e88d701b6140408884ab0bfa2b8456b86c120f2112c4e6871c81eb037c25d82a91785025624d8604811f085c8a14081821a07cc0b4827c80f705040a182ca80971274149402b84be069c1d081ba801b00ac34581350b521abc047804b0a1a0664305860f02721b0488180fd001a077c040921300f607c2040c1390056012c09a85a9011e1a2c3108081040a066c0da81a3012a06cc05d9204812b1b042868d6b01290206286868b0056012c09a85a9011e0664305860f027209143579103001a03f436081df0c0e0204186819f01ea0d941b591ab02160bea07ac0b90c820372040c02b009604d42d4808f0d16066430781390a1a1abc3059103001a03f436081df034a02e48b984590102214407a41a58056091402581350b52023c34586af0332182c30780b300de217c33780f4801b03f4122918b001a069209cc02b026a16a4122813903c61b7c047833e8273012c09c4199805604d42d4808f10520cfc82e4139877a1dc209ac04b048a00ac3458621036e0a7c162900903321abc0e2822120ba44740fe86550626184426e86bd050a0bfc8fe8a390ec20e341c881d9026a3e8436682ed019604e40cd81b5034648140d941398e2204e444e88f9233225fa110c02b0d1606dc162900900960ff48fe804b036e0b14804802b0d1609140cc86af0c0e182c7fd849d0cde04dc0d6919b05f5076617c8e3c838b202c3b841998d5216740cc8860836f0914015911f109a18fc02580dc81eb03d439a8aba834b0bbc3f785b28097012c1148183901604c209cc999135225c44cf82b91205012e015868b048a213c19586b68057012c09c81b70056130c58888e901a6012c257868b03062a1c804910314b60c4c38d4183827200ac280849109862c4447480d30442040c28682cf030504e609c802b098a130c0d285f515ea2b7c4748b1109662c1a0d2c02b00961314261882926b62bd456f88e916220da4069825f253e088209cc2450b7500ae12285bb0096131426184af0922143401584dd09e21b0435e8139036e060e0e2836a827313c426e86bb0272144c3c787911f5a163c0c181c5034a251c53b906f11b907160e2836103b1071620b81c4834b1aec11482ed072e032c97c825f08ba069498a90a504961c820c1c6bb0a261e3c7d688e512a241bc5404139860e04e4540402b8096130c015818315e2285c4a882b915fd060e01588f706264474303804b098a130c25784910a1a08bc0c184cf142e254456d89d115fd08be363836a805723dc189911d0c0e012c25784910a1a13dc0158183036f0c341b54183a1ae1404107836b02021dc2015c8f7062644742fa804b098a130c25784f70056402409c8a6120be0a7c374825f0482223c07b88d911ba22b448f88e082731c44183840f14ed00ae09c818300562b3c5008ad705722502015c4f7081e23740158aee83072944526884b149104e627b8a6120be0a7c15086e9116a097a025c4c50d16012c3608ae3214617d409c836b0e2903d654e88d3157603d455a413980961b048519009098a130c25780330d8e234c54e8abb01eb2abc52084f70055012e025839d0065012e26282450b760dac0db85e30bba04e4320804b01e904e612286df092a447442681390296060c30841b784520dac122822f048a16ec26285f50e2903d626284c304520e5c0dd8f490e222ad41b48aa881a317740db40cd91ee0fb430040918196096c210830d04d210cc20d88b109ea0244472889711d2237425882950f0223b446c80cd08d6169c2628ba711c20ae445640cd91d223ac289879b0ed61412048c0cb116213d420d82ed01a603340688b1112a22bc414a8b1701222c4c8db879b0ed641a450b4091962203d406d84bb236e1c7c281878f1f5a1d3c04840f586260c9c47b8b1881230164114862101b621c443990b702320d6407a8091007e1bc405c874d08a2116457f8adb2256017c6434433860e2a04069870e88430c1c18684ff1162044407c8927150e0a5454792b91f6a0bea20ec50d03fa1b6c7e8882a882f0914007800923360a5a20ac4ef0221103e3c08269225104d6345850d023a21ba03fc07f026a13ca123c0c7036a) (ReplayFast.packedGroup 6 0x44406583cb1b720f64109837107910f6605880dd026e003c97143cb848a2194261845f029e19bc23b80b5051e084c02480470f962d821e4ca871196299c4938a770562493a078ca67150e0f44465892711522a041e483cb01e10f2646582b1124e036c4c18a87079212f43858bc2879301bc1de822507a20c2c09d82c3032501f603e81a2827704ec1e48a2a851f0d94147413b8276299a1e9c4db08290f463b38a86875b017c37984450b0a1e4c8589085075a194a1e7c3db03890f360f183a908590f2e1e58217268a24321e5c3c7034503c627f89271156032c08880f1084242a21e4c13b14650f1e00681828787112c42e80b88783081c08c43bf840e068a125c3a304950ef61e38032845f136427581108277249c54383bd119604ec340822e877b2a1c3df8a8e863f00340d1428f86660eda12dc1e3085904ee09d8927036203d211fc45f04b5085619581e30121071e1478665047d068e0d18abe838b078c214400b838e002a0b9c2ef0389048e0b98118819b0c4c066406381de048a010c02100c5070e27286ce81eb0c7c07a419b842a066a099c6c3026501ce0e1807285270b9436f405ba012016a0b1c4b10525009e0b18026810703ec04140198032060a00dc01b0bdd051e172814687330e64263437d87320df21c1c39907050ee61cc85b681230f4c04843b7879602421dac3cd01210dde1bb809087671134048437186e202421bac37501210ec622a80908753113c048439d877e0242036c06d01210e5e1db8090871f0ecc048438d876202421c5c5ab01210dee2d3809080df01bc04843738b3602421b5c59301210da61b9809086cb165c0484361877202421adc3c901210d662d0809086a70f0c048434987820242034c06901210cee2608090866f0e3c0484333871a0242195c4c5012104962618124864f48cc86842fd86b60d4a152c2a505f9068e4ad8b1d0346044c545898711d5068e4ad8327163a0cac52e850d15f223ac929878f0f263eb4842906f15161b0407e833d06de22a485f81a316250cae4ad831f163a23ac0d880f486130ac4184432792b62ca44758abf064e2c74158898711521be436488af15162c4c065830d09fe22c2192c2b10e3d08165dc8ba9069e081218ac34901da0cf47b742bf857e31b2070c763113e05bc36c40c981c20322185c5ad0121015602a8148836f180c0db430981d21e4a17fc4e5022109fe13f932485ef30b41cf83a518550b1e7498e8f074230ba134c3cf01220b1c17b826918750bde1cf83a518710b1e1e780911d8630f41d08ebc83731ddc0dd41538066054c1e78091185a06e428842bf9eae0e8c7a442af80660abc15f83a11c2a06e474742bf8d2200ca157c3b500650aa61848032854f0c34019422d806208b2074d0850752442c07442a18a32060a115cca118f6293c64742298f5223ec14a899683cf0dfc01741bf91a62aec85c8a408333157c6c340ff85ca03fa0b2c19918c9007600e86831b9a059460941ab8ada15a42164185926210d421f892f1f2a0242076c0fd03bd01860f38118806308a401880ed068a060c0df8184806300c40178228806306ac2e382290c9e03bc01885f10ab608ac32682c105ee171c2f8855b0aba0a8427f919b1ace0b3405887cf00c200ca150cfa726f2105a018c501006243ba0d5c1310451060e150833281db08a4115800d03060a8c16381ab01da1fc2150c649062a1d6a149c4f70f1108062868200850b2ffc6a283a31aa509d6166827485073b546ac8d0d1cd6322413ed333000109d619c826d857e3152134cebb07463b0a12dc4c3201e20ca129c2511dd5092e1e880908433086412983a304e9080636080fd0d8904360f4810d0401090645884db09fe0e141be913324e108be0068a9080ef01dc3548d870d9a2cac7cd422781ba156c0f942219a1a356403c8e30821b0e8c12a4081821a02041364005879e0014048420788b202420fed06324a507ce06e92e7026d07c606d84bb05762f0a0f1c38b0121074601885e482770aa409d41c58342067c420417382e63c1a071c28301c600d46b141999e720e8479e413383be080c11b834682030b34164818f04f60a041f640eb801a19da018c10101d61394018848e820303ac2ed84e509d613c426f8101026103ae22b80eb005e04cc5a88b7d03a2089a099c3f9026505663e68ff8826700bc1ff8fdd0d2e0a9c10240eb8262119c2ae812701de1ec400483d50d860bdc07584670aba44e416040eb8126427417d80d188ee19e2049c4c51b2101f6158800d00fa2c4458c8a17064a06644a8407d801a01f40ac809301a60ac419280d112ae04cc06d81cb0e2e0d647d688b92165034619280d3096a16a415884f711523dd43c787910f26415c2c7908508da03ac24686d10bea0d9c2f091a3012244a44a3407d856201f406980d080fb268c5888b19142e0dac03e40d1812603440accb2511522582068c2b1064a03444d4876d0396255a068c8a91eea1e6c3b5900d1205024e50f88a9122901f63b684bb0d7646b2015c02b23360034122822900fa164406e81370bba1d840d6853d058a0d1c0ac8337081101f61b582290056071485e90bb2336003412282070d62124c03e80930e460b0203ec22901a2037411485e30c8202e409b810b0206381c03e83f50f31071626285a7040d00ae0068413038a)))) (q (q (ReplayFast.packedGroup 6 0xc4440384f108b601a438481e101560f3c4b4821f0ad2015c15a431187620c442338327802a11c2188d23306d20dc41ba870900e20bdc1b88501061e105c17e430f876202ac05883cf04fa1b5c30d4305876208e474280ab079d0bde65885690dae031440642e5942e2c444a88ab511ca085c0f840f181e2003216bc5010bbe209216ac2671a990b4e32d81a285a30dac0d142538cb6094a114c229087e1ea2163c06f017109fe13f90c9095a1a8c1644297865211dc6b1428d8306384212fcf3f1e86188c7a0420797c222144b5415f9e2231546ff815f1ca106b60d682070762097a0d6c0b7066a037409b855d0b8e010c1be8009007213fc45881ac84fb384467a8d3d1e7e16d463240bf81ba22c42ae80be84e721441c1425f816e03742ae81f284bb14b433780b484473f54111425390aa068a11ecbd7175618b45f041c98022035414b41c38346003c19385af10a906be00683070ed1063601881a281e3207c0784151875612041d741418282041a0a5cc55023216fc7814139867a0032030c11902720014030836f038504e617b82c6825308f412f840b0a4503c616b80cf819e03c2093c55d0bd5047e1bd83b30429033e06782d4821f05542914107941a058c0b340e589d21b0c04983d4818b04a409382e5001a0b5c06280cf85a60b4473c40c58252049c172800d05aa0b5a049c5a306e60e648ca40838cee0b02007c0150a5e14942f581a300f611cc1b8809301aa032c22f83e7001e15bc2ba85770af2215486e81db01063d5c6818e23023e3a5a041c0cd044a143436d8f8f1f360ca2007c07b08e6005429785250bd6068c1b880d50196117c1f3800f0ada15ac2b483b921ba03140a78083088a10ec06689491556237c57189870019020e72f8f5d17ae12b4041809f808e403c05c40839d96340c00080e50e0e09bc083400f80f611cc00a852f0a4a17ac0d1837107f2024c06b845f048a003c419809f10aa076c0558082813f068c2b980cf0592043c222843b160e027c0a8410f9ebe06ec5eb827f04a5033e00a852f0a4a17ac0d180cf1ebe06ec12e8f08819f033c19c82250319033e2228f0f0b0a18d42c089a7044a3ab2007c1a3019609140078395019e15c49198047095a1f341cd82c91e1e31541d28f08819f14bc29282450af643740a58699019a0e6c1648f0880f7024c27e845f002a14c412284031bbe4a2c72e907509c20f6c4198497067604e403d88c3021e06bc30d81c9019e4a4418a827283931b7409b914d00b60bbc1648328835f00542f28643114a1dc2087c8c32516005400281af0bca190c452810e835f068c15f8165888a10ec583407b8a6201ec0a18800827309149458833007a13f404990750676100c1ed84ef1cba377c06580150a5e14941f3856f0ad2031408a8045818a068c2f583b9083a053c0668ecb1cbe340c7ae827d00890336222843b12922aac5848b050272237a062c64d0391024e06b84fd08be0054298852f0a4a09148e3847508ee1a34201828f2516397427084ef1066011c3e480c50f9a024c2b4841d019a0d1c0b2409388ee4a2c12280d70a5e13f420184e1002a14c48e388330f921f3422f868d08ea011c11f811d01260b1435b4093817217b41124015802a15a42b690dd00a60dcc04981a301ba0894019828d08760d8a00ac5250126068c182850108b604441b1830f002a06bc1d3430580a6051e11280dc824b0914068c7cd0589014e0498405020a119c22d85010f6a42ac17483df0a5e06b42928053028e1a5436d8a9b01a1014e1ef852f035a186c02982ef01a1014e01c83df09c2139c298852f0a4a09141888f6f01861f34420801f21f6014c166409380620372029c52501261a3429883950af60124391805305b604941c18090802b1014007801507be21b423e40d18a62149417d80d105810bfe6a58d470c463522062c245018a1f347ff42af8c9615bc3fa415382a60abc08c42b586660242146c30d155d07762b487f483930ee42d789190449070e169800c830f0e2c0d14159860e263a09dd33b001903e622881a281e3077400640e981ba0eec2aa87f4801b299c543800d1eea1e6c3b588cb01e203e40748929201a243207cc3d1063e2a1c0068f750f361dac46580f1136e4614074ca87001a22a4465409589ae0bfa006ca810a360ad405b800d07a204ec0e184c309fe03c40a7818701f204440749075076a1ebc04a40e989fe00340c380f90222035c1e880f1029e130c0e183bd01d204ec347824508be11dc35a8365071a10bc3e6832925f20a3433384f307c60c9c150840881f30f4409d868f048a130c22f80f1029e03ec07c8103257249ec7da837702b1061e15a80b7001a0f4409d868f0386091426184ff030e0ddc0e480fb100e1f3419b83808393003427f83d10986070c15a80b7030e0dc41de80e90be607220c3d075030e04620e4c45f07a203c40a784c31f36070c07084ff07a2130c08285d110a200341228cc50d520d944068345030607242ff42b587a2130c0e183bd001a03a427f834301720ec418240e98062081c1a180b8801b070c1e880f1029e130c22f88cb00be03a40d18031001a0f1c15a8345189a2ccc7cd87c081d303c4465805f150e0f4426184ff088a1bcc3c982b501d1070e1e884c309fe3e0c12280f1029e02cc058813701ba171c9bc88650386) (q (ReplayFast.packedGroup 6 0x2abc0cd898e808f14dc09840458162001a011c0070a0215742aa85e70806235405881528017001c0058369080a155400dc0b10231002e0058501080e10141b8800707a6008c1ba83df08b6119c00a80d92176030c0ef80ef044a05240058405000e089422d84670a02101c1b880b107a6008c171837507ba138427380090062068c00d812b071a0e740e8858c8037002c2028007044a1404203837107a6032c01180ab06ce00240da803100360b1499d81071a1a3d746ac8e3101123da200dc00b080a001c112845b08ce1404203837101620f4c01182e306ea0f741ef800900a6036485d80ff02fa057c1a383390d1e006a011c5d10209002e0048007006214041f3800b0806397427384e109de0f7448880b1044a046422380230542207c06282571e720a3472b810f18c9008e00380310a02002c20184e709de138448882250162046422381db01560f7472e840d00120f9c16782e3040603b420e8133068e02d413c811500f619cc19c8f131e0a31540118523069605541338e4e804737046fb819d1a2d002e1fc80070062140400580fd004614dc2f585c300fd008e2808007006200240da837506e2002c07e80ab016204441b383e705ae08940ed80cb00461b0436181071a1a3d746ac8c771c6200fc155858b02aa3d8c9228e6a80474644076400b800e00341b88009036a00c40d1800b01960bb4150802311a624d455d8aaf087a24aa011c00d0062068c10782a9044a00cc00c80231eea1e3c7d680170235008e17289a2802f49342008a5e80170dc41b38031041e005c11281a3001600640b18a1715fe045c4a84019801a26a4474895705760fca005c00b1575005e006803305520624005c1631569002600380310032001c0188501001242ac1ed84030aba1704365822503ba46c491d81db07ce02c405581a301c2005c22289a88013001c01885011d0a06a475480090ad226842e585408013001c0588007006206a40d183e7006600246368f571a0615fc2c2800b0e1205ea005c0010136388a004c007006205940d1400780161034280840307b6001c03884e70206397423885710c36002436e401192f6240c06f811312da2624084899a8013004409b800700e21404005840309ce10340818e5d08e20f6c754800901ba179c54d840d00f619e416040179eae397c6818e971a9e16142b380008017001c038800901ba170409b8291000e01c400480dd0016087a008c00700e2002406e85e725160f7c00b80cf001713a4023400981ba17040048127251500260318136800f02ec0e1800b0346001c01180092516179c036805c8017179432c40078346008c2f381c304a60bf402e800700161fd42b690dd014602e401a8212801708e40e182fd000e20cc09b81a30046179c11e82d70206094c280814f001616641ea84610e3a3f7405180b9006a007c84480c30125002e11c81c305fa001c419805d0346008c2f382d702fa032c12983e70b5e15842b6856f21ba028c06682831a9e340c7118ecb00160502003c13700ba068c01185e7047a0b5c0e181030196094c11c850107ce001c008803d03b2019c05c83c32426014402681f50b5e01142b58e5d121211cc07241f5924242ea0ecc05d0472068c01185e705ae08f40e1825303a20ee485d845f0986027a0e8c8650ad616c2049c50108060f6c2738e5d034608f40e182530472074429c80930a6219a42d78497094e01bc1da4093812615020e8c8650b32168c185912f057a0d7a0e1c5010222005c07e82fc81df03bc18d411b859e461449a411586560a3a005c075001501b61c1845f008d01761298115034606d411c8501004608f42aa81c305ae04dc14880cb020601b41b3837506e20fe41a9839d0172158c0fa805d0686041c02687870f3101b612981150346008c2aa81c305ae04dc148823d036a08e428084032516397427385d10cbe046c03681d08183068c3f2811311e501b6034806d06c20d6c00f80c301820a948ca901d068d074605c927103ea076406c833b0769046e09b850108061744273928b04a604540d180230aaa070c16b8291047a06d411c806f058e0dcc051921310ce0cdc0c583b50236125c29e8a7a838714dc3b84115822a19620cfc19f0019011e01c81d10346157402383832176466c00c81b5014608f412980b9058e0b82023c1370072040c0e881a307f2157411c850106e211cc0e48477045e067c00f91b103861044394836d047a011c11f80b8845f11dc01c82390a020724081851b1fba4544160421f81ba0fe42ae80cf820600e40388019246609ca038c457006201c40e880dc80e314041f2840311aa1dc200cc3b10a020c1400c840d080610149458e5d0206139c1ed84711d520ccc2b483b702320cac19d803500d219cc00f80c3058100661ba83710032119406c822e80330c442e0836906e20dd491983b1019e006403882f7043e186c30b83cf014a0ad210fc31106e248cc1ba801900e20da417480cf060a140435e86d5105a422428441e1801a25c41978902819f033c00cc4f101fa00640f040cf86920c441958033073a0da438483f906e20dd4182923307621404174807105ea02ac0ed830f079e04b4189821f019e015c33642f5a4661c242e0813701720d0c3cc82f51bce0b02188c3b10a02101c233845b09ce0c9a0f0c30524660ec41b483750a02) (ReplayFast.packedGroup 6 0x43d588e91576071c4ac80db0562287c08f807d16220c3410885d6823f000427f81c7031a2aec59282b1048a074407b80270222032c0e5900d06aa26a4186805d023e02fc25e8db91f1619bc3388a5b02ce150208fc06f023d07460e38b07164a06dc50f405d800e01742d941c7863e070600087aa82bf276444b40f781ee057c0e38aba8343000457a415f8342261c0d0815f01ed068644b80f712ae071c18381c081ef000448a80f7034222b450581d1143d06860d083190ed1057e000818d0472237447488d309f20ae48c9904311c2057c47641c1862e00040e041d183fa42da0afc0f902be23c20e3c0011552070e469893503fa4afa0d8c001087e06c20dac001096e32cc11981b188722bba0d7c00115f623b4927895e83533f040148d66802b000411440118c420042006c015001903c616780f0817f02fc00641a38c421fd208fc11f034506860d182cf078d067618a800c83370f040d140ed81da0032071c0e300190646310822683170904006417382e600320c2c1850345062631081f2830718840f3410182020032015c02b034503ae07581a2830318840d8417d859e0a820bdc3bb0345059e1a881a282cb068c149800c82c70fec006415f884e068a064c0c9001905560be800c82a70cc40d1414585ce068a0a0c62112d104ce40d800c826321a40d1412d8c42108a093c62106fd0476349800c8237188433f41178c421f9208ac6212135044e3108856821f18849014109859e207a083c2cf243903fe3108fd281fb14f400640f38ec2068a077c621231d03a6167902e81cf4bf40d140e59162003206fd0090019033e31092e4819b188473a40c585be0032060c6210fa1028e16785d08137188496540938c424b6a045c2db00190226156800c810f1884815407f87aa003203dc621173d01c631090c680db0b3c30e406385e60032030c6c1001901762ee81a280af18fc0d140538b52068a028c595034501362c881a28097178c0d140458c96068a013c0fd0019008e177800c803b08dc0064019846a0032008d1950fe9003e5fb8d25074634a2005c35910c900261d18bf28003002c0008027015a02cc007827d000202dc06e85df0032179c11c80b3001e00240c78193050249ac0be833e8013000405b80b3001e002400e86110d99002600080b701ba174c01384570346112c1d884310012008c0064009800202dc06e8137002200641fb81ad0a0202cc00784570346112c1d8833d05e61bbc746800903ee03045d440118002115c0d1844b00220ec200cc001016e04dc059800f08ae068c22583b1218e063c366804500320046008833e8033000405b800f0166112c09b8457218e1b340c780dd0ba6009c0d680ad03460ec430d8045067a25c44818019050a085c45e40458002003c0598027015a09f2011c0230b0a228c0228902804f00040d680b70166003c22584570762037409b85df0bce0a4402680510d9a012c0f080010762115c00780b3016e014c22586190ae608e4415810307ee14040d182010d820044248849f043209bc4c7834d17422e741a0802716fd014e1898f9303c1012e30d804a80a308e4863804b062621d2026c3130472063c86388750097068c65e8e8c808f03cc4ab4045925626a2011c02313522aec4748b07043612f43ba4023a3f642343c78fad0046493447989348047228c10d88d2802b05cc045400f800202dc0008137001603742e3829108960db40d683b107ce02cc0568033002a053c01880450302003c023818101ba155411c882b02fa008c0d740478002115c0d1844b19790116000800b035a112c09b80dd06da053c01884570aaa08e41d8818b0ade16bc4378744806338c411085531ea1008e2cc814f03161ab435482c3239a42ec8ce82bd095a2d5c5a88be11672021c5c540158002002c05980ad089604dc06e836d0aaa0ec41f380e9055e15843e08283002a390469081ff12e1005600a8d2d03f225c200ac20b12e1003e5a78b55166e021c5c4400b817602dc000400985e24532003c1a100190006003803103461404004800b000242ac00781650321003e2808001080e101400580070062156400a87f5044a235408240018016002400380310346083c1f385d30046003c2be8045015602c43e3804705ae08940ed87f50a6a15bc846817d02ce34346ac8c771c623a74735800102aa159a022c0070046002c01881a3001a0114112853705b20aa42228aba808b001c00780230ba6002c00480310346083c1dc87f50d1a15b486e801906261b840c1400f8046174c00580070062068c1078501008a003c27384e109da13bc1fc83db122208940ed80610626006400783f9008a001c27784e7004600c428084e11222076c2768061044a0f4c05583dd07be002c00482e301da012c3f780ed018601840e38145009a150429e82c50fee31542df8646809b15ec43182748097140403d8833028a012c02b9074801f011401185d30016002400380310346083c280840301561f1c02382d7044a076c096805101ce00e4081838308e60914444804d040e0914280840308e6117c3cc811d0822003a026c24503460034029804d062621d40c140538876111446f8aab130e2522028c5d305da106c1508019809a10ec222801915550136006804d00321bcc25b89230f1e16147d68903249a228a026c9f71576))) (q (q (ReplayFast.packedGroup 6 0x39046688de302ae0fac29140a3819e0e7c2188107024e028c0e241638aba020a060c271010900462ae80c1018a06ca006c0110019057e12f800c82bb068c006412b825600320adc3ad00190006000837c82a70bfc006414b801a00040c84145902a00320a1c00d000206220a0c0010306003209fc247001904f60d3800c811f023c00641358dda0032099c533001904c60c0800c825b1834006412182420032093c1410019048e096800c823f0004093800c823b0004283800c82371e7c00641178f3a003208ac7a30019044e3d2800c821f291c006410b82360032080c117001903fe0068001022903f665e800c81f3044c00640f7a4320032079c00d0002043a077c00d000203fa076c00101de0032075d3a90019039e2c1800c819f003400080ce81cb4a9400640cd801a000406640c18182003204dc00101360032049c00d0002024a071c6f700190356944800c819300048f840c5801a000491140bf8002465a043c087001902f600086b880f701ec006407180e2003205ac62b0019028610d800c813f17e4006408d8baa0032045c6230019020e0008fef001901fe000899880fb10dc006407788820032035c635001901a6317800c80cf18a400640638886003202ec6370019015e31c800c80a716140064051888a0032026c0011329012e00088dc808b17ec00640438c76003201dc217001900de31e800c805700044a34029838627da011c49b166e2f441258bd8803f00045054015a31603b2006c00d002a007c18f8498803f00343b4401d80022aa200cd12901a6234a00ac01d031a003400a88c5131e064c0298018802b03dc0c6801500ba0374025801d0472003400f82cd131e01dc07e87c1248e0b342bc827b01160a1c490802b05f5007e00a818d01ba012c00e823901ee0b0c09f8019800203dc08f818d002a037400c8137033e08e4006801d0f1a008c00f804500a202e403e80f3007603f406b8676804732d409e804500ae061c21f8c6d1d963d740468e5e8033009c06480190105007600a80eb008600dc00a80eb0046047c07b818d008608e4006801d053603ca00ec0fd0266007433582fb01961ee455a402381ee063400a80eb008608e40348023023a03cc0358037147201340d4402381ee063400a80eb008601a402c8239001a047c0358067067204c411c813700c6008c0718d63053242ec014878a80d703dc0c6801501d6012c0218069047213fc0728137006a03540cf81730f9a00dc09886a680d3000414f8043002a03ac0598059031a08e4006811f01ee0b3409b819f00ce13fc04f80e5017e01a44194067926a000435d871f11a5010e0068499063e0b24000811f001a005418f878d01d6019c037843f009601ac021814f073602940598015001a06347808ea719b234c4111923e80cf02940598059002a003408f818d135a0a8c1658f0900ce409c7878e511d5a05746994067886a10fc27c818504b61c7c4664015831a02ea006c2a7031a0374025818d01ee02f407c800d00ce02e403e805d0472047c09b819f00fe048c16e8205118a028407e832901e6008c02882d1002a0a72050c001004e19dc8e480c5227213fc6b18321014220ca03fc29f059a01fc0288187016a03f40af80e70cd613e421f82eb21fa06ba03fc2cd0202063c0a9807e80fb000411c80dd026e012c0cf807d059a04d40859197017e20cc0c38cb4826b000406e804b05da062c02b810080fb009c09a803924e601f209ac00100964e740b9829680cf003405e80eb006f063411c80f7004e04dc0cf8037059a019c035801f0192058c041c0d5010500de0138037006a025403ec2ed07a6090c6b34037833e012c3e681730652358c0e6867701aa1a9a006c18d01ba03e405e803700fa00040c680b905f2012c347823901ee13fc261813301ca04dc079823f01ae013415a92150086027c00640378002012c0c6823901ee04d401b89f900860e1409b81c900d2067c00f413581f202f409a807d013f03dc0c68137033e1a3c34d823908be13fc261813324f236e407988330d52054c04f8b5116fa2f6c0ad8b8a826b012c05e818d01ee017411c807d0266050c02680f280fb051418f811f00fa04d20a1c68f047213fc26192791f0604dc12e80d5033e00340a1801e826b225c45188f1115a0f1409a4145800202f40c680f7063e047c02e8053058603ac025814500b201bc25b814b0d7601f4289889711ba23c445688e5032e1e3c1e28487081e0d5a0a5c2c300a613fc261825d02ce06d40d8830902c905160c6819281f3063406e8145063e02f407c80b3077e06b40228165056209b4161814a82cb225c47088f1036e22b20a5c18d023e02f405983bf035a10c48fd8793210a0514022804b0d1e01f427f872924f201dc06590bf120505160c680f7023e02f405983bf035a08e4075804b008a09d40af82b104da04fe09f807f020104fe09f818e81d7063406e40e780022bec14a8946817b02f41cd82c9031a03dc02e823901ba04dc0a5804b033e143403081651056008c07383291ac603ac6c38475013e20ca05ec18d0d360c7c05e834702f605140cd82d302d615d4955419b82f606340e380b8828b0514029819a838f1a6c169912302d505ee05980ad02f609f20cdc7f71dfd052e05e83471dfd048e0c68005033609a41a78c5502960e84091411f92ae) (ReplayFast.packedGroup 6 0x102015c02b158d010600e893513ee03945574037806e007403181b9007b02dc06e4037807a0372009c01d00c630fc0098036807b0074096878f0e9e018c3b4820f044a02dc05580b1007a2fbc49a88d313ee263c25d80e500be00b4557403d803a04b43c990b10f1e1d3c03184f90ed224d446989f7131e12ec0728aaf005a043c02f805307de0542016c01d00c613e419581e3079a02442fa802c806317d4011402b8056234a016c57d022500ae55d8935022e27da00fd27b020603fa00ec01d0342012c01580db09760ac400f8131005900be04d81db033900b61918bc2804b013c0a1813701ba150c002827703ca01e41354023875206ca000c0090002024c0a5802f0449002616680018d521aac01880010332008a000c02d004a000408f855b013603140ed80830b86171404a8a3910a2009c7d580f0800300cc3548025005a00c401e86ab00820c740a08105001201ec2af8001035a0852020c02d0d520102004c141012a1aa435582250011010609a82651c5238c40458e2e807b1aa427f82ed022203ec013810500da05f4084815e806302c4012402d804a1aa435580bd006200b4232845f2542008a018c0b117b62f4c250824b167100b60128141044a009405886ab004a1aa40a0802d0ab602f4004c0b71f360fa4004811901c20144026402d8d561a8c01280bd0d5200b406280311f36041405880e1007a05640cf8041010e016c1624041848a0c742b980d701a212b201ec379025100c61128024805b009411286a9005a020c09f86ab004a02f41228f9b016203840ac8155007a02bc0188971013e26ba016c52f0d56009405e86a9005a089405880e1016e00f6004811900ee01fa016c17900a9009635480dd023e156c0628253035a00942ad8083013628e46c3852709fe040c077402582422eaa007c55b0105002615f8118800b047c01e8003016a003c2a48169000a01e401680411a0634340d68cfb025e1cb4397873b0e92293c0128caf19ea01c4085857502720ea495580088083047c0078549000605a40028079016a00f412481ed035a098c097872d0e76293c145807107520e8c05981ea805b047c0078549000605a40028079008200b40de4041823e076c0a5402d801e096408f800f0a92000c0b4800500f200f40208d01035a00b2020c267001d00b608f800f0a92000c0b4800500f209941268c8b19be334c67c80c3025e03a43978cf30e9200961a681fb0439001600280b3023e00140d6800f03b602b4012814b005a0e8c13082671a8500b6002811f03b602b40a5800f0082075a012c11f000602d40078169000a06b4056802d03b60ea4038802503ae052c020c26717f900962a48dad004a1ccc38080c100ca010463e402d8afa2fec6a08d5119020c0c14440058b8e15f40168067001e047c0ed803d0afa0124002814b18da099c2de40498b8e058a016c00f023e076c01e80a5049e052c16a400f8b8e003c0b18003016a047c01e80691c42327c70980491b6601ac0168d1880d702940074049823e076c0a58049247605fc1ae8df680d302cc007c11f001e01a40d68c190746386a034c00f0b8e00f460883a302c6384a007c5c70afa003c033c1630231003e001811f03b606b41d480ad001e01c460d806717ea303c5f38c07005b00b45f68ff080cf15f43f48d1f11ea1bec37e873b0e0a3fc4115400f816a386460b8d1d194a00b40ba832c8007047c0ed8de3023e000c0ed803d1992003c0598be8801f047c0ed8003007a33240d68cc7074605bc5b9803f015a31fa001c11f0b8e076c2be806900ce01a42a4811f03b615f40d6806b000615242be8289010a1b3461a8265049a099c6018c331882030c13d8ffe8007047c0ed8069035a01d40078003015a3492007c11f03b605bc037400380ea000c2be811f03b601a40d68081015a003a040c11f03b62dcc037c0ad17ed01ae02781e9021a0954181808480d3047c0ed814b0a92047c0ed803d0afa01a403a8085029e014c0ab816d056e0b34162832b00d6099c1268e3f04f63a82035c231047607bc0408397013901a608f81db007a01a40e980a903dd01a601e811f03b601a40598d2680d3047c0ed80a904ce3b2201ec06b00de00f408f81db0b8e058c760406782c609a201ec0dd00de00bc0338069007a33dc70b85490146029c91e8d3f1cb201d40ab8084814701a4218857d0146319a01ec02f044a01bc0338069018e328c0588bf10b1600f4020923b1959031e017822500de019c07b8069018e037c03a80f90a920a24042805302ae05b4133824d020e48f41c78349170e3934733827f1c89041e0b682b318a6302462440f981be01d4017822500de019c034857d01f235b47bb87070dfe02c460a83a51dca048c3a940f9805e01a406f8225017a38b4058806f005e019c03480c70afa30541d286890e0e1bfc77281771e161d4c60482511bd9037e03480df0156346a06fc069018e099413380ab1a2202f46aa406780ce01a42188f4d0266031c13282671b4602f47b340a3874a0462037c06b00d210c405180df00de046c4598d2b02e2332a037c57d06ce10c41cf811901be01bc11640df8afa0d9c218839f023202c4051806900d6151c1cf81cf1995028e1cf854700d6019c08f81db039e333408f85c703b615f41b38431073e04640358083019e028c07c80df2556)) (q (ReplayFast.packedGroup 5 0x1a010c021000d00761f4801c804f212c00e4023a252007200dc4f90039006603e801c802301dc00e400d80c60072005c323000d002601d8006800b0014055801d000e002c004895700c6001410783cd0bea02c4096813d112e1e5411284bb0f6e240c01680e712bd001600e80070012255c03180048017009c00e80770012083c00585f5001a15f402187bb20e632cc4ab400d803a002c2fa820f00120034112813d12ad003600580090bea0034481801d041e01dc0298f5519fa02c41f88029022a2252006c01d041e01dc2e980b100ae1eec8398cb311fe00a444a400b803a01dc004850b003202ac216842b07260e441eb83e3001a174c08f822507a6052400580b10196214c27d87f9106623f2006c01d015610ac2168391072601dc004800d02a600440a480b10256240a008c225023a235448a8e9504123d62006c01d015610ac26d842d070e125403b800d044a23540ea400d803a15f4004801b198a255c4a88cb30b721822005c4a9092a15540064009803a00ac011850b001201dc03181e301560f340e283e307c20f4c00883e90ab202f401c80bf038221ec185800b1242049481a40118aaa0312004c01d004606ec681801107d2047c1128e230602099c0048f5e80230074003802f0056032463685590afa008c10780ab079a07140d585f509da0f8c1f083d3008602f43d987bb048a42cc8398011025a3d6c0e08047164a01cc430800b0e8e3a5a017c02b0ab2008c0dc80ab044a006a015c01d004600ac03b80b1015631b46a78d031eae01d400e802f023e02347ad402f8512388a015c01d005604641b381e301220cec10a8023232602ac0e283d30196070458b80630fa900ae05880228053007403b805300be31aa011c023004f00740038077000b037409b85c7000a03b40988ec2804700740038023005202e41638059004e028401d8101113213e419240298046037409b85c7014a03b408c40278dea0072011c01101b9006e0d5815c8033126c4184007957600740148006802b007404c80e2800f2aec3b48037023e00ac030868b00320054003813902760224066802f018615542ae8db92176036401a801b24761b344c7401b97aa064a003c03700561da43458019002a047c030800701da020c017801d0ed215746dc80cf00c613e485d814d02c2263c96991bd053e01640df4007806e026c00c811f00560184003819c802b018408f800f01e6001c09c801480330074013801b022213fc00c8ab48037007401b80230106157407685d300c60f4c096878f0f2a1d3c3db801b026e001402e80310081006e05b801a8047007401b85c10b8a008c096878f0e9e) (ReplayFast.packedGroup 4 0xc05b80bb000602cc0148003035a002400d800101ba389c2e980d48007000c50f8005000e000c00080110052284448a8027005a00bc2fa80fd02762772004c003143d001e45680038282000c2e9800f001600240008011000e06b40828195001a0e24022809904190036002800d160e00d447040078006174c00e80030ba600f2001c00f0012000400a8003000e006c087803d001b001406e8225133d001e001800f00120054583803d0009000e0078009002a001c00280b70005001e067800b001200045838127003640040a2878f161e3eb4003813b0019003e000801112ae006c80087950f6e0504009800f0ba600ac4a6400f800a142c4ab801b000240043ca87b7001206b444b80371206089405980130ba6003c4a880d30045004e0008957112e00dc0a38902801f13fc00d800101d6004c4af84c3003d00360068b0711c200c45284001801e005c0068141016e02ac05880331a06353c636803f0d121c1c37f80211e1200047af82671c45003e014814101ba0064001c0ad016604dc2e3800301da003c6ee802504ce3b3200cc0dd002e003409b85c7000603b4761400d801a0064583401787520012003c017000d00de0ad8006806b07c40034031812e001a017c1a5000d00b607a80068057023c00340298262))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26048 : (runProg 6 (evenMask 217) (s26048,get4 s26048 0) p26048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h72 h78 h80 h82 h87 h90 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26048 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4220 u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1159,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1159,Z1159⟩,⟨Z1990,Z6750,Z1990,Z1990⟩,⟨Z2804,(R Z7453 u82 82),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z239 65),(R Z4708 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1391,(R (R Z5741 u62 62) u126 126),Z1391,Z1391⟩,⟨(R u43 Z2212 43),(R Z6898 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3009 43),Z7597,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z664 109),(R Z5204 u79 79),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1517,Z5842,Z1517,Z1517⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7025 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3357,Z7748,Z3357,Z3357⟩⟩,⟨⟨Z1024,(R Z5368 u112 112),Z1024,Z1024⟩,⟨Z1780,Z6356,Z1780,Z1780⟩,⟨Z2645,(R (R Z7237 u64 64) u128 128),Z2645,Z2645⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4392 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1224 u8 8),(R (R Z5580 u87 87) u112 112),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2025,Z6800,Z2025,Z2025⟩,⟨Z2840,(R Z7476 u82 82),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z333 72),(R Z4949 u76 76),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u26 Z1414 26),(R Z5761 u96 96),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2235 107),(R (R Z6941 u70 70) u82 82),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3078 u64 64),Z7641,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5258 u79 79) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1579,(R (R (R Z5866 u62 62) u112 112) u126 126),Z1579,Z1579⟩,⟨(R u49 Z2500 49),(R (R Z7094 u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3460,(R (R Z7781 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z1077,Z5402,Z1077,Z1077⟩,⟨Z1850,Z6474,Z1850,Z1850⟩,⟨Z2668,(R (R Z7286 u64 64) u128 128),Z2668,Z2668⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4546 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1305 u90 90),(R (R (R Z5670 u62 62) u96 96) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2061,Z6827,Z2061,Z2061⟩,⟨Z2869,(R (R Z7511 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5000 u62 62) u76 76) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1433,(R Z5785 u96 96),Z1433,Z1433⟩,⟨(R u107 Z2270 107),(R (R (R Z6970 u64 64) u70 70) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3147 109),(R (R Z7672 u64 64) u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z972,(R (R (R Z5283 u62 62) u79 79) u126 126),Z972,Z972⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z6052 u70 70),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2521 113),Z7155,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3524,(R (R Z7814 u64 64) u128 128),Z3524,Z3524⟩⟩,⟨⟨Z1104,(R (R Z5479 u62 62) u126 126),Z1104,Z1104⟩,⟨Z1878,Z6586,Z1878,Z1878⟩,⟨(R u113 Z2708 113),(R Z7413 u82 82),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3859⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4620,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u26 Z1322 26),(R (R Z5707 u62 62) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6857,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),Z7557,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5040 u62 62) u76 76) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1493,(R Z5810 u112 112),Z1493,Z1493⟩,⟨(R u109 Z2319 109),(R (R (R Z7000 u64 64) u70 70) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3262 u128 128),Z7695,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z998,(R (R (R Z5312 u62 62) u79 79) u126 126),Z998,Z998⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6296 u82 82),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,(R Z7191 u82 82),Z2575,Z2575⟩,⟨Z3613,(R (R Z7845 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1142 u70 70) u82 82),(R (R Z5532 u87 87) u96 96),(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨(R u109 Z1930 109),(R (R Z6708 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2772,(R Z7432 u82 82),Z2772,Z2772⟩,(R Z3918 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4246 u62 62) u79 79) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1164,(R Z5563 u87 87),Z1164,Z1164⟩,⟨(R Z1994 u70 70),(R Z6781 u82 82),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2816,(R Z7459 u82 82),Z2816,Z2816⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4730 u62 62) u126 126),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1395,(R Z5746 u112 112),Z1395,Z1395⟩,⟨(R u43 Z2222 43),(R Z6910 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3028 107),Z7608,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R (R Z5220 u62 62) u79 79) u126 126),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1521,(R Z5846 u112 112),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7031 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3378,(R (R Z7758 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z1034,(R (R Z5377 u96 96) u112 112),Z1034,Z1034⟩,⟨(R u43 Z1789 43),(R (R Z6398 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2650,Z7246,Z2650,Z2650⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4412 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u72 Z1243 72),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2044,(R (R Z6805 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2846,(R (R (R Z7482 u64 64) u82 82) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z386 72),(R (R (R Z4964 u62 62) u76 76) u126 126),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1419,(R (R (R Z5766 u62 62) u96 96) u126 126),Z1419,Z1419⟩,⟨(R u107 Z2239 107),(R (R (R (R Z6945 u64 64) u70 70) u82 82) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3093,Z7647,Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5267 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1583,(R (R Z5871 u62 62) u126 126),Z1583,Z1583⟩,⟨(R u113 Z2508 113),Z7113,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,Z7787,Z3465,Z3465⟩⟩,⟨⟨(R Z1091 u87 87),(R (R (R Z5410 u62 62) u112 112) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1859,(R (R Z6490 u64 64) u128 128),Z1859,Z1859⟩,⟨Z2672,(R (R Z7292 u64 64) u128 128),Z2672,Z2672⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4576 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1310 26),(R (R Z5678 u62 62) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2078,Z6835,Z2078,Z2078⟩,⟨Z2876,Z7522,Z2876,Z2876⟩⟩,⟨⟨Z455,(R (R Z5007 u76 76) u112 112),Z455,Z455⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),Z5789,(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,⟨(R u45 Z2298 45),(R Z6976 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3211,Z7676,Z3211,Z3211⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z5293 u79 79) u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1624 u79 79) u87 87),(R Z6068 u70 70),(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u49 Z2526 49),Z7159,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3546,(R (R Z7822 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨Z1108,(R Z5489 u112 112),Z1108,Z1108⟩,⟨Z1883,Z6612,Z1883,Z1883⟩,⟨(R u113 Z2718 113),(R Z7417 u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4644 u62 62) u126 126),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u26 Z1326 26),(R Z5716 u96 96),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2175,(R (R Z6868 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2942,(R (R Z7563 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R (R Z5049 u62 62) u76 76) u112 112) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1499,(R Z5818 u112 112),Z1499,Z1499⟩,⟨(R u109 Z2323 109),(R Z7004 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3321,(R (R Z7711 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z1002,(R (R Z5330 u87 87) u96 96),Z1002,Z1002⟩,⟨Z1742,(R Z6306 u82 82),Z1742,Z1742⟩,⟨(R u113 Z2602 113),(R Z7195 u82 82),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3618,(R (R Z7850 u64 64) u128 128),Z3618,Z3618⟩⟩,⟨⟨(R (R Z1146 u70 70) u82 82),(R Z5539 u87 87),(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z1955,(R Z6719 u70 70),Z1955,Z1955⟩,⟨(R Z2781 u126 126),(R Z7436 u82 82),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(R (R Z4084 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4284,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1203,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1203,Z1203⟩,⟨Z2006,(R Z6787 u82 82),Z2006,Z2006⟩,⟨Z2827,(R (R (R Z7467 u64 64) u82 82) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z300,(R (R Z4929 u76 76) u79 79),Z300,Z300⟩,⟨Z1403,(R (R Z5752 u62 62) u126 126),Z1403,Z1403⟩,⟨(R u107 Z2226 107),(R (R Z6933 u70 70) u82 82),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3037 107),(R (R Z7617 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z5226 u79 79) u87 87),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z5855 u62 62) u112 112) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R Z2457 u16 16),Z7049,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3385,(R (R Z7765 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R Z1039 u82 82),Z5382,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u107 Z1827 107),(R (R Z6446 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2659,Z7251,Z2659,Z2659⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4484,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1255 26),Z5659,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2049,(R (R Z6817 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2853,(R (R (R Z7487 u64 64) u82 82) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z4991 u76 76),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u26 Z1425 26),(R Z5773 u96 96),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2243 43),(R Z6959 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3100 u128 128),Z7654,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z936,(R (R (R Z5272 u79 79) u96 96) u112 112),Z936,Z936⟩,⟨Z1587,Z5994,Z1587,Z1587⟩,⟨(R u113 Z2512 113),Z7131,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3491,(R (R Z7795 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z1096,(R (R (R Z5429 u62 62) u87 87) u126 126),Z1096,Z1096⟩,⟨Z1866,(R (R Z6532 u64 64) u128 128),Z1866,Z1866⟩,⟨Z2676,(R Z7402 u82 82),Z2676,Z2676⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4588 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1314 26),(R (R Z5691 u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u72 Z2085 72),Z6843,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2885,(R (R Z7530 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z5018 u76 76) u96 96),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1467,Z5795,Z1467,Z1467⟩,⟨(R u45 Z2309 45),(R (R (R Z6981 u64 64) u70 70) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3236 u64 64),Z7682,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z990,(R (R (R Z5301 u62 62) u79 79) u126 126),Z990,Z990⟩,⟨(R Z1646 u16 16),(R (R (R Z6100 u64 64) u70 70) u128 128),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2531 49),Z7164,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3564,(R (R Z7831 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z1112,(R (R Z5506 u62 62) u126 126),Z1112,Z1112⟩,⟨Z1887,(R (R Z6650 u64 64) u128 128),Z1887,Z1887⟩,⟨(R u113 Z2726 113),(R (R (R Z7422 u64 64) u82 82) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3880⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4685 u62 62) u126 126),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1381,(R (R Z5723 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2195,Z6875,Z2195,Z2195⟩,⟨Z2986,Z7569,Z2986,Z2986⟩⟩,⟨⟨Z618,(R (R (R Z5056 u62 62) u76 76) u126 126),Z618,Z618⟩,⟨Z1506,(R (R Z5826 u62 62) u126 126),Z1506,Z1506⟩,⟨(R u109 Z2327 109),(R Z7012 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3325,(R (R Z7731 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z1006,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1006,Z1006⟩,⟨Z1768,(R Z6320 u82 82),Z1768,Z1768⟩,⟨(R u113 Z2612 113),(R (R (R Z7201 u64 64) u82 82) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3635⟩,⟨⟨Z1151,(R (R Z5544 u87 87) u96 96),Z1151,Z1151⟩,⟨Z1963,(R Z6727 u70 70),Z1963,Z1963⟩,⟨(R Z2785 u126 126),(R (R (R Z7443 u64 64) u82 82) u128 128),(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z4112 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4363 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1216,(R Z5576 u87 87),Z1216,Z1216⟩,⟨Z2018,(R (R (R Z6792 u64 64) u82 82) u128 128),Z2018,Z2018⟩,⟨(R Z2836 u87 87),(R Z7471 u82 82),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z320,(R (R Z4938 u76 76) u87 87),Z320,Z320⟩,⟨Z1410,(R (R Z5756 u96 96) u112 112),Z1410,Z1410⟩,⟨(R u107 Z2230 107),(R (R Z6937 u70 70) u82 82),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3045 107),(R (R Z7626 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z749 u16 16),(R Z5247 u79 79),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1575,(R (R Z5862 u62 62) u126 126),Z1575,Z1575⟩,⟨(R u49 Z2490 49),(R Z7076 u82 82),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,Z7774,Z3433,Z3433⟩⟩,⟨⟨Z1065,(R (R Z5395 u62 62) u126 126),Z1065,Z1065⟩,⟨Z1837,Z6460,Z1837,Z1837⟩,⟨Z2663,Z7263,Z2663,Z2663⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4520,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1299,(R Z5666 u96 96),Z1299,Z1299⟩,⟨Z2054,Z6822,Z2054,Z2054⟩,⟨(R Z2864 u64 64),Z7503,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 (R Z402 u70 70) 72),(R Z4996 u76 76),(R u72 (R Z402 u70 70) 72),(R u72 (R Z402 u70 70) 72)⟩,⟨(R u26 Z1429 26),(R (R Z5780 u96 96) u112 112),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2248 43),(R Z6963 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3104 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z959,(R Z5277 u79 79),Z959,Z959⟩,⟨Z1591,(R (R Z6028 u64 64) u128 128),Z1591,Z1591⟩,⟨(R u113 Z2516 113),Z7140,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3500,(R (R Z7802 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z1100,(R (R Z5462 u62 62) u126 126),Z1100,Z1100⟩,⟨Z1873,(R (R Z6566 u64 64) u128 128),Z1873,Z1873⟩,⟨Z2680,(R Z7408 u82 82),Z2680,Z2680⟩,Z3830⟩⟩,⟨⟨⟨Z141,Z4600,Z141,Z141⟩,⟨(R u26 Z1318 26),(R Z5699 u112 112),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u72 Z2094 72),Z6850,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2890 u128 128),Z7548,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z5027 u62 62) u76 76) u126 126),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1487,Z5803,Z1487,Z1487⟩,⟨(R u109 Z2314 109),(R Z6995 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3255,Z7688,Z3255,Z3255⟩⟩,⟨⟨Z994,(R (R Z5306 u79 79) u112 112),Z994,Z994⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6174 u82 82),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3578,Z7837,Z3578,Z3578⟩⟩,⟨⟨Z1123,(R Z5526 u87 87),Z1123,Z1123⟩,⟨(R u45 Z1892 45),(R (R Z6686 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2757,(R Z7427 u82 82),Z2757,Z2757⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z4701 u62 62) u112 112) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1387,(R Z5733 u112 112),Z1387,Z1387⟩,⟨Z2202,(R (R Z6883 u64 64) u128 128),Z2202,Z2202⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7587 u64 64) u128 128),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5198 u79 79) u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1513,(R (R Z5833 u62 62) u126 126),Z1513,Z1513⟩,⟨(R u45 Z2331 45),(R Z7020 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,Z7739,Z3339,Z3339⟩⟩,⟨⟨Z1020,Z5360,Z1020,Z1020⟩,⟨Z1774,(R Z6342 u82 82),Z1774,Z1774⟩,⟨(R u113 Z2617 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3672⟩,⟨⟨Z1155,(R (R Z5550 u87 87) u96 96),Z1155,Z1155⟩,⟨Z1975,Z6739,Z1975,Z1975⟩,⟨Z2796,(R Z7448 u82 82),Z2796,Z2796⟩,(R Z4190 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4224 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1160,(R Z5558 u87 87),Z1160,Z1160⟩,⟨(R Z1991 u70 70),Z6752,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2807,(R Z7455 u82 82),Z2807,Z2807⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4714 u62 62) u126 126),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1392,(R Z5743 u112 112),Z1392,Z1392⟩,⟨(R u43 Z2213 43),(R (R Z6902 u70 70) u82 82),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3011 43),Z7599,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R (R Z5206 u62 62) u79 79) u126 126),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1518,(R Z5843 u112 112),Z1518,Z1518⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7026 u64 64) u70 70) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3372,Z7749,Z3372,Z3372⟩⟩,⟨⟨Z1025,(R (R Z5371 u62 62) u126 126),Z1025,Z1025⟩,⟨Z1781,Z6364,Z1781,Z1781⟩,⟨Z2646,Z7238,Z2646,Z2646⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4401 u87 87) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1227 u8 8),(R (R (R Z5582 u62 62) u87 87) u126 126),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2032,Z6801,Z2032,Z2032⟩,⟨Z2841,(R (R (R Z7478 u64 64) u82 82) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R (R Z4950 u62 62) u76 76) u126 126),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u26 Z1415 26),(R (R Z5763 u96 96) u112 112),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2236 107),(R (R Z6942 u70 70) u82 82),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3082,(R (R Z7642 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5263 u79 79) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1580,(R Z5867 u112 112),Z1580,Z1580⟩,⟨(R u49 Z2505 49),Z7109,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,Z7782,Z3462,Z3462⟩⟩,⟨⟨Z1078,(R (R Z5406 u62 62) u126 126),Z1078,Z1078⟩,⟨Z1853,Z6476,Z1853,Z1853⟩,⟨Z2669,Z7287,Z2669,Z2669⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4556 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1306,(R Z5671 u96 96),Z1306,Z1306⟩,⟨Z2063,(R (R Z6828 u64 64) u128 128),Z2063,Z2063⟩,⟨Z2870,Z7517,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),(R Z5003 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1448,(R (R (R Z5786 u62 62) u96 96) u126 126),Z1448,Z1448⟩,⟨(R u107 Z2271 107),(R Z6971 u70 70),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3150 109),Z7673,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z982,(R Z5284 u79 79),Z982,Z982⟩,⟨(R (R Z1621 u79 79) u96 96),(R Z6054 u70 70),(R (R Z1621 u79 79) u96 96),(R (R Z1621 u79 79) u96 96)⟩,⟨Z2522,Z7156,Z2522,Z2522⟩,⟨Z3525,(R (R Z7816 u64 64) u128 128),Z3525,Z3525⟩⟩,⟨⟨Z1105,Z5480,Z1105,Z1105⟩,⟨Z1879,Z6588,Z1879,Z1879⟩,⟨(R u113 Z2712 113),(R Z7414 u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3860⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4624,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u26 Z1323 26),(R (R Z5712 u96 96) u112 112),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6858,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),Z7558,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z5042 u76 76) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1494,Z5813,Z1494,Z1494⟩,⟨(R u109 Z2320 109),(R Z7001 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,(R (R Z7696 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z999,(R (R Z5325 u62 62) u126 126),Z999,Z999⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6300 u82 82),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7192 u82 82),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3614,(R (R Z7847 u64 64) u128 128),Z3614,Z3614⟩⟩,⟨⟨(R Z1143 u82 82),(R Z5533 u87 87),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R u109 Z1931 109),(R (R Z6710 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2773,(R (R (R Z7433 u64 64) u82 82) u128 128),Z2773,Z2773⟩,(R (R Z4056 u76 76) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4248 u62 62) u79 79) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1167,Z1167⟩,⟨(R Z1995 u70 70),(R Z6783 u82 82),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2818,(R (R (R Z7460 u64 64) u82 82) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z4732 u62 62) u126 126),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1397,(R (R Z5748 u62 62) u126 126),Z1397,Z1397⟩,⟨(R u43 Z2223 43),(R Z6915 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3031 107),(R (R Z7611 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z5223 u79 79) u87 87),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u26 Z1524 26),(R (R Z5848 u62 62) u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7033 u64 64) u70 70) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3380,Z7759,Z3380,Z3380⟩⟩,⟨⟨(R Z1036 u82 82),(R Z5378 u96 96),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u107 Z1815 107),(R (R Z6400 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2651,(R (R Z7247 u64 64) u128 128),Z2651,Z2651⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4414 u62 62) u87 87) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u72 Z1246 72),(R Z5653 u96 96),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2046,Z6811,Z2046,Z2046⟩,⟨Z2847,(R Z7483 u82 82),Z2847,Z2847⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R (R (R Z4974 u76 76) u87 87) u112 112),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1420,(R (R Z5769 u96 96) u112 112),Z1420,Z1420⟩,⟨(R u107 Z2240 107),(R Z6950 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3094,Z7650,Z3094,Z3094⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z5268 u79 79) u96 96),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1584,(R Z5972 u82 82),Z1584,Z1584⟩,⟨(R u113 Z2509 113),Z7114,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3467,(R (R Z7790 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z1093,(R (R Z5413 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1860,(R (R Z6492 u64 64) u128 128),Z1860,Z1860⟩,⟨Z2673,(R Z7398 u82 82),Z2673,Z2673⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4580 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1311 26),(R Z5682 u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u72 Z2079 72),Z6839,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2878,Z7526,Z2878,Z2878⟩⟩,⟨⟨Z459,(R (R (R Z5010 u62 62) u76 76) u126 126),Z459,Z459⟩,⟨(R (R Z1464 u76 76) u96 96),Z5792,(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u45 Z2299 45),(R Z6978 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3232 u64 64),(R (R Z7677 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z986,(R Z5294 u79 79),Z986,Z986⟩,⟨Z1626,(R Z6072 u70 70),Z1626,Z1626⟩,⟨(R u49 Z2528 49),Z7160,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3547,(R (R Z7826 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z1109,(R (R Z5492 u62 62) u126 126),Z1109,Z1109⟩,⟨Z1884,Z6624,Z1884,Z1884⟩,⟨(R u113 Z2719 113),(R Z7418 u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4648,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u26 Z1327 26),Z5718,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2176,Z6869,Z2176,Z2176⟩,⟨Z2946,(R (R Z7565 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5052 u62 62) u76 76) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1500,Z5819,Z1500,Z1500⟩,⟨(R u109 Z2324 109),(R Z7005 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3322,(R (R Z7722 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z1003,(R Z5333 u87 87),Z1003,Z1003⟩,⟨Z1743,(R Z6312 u82 82),Z1743,Z1743⟩,⟨(R u113 Z2603 113),(R Z7196 u82 82),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3619,(R (R Z7851 u64 64) u128 128),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R (R (R Z5540 u62 62) u87 87) u126 126),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1956,(R Z6722 u70 70),Z1956,Z1956⟩,⟨(R Z2782 u126 126),(R Z7438 u82 82),(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R Z4088 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4312,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1206,(R (R Z5572 u87 87) u112 112),Z1206,Z1206⟩,⟨Z2012,(R Z6788 u82 82),Z2012,Z2012⟩,⟨Z2830,(R Z7468 u82 82),Z2830,Z2830⟩⟩,⟨⟨Z315,(R (R Z4931 u76 76) u79 79),Z315,Z315⟩,⟨Z1407,(R Z5753 u96 96),Z1407,Z1407⟩,⟨(R u107 Z2227 107),(R (R Z6934 u70 70) u82 82),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3041 107),Z7618,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5230 u79 79) u87 87) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1572,(R (R Z5858 u62 62) u126 126),Z1572,Z1572⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7052 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3388,(R (R Z7767 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R Z1041 u82 82),Z5386,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u107 Z1828 107),(R (R Z6448 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2660,Z7253,Z2660,Z2660⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4506 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1280,(R (R Z5661 u62 62) u126 126),Z1280,Z1280⟩,⟨Z2050,Z6818,Z2050,Z2050⟩,⟨Z2856,(R (R (R Z7488 u64 64) u82 82) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4992 u76 76) u96 96),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u26 Z1426 26),(R (R Z5774 u96 96) u112 112),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2244 43),(R Z6960 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3101 u128 128),Z7655,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z941,(R (R Z5273 u79 79) u96 96),Z941,Z941⟩,⟨Z1588,Z6000,Z1588,Z1588⟩,⟨(R u113 Z2513 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,(R (R Z7796 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z1097,Z5445,Z1097,Z1097⟩,⟨Z1867,Z6540,Z1867,Z1867⟩,⟨Z2677,(R Z7405 u82 82),Z2677,Z2677⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4590,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1315 26),(R Z5693 u112 112),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2087,Z6844,Z2087,Z2087⟩,⟨(R Z2887 u128 128),Z7534,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u26 Z475 26),(R (R (R (R Z5019 u62 62) u76 76) u96 96) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1468,Z5796,Z1468,Z1468⟩,⟨(R u45 Z2310 45),(R Z6990 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3237,(R (R Z7684 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z991,(R (R Z5303 u79 79) u112 112),Z991,Z991⟩,⟨(R Z1647 u64 64),Z6140,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7166 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3572,(R (R Z7832 u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨Z1113,(R (R Z5508 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1888,(R (R Z6652 u64 64) u128 128),Z1888,Z1888⟩,⟨Z2734,(R Z7423 u82 82),Z2734,Z2734⟩,Z3881⟩⟩,⟨⟨⟨Z194,(R (R Z4687 u62 62) u126 126),Z194,Z194⟩,⟨Z1382,Z5724,Z1382,Z1382⟩,⟨Z2196,(R (R Z6877 u64 64) u128 128),Z2196,Z2196⟩,⟨(R Z2993 u126 126),Z7574,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z5194 u79 79) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1507,(R Z5828 u112 112),Z1507,Z1507⟩,⟨(R u109 Z2328 109),(R Z7014 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3327,(R (R Z7732 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z1007,(R Z5339 u87 87),Z1007,Z1007⟩,⟨Z1769,(R Z6332 u82 82),Z1769,Z1769⟩,⟨(R u113 Z2613 113),Z7210,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3641⟩,⟨⟨Z1152,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1152,Z1152⟩,⟨Z1964,(R (R (R Z6730 u64 64) u70 70) u128 128),Z1964,Z1964⟩,⟨(R Z2786 u126 126),(R Z7444 u82 82),(R Z2786 u126 126),(R Z2786 u126 126)⟩,(R (R (R Z4114 u62 62) u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4380 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1219,(R (R Z5577 u87 87) u112 112),Z1219,Z1219⟩,⟨Z2020,Z6794,Z2020,Z2020⟩,⟨(R Z2837 u87 87),(R (R (R Z7473 u64 64) u82 82) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4940 u76 76),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1411,(R Z5757 u96 96),Z1411,Z1411⟩,⟨(R u107 Z2232 107),(R (R Z6938 u70 70) u82 82),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3052,(R (R Z7629 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z750,(R (R Z5248 u79 79) u96 96),Z750,Z750⟩,⟨Z1576,(R Z5863 u112 112),Z1576,Z1576⟩,⟨(R u49 Z2491 49),(R Z7078 u82 82),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3434,(R (R Z7775 u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z1067,(R Z5398 u112 112),Z1067,Z1067⟩,⟨Z1843,Z6464,Z1843,Z1843⟩,⟨Z2664,(R (R Z7264 u64 64) u128 128),Z2664,Z2664⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4524,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1301 u90 90),(R (R Z5667 u96 96) u112 112),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2055,Z6823,Z2055,Z2055⟩,⟨(R Z2865 u64 64),Z7506,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z406,(R (R Z4997 u76 76) u112 112),Z406,Z406⟩,⟨Z1430,(R (R (R (R Z5781 u62 62) u96 96) u112 112) u126 126),Z1430,Z1430⟩,⟨(R u43 Z2249 43),(R Z6965 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3121 45),Z7667,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z960,(R Z5278 u79 79),Z960,Z960⟩,⟨Z1592,(R Z6034 u70 70),Z1592,Z1592⟩,⟨(R u113 Z2517 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3501,Z7803,Z3501,Z3501⟩⟩,⟨⟨Z1101,(R (R (R Z5471 u62 62) u96 96) u126 126),Z1101,Z1101⟩,⟨Z1875,(R (R Z6568 u64 64) u128 128),Z1875,Z1875⟩,⟨(R u49 Z2682 49),(R (R (R Z7410 u64 64) u82 82) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3831⟩⟩,⟨⟨⟨Z149,(R Z4602 u112 112),Z149,Z149⟩,⟨(R u26 Z1319 26),(R (R (R Z5700 u62 62) u112 112) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2096 u112 112),Z6851,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2891 u128 128),(R (R Z7551 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z5031 u76 76) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1488,(R (R Z5805 u62 62) u126 126),Z1488,Z1488⟩,⟨(R u109 Z2315 109),(R Z6996 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3258 u128 128),Z7689,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z995,(R (R (R Z5308 u62 62) u79 79) u126 126),Z995,Z995⟩,⟨(R (R Z1651 u16 16) u64 64),Z6204,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3589,(R (R Z7839 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z1125,(R (R Z5527 u87 87) u112 112),Z1125,Z1125⟩,⟨(R u109 Z1918 109),(R (R Z6688 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2763,(R Z7428 u82 82),Z2763,Z2763⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4702 u62 62) u112 112) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1388,Z5734,Z1388,Z1388⟩,⟨Z2203,(R (R Z6886 u70 70) u82 82),Z2203,Z2203⟩,⟨(R (R Z2998 u90 90) u126 126),Z7592,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5200 u79 79),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1514,(R (R Z5835 u62 62) u126 126),Z1514,Z1514⟩,⟨(R u45 Z2334 45),(R (R (R Z7021 u64 64) u70 70) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,(R (R Z7740 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z1021,(R (R Z5361 u62 62) u126 126),Z1021,Z1021⟩,⟨Z1775,(R (R (R Z6346 u64 64) u82 82) u128 128),Z1775,Z1775⟩,⟨Z2626,Z7227,Z2626,Z2626⟩,Z3675⟩,⟨⟨Z1156,(R Z5551 u87 87),Z1156,Z1156⟩,⟨Z1981,Z6745,Z1981,Z1981⟩,⟨Z2797,(R Z7449 u82 82),Z2797,Z2797⟩,(R (R Z4200 u79 79) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4240 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1161,(R (R Z5561 u87 87) u112 112),Z1161,Z1161⟩,⟨(R Z1992 u70 70),(R (R Z6763 u64 64) u128 128),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2810,(R Z7456 u82 82),Z2810,Z2810⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4720,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1393,(R Z5744 u112 112),Z1393,Z1393⟩,⟨(R u43 Z2214 43),(R Z6904 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3016 43),Z7601,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z5207 u79 79),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1519,(R Z5844 u112 112),Z1519,Z1519⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7027 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3373,(R (R Z7753 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z1032,Z5372,Z1032,Z1032⟩,⟨Z1782,Z6384,Z1782,Z1782⟩,⟨Z2647,Z7240,Z2647,Z2647⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4403 u87 87) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u72 Z1239 72),(R Z5583 u87 87),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2038,Z6802,Z2038,Z2038⟩,⟨Z2843,(R Z7479 u82 82),Z2843,Z2843⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4954 u76 76),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u26 Z1416 26),(R Z5764 u96 96),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2237 107),(R (R Z6943 u70 70) u82 82),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3087,Z7643,Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5264 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1581,(R (R (R Z5868 u62 62) u112 112) u126 126),Z1581,Z1581⟩,⟨(R u113 Z2506 113),Z7111,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,Z7783,Z3463,Z3463⟩⟩,⟨⟨(R Z1089 u87 87),(R Z5408 u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1856,Z6478,Z1856,Z1856⟩,⟨Z2670,(R (R Z7289 u64 64) u128 128),Z2670,Z2670⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4560 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1308 26),Z5672,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2066,Z6829,Z2066,Z2066⟩,⟨Z2872,Z7518,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z446 65),(R Z5004 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R Z5787 u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,⟨(R u107 Z2276 107),(R Z6973 u70 70),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3151 109),Z7674,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z5287 u79 79) u112 112),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u96 96),(R Z6056 u70 70),(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,⟨(R u49 Z2523 49),(R (R Z7157 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3543,(R (R Z7817 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨Z1106,Z5484,Z1106,Z1106⟩,⟨Z1880,(R (R Z6598 u64 64) u128 128),Z1880,Z1880⟩,⟨(R u113 Z2713 113),(R Z7415 u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3861⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4636,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u26 Z1324 26),(R Z5713 u96 96),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6862 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2934 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R (R Z5045 u62 62) u76 76) u126 126),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1497,(R (R Z5814 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u109 Z2321 109),(R Z7002 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,Z7703,Z3317,Z3317⟩⟩,⟨⟨Z1000,(R Z5328 u87 87),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6302 u82 82),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7193 u82 82),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3615,(R (R Z7848 u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨(R (R Z1144 u70 70) u82 82),(R Z5535 u87 87),(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨Z1939,(R (R Z6712 u64 64) u128 128),Z1939,Z1939⟩,⟨Z2776,(R Z7434 u82 82),Z2776,Z2776⟩,(R (R Z4068 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4252 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1172,(R Z5566 u87 87),Z1172,Z1172⟩,⟨Z1996,(R Z6784 u82 82),Z1996,Z1996⟩,⟨Z2819,(R Z7464 u82 82),Z2819,Z2819⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4925 u76 76) u79 79),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1398,Z5749,Z1398,Z1398⟩,⟨(R u43 Z2224 43),(R (R (R Z6916 u64 64) u70 70) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3033 107),Z7612,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z5224 u79 79) u87 87),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u26 Z1530 26),(R (R Z5850 u62 62) u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7035 u64 64) u70 70) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3382,Z7760,Z3382,Z3382⟩⟩,⟨⟨(R Z1037 u82 82),(R Z5379 u96 96),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u107 Z1818 107),Z6404,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2653,Z7248,Z2653,Z2653⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4416 u62 62) u87 87) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1249 u87 87) u96 96),Z5654,(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨Z2047,Z6812,Z2047,Z2047⟩,⟨Z2850,(R Z7484 u82 82),Z2850,Z2850⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R (R (R Z4977 u62 62) u76 76) u87 87) u126 126),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1423,(R Z5770 u96 96),Z1423,Z1423⟩,⟨(R u107 Z2241 107),(R Z6955 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3098,(R (R Z7651 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u26 Z901 26),(R (R Z5269 u79 79) u96 96),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1585,Z5982,Z1585,Z1585⟩,⟨(R u113 Z2510 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,Z7791,Z3488,Z3488⟩⟩,⟨⟨(R Z1094 u87 87),Z5414,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1862,Z6504,Z1862,Z1862⟩,⟨Z2674,(R Z7399 u82 82),Z2674,Z2674⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4582 u62 62) u96 96) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1312 26),(R (R Z5685 u62 62) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2081,Z6840,Z2081,Z2081⟩,⟨Z2879,Z7527,Z2879,Z2879⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z5014 u76 76) u96 96),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),Z5793,(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,⟨(R u45 Z2300 45),(R Z6979 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3234 u64 64),Z7680,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5296 u62 62) u79 79) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1627,(R Z6094 u70 70),Z1627,Z1627⟩,⟨(R u49 Z2529 49),Z7161,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3550,Z7827,Z3550,Z3550⟩⟩,⟨⟨Z1110,(R (R Z5497 u62 62) u126 126),Z1110,Z1110⟩,⟨Z1885,(R (R Z6626 u64 64) u128 128),Z1885,Z1885⟩,⟨(R u113 Z2720 113),(R Z7419 u82 82),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4668 u62 62) u126 126),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u26 Z1329 26),(R Z5720 u112 112),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2177,(R (R Z6873 u64 64) u128 128),Z2177,Z2177⟩,⟨(R u26 Z2962 26),(R (R Z7566 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5054 u62 62) u76 76) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1501,Z5820,Z1501,Z1501⟩,⟨(R u109 Z2325 109),(R Z7006 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,(R (R Z7726 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z1004,(R (R Z5335 u87 87) u112 112),Z1004,Z1004⟩,⟨Z1754,(R Z6314 u82 82),Z1754,Z1754⟩,⟨(R u113 Z2604 113),(R Z7198 u82 82),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3620⟩,⟨⟨Z1149,(R Z5541 u87 87),Z1149,Z1149⟩,⟨Z1959,(R Z6724 u70 70),Z1959,Z1959⟩,⟨Z2783,(R Z7440 u82 82),Z2783,Z2783⟩,(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4361 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1208,(R Z5573 u87 87),Z1208,Z1208⟩,⟨Z2015,(R Z6789 u82 82),Z2015,Z2015⟩,⟨Z2834,(R Z7469 u82 82),Z2834,Z2834⟩⟩,⟨⟨Z317,(R (R (R Z4932 u76 76) u79 79) u112 112),Z317,Z317⟩,⟨Z1408,(R Z5754 u96 96),Z1408,Z1408⟩,⟨(R u107 Z2228 107),(R (R Z6935 u70 70) u82 82),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3042 107),Z7619,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R (R Z5233 u62 62) u79 79) u87 87) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1573,Z5859,Z1573,Z1573⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7069 u82 82),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3390,(R (R Z7768 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨Z1042,(R Z5392 u112 112),Z1042,Z1042⟩,⟨(R u107 Z1830 107),Z6456,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2661,Z7255,Z2661,Z2661⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4508 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1292,Z5662,Z1292,Z1292⟩,⟨Z2051,Z6819,Z2051,Z2051⟩,⟨Z2859,(R (R Z7500 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z398 72),(R Z4993 u76 76),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u26 Z1427 26),(R (R (R Z5777 u62 62) u96 96) u126 126),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2246 43),(R Z6961 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3102,Z7656,Z3102,Z3102⟩⟩,⟨⟨Z957,(R (R (R (R Z5275 u62 62) u79 79) u96 96) u126 126),Z957,Z957⟩,⟨Z1589,Z6012,Z1589,Z1589⟩,⟨(R u113 Z2514 113),Z7138,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3496,Z7797,Z3496,Z3496⟩⟩,⟨⟨Z1098,(R Z5449 u112 112),Z1098,Z1098⟩,⟨Z1869,Z6554,Z1869,Z1869⟩,⟨Z2678,(R Z7406 u82 82),Z2678,Z2678⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4592,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1316 26),Z5694,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u72 Z2088 72),(R (R Z6847 u64 64) u128 128),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R Z2888 u128 128),(R (R Z7538 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u78 Z492 78),(R Z5021 u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1471,Z5798,Z1471,Z1471⟩,⟨(R u45 Z2311 45),(R (R (R Z6991 u64 64) u70 70) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3248,(R (R Z7686 u64 64) u128 128),Z3248,Z3248⟩⟩,⟨⟨Z992,(R (R Z5304 u79 79) u112 112),Z992,Z992⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z6166 u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),Z7168,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3574,Z7833,Z3574,Z3574⟩⟩,⟨⟨Z1114,(R Z5521 u87 87),Z1114,Z1114⟩,⟨Z1889,(R (R Z6669 u64 64) u128 128),Z1889,Z1889⟩,⟨Z2750,(R Z7424 u82 82),Z2750,Z2750⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4696 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1383,(R Z5727 u112 112),Z1383,Z1383⟩,⟨Z2197,(R (R Z6880 u64 64) u128 128),Z2197,Z2197⟩,⟨(R (R Z2994 u90 90) u126 126),Z7576,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u45 Z633 45),(R Z5196 u79 79),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1509,(R (R (R Z5830 u62 62) u112 112) u126 126),Z1509,Z1509⟩,⟨Z2329,(R (R (R Z7015 u64 64) u70 70) u128 128),Z2329,Z2329⟩,⟨Z3328,Z7733,Z3328,Z3328⟩⟩,⟨⟨Z1008,(R Z5353 u96 96),Z1008,Z1008⟩,⟨Z1770,(R Z6334 u82 82),Z1770,Z1770⟩,⟨(R u113 Z2614 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3654⟩,⟨⟨Z1153,(R (R Z5547 u87 87) u96 96),Z1153,Z1153⟩,⟨Z1965,(R Z6733 u82 82),Z1965,Z1965⟩,⟨Z2787,(R Z7445 u82 82),Z2787,Z2787⟩,(R (R (R Z4116 u62 62) u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4384 u87 87) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1222 u8 8),(R (R Z5578 u87 87) u112 112),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2021,Z6795,Z2021,Z2021⟩,⟨(R Z2838 u87 87),(R Z7474 u82 82),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4942 u76 76) u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1412,(R (R (R Z5759 u62 62) u96 96) u126 126),Z1412,Z1412⟩,⟨(R u107 Z2233 107),(R (R Z6939 u70 70) u82 82),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3075 u64 64),(R (R Z7631 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5253 u79 79) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1577,(R (R (R Z5864 u62 62) u112 112) u126 126),Z1577,Z1577⟩,⟨(R u49 Z2495 49),(R Z7079 u82 82),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3437,Z7776,Z3437,Z3437⟩⟩,⟨⟨Z1068,Z5399,Z1068,Z1068⟩,⟨Z1847,Z6466,Z1847,Z1847⟩,⟨Z2665,(R (R Z7271 u64 64) u128 128),Z2665,Z2665⟩,Z3767⟩⟩,⟨⟨⟨Z88,Z4540,Z88,Z88⟩,⟨(R Z1302 u90 90),(R Z5668 u96 96),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2057,Z6824,Z2057,Z2057⟩,⟨(R Z2866 u64 64),Z7507,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4998 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1431,(R (R Z5782 u96 96) u112 112),Z1431,Z1431⟩,⟨(R u43 Z2251 43),(R Z6967 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3143 109),Z7668,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z970,(R (R Z5280 u79 79) u112 112),Z970,Z970⟩,⟨Z1611,(R (R Z6042 u70 70) u82 82),Z1611,Z1611⟩,⟨(R u113 Z2518 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3517,(R (R Z7807 u64 64) u128 128),Z3517,Z3517⟩⟩,⟨⟨Z1102,Z5473,Z1102,Z1102⟩,⟨Z1876,Z6574,Z1876,Z1876⟩,⟨(R u49 Z2688 49),(R Z7411 u82 82),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3854⟩⟩,⟨⟨⟨Z156,(R Z4604 u112 112),Z156,Z156⟩,⟨(R u26 Z1320 26),(R (R Z5703 u62 62) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6855 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2892 u128 128),Z7552,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5034 u62 62) u76 76) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1489,(R Z5808 u112 112),Z1489,Z1489⟩,⟨(R u109 Z2316 109),(R Z6997 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3260 u128 128),Z7691,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z996,(R Z5309 u79 79),Z996,Z996⟩,⟨Z1678,(R (R Z6230 u64 64) u128 128),Z1678,Z1678⟩,⟨(R u113 Z2554 113),(R Z7189 u82 82),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3591,(R (R Z7841 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z1130,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1130,Z1130⟩,⟨(R u109 Z1924 109),(R (R Z6700 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2764,(R Z7429 u82 82),Z2764,Z2764⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z4703 u62 62) u112 112) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1389,(R Z5738 u112 112),Z1389,Z1389⟩,⟨Z2204,(R Z6887 u70 70),Z2204,Z2204⟩,⟨Z2999,Z7593,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5202 u79 79),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1515,Z5839,Z1515,Z1515⟩,⟨(R u109 Z2360 109),(R Z7022 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3352,Z7746,Z3352,Z3352⟩⟩,⟨⟨Z1022,Z5362,Z1022,Z1022⟩,⟨Z1778,(R (R (R Z6348 u64 64) u82 82) u128 128),Z1778,Z1778⟩,⟨Z2628,Z7232,Z2628,Z2628⟩,Z3680⟩,⟨⟨Z1157,(R (R Z5554 u87 87) u112 112),Z1157,Z1157⟩,⟨Z1983,Z6746,Z1983,Z1983⟩,⟨Z2801,(R Z7451 u82 82),Z2801,Z2801⟩,(R Z4212 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4244 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1163,(R Z5562 u87 87),Z1163,Z1163⟩,⟨(R Z1993 u70 70),(R Z6779 u82 82),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2815,(R Z7457 u82 82),Z2815,Z2815⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4724 u62 62) u126 126),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1394,(R (R (R Z5745 u62 62) u112 112) u126 126),Z1394,Z1394⟩,⟨(R u43 Z2221 43),(R Z6905 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3018 43),(R (R Z7604 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z5217 u79 79) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u26 Z1520 26),(R (R (R Z5845 u62 62) u112 112) u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7030 u64 64) u70 70) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3375,Z7754,Z3375,Z3375⟩⟩,⟨⟨Z1033,(R Z5375 u96 96),Z1033,Z1033⟩,⟨Z1784,Z6386,Z1784,Z1784⟩,⟨Z2648,Z7242,Z2648,Z2648⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4408 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1240,(R (R (R Z5584 u62 62) u87 87) u126 126),Z1240,Z1240⟩,⟨Z2043,Z6803,Z2043,Z2043⟩,⟨Z2844,(R Z7480 u82 82),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z4961 u76 76) u112 112),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u26 Z1417 26),(R Z5765 u96 96),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2238 107),(R (R Z6944 u70 70) u82 82),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3092,Z7646,Z3092,Z3092⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5266 u62 62) u79 79) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1582,(R (R Z5869 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u113 Z2507 113),Z7112,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,(R (R Z7786 u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨(R Z1090 u87 87),(R Z5409 u112 112),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1858,Z6480,Z1858,Z1858⟩,⟨Z2671,(R (R Z7291 u64 64) u128 128),Z2671,Z2671⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4572 u96 96) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1309 26),Z5676,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2076,Z6834,Z2076,Z2076⟩,⟨Z2873,(R (R Z7521 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z449 65),(R Z5006 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1461 u90 90) u96 96),(R (R (R Z5788 u62 62) u96 96) u126 126),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6975 u70 70),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R Z3153 u126 126),Z7675,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z984 u87 87),(R (R (R Z5290 u62 62) u79 79) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u96 96),(R Z6058 u70 70),(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,⟨(R u49 Z2525 49),Z7158,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3545,Z7821,Z3545,Z3545⟩⟩,⟨⟨Z1107,(R (R Z5486 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1882,(R (R Z6600 u64 64) u128 128),Z1882,Z1882⟩,⟨(R u113 Z2714 113),(R Z7416 u82 82),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4640,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u26 Z1325 26),(R (R (R Z5715 u62 62) u96 96) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2155,Z6865,Z2155,Z2155⟩,⟨(R u113 Z2937 113),Z7562,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z579,(R (R Z5048 u76 76) u112 112),Z579,Z579⟩,⟨Z1498,(R (R Z5816 u62 62) u126 126),Z1498,Z1498⟩,⟨(R u109 Z2322 109),(R Z7003 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R (R Z7704 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z1001,(R Z5329 u87 87),Z1001,Z1001⟩,⟨Z1731,(R Z6304 u82 82),Z1731,Z1731⟩,⟨(R u49 Z2588 49),(R Z7194 u82 82),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3616,Z7849,Z3616,Z3616⟩⟩,⟨⟨(R Z1145 u70 70),(R (R Z5537 u87 87) u112 112),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1943,(R (R Z6716 u70 70) u82 82),Z1943,Z1943⟩,⟨Z2779,(R Z7435 u82 82),Z2779,Z2779⟩,(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4280,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1201,(R (R Z5567 u87 87) u112 112),Z1201,Z1201⟩,⟨Z2003,(R Z6786 u82 82),Z2003,Z2003⟩,⟨Z2821,(R Z7466 u82 82),Z2821,Z2821⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4928 u76 76) u79 79),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1399,(R (R Z5750 u62 62) u126 126),Z1399,Z1399⟩,⟨(R u43 Z2225 43),(R (R Z6932 u70 70) u82 82),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3035 107),Z7613,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u78 Z716 78),(R (R (R Z5225 u79 79) u87 87) u96 96),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u78 Z1553 78),(R (R Z5852 u62 62) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R Z2456 u64 64),(R (R (R Z7036 u64 64) u70 70) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3384,(R (R Z7762 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R Z1038 u82 82),(R (R (R Z5380 u62 62) u96 96) u126 126),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u107 Z1819 107),Z6420,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2654,Z7249,Z2654,Z2654⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4420 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1254,Z5657,Z1254,Z1254⟩,⟨Z2048,Z6813,Z2048,Z2048⟩,⟨Z2852,(R (R (R Z7485 u64 64) u82 82) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z389 72),(R (R Z4978 u76 76) u87 87),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u26 Z1424 26),(R (R (R Z5772 u62 62) u96 96) u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2242,(R (R (R Z6958 u64 64) u70 70) u128 128),Z2242,Z2242⟩,⟨(R Z3099 u128 128),Z7653,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z906,(R (R Z5270 u79 79) u96 96),Z906,Z906⟩,⟨Z1586,Z5984,Z1586,Z1586⟩,⟨(R u113 Z2511 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,(R (R Z7793 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z1095,(R (R Z5417 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1863,(R (R Z6530 u64 64) u128 128),Z1863,Z1863⟩,⟨Z2675,(R Z7401 u82 82),Z2675,Z2675⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4584 u62 62) u96 96) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1313 26),Z5689,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u72 Z2082 72),Z6842,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2882,Z7529,Z2882,Z2882⟩⟩,⟨⟨(R u26 Z469 26),(R (R (R Z5016 u76 76) u96 96) u112 112),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1466,(R (R Z5794 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u45 Z2301 45),(R Z6980 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3235 u64 64),(R (R Z7681 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z989,(R (R Z5298 u79 79) u112 112),Z989,Z989⟩,⟨Z1636,(R (R (R Z6098 u64 64) u70 70) u128 128),Z1636,Z1636⟩,⟨(R u49 Z2530 49),(R (R Z7162 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3559,(R (R Z7829 u64 64) u128 128),Z3559,Z3559⟩⟩,⟨⟨Z1111,(R (R (R Z5501 u62 62) u112 112) u126 126),Z1111,Z1111⟩,⟨Z1886,(R (R Z6628 u64 64) u128 128),Z1886,Z1886⟩,⟨(R u113 Z2725 113),(R Z7421 u82 82),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4680,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1360,Z5721,Z1360,Z1360⟩,⟨Z2178,Z6874,Z2178,Z2178⟩,⟨Z2975,Z7567,Z2975,Z2975⟩⟩,⟨⟨(R Z591 u16 16),(R Z5055 u76 76),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1503,(R (R Z5821 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u109 Z2326 109),(R (R (R Z7008 u64 64) u70 70) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3324,(R (R Z7729 u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨Z1005,(R Z5336 u87 87),Z1005,Z1005⟩,⟨Z1756,(R Z6316 u82 82),Z1756,Z1756⟩,⟨(R u113 Z2605 113),(R Z7200 u82 82),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3633⟩,⟨⟨Z1150,(R (R Z5542 u87 87) u96 96),Z1150,Z1150⟩,⟨Z1962,(R Z6725 u70 70),Z1962,Z1962⟩,⟨(R Z2784 u126 126),(R Z7442 u82 82),(R Z2784 u126 126),(R Z2784 u126 126)⟩,(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4362 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1210,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1210,Z1210⟩,⟨Z2017,(R Z6790 u82 82),Z2017,Z2017⟩,⟨(R Z2835 u87 87),(R Z7470 u82 82),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z318,(R (R (R (R Z4935 u62 62) u76 76) u79 79) u126 126),Z318,Z318⟩,⟨Z1409,(R Z5755 u96 96),Z1409,Z1409⟩,⟨(R u107 Z2229 107),(R (R Z6936 u70 70) u82 82),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3044 107),(R (R Z7622 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5234 u79 79) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1574,(R (R Z5860 u62 62) u126 126),Z1574,Z1574⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7072 u82 82),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3432,Z7772,Z3432,Z3432⟩⟩,⟨⟨Z1044,Z5394,Z1044,Z1044⟩,⟨Z1833,Z6458,Z1833,Z1833⟩,⟨Z2662,(R (R Z7256 u64 64) u128 128),Z2662,Z2662⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4516 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1293,(R Z5663 u96 96),Z1293,Z1293⟩,⟨Z2052,Z6820,Z2052,Z2052⟩,⟨(R Z2861 u64 64),Z7502,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R Z4994 u76 76),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u26 Z1428 26),(R (R Z5779 u96 96) u112 112),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2247 43),(R Z6962 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3103 u128 128),(R (R Z7659 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z958,(R (R Z5276 u79 79) u96 96),Z958,Z958⟩,⟨Z1590,(R (R Z6026 u64 64) u128 128),Z1590,Z1590⟩,⟨(R u113 Z2515 113),Z7139,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3498,Z7798,Z3498,Z3498⟩⟩,⟨⟨Z1099,(R (R Z5452 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1870,Z6556,Z1870,Z1870⟩,⟨Z2679,(R Z7407 u82 82),Z2679,Z2679⟩,Z3829⟩⟩,⟨⟨⟨Z139,Z4596,Z139,Z139⟩,⟨(R u26 Z1317 26),(R (R Z5696 u62 62) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u72 Z2091 72),Z6849,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2889,(R (R Z7545 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z5024 u76 76) u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1477,(R (R Z5800 u62 62) u126 126),Z1477,Z1477⟩,⟨(R u109 Z2313 109),(R Z6992 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3252,(R (R Z7687 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z993,(R (R (R (R Z5305 u62 62) u79 79) u112 112) u126 126),Z993,Z993⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6168 u64 64) u128 128),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3575,(R (R Z7836 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z1115,(R (R Z5522 u87 87) u96 96),Z1115,Z1115⟩,⟨Z1890,(R (R Z6672 u64 64) u128 128),Z1890,Z1890⟩,⟨(R Z2756 u62 62),(R Z7425 u82 82),(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4700 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1385,(R (R Z5730 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2201,(R (R Z6882 u64 64) u128 128),Z2201,Z2201⟩,⟨(R (R Z2995 u90 90) u126 126),(R (R Z7577 u64 64) u128 128),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u45 Z634 45),(R Z5197 u79 79),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1510,(R Z5831 u112 112),Z1510,Z1510⟩,⟨(R u45 Z2330 45),(R Z7018 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3337,Z7737,Z3337,Z3337⟩⟩,⟨⟨Z1009,(R Z5358 u112 112),Z1009,Z1009⟩,⟨Z1772,(R Z6336 u82 82),Z1772,Z1772⟩,⟨(R u113 Z2616 113),Z7215,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3656⟩,⟨⟨Z1154,(R (R (R (R Z5549 u62 62) u87 87) u96 96) u126 126),Z1154,Z1154⟩,⟨Z1972,Z6736,Z1972,Z1972⟩,⟨Z2795,(R Z7447 u82 82),Z2795,Z2795⟩,(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4388 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1223,(R (R (R (R Z5579 u62 62) u87 87) u112 112) u126 126),Z1223,Z1223⟩,⟨Z2022,Z6797,Z2022,Z2022⟩,⟨(R Z2839 u87 87),(R Z7475 u82 82),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u72 Z330 72),(R (R Z4947 u76 76) u112 112),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1413,(R Z5760 u96 96),Z1413,Z1413⟩,⟨(R u107 Z2234 107),(R (R Z6940 u70 70) u82 82),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3077 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5257 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1578,(R Z5865 u112 112),Z1578,Z1578⟩,⟨(R u49 Z2497 49),(R (R (R Z7081 u64 64) u82 82) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3439,Z7777,Z3439,Z3439⟩⟩,⟨⟨Z1076,(R (R Z5401 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1849,Z6468,Z1849,Z1849⟩,⟨Z2667,(R (R Z7282 u64 64) u128 128),Z2667,Z2667⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4544,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1304 u90 90),(R Z5669 u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2060,Z6825,Z2060,Z2060⟩,⟨Z2867,Z7510,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z423 1),(R Z4999 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1432,(R (R (R Z5784 u62 62) u96 96) u126 126),Z1432,Z1432⟩,⟨(R u43 Z2252 43),(R Z6969 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3145 109),Z7669,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z971,(R Z5281 u79 79),Z971,Z971⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R Z6044 u70 70) u82 82),(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2519 113),Z7154,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3519,(R (R Z7811 u64 64) u128 128),Z3519,Z3519⟩⟩,⟨⟨Z1103,Z5477,Z1103,Z1103⟩,⟨Z1877,Z6582,Z1877,Z1877⟩,⟨(R u49 Z2694 49),(R Z7412 u82 82),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3858⟩⟩,⟨⟨⟨Z161,(R (R Z4616 u62 62) u126 126),Z161,Z161⟩,⟨(R u26 Z1321 26),Z5704,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6856,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z5037 u76 76) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1490,(R (R (R Z5809 u62 62) u112 112) u126 126),Z1490,Z1490⟩,⟨(R u109 Z2317 109),(R Z6999 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3261 u128 128),Z7693,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z997,(R (R (R Z5310 u62 62) u79 79) u126 126),Z997,Z997⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6232 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7190 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3595,(R (R Z7842 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨Z1136,(R Z5531 u87 87),Z1136,Z1136⟩,⟨(R u109 Z1925 109),(R (R Z6706 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2770,(R Z7430 u82 82),Z2770,Z2770⟩,Z3910⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z4704 u62 62) u112 112) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1390,Z5739,Z1390,Z1390⟩,⟨Z2206,(R Z6889 u70 70),Z2206,Z2206⟩,⟨(R u43 Z3005 43),(R (R Z7596 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z5203 u79 79) u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1516,(R (R Z5841 u62 62) u126 126),Z1516,Z1516⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7023 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3353,(R (R Z7747 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z1023,(R Z5363 u96 96),Z1023,Z1023⟩,⟨Z1779,Z6354,Z1779,Z1779⟩,⟨Z2640,Z7236,Z2640,Z2640⟩,Z3684⟩,⟨⟨Z1158,(R Z5555 u87 87),Z1158,Z1158⟩,⟨Z1986,(R (R Z6747 u64 64) u128 128),Z1986,Z1986⟩,⟨Z2802,(R (R (R Z7452 u64 64) u82 82) u128 128),Z2802,Z2802⟩,(R (R Z4216 u79 79) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26048 ok26048)
