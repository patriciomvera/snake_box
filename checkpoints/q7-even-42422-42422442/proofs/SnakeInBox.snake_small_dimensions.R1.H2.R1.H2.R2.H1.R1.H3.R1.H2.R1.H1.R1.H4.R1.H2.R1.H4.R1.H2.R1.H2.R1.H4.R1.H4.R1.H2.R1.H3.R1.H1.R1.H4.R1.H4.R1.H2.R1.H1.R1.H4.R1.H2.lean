import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s24472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144037463741677664) (lf 57349) (lf 57349)) (node (lf 12282388627) (lf 950363986388828202) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038938879508502) (lf 1062942981286101034) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13724918087124272316500)) (node (node (lf 13758472325) (lf 1144024264971190312) (lf 13758472325) (lf 13758472325)) (node (lf 12953575611) (lf 792721504474628104) (lf 12953575611) (lf 12953575611)) (node (lf 15101305037) (lf 8707718976887310499876) (lf 15101305037) (lf 15101305037)) (lf 9445881521099197104318)) (node (node (lf 1269899) (lf 1008918479602712652) (lf 1269899) (lf 1269899)) (node (lf 57729259970569) (lf 792721504743063564) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 7231952435987167510576) (lf 15369543845) (lf 15369543845)) (lf 3293509)) (node (node (lf 57728185999399) (lf 950356287794053132) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858300559) (lf 882793497424855054) (lf 114912858300559) (lf 114912858300559)) (lf 69826572574799) (lf 900827138461597726))) (node (node (node (lf 1597587) (lf 1008908581716361246) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 950367285326413872) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 1062953976402378814) (lf 6510288981) (lf 6510288981)) (lf 16712130743)) (node (node (lf 5436219407) (lf 1008908583326974006) (lf 5436219407) (lf 5436219407)) (node (lf 9371810785588751548574) (lf 6789149491433807593480) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1585320401457348696) (lf 7231916401692590342182) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1157564758318907584)) (node (node (lf 34636696870927) (lf 1117024661869101168) (lf 34636696870927) (lf 34636696870927)) (node (lf 8560262138234951729288) (lf 1153011673955860492) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642281) (lf 1153049059767681072) (lf 66528037642281) (lf 66528037642281)) (lf 3424599)) (node (node (lf 1053944578863022218) (lf 1071979316391034894) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510223439) (lf 8707800029585975410702) (lf 6510223439) (lf 6510223439)) (lf 9372026984762366017742) (lf 1080963977066709046))) (node (node (node (lf 882795696314450053) (lf 8265069173412979130398) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 9076653868811560468630) (lf 140752455139384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 140753864228980) (lf 761931) (lf 761931)) (lf 141303956283577)) (node (node (lf 1243039678052057092) (lf 8855446061760190873654) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 565315) (lf 8781442887394336833544) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1153055656166457382) (lf 1990885) (lf 1990885)) (lf 3277077)) (node (node (lf 15101075617) (lf 8855446073854818779212) (lf 15101075617) (lf 15101075617)) (node (lf 59928551661581) (lf 7231916387398939181068) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461640) (lf 9003083065844430651448) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3244399)) (node (node (lf 16040468651) (lf 127558315409512) (lf 16040468651) (lf 16040468651)) (node (lf 132506252353743) (lf 140748897206292) (lf 132506252353743) (lf 132506252353743)) (lf 141303419363565) (lf 109964049014856))) (node (node (node (lf 13490004103) (lf 109963645616168) (lf 13490004103) (lf 13490004103)) (node (lf 105015911276715) (lf 140753864646772) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826971) (lf 6789194542823244169252) (lf 1826971) (lf 1826971)) (lf 958573)) (node (node (lf 10805764233) (lf 1008922877246570580) (lf 10805764233) (lf 10805764233)) (node (lf 8412670170696942895236) (lf 1153055654153191432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1153025969620500522) (lf 7047258181) (lf 7047258181)) (lf 3326247)) (node (node (lf 10847144912192706764834) (lf 1004396184519131144) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 121509793800333) (lf 1153029266142167052) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 1153051260938453072) (lf 1941613) (lf 1941613)) (lf 3187075)) (node (node (lf 1071953479747289230) (lf 1071979317867429924) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1744981) (lf 855774099891798052) (lf 1744981) (lf 1744981)) (lf 141303419117745) (lf 136352529645688)))) (node (node (node (node (lf 1106053) (lf 1144050657881211000) (lf 1106053) (lf 1106053)) (node (lf 133603213631667) (lf 1004417077522071594) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023641) (lf 828759099197292592) (lf 2023641) (lf 2023641)) (lf 16712114389)) (node (node (lf 5301854223) (lf 1080977167783411752) (lf 5301854223) (lf 5301854223)) (node (lf 140200686117047) (lf 6125057697579801018376) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810637) (lf 8560226089090658467876) (lf 1810637) (lf 1810637)) (lf 141304358969569)) (node (node (lf 12550660251) (lf 954876383585796174) (lf 12550660251) (lf 12550660251)) (node (lf 99135754527527676485877768) (lf 1044923083876270092) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 8707718983484380266544) (lf 7047274535) (lf 7047274535)) (lf 3391821)) (node (node (lf 57727649128485) (lf 87970460360718) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092566125297806) (lf 1071944681774759950) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192090831) (lf 1080953531370700830))) (node (node (node (lf 1409359877) (lf 918839887703670814) (lf 1409359877) (lf 1409359877)) (node (lf 34638307680295) (lf 1044951123838697520) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120967257) (lf 1062957274937262148) (lf 8120967257) (lf 8120967257)) (lf 16577781943)) (node (node (lf 5436219401) (lf 927847088569040950) (lf 5436219401) (lf 5436219401)) (node (lf 141300197744817) (lf 1153012773199069192) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441489) (lf 1153018272770555942) (lf 141302345441489) (lf 141302345441489)) (lf 3187075)) (node (node (lf 10551960982613777367054) (lf 8265060189303468556360) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302231115) (lf 6494019602851450667020) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820840) (lf 1153052358302613552) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375457)) (node (node (lf 352269) (lf 129756532932628) (lf 352269) (lf 352269)) (node (lf 62128917192781) (lf 1153052356020912142) (lf 62128917192781) (lf 62128917192781)) (lf 62129856946225) (lf 12886425635))) (node (node (node (lf 2617368583) (lf 8855446048566051340318) (lf 2617368583) (lf 2617368583)) (node (lf 1405189058262908968) (lf 140751649882174) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 679963) (lf 7674593222366639472676) (lf 679963) (lf 679963)) (lf 9187586568371679461560)) (node (node (lf 2080563219) (lf 112163072458828) (lf 2080563219) (lf 2080563219)) (node (lf 1613893) (lf 8560117987306438590472) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 8560081977201117233194) (lf 1990887) (lf 1990887)) (lf 3440927)) (node (node (lf 417827) (lf 8855446074954330406990) (lf 417827) (lf 417827)) (node (lf 100344827939109294114947084) (lf 8781442889593360089100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 1153055657777070142) (lf 1925227) (lf 1925227)) (lf 3441009)) (node (node (lf 12819243151) (lf 1004393987374891044) (lf 12819243151) (lf 12819243151)) (node (lf 132506252353737) (lf 1062950674377408532) (lf 132506252353737) (lf 132506252353737)) (lf 141303419363537) (lf 112163273834572))) (node (node (node (lf 9597722763) (lf 112163071557672) (lf 9597722763) (lf 9597722763)) (node (lf 138001528610987) (lf 6272523563778688778248) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056395) (lf 8560081973902582349860) (lf 2056395) (lf 2056395)) (lf 14093884496544902398014)) (node (node (lf 14563942537) (lf 1144037463137697888) (lf 14563942537) (lf 14563942537)) (node (lf 13893181639) (lf 8707502790911056789516) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 1153029268155433002) (lf 7852564549) (lf 7852564549)) (lf 3195187)) (node (node (lf 15503646887) (lf 950373879711924232) (lf 15503646887) (lf 15503646887)) (node (lf 8117504253868195217548) (lf 8707908114877520871436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 925805) (lf 9003074085033454960744) (lf 925805) (lf 925805)) (lf 3359103)) (node (node (lf 1450033) (lf 1004396186532397094) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 1062939682751217700) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445818464107209818288) (lf 1008916280780783688)))) (node (node (node (node (lf 1597573) (lf 1116979577059868702) (lf 1597573) (lf 1597573)) (node (lf 16443138213) (lf 1062972119015325738) (lf 16443138213) (lf 16443138213)) (node (lf 1728663) (lf 1062946279820984368) (lf 1728663) (lf 1728663)) (lf 8121147507)) (node (node (lf 13892706439) (lf 1080987063388209192) (lf 13892706439) (lf 13892706439)) (node (lf 105015911309471) (lf 7674584199774221926408) (lf 105015911309471) (lf 105015911309471)) (node (lf 778271) (lf 1153049058962374692) (lf 778271) (lf 778271)) (lf 141304358772929)) (node (node (lf 14832377997) (lf 1144027567935701070) (lf 14832377997) (lf 14832377997)) (node (lf 128107132035269) (lf 6125057699778824273932) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1153029268558086192) (lf 15638257831) (lf 15638257831)) (lf 3408207)) (node (node (lf 31339370061833) (lf 950352989393338382) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535523156041) (lf 8560027918612425900046) (lf 44535523156041) (lf 44535523156041)) (lf 16175194343) (lf 12886237224))) (node (node (node (lf 4630683653) (lf 1080969474289303582) (lf 4630683653) (lf 4630683653)) (node (lf 105015777091751) (lf 1071979318672736304) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 1071971071261786192) (lf 16711885013) (lf 16711885013)) (lf 13872496543863466164312)) (node (node (lf 1225023082331226120) (lf 1116998272918945846) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 141300197695649) (lf 8560054936911655288840) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397716005191840) (lf 9002893904764476096550) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3293449)) (node (node (lf 8191210140627843072142) (lf 9371873840927309676616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15772278987) (lf 7231889365801174908940) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404873) (lf 8707718987882426777656) (lf 132506789404873) (lf 132506789404873)) (lf 3490145)) (node (node (lf 401421) (lf 116009886548010) (lf 401421) (lf 401421)) (node (lf 6510223433) (lf 17181179924) (lf 6510223433) (lf 6510223433)) (lf 62129722695761) (lf 109964250529864))) (node (node (node (lf 10134610055) (lf 105565330522152) (lf 10134610055) (lf 10134610055)) (node (lf 16711622839) (lf 140752455336016) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608356753915930) (lf 6494019616045590200356) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1040507)) (node (node (lf 1302679) (lf 131954281758832) (lf 1302679) (lf 1302679)) (node (lf 97926681115943859833552900) (lf 8707745983091911983112) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 1153018273038991402) (lf 1925315) (lf 1925315)) (lf 3178789)) (node (node (lf 1466531) (lf 8855446078252865290324) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 7674674273965792755724) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 1153051260133146692) (lf 15906726091) (lf 15906726091)) (lf 3391859)) (node (node (lf 11476983951) (lf 1004399484933111844) (lf 11476983951) (lf 11476983951)) (node (lf 1080987069898670280) (lf 1062963868517138452) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507057856721) (lf 116561320345684))) (node (node (node (lf 11476885643) (lf 131954281152552) (lf 11476885643) (lf 11476885643)) (node (lf 1126004372998078634) (lf 1152998479547695112) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810525) (lf 1153018272636338212) (lf 1810525) (lf 1810525)) (lf 141304358985967)) (node (node (lf 118757994446984) (lf 927851487286640712) (lf 118757994446984) (lf 118757994446984)) (node (lf 13893165191) (lf 792710503452540940) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 1153035865225297962) (lf 16443580645) (lf 16443580645)) (lf 3227961)) (node (node (lf 26940786663461) (lf 1071979315988381704) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898083468) (lf 1153051256375050252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057823949) (lf 1153052362329145452) (lf 132507057823949) (lf 132507057823949)) (lf 3473791)) (node (node (lf 7583703081) (lf 1044957720237375526) (lf 7583703081) (lf 7583703081)) (node (lf 1098997070630109380) (lf 828753601639153702) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 111830139851395719213236274) (lf 1080976073842098252)))) (node (node (node (node (lf 1597575) (lf 8855256897381701435422) (lf 1597575) (lf 1597575)) (node (lf 16376070322) (lf 140751649718314) (lf 16376070322) (lf 16376070322)) (node (lf 2023623) (lf 1044936279357980728) (lf 2023623) (lf 2023623)) (lf 8523800631)) (node (node (lf 3288457229) (lf 1144046255204073512) (lf 3288457229) (lf 3288457229)) (node (lf 12819292319) (lf 9002749773083725561864) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 1153052357497307172) (lf 1826975) (lf 1826975)) (lf 141303419248833)) (node (node (lf 120957017735308) (lf 1144030866470584404) (lf 120957017735308) (lf 120957017735308)) (node (lf 128107132035209) (lf 7010501415318493364236) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 1153035865627951152) (lf 15503777959) (lf 15503777959)) (lf 3375445)) (node (node (lf 1400875) (lf 1004407180038225934) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 7674638246268285353998) (lf 53331750412361) (lf 53331750412361)) (lf 17114718443) (lf 105565331415094))) (node (node (node (lf 13221568645) (lf 9150485867354883948574) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651925158) (lf 1062965522482430002) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843417) (lf 1071986464424575084) (lf 1843417) (lf 1843417)) (lf 141303956300021)) (node (node (lf 12013756563) (lf 8855355989767643299894) (lf 12013756563) (lf 12013756563)) (node (lf 1153027620231119008) (lf 7231916385199915925512) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942183) (lf 1153035864956862502) (lf 942183) (lf 942183)) (lf 3457297)) (node (node (lf 12953329823) (lf 8265096220299510841420) (lf 12953329823) (lf 12953329823)) (node (lf 59928551710789) (lf 8781415867995595816972) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899593) (lf 8707800052675719594040) (lf 136904835899593) (lf 136904835899593)) (lf 3309923)) (node (node (lf 892941) (lf 122607895838776) (lf 892941) (lf 892941)) (node (lf 123709085573325) (lf 936839987327189012) (lf 123709085573325) (lf 123709085573325)) (lf 13577312605488510795824) (lf 123158390063200))) (node (node (node (lf 7305658333200028598407) (lf 1080963973643681832) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1581241) (lf 1099008065611399276) (lf 1581241) (lf 1581241)) (node (lf 2056413) (lf 8560054952304818077732) (lf 2056413) (lf 2056413)) (lf 16846315707)) (node (node (lf 12282159251) (lf 954875283671515212) (lf 12282159251) (lf 12282159251)) (node (lf 125908377247941) (lf 9002947931467330224136) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 8707691958588081111082) (lf 1597603) (lf 1597603)) (lf 3326245)) (node (node (lf 15369281669) (lf 122606285029384) (lf 15369281669) (lf 15369281669)) (node (lf 130306960662733) (lf 7674701295563557027852) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943787) (lf 9003056057440805912656) (lf 16040943787) (lf 16040943787)) (lf 3408249)) (node (node (lf 16040419471) (lf 1004417077119418404) (lf 16040419471) (lf 16040419471)) (node (lf 1745107) (lf 747687708834709540) (lf 1745107) (lf 1745107)) (lf 132507057660081) (lf 123158390112352))) (node (node (node (lf 5167489035) (lf 927851479636181032) (lf 5167489035) (lf 5167489035)) (node (lf 9224227823600260169882) (lf 7674485120582419595272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820749) (lf 8560118002699601379364) (lf 6241820749) (lf 6241820749)) (lf 141304358887615)) (node (node (lf 118759605141640) (lf 1117002671636545608) (lf 118759605141640) (lf 118759605141640)) (node (lf 57729259987013) (lf 140746883760140) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1153051258388316202) (lf 15906676933) (lf 15906676933)) (lf 3547567)) (node (node (lf 31339370061863) (lf 950349690724188172) (lf 31339370061863) (lf 31339370061863)) (node (lf 100948774286038799349235726) (lf 747685508603494414) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 131957302051020) (lf 878301993499017246)) (node (node (lf 1378131176212152338) (lf 1004399485335765034) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 729111) (lf 1071947981517602854) (lf 729111) (lf 729111)) (lf 16846315699) (lf 1117009268907638868))))) (node (node (node (node (node (lf 90119) (lf 1117024662070427760) (lf 90119) (lf 90119)) (node (lf 12550824083) (lf 1004407181917274154) (lf 12550824083) (lf 12550824083)) (node (lf 1777875) (lf 1098971778305130538) (lf 1777875) (lf 1777875)) (lf 16712114419)) (node (node (lf 112159649513604) (lf 1008918473160097832) (lf 112159649513604) (lf 112159649513604)) (node (lf 106115691405471) (lf 936836692550746120) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843421) (lf 1153025969217847332) (lf 1843421) (lf 1843421)) (lf 9445881518900173848766)) (node (node (lf 1532059) (lf 1080976073640771660) (lf 1532059) (lf 1532059)) (node (lf 57729796874249) (lf 828750301762093068) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 7674674293757002055728) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342661)) (node (node (lf 57727112241161) (lf 1004399483322499084) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967751) (lf 936836692953399310) (lf 131405666967751) (lf 131405666967751)) (lf 13503584177088541573222) (lf 918841536971112478))) (node (node (node (lf 7158066364012550996100) (lf 1080966175754420254) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339772796967) (lf 1004410480854859824) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 1098982773421408318) (lf 5973385289) (lf 5973385289)) (lf 17114783987)) (node (node (lf 3288440841) (lf 1080966177365033014) (lf 3288440841) (lf 3288440841)) (node (lf 106115691389105) (lf 7674593206973476683784) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348688) (lf 7674638259462424887334) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9482770504547611443392)) (node (node (lf 10551960965571011592206) (lf 1144046259633373296) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8560262142083443769480) (lf 7674593209172499939340) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 8781713125362212110384) (lf 62129453998121) (lf 62129453998121)) (lf 3473751)) (node (node (lf 401451) (lf 140752454795278) (lf 401451) (lf 401451)) (node (lf 7583965263) (lf 8781587005880947834894) (lf 7583965263) (lf 7583965263)) (lf 1974385) (lf 1080971125167358006))) (node (node (node (lf 1105927) (lf 8265096195010743402526) (lf 1105927) (lf 1105927)) (node (lf 1515577) (lf 1004417078864248894) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 6272640672762163413028) (lf 1007709) (lf 1007709)) (lf 9445854497302812360920)) (node (node (lf 1243039678052057092) (lf 9371954895824997842998) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1614019) (lf 1153018270757289992) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 6567833617236861780010) (lf 1876163) (lf 1876163)) (lf 3293461)) (node (node (lf 303139) (lf 9371954907919625748556) (lf 303139) (lf 303139)) (node (lf 100344827939109294114947140) (lf 7674638245168773726220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129425608) (lf 1153029269497610302) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3285391)) (node (node (lf 12819243175) (lf 129757338665068) (lf 12819243175) (lf 12819243175)) (node (lf 123709085556937) (lf 1062946276330831892) (lf 123709085556937) (lf 123709085556937)) (lf 132507192107217) (lf 109964250579016))) (node (node (node (lf 13490004101) (lf 116560715481128) (lf 13490004101) (lf 13490004101)) (node (lf 105015911276699) (lf 140753864745076) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728715) (lf 7010555471708161441828) (lf 1728715) (lf 1728715)) (lf 1711434936395595868)) (node (node (lf 12416458903) (lf 1080980471284629588) (lf 12416458903) (lf 12416458903)) (node (lf 8412670172895966150788) (lf 6051171644292049518604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 7674728333653995716650) (lf 7047258149) (lf 7047258149)) (lf 3162411)) (node (node (lf 10847144904496058220550) (lf 1004399483054063624) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886822541) (lf 8560226075896518934540) (lf 130305886822541) (lf 130305886822541)) (node (lf 893035) (lf 9003083079038570184784) (lf 893035) (lf 893035)) (lf 3219847)) (node (node (lf 1071961176731369614) (lf 140751649669156) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 64327135043605) (lf 882795697656070180) (lf 64327135043605) (lf 64327135043605)) (lf 9445818464107210014928) (lf 139650862964862)))) (node (node (node (node (lf 1138821) (lf 105563719794718) (lf 1138821) (lf 1138821)) (node (lf 8929061901273685835922) (lf 1044951123436044330) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777815) (lf 882802294725836848) (lf 1777815) (lf 1777815)) (lf 16443547861)) (node (node (lf 10671480971) (lf 1117005965339246632) (lf 10671480971) (lf 10671480971)) (node (lf 12953575583) (lf 6272631650169745866760) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 8707800041680603316260) (lf 794719) (lf 794719)) (lf 141304358969537)) (node (node (lf 12550627475) (lf 1008919579114340430) (lf 12550627475) (lf 12550627475)) (node (lf 99135754527527676485861384) (lf 1062937482385784844) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 7674728336952530599984) (lf 7449927719) (lf 7449927719)) (lf 3457357)) (node (node (lf 31338833158153) (lf 122606285078542) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125265038) (lf 140748226936846) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16175194347) (lf 1080971123556745246))) (node (node (node (lf 2483101701) (lf 927847086958428190) (lf 2483101701) (lf 2483101701)) (node (lf 93696104730988573316399126) (lf 1044957720908464176) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120901705) (lf 140750643003460) (lf 8120901705) (lf 8120901705)) (lf 9372063017957968363702)) (node (node (lf 1225023080049508360) (lf 954868686333313078) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 141300197744801) (lf 6494019600652427411464) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345375905) (lf 8560118003799113007142) (lf 141302345375905) (lf 141302345375905)) (lf 3219847)) (node (node (lf 8191075032088930599054) (lf 8855355999663247949896) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893214411) (lf 6567806579146423091212) (lf 13893214411) (lf 13893214411)) (node (lf 108807456308923179341512744) (lf 1153055656837546032) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408225)) (node (node (lf 892971) (lf 17181597716) (lf 892971) (lf 892971)) (node (lf 6510223437) (lf 1153055654555844622) (lf 6510223437) (lf 6510223437)) (lf 62129856913489) (lf 12886425763))) (node (node (node (lf 9597689991) (lf 9371954882630858309662) (lf 9597689991) (lf 9597689991)) (node (lf 171531867463734) (lf 140752455188542) (lf 171531867463734) (lf 171531867463734)) (node (lf 1007691) (lf 8560036937906308562980) (lf 1007691) (lf 1007691)) (lf 9445854497302006923448)) (node (node (lf 2080563207) (lf 113262584086606) (lf 2080563207) (lf 2080563207)) (node (lf 46734412161093) (lf 8707691939896383438856) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 8707655929791062081578) (lf 1892547) (lf 1892547)) (lf 3473695)) (node (node (lf 1351843) (lf 9150593980134220103758) (lf 1351843) (lf 1351843)) (node (lf 100344827939109294114897932) (lf 9002803818478277361676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 1153035866970128452) (lf 7449976939) (lf 7449976939)) (lf 3457393)) (node (node (lf 16040583345) (lf 950352990869733412) (lf 16040583345) (lf 16040583345)) (node (lf 1008921229322191048) (lf 1098979471933243412) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 141303419363505) (lf 113262583898190))) (node (node (node (lf 10403029131) (lf 113262583201832) (lf 10403029131) (lf 10403029131)) (node (lf 102816351084699) (lf 6493884492663606050824) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 8707655926492527198244) (lf 1663131) (lf 1663131)) (lf 14093884496544365527102)) (node (node (lf 14564139169) (lf 1117024661466447984) (lf 14564139169) (lf 14564139169)) (node (lf 15503794375) (lf 1152999579327774732) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 8560226092389193351210) (lf 7852564517) (lf 7852564517)) (lf 3309875)) (node (node (lf 15503515783) (lf 1004417075240370184) (lf 15503515783) (lf 15503515783)) (node (lf 8707800064226900869260) (lf 1153049057351761932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 1153051262549065832) (lf 7584194637) (lf 7584194637)) (lf 3383707)) (node (node (lf 401449) (lf 1004399485067329574) (lf 401449) (lf 401449)) (node (lf 134705007206597) (lf 1071946882005975076) (lf 134705007206597) (lf 134705007206597)) (lf 9445818464106941382832) (lf 1080973874818842696)))) (node (node (node (node (lf 1138823) (lf 864791194616905758) (lf 1138823) (lf 1138823)) (node (lf 16443187365) (lf 1071972721200316458) (lf 16443187365) (lf 16443187365)) (node (lf 1827015) (lf 1098975076840013872) (lf 1827015) (lf 1827015)) (lf 8523817079)) (node (node (lf 13892837519) (lf 1117015860944044072) (lf 13892837519) (lf 13892837519)) (node (lf 140200551866551) (lf 8560027915313891016712) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843423) (lf 8781713118765142343716) (lf 1843423) (lf 1843423)) (lf 141303956250849)) (node (node (lf 10738679948) (lf 1008922877649223764) (lf 10738679948) (lf 10738679948)) (node (lf 114912455598217) (lf 6272631652368769122316) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 8560226095687728234544) (lf 16577847527) (lf 16577847527)) (lf 3440975)) (node (node (lf 57728186064937) (lf 1004396184921784334) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750412365) (lf 8707601871202370748430) (lf 53331750412365) (lf 53331750412365)) (lf 140203907735759) (lf 13087801384))) (node (node (node (lf 4630814725) (lf 1116998271308333086) (lf 4630814725) (lf 4630814725)) (node (lf 135802505339063) (lf 1099000916437008432) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777877) (lf 1098992669026058320) (lf 1777877) (lf 1777877)) (lf 13872496543863466033208)) (node (node (lf 1225023082331209736) (lf 1144019870683217974) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 141300197630113) (lf 8707628889501600137224) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397716005126304) (lf 8560226090190170095654) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326217)) (node (node (lf 8191210140077751713934) (lf 8855446071655795523656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893197963) (lf 7674611223571009454092) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 7674728341350577111096) (lf 136904835915977) (lf 136904835915977)) (lf 3514795)) (node (node (lf 892977) (lf 122606956314666) (lf 892977) (lf 892977)) (node (lf 7583965257) (lf 792723697592205332) (lf 7583965257) (lf 7583965257)) (lf 62129722695729) (lf 112163273785420))) (node (node (node (lf 11208351879) (lf 900819985864507432) (lf 11208351879) (lf 11208351879)) (node (lf 12953526455) (lf 1062977069569114216) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 6789167521225479897124) (lf 1827037) (lf 1827037)) (lf 17114816755)) (node (node (lf 1237127) (lf 136352328269944) (lf 1237127) (lf 1237127)) (node (lf 117111747322053) (lf 8560226073697495678984) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 7231952432688632627242) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 1351717) (lf 9150593983432754987092) (lf 1351717) (lf 1351717)) (node (lf 130305886871693) (lf 8560117989505461846028) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 1153055658179723332) (lf 15906726059) (lf 15906726059)) (lf 3277173)) (node (node (lf 16040419495) (lf 1004403882979688484) (lf 16040419495) (lf 16040419495)) (node (lf 1080987069898653896) (lf 1062977062656868372) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507057856689) (lf 123158187999267))) (node (node (node (lf 13624500363) (lf 136352327729192) (lf 13624500363) (lf 13624500363)) (node (lf 1126004372998078618) (lf 720654014831771656) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321749) (lf 7674647265562168016932) (lf 6510321749) (lf 6510321749)) (lf 141304358985919)) (node (node (lf 118759605141654) (lf 954873085050912840) (lf 118759605141654) (lf 118759605141654)) (node (lf 15503777927) (lf 828739301008375820) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 8707908131370195288106) (lf 15638241477) (lf 15638241477)) (lf 3277113)) (node (node (lf 31338833174565) (lf 140752454746120) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 1153052355886694412) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152652) (lf 1153055660864077932) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3506559)) (node (node (lf 16174817457) (lf 1071979318001647654) (lf 16174817457) (lf 16174817457)) (node (lf 1098999269653364932) (lf 936839992696242214) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16577896691) (lf 1144026468625399884)))) (node (node (node (node (lf 1204363) (lf 9371765731446508404766) (lf 1204363) (lf 1204363)) (node (lf 134152768077988) (lf 140752455024682) (lf 134152768077988) (lf 134152768077988)) (node (lf 1630359) (lf 1062950677867495480) (lf 1630359) (lf 1630359)) (lf 16712130803)) (node (node (lf 5435940877) (lf 1144050653250650152) (lf 5435940877) (lf 5435940877)) (node (lf 17114325175) (lf 1153011673687425032) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 1153055656032239652) (lf 1843297) (lf 1843297)) (lf 1157564758855909600)) (node (node (lf 14765211788) (lf 1080987068757049440) (lf 14765211788) (lf 14765211788)) (node (lf 8560262142083443769540) (lf 7674584201973245181964) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 8707908134668730171440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391829)) (node (node (lf 1342130965958639626) (lf 1004417075643023374) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62127843434569) (lf 1153018271159943182) (lf 62127843434569) (lf 62127843434569)) (lf 16040943823) (lf 105565330628662))) (node (node (node (lf 11074117765) (lf 9371846796239801221150) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651925142) (lf 1004407182856798264) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885001) (lf 1099008062188847212) (lf 16711885001) (lf 16711885001)) (lf 141303956299961)) (node (node (lf 945853788618670227) (lf 8265069186607118663734) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1153027620231053472) (lf 7674638242969750470664) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 106994141370981130044981282) (lf 8707908129171172032550) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490065)) (node (node (lf 1581217) (lf 8855392030659290234956) (lf 1581217) (lf 1581217)) (node (lf 59928820162629) (lf 9002776796880513089548) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803273) (lf 9002947957855609290808) (lf 136905372803273) (lf 136905372803273)) (lf 3178857)) (node (node (lf 11879669927) (lf 122608298491966) (lf 11879669927) (lf 11879669927)) (node (lf 132505178595533) (lf 1062940778772611092) (lf 132505178595533) (lf 132505178595533)) (lf 13577312605488242360368) (lf 131954483085424))) (node (node (node (lf 1122313) (lf 1116992771199516712) (lf 1122313) (lf 1122313)) (node (lf 16711688377) (lf 140753327775852) (lf 16711688377) (lf 16711688377)) (node (lf 1810587) (lf 8707628904894762926116) (lf 1810587) (lf 1810587)) (lf 16846250171)) (node (node (lf 10671546503) (lf 1008919578711687246) (lf 10671546503) (lf 10671546503)) (node (lf 117111747289221) (lf 1153035862943596552) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 8781478934883053535274) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 125355399856260) (lf 1004392885984198664) (lf 125355399856260) (lf 125355399856260)) (node (lf 121510062301325) (lf 8707718963693170966540) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846250155) (lf 1153049061915164752) (lf 16846250155) (lf 16846250155)) (lf 3424633)) (node (node (lf 16040386703) (lf 1044957720103157796) (lf 16040386703) (lf 16040386703)) (node (lf 1728707) (lf 765702107344224292) (lf 1728707) (lf 1728707)) (lf 141303419314385) (lf 131954281570416))) (node (node (node (lf 5167489029) (lf 1008916274136809512) (lf 5167489029) (lf 5167489029)) (node (lf 1564735) (lf 936823494652624904) (lf 1564735) (lf 1564735)) (node (lf 761941) (lf 8707691955289546227748) (lf 761941) (lf 761941)) (lf 140204578889967)) (node (node (lf 1269787) (lf 1144024269400817736) (lf 1269787) (lf 1269787)) (node (lf 57729259986953) (lf 738678309214519308) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 1153055656434892842) (lf 15906676901) (lf 15906676901)) (lf 3178821)) (node (node (lf 26940786663433) (lf 1004392886252634124) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465358) (lf 792721504877281294) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 130307833233612) (lf 107214867251230)) (node (node (lf 1378164161762451490) (lf 950357389318963242) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 974919) (lf 1098969579281874982) (lf 974919) (lf 974919)) (lf 9224480056519836713138) (lf 1080987066810892384))))) (node (node (node (node (node (lf 286739) (lf 1144046259834699888) (lf 286739) (lf 286739)) (node (lf 16308986035) (lf 950367284923760682) (lf 16308986035) (lf 16308986035)) (node (lf 1827033) (lf 140748898172970) (lf 1827033) (lf 1827033)) (lf 16443662549)) (node (node (lf 1171471) (lf 1080976068271767592) (lf 1171471) (lf 1171471)) (node (lf 140200686117051) (lf 1044923083607834632) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832804045) (lf 8707745998485074772004) (lf 14832804045) (lf 14832804045)) (lf 9408965512754617893054)) (node (node (lf 10671579283) (lf 1117004870659801164) (lf 10671579283) (lf 10671579283)) (node (lf 99135754527527676485877828) (lf 882793497290637324) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 8560118009296671146032) (lf 7449944167) (lf 7449944167)) (lf 3424585)) (node (node (lf 31339370061861) (lf 1004407179904008204) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092566125297862) (lf 1044923084010487822) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13503521126143666995278) (lf 954870333990141982))) (node (node (node (lf 1089541) (lf 1144016570537721886) (lf 1089541) (lf 1089541)) (node (lf 34638441930791) (lf 950373882396278832) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901717) (lf 140750240350270) (lf 8120901717) (lf 8120901717)) (lf 17114783975)) (node (node (lf 5435924489) (lf 900825490804768822) (lf 5435924489) (lf 5435924489)) (node (lf 141300197744825) (lf 8560036922513145774088) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457315920) (lf 8560081975002093977638) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1157561459784024256)) (node (node (lf 10551960982613777399830) (lf 1144050657679884408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560262142083443753096) (lf 8707610877302113878028) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 9003074054247129382960) (lf 66527500509225) (lf 66527500509225)) (lf 3391835)) (node (node (lf 352293) (lf 116009885581332) (lf 352293) (lf 352293)) (node (lf 53331750395977) (lf 1153035863346249742) (lf 53331750395977) (lf 53331750395977)) (lf 62129856946281) (lf 1116999922186387510))) (node (node (node (lf 1006706695) (lf 8855392005370522796062) (lf 1006706695) (lf 1006706695)) (node (lf 66524279136297) (lf 1044957721847988286) (lf 66524279136297) (lf 66524279136297)) (node (lf 761883) (lf 6494001601647080685604) (lf 761883) (lf 761883)) (lf 9445854497302812360888)) (node (node (lf 151738241949700) (lf 9150666024534118629430) (lf 151738241949700) (lf 151738241949700)) (node (lf 1630403) (lf 7674647250169005228040) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 7231916403891613597738) (lf 1876131) (lf 1876131)) (lf 3326229)) (node (node (lf 319523) (lf 8265096221399022469198) (lf 319523) (lf 319523)) (node (lf 100344237589254090412032012) (lf 8560081960708442816524) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117024664621465800) (lf 8707800055974254477374) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3342703)) (node (node (lf 11879637135) (lf 130856850292846) (lf 11879637135) (lf 11879637135)) (node (lf 132505178579145) (lf 140749299908628) (lf 132505178579145) (lf 132505178579145)) (lf 132507192107185) (lf 112163071557667))) (node (node (node (lf 109960357789828) (lf 131953878499368) (lf 109960357789828) (lf 109960357789828)) (node (lf 138001528610995) (lf 5239505895649074839560) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056403) (lf 7231916400593078714404) (lf 2056403) (lf 2056403)) (lf 2089087)) (node (node (lf 12416376969) (lf 1117009268303659092) (lf 12416376969) (lf 12416376969)) (node (lf 1630279) (lf 6493893502061884063756) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 8560172049193664806954) (lf 7315693637) (lf 7315693637)) (lf 3195179)) (node (node (lf 88859811120682653817520134) (lf 1004403881100640264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960629901) (lf 8707800028486463782924) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194661) (lf 1153052360450097232) (lf 7584194661) (lf 7584194661)) (lf 3391869)) (node (node (lf 1071961176731336846) (lf 140752454975524) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 102762974726248130400632900) (lf 936838893184614436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9445818464107210014896) (lf 139651064529022)))) (node (node (node (node (lf 1204357) (lf 900806791724859422) (lf 1204357) (lf 1204357)) (node (lf 12416606373) (lf 1044957720505810986) (lf 12416606373) (lf 12416606373)) (node (lf 1728711) (lf 936845490254381104) (lf 1728711) (lf 1728711)) (lf 1117027414004498644)) (node (node (lf 13892706443) (lf 1080980466318344232) (lf 13892706443) (lf 13892706443)) (node (lf 17114341567) (lf 6493992579054663139336) (lf 17114341567) (lf 17114341567)) (node (lf 778319) (lf 1153035864822644772) (lf 778319) (lf 778319)) (lf 141304358904033)) (node (node (lf 12550627467) (lf 1080977173152399438) (lf 12550627467) (lf 12550627467)) (node (lf 114912455614601) (lf 1098966279404814348) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 8560172052492199690288) (lf 16040927463) (lf 16040927463)) (lf 3539277)) (node (node (lf 57728185999397) (lf 1004392886386851854) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 6125057700878335901710) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203907735783) (lf 1116999920575774750))) (node (node (node (lf 4630585349) (lf 954868684722700318) (lf 4630585349) (lf 4630585349)) (node (lf 105015777091763) (lf 1062965522348212272) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272277) (lf 1044949473497514064) (lf 15101272277) (lf 15101272277)) (lf 2039929)) (node (node (lf 10035389090457404407816) (lf 1008911881861857334) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 106115288670369) (lf 7231889363602151653384) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005191888) (lf 8707691956389057855526) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3260675)) (node (node (lf 8191210140627843104918) (lf 7822347338732888768584) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15772262603) (lf 6789167508031340363788) (lf 15772262603) (lf 15772262603)) (node (lf 108807751456828358694338600) (lf 8707800049377184710706) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440993)) (node (node (lf 401445) (lf 122606553661476) (lf 401445) (lf 401445)) (node (lf 7583965261) (lf 96767761055764) (lf 7583965261) (lf 7583965261)) (lf 62129856913457) (lf 12886425667))) (node (node (node (lf 11208302727) (lf 9150666011339979096094) (lf 11208302727) (lf 11208302727)) (node (lf 12953526455) (lf 1062965523690389572) (lf 12953526455) (lf 12953526455)) (node (lf 614427) (lf 8707610890496253411364) (lf 614427) (lf 614427)) (lf 9445854496202495295672)) (node (node (lf 3691241495) (lf 116561118969940) (lf 3691241495) (lf 3691241495)) (node (lf 97926681079912863791333380) (lf 7674701293364533772296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 8781442906086034505770) (lf 1892515) (lf 1892515)) (lf 3490079)) (node (node (lf 1368227) (lf 9371954909019137376334) (lf 1368227) (lf 1368227)) (node (lf 114912724082829) (lf 1153018271025725452) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960235) (lf 8707908145663846449220) (lf 16040960235) (lf 16040960235)) (lf 3482023)) (node (node (lf 16040468623) (lf 1004396186398179364) (lf 16040468623) (lf 16040468623)) (node (lf 1080978823360118984) (lf 140750239547412) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507191877809) (lf 113262785462350))) (node (node (node (lf 11476770955) (lf 116561118134312) (lf 11476770955) (lf 11476770955)) (node (lf 138001260109995) (lf 7674476113383164837896) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 8781442902787499622436) (lf 2056347) (lf 2056347)) (lf 14093884494345342271550)) (node (node (lf 14564139145) (lf 1144046259230720112) (lf 14564139145) (lf 14564139145)) (node (lf 13490512007) (lf 87970325626892) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 8707800044979138199594) (lf 6778560549) (lf 6778560549)) (lf 3424567)) (node (node (lf 127005875298439) (lf 1044957718224109576) (lf 127005875298439) (lf 127005875298439)) (node (lf 8707854109071898132620) (lf 8781713105571002810380) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893005) (lf 1153052362060709992) (lf 893005) (lf 893005)) (lf 3408255)) (node (node (lf 7583703081) (lf 1004403883113906214) (lf 7583703081) (lf 7583703081)) (node (lf 990910679573217476) (lf 140748495519780) (lf 990910679573217476) (lf 990910679573217476)) (lf 9445818463007429755056) (lf 1008918479804039244)))) (node (node (node (node (lf 1204359) (lf 7600878300367170224158) (lf 1204359) (lf 1204359)) (node (lf 12349489316) (lf 1071979318270083114) (lf 12349489316) (lf 12349489316)) (node (lf 2023647) (lf 855781796473192498) (lf 2023647) (lf 2023647)) (lf 8121147495)) (node (node (lf 927828394254614662) (lf 1144037459110920232) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12819325087) (lf 8707601867903835865096) (lf 12819325087) (lf 12819325087)) (node (lf 1827023) (lf 9003074047650059616292) (lf 1827023) (lf 1827023)) (lf 141303956250817)) (node (node (lf 120957017735308) (lf 1080980471687282772) (lf 120957017735308) (lf 120957017735308)) (node (lf 128106595131529) (lf 6493992581253686394892) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 8707800048277673082928) (lf 16040911015) (lf 16040911015)) (lf 3457359)) (node (node (lf 57727649128457) (lf 1004399483456716814) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843434573) (lf 1153011674090078222) (lf 62127843434573) (lf 62127843434573)) (lf 17114734831) (lf 107214867447862))) (node (node (node (lf 9463472261) (lf 1144019869072605214) (lf 9463472261) (lf 9463472261)) (node (lf 135802102669479) (lf 140751649767472) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272265) (lf 140751448309840) (lf 15101272265) (lf 15101272265)) (lf 113643491687329514818043960)) (node (node (lf 3422724115) (lf 8855337975369133785142) (lf 3422724115) (lf 3422724115)) (node (lf 869299194036617376) (lf 1153014972222357512) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 843877) (lf 8707800042780114944038) (lf 843877) (lf 843877)) (lf 3375377)) (node (node (lf 1319071) (lf 8265069198701746569292) (lf 1319071) (lf 1319071)) (node (lf 8634004080183119200394) (lf 8560054939110678544396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803301) (lf 8707746009480191049784) (lf 136905372803301) (lf 136905372803301)) (lf 3539297)) (node (node (lf 303117) (lf 116010289201200) (lf 303117) (lf 303117)) (node (lf 7584096337) (lf 936838887815544852) (lf 7584096337) (lf 7584096337)) (lf 62129722499121) (lf 113262785413198))) (node (node (node (lf 13355835527) (lf 927841584031383592) (lf 13355835527) (lf 13355835527)) (node (lf 136902151184567) (lf 1071984269629177960) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810643) (lf 7010528450110397169700) (lf 1810643) (lf 1810643)) (lf 17114816747)) (node (node (lf 1499287) (lf 139650863153278) (lf 1499287) (lf 1499287)) (node (lf 125907840344261) (lf 8707800026287440527368) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 7674674290458467172394) (lf 1990851) (lf 1990851)) (lf 3260709)) (node (node (lf 2751766533) (lf 9372026976508780085344) (lf 2751766533) (lf 2751766533)) (node (lf 130306155323589) (lf 8707691942095406694412) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846282987) (lf 8707908152260916215888) (lf 16846282987) (lf 16846282987)) (lf 3252619)) (node (node (lf 12819193999) (lf 1004407181514620964) (lf 12819193999) (lf 12819193999)) (node (lf 696403) (lf 140753058463764) (lf 696403) (lf 696403)) (lf 141303419347153) (lf 123158188548192))) (node (node (node (lf 7453250302387237781643) (lf 139650862661672) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1126004372998013082) (lf 6051171642093026263048) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321741) (lf 7010591500505180471332) (lf 6510321741) (lf 6510321741)) (lf 141304358953199)) (node (node (lf 118759605059720) (lf 1008916280579457096) (lf 118759605059720) (lf 118759605059720)) (node (lf 8486430125394151096454) (lf 882782497342128140) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 1153049059365027882) (lf 15638241445) (lf 15638241445)) (lf 3309881)) (node (node (lf 22542605918217) (lf 1004380791624548364) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028331806735) (lf 1153055654421626892) (lf 61028331806735) (lf 61028331806735)) (lf 131957302051044) (lf 107212987236382)) (node (node (lf 16107700401) (lf 140752454991910) (lf 16107700401) (lf 16107700401)) (node (lf 729159) (lf 1044926383753330726) (lf 729159) (lf 729159)) (lf 16846332147) (lf 1008922877850550356)))) (node (node (node (node (lf 1335435) (lf 105565599809566) (lf 1335435) (lf 1335435)) (node (lf 16376021156) (lf 1004403883784994864) (lf 16376021156) (lf 16376021156)) (node (lf 2023575) (lf 1071957877122252856) (lf 2023575) (lf 2023575)) (lf 17114800375)) (node (node (lf 3288457225) (lf 105565600006198) (lf 3288457225) (lf 3288457225)) (node (lf 140200551833759) (lf 6272640657369000624136) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 1153014974235623462) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1157564758855909568)) (node (node (lf 14765260940) (lf 1117015865776078944) (lf 14765260940) (lf 14765260940)) (node (lf 7969930299079227113608) (lf 8560027917512914272268) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 8781695110963702595632) (lf 1908841) (lf 1908841)) (lf 3473749)) (node (node (lf 12550758539) (lf 1062965520066510862) (lf 12550758539) (lf 12550758539)) (node (lf 5436465225) (lf 8707691943194918322190) (lf 5436465225) (lf 5436465225)) (lf 17114718439) (lf 107215270101046))) (node (node (node (lf 13221601413) (lf 7822338308443889827870) (lf 13221601413) (lf 13221601413)) (node (lf 9076626847213796245654) (lf 1044957721445335096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777865) (lf 140753327358060) (lf 1777865) (lf 1777865)) (lf 136905775456441)) (node (node (lf 151734014066692) (lf 9371873831031705026614) (lf 151734014066692) (lf 151734014066692)) (node (lf 9445602264933327044768) (lf 8560081958509419560968) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1892581) (lf 1153051258119880742) (lf 1892581) (lf 1892581)) (lf 3522833)) (node (node (lf 1843361) (lf 9150539935839179931724) (lf 1843361) (lf 1843361)) (node (lf 44535388872717) (lf 1153014972490792972) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063176) (lf 8707908139066776682552) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211625)) (node (node (lf 12819243179) (lf 116012436684880) (lf 12819243179) (lf 12819243179)) (node (lf 123709085573321) (lf 1098969576328445972) (lf 123709085573321) (lf 123709085573321)) (lf 13577312604388730732592) (lf 136352529596536))) (node (node (node (lf 4899282953) (lf 1144014369366392872) (lf 4899282953) (lf 4899282953)) (node (lf 2039993) (lf 140753327874156) (lf 2039993) (lf 2039993)) (node (lf 1827019) (lf 8781415881189735350308) (lf 1827019) (lf 1827019)) (lf 1144052310303654074)) (node (node (lf 12282224791) (lf 1080977172749746254) (lf 12282224791) (lf 12282224791)) (node (lf 7822338331541218279556) (lf 8707908112678497615880) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1153022671085568042) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 1368103) (lf 1004393985495842824) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 7674728317161321299980) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 8781713142954398154832) (lf 15772246187) (lf 15772246187)) (lf 3449251)) (node (node (lf 16040583311) (lf 1062965521542905892) (lf 16040583311) (lf 16040583311)) (node (lf 1990867) (lf 792723705108496420) (lf 1990867) (lf 1990867)) (lf 141303419314353) (lf 131954483134576))) (node (node (node (lf 630797) (lf 1080973869248479272) (lf 630797) (lf 630797)) (node (lf 69823216672799) (lf 738678308946083848) (lf 69823216672799) (lf 69823216672799)) (node (lf 761933) (lf 1153022670682914852) (lf 761933) (lf 761933)) (lf 9445881521099734106334)) (node (node (lf 1302683) (lf 927853686309896268) (lf 1302683) (lf 1302683)) (node (lf 57729796874309) (lf 747685508469276684) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 8707664940288851722288) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 57727649128487) (lf 950352989259120652) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929432590) (lf 801728704132038670) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 131957302001868) (lf 105564056305694)) (node (node (lf 1378164161560985618) (lf 950360687853895722) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 581655) (lf 792727003643379754) (lf 581655) (lf 581655)) (lf 2007157) (lf 1080987068958376032))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144050655733727352) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816619585683) (lf 950373881993625642) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777863) (lf 801737501433020464) (lf 1777863) (lf 1777863)) (lf 16712114405)) (node (node (lf 2080497675) (lf 1008919572671741992) (lf 2080497675) (lf 2080497675)) (node (lf 12953575607) (lf 1062937482117349384) (lf 12953575607) (lf 12953575607)) (node (lf 1810645) (lf 1153029267752779812) (lf 1810645) (lf 1810645)) (lf 141304358969585)) (node (node (lf 10671579275) (lf 1144026468424073292) (lf 10671579275) (lf 10671579275)) (node (lf 99135164195684672269221896) (lf 936836692819181580) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274567) (lf 7231979457584931782704) (lf 7047274567) (lf 7047274567)) (lf 3457353)) (node (node (lf 26940786647049) (lf 140752454778892) (lf 26940786647049) (lf 26940786647049)) (node (lf 8191291231262545068174) (lf 1062937482520002574) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203907735787) (lf 1008913529518686238))) (node (node (node (lf 872488965) (lf 900825489194156062) (lf 872488965) (lf 872488965)) (node (lf 34638441930775) (lf 1004417077924724784) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510288969) (lf 936856485370658884) (lf 6510288969) (lf 6510288969)) (lf 17114783927)) (node (node (lf 5436219405) (lf 918839889314283574) (lf 5436219405) (lf 5436219405)) (node (lf 106115691323553) (lf 8707610875103090622472) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345474257) (lf 8707655927592038826022) (lf 141302345474257) (lf 141302345474257)) (lf 3162371)) (node (node (lf 10551960982613777399822) (lf 7822338331533634011208) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663051) (lf 1153012773467504652) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 1153051258790969392) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3318163)) (node (node (lf 7315218469) (lf 122607358050324) (lf 7315218469) (lf 7315218469)) (node (lf 5436448841) (lf 1153051256509267982) (lf 5436448841) (lf 5436448841)) (lf 62129856946257) (lf 1144021519950659638))) (node (node (node (lf 2617319431) (lf 9150539910550412492830) (lf 2617319431) (lf 2617319431)) (node (lf 171527639580712) (lf 1062972120357503038) (lf 171527639580712) (lf 171527639580712)) (node (lf 680011) (lf 6789149506826970382372) (lf 680011) (lf 680011)) (lf 9445854497302812229816)) (node (node (lf 1237015) (lf 109964049203272) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 7674674271766769500168) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 7674638261661448142890) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 352291) (lf 9150539936938691559502) (lf 352291) (lf 352291)) (node (lf 100344827885064449117683724) (lf 8707655913298387664908) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1117024664621449416) (lf 1153051259730493502) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3375473)) (node (node (lf 16040468647) (lf 17181696160) (lf 16040468647) (lf 16040468647)) (node (lf 132506252353741) (lf 936849882931986452) (lf 132506252353741) (lf 132506252353741)) (lf 132507192074417) (lf 112163072270412))) (node (node (node (lf 2885804043) (lf 109964048269352) (lf 2885804043) (lf 2885804043)) (node (lf 105015911211163) (lf 6051162634893771505672) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728667) (lf 7674638258362913259556) (lf 1728667) (lf 1728667)) (lf 14093884496544902529118)) (node (node (lf 12416458889) (lf 1080987068354396256) (lf 12416458889) (lf 12416458889)) (node (lf 5302198343) (lf 7674485122781442850828) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 8707746001783609655338) (lf 7315693605) (lf 7315693605)) (lf 3162419)) (node (node (lf 12282290311) (lf 1004407179635572744) (lf 12282290311) (lf 12282290311)) (node (lf 8707854109071898132676) (lf 1153035863212032012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194637) (lf 8781713156148537688168) (lf 7584194637) (lf 7584194637)) (lf 3416479)) (node (node (lf 1071961176328683662) (lf 950352991003951142) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 102762089264516544363790356) (lf 1044925284241702948) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8892402629997261095088) (lf 954873085252239432)))) (node (node (node (node (lf 1335429) (lf 1080950779504033822) (lf 1335429) (lf 1335429)) (node (lf 16443187379) (lf 1062965521945559082) (lf 16443187379) (lf 16443187379)) (node (lf 2023635) (lf 1044931881311469616) (lf 2023635) (lf 2023635)) (lf 2023543)) (node (node (lf 10671480967) (lf 1117009263874179112) (lf 10671480967) (lf 10671480967)) (node (lf 12819325111) (lf 6789140484234552836104) (lf 12819325111) (lf 12819325111)) (node (lf 1040479) (lf 8707908128071660404772) (lf 1040479) (lf 1040479)) (lf 141304358904001)) (node (node (lf 10805797005) (lf 1117005970171428942) (lf 10805797005) (lf 10805797005)) (node (lf 128106595147913) (lf 140748226920460) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 8707746005082144538672) (lf 16577798375) (lf 16577798375)) (lf 3359055)) (node (node (lf 57727112224777) (lf 1004393985898496014) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 6272631653468280750094) (lf 1712209) (lf 1712209)) (lf 132507192058063) (lf 1144021518340046878))) (node (node (node (lf 2483200005) (lf 1008911880251244574) (lf 2483200005) (lf 2483200005)) (node (lf 101717107957927) (lf 1062972119417978928) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368585) (lf 1062963872007028816) (lf 14564368585) (lf 14564368585)) (lf 66528306077753)) (node (node (lf 1225023082331226124) (lf 1080969475899916342) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 141300197695665) (lf 7674611221371986198536) (lf 141300197695665) (lf 141300197695665)) (node (lf 8302034753247350751392) (lf 8707745999584586399782) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3318163)) (node (node (lf 8191210140627843104910) (lf 9150512912042392404040) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13758980235) (lf 7010528436916257636364) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803303) (lf 1153049059901898802) (lf 136905372803303) (lf 136905372803303)) (lf 3473761)) (node (node (lf 3288637453) (lf 122606687879206) (lf 3288637453) (lf 3288637453)) (node (lf 62128917192777) (lf 129753110380564) (lf 62128917192777) (lf 62128917192777)) (lf 62129856716849) (lf 13087801530))) (node (node (node (lf 13355786375) (lf 9372026940224896368670) (lf 13355786375) (lf 13355786375)) (node (lf 1515703) (lf 140751649931332) (lf 1515703) (lf 1515703)) (node (lf 1007643) (lf 1153012775078117412) (lf 1007643) (lf 1007643)) (lf 2056315)) (node (node (lf 1237139) (lf 123158188736608) (lf 1237139) (lf 1237139)) (node (lf 97926681115941660810297348) (lf 7674728314962298044424) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 9002803834970951778346) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 1400995) (lf 9372062995410194464846) (lf 1400995) (lf 1400995)) (node (lf 130305886871749) (lf 7231952416195958210572) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 1153049061109858372) (lf 16846266603) (lf 16846266603)) (lf 3506545)) (node (node (lf 12819194023) (lf 950356289404665892) (lf 12819194023) (lf 12819194023)) (node (lf 1080987069898670284) (lf 140750642249748) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 141303419347177) (lf 116561118781524))) (node (node (node (lf 13624254603) (lf 123158187999272) (lf 13624254603) (lf 13624254603)) (node (lf 855786745484361882) (lf 8707493781512778776584) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9224371956932425629850) (lf 9002803831672416895012) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358985975)) (node (node (lf 101165808402568) (lf 918844288031883336) (lf 101165808402568) (lf 101165808402568)) (node (lf 15503843527) (lf 765688905285664780) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 9002947950159027896362) (lf 15906709733) (lf 15906709733)) (lf 3178809)) (node (node (lf 1035927981061849222) (lf 1062965519663857672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854107422429315212) (lf 9003074034455920082956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 1153055660595642472) (lf 132507057873101) (lf 132507057873101)) (lf 3441023)) (node (node (lf 925745) (lf 1004407181648838694) (lf 925745) (lf 925745)) (node (lf 1098999269854716114) (lf 792724804620124198) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 7852679219) (lf 1080976071694614604)))) (node (node (node (node (lf 1335431) (lf 8264961087021922041886) (lf 1335431) (lf 1335431)) (node (lf 134152768077988) (lf 1098994318964588586) (lf 134152768077988) (lf 134152768077988)) (node (lf 1826967) (lf 936846589766008882) (lf 1826967) (lf 1826967)) (lf 8121147447)) (node (node (lf 1006739465) (lf 1117024657037197352) (lf 1006739465) (lf 1006739465)) (node (lf 17114325179) (lf 8781388844198808289288) (lf 17114325179) (lf 17114325179)) (node (lf 2089183) (lf 1153051257985663012) (lf 2089183) (lf 2089183)) (lf 141303956119745)) (node (node (lf 14765260954) (lf 1117009268706312276) (lf 14765260954) (lf 14765260954)) (node (lf 119311039013001) (lf 6789140486433576091660) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 8781587024572645507120) (lf 16577781927) (lf 16577781927)) (lf 3539279)) (node (node (lf 57728185999369) (lf 1004403881503293454) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436465229) (lf 8707628892800135020558) (lf 5436465229) (lf 5436465229)) (lf 16175194319) (lf 105565330522147))) (node (node (node (lf 11074084997) (lf 8855337962174994251806) (lf 11074084997) (lf 11074084997)) (node (lf 7010591510958326464662) (lf 140752455073840) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 1062977066146562152) (lf 16711950553) (lf 16711950553)) (lf 13872496543862660726840)) (node (node (lf 12013723795) (lf 7822338321638029361206) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231119024) (lf 6789194527430081380360) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 876647) (lf 9002947947960004640806) (lf 876647) (lf 876647)) (lf 3440913)) (node (node (lf 15100813471) (lf 8855365009061525962828) (lf 15100813471) (lf 15100813471)) (node (lf 1679437) (lf 8707628891700623392780) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 9002893914660080746552) (lf 132506789388489) (lf 132506789388489)) (lf 3162467)) (node (node (lf 892965) (lf 122607358967856) (lf 892965) (lf 892965)) (node (lf 114912858317001) (lf 140748494503956) (lf 114912858317001) (lf 114912858317001)) (lf 62129454063665) (lf 116561320296532))) (node (node (node (lf 13356032135) (lf 954863182198259752) (lf 13356032135) (lf 13356032135)) (node (lf 16711622839) (lf 140753059438696) (lf 16711622839) (lf 16711622839)) (node (lf 1810635) (lf 7674611236765148987428) (lf 1810635) (lf 1810635)) (lf 17114816699)) (node (node (lf 10671546515) (lf 1080973874214862920) (lf 10671546515) (lf 10671546515)) (node (lf 117111478853765) (lf 8781587002582412951560) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 8560118005998136262698) (lf 1990819) (lf 1990819)) (lf 3309861)) (node (node (lf 10773348921001831055364) (lf 9372063005305799114848) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724033677) (lf 9002839847275296391180) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 8781695128555888640080) (lf 16040943819) (lf 16040943819)) (lf 3375481)) (node (node (lf 16040583339) (lf 1004410480049553444) (lf 16040583339) (lf 16040583339)) (node (lf 942163) (lf 140753326931988) (lf 942163) (lf 942163)) (lf 141303419347121) (lf 123158187999299))) (node (node (node (lf 1155085) (lf 918844280247222312) (lf 1155085) (lf 1155085)) (node (lf 1126002723126591642) (lf 6493893499862860808200) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794717) (lf 7674674287159932289060) (lf 794717) (lf 794717)) (lf 141304358953151)) (node (node (lf 972878685320429704) (lf 1080973874617516104) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1646665) (lf 1062926485121302540) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 8781713122063677227050) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 57727112241189) (lf 122606285062156) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465414) (lf 738678309348737038) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1080994218402152652) (lf 819744752982736926)) (node (node (lf 1466419) (lf 950356289807319082) (lf 1466419) (lf 1466419)) (node (lf 974937) (lf 1062940782262845478) (lf 974937) (lf 974937)) (lf 16443662515) (lf 1080980471888609364)))) (node (node (node (node (lf 1597579) (lf 927843788423544862) (lf 1597579) (lf 1597579)) (node (lf 16376070308) (lf 1004407182319927344) (lf 16376070308) (lf 16376070308)) (node (lf 9076798002143725928598) (lf 936853186835775550) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16712130791)) (node (node (lf 5435940873) (lf 927843790034157622) (lf 5435940873) (lf 5435940873)) (node (lf 17114325151) (lf 6494001586253917896712) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 6789194543922755797030) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1157564758855778496)) (node (node (lf 1302559) (lf 1144037463540351072) (lf 1302559) (lf 1302559)) (node (lf 8560226109437932765320) (lf 8707601870102859120652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 9003056039848619868208) (lf 66528037642313) (lf 66528037642313)) (lf 3359063)) (node (node (lf 15772115115) (lf 1062972117136277518) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192783) (lf 1153029266276384782) (lf 62128917192783) (lf 62128917192783)) (lf 17114718415) (lf 918841538581725238))) (node (node (node (lf 13221798021) (lf 8855355976573503766558) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651826838) (lf 1071979319209607224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040025) (lf 1099009161700474990) (lf 2040025) (lf 2040025)) (lf 141303956283625)) (node (node (lf 151738241949714) (lf 8855392018564662329398) (lf 151738241949714) (lf 151738241949714)) (node (lf 1153027619828400288) (lf 8707655911099364409352) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1925349) (lf 9003083055948826001446) (lf 1925349) (lf 1925349)) (lf 3178773)) (node (node (lf 15101075617) (lf 9371900864724097204300) (lf 15101075617) (lf 15101075617)) (node (lf 59928820162573) (lf 6567833600744187363340) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117024664621465828) (lf 1153051259327840312) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342697)) (node (node (lf 11879669903) (lf 122609506451536) (lf 11879669903) (lf 11879669903)) (node (lf 132505178595529) (lf 792726996127137812) (lf 132505178595529) (lf 132505178595529)) (lf 132507192107241) (lf 139651064479870))) (node (node (node (lf 9740205152082650513412) (lf 12886425640) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16711688377) (lf 140753462091886) (lf 16711688377) (lf 16711688377)) (node (lf 2056415) (lf 1153014974101405732) (lf 2056415) (lf 2056415)) (lf 1007733)) (node (node (lf 12282159239) (lf 1144027567533047886) (lf 12282159239) (lf 12282159239)) (node (lf 8412634141899923931268) (lf 1153051256106614792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 8707718980185845383210) (lf 7315726437) (lf 7315726437)) (lf 3260711)) (node (node (lf 10846928731713944436742) (lf 950352988990685192) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 130306960629957) (lf 8707745985290935238668) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 9003074071839315427408) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506553)) (node (node (lf 855780697633505422) (lf 1062972118612672548) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1728659) (lf 828752502127525924) (lf 1728659) (lf 1728659)) (lf 132506789224625) (lf 136352328081528))) (node (node (node (lf 13758472331) (lf 1117002666804314152) (lf 13758472331) (lf 13758472331)) (node (lf 106115691405495) (lf 765699906710355976) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 7674701308757696561188) (lf 15101305045) (lf 15101305045)) (lf 9445881521099733975230)) (node (node (lf 1269907) (lf 954875284074168396) (lf 1269907) (lf 1269907)) (node (lf 44535120437257) (lf 765699906978791436) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 1153019372953288752) (lf 16443547813) (lf 16443547813)) (lf 3260741)) (node (node (lf 31338833174537) (lf 1004396184787566604) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405666967755) (lf 828750301896310798) (lf 131405666967755) (lf 131405666967755)) (lf 1957999) (lf 107215269904414)) (node (node (lf 12550856883) (lf 1004403883382341674) (lf 12550856883) (lf 12550856883)) (node (lf 974871) (lf 936842191719497770) (lf 974871) (lf 974871)) (lf 8121131093) (lf 1117015865977405536))))))
set_option maxRecDepth 524288 in
private def p24472 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38de311862509b536ee1ec8dba9c6b113c6f74e3387b210cc1f747158e9a1c5207cc49104fa03e2718c25901dd38be3348df3094138b613f82b4893b109c1d7849c9c570a3c5624e2987ba11ba713c06b004538961fd83089c4719446f74e2189020f1c2564e1f85ca0c2270ec2cb184d0a0e24c828281f3194407c8d769b03109c1d8849e85070a0c6c046cf8df21b3a70dc1ff0c420a3c11d46ed8eba1bb270cc5671ae5385e30f861b09b538562418e0a81f303e46f74d7d8932034414a8d7c9547126414a8aa29bf7164c1c246c79bf61b1a709c6550ca6136a708c3dd0ca617ea2a0c4ef0a81370e1ec8dc29c1b0f647064e0f85ca107a706c48507dd382e1ec83ee9c1313bc2ba47318e661cc256bc53515ad381e2cc859d09b53816301860709b5380e0ff826e9c0307fc1394dff8b0e163426d4dfd887e03ca6fdc76b0e512b5621f8ad49bf304f424181169bef0a3c1394de5887614ec325471b9bca1c6a6f5c493086e37aa6fac6511af637bc6f9c7291be31dac3b44def891e186413e86689bd704fc6f54ded8ece1d926f5c4830d2e12c26f3cd971af537963b3876c9bbf0a5c33f4ddb8cae187424b868b050a19fa56dc0d101e52b5e30e84970a5e136c32a85870cf92b5606a80f2959b0a4c562c1ff04751b3639986cc954703446c0457d892615f253dc42f090e0fb253cc48505a60fb228cc5190a2e107a4b5c6570c4e19fa02bc14d0a32015a0abc1fd1522055c56d46a989de14fa192c14f15ad055e0fe8a9102ae137427384e315aa2b4c2e98dc51bcd055e0ab8ad503fa06dc548415794f625ac1928ad28287050c0ab43259bb62b343548ac503fa2a440a181a5155e06fc0dd8a79154601241148177064a37a40ab496b8ba625ac0fa4ddb9bce07f454881bd15b706b455d4ad780da0682038c07108dd2b3e2a78de292d72a0c1598ada92d3107407a46db887e1874324416182861bbc37987610e861b6c36a816102be12d400081568d5307f454886a9036e2b52354cddf12d2040c35449699bbe07f4548826d1bc91aa64b4896b0d52378c5678a6c8e031c9c3804acf83fa06d454846a99bce154c6ed81fd1522050c0dd81c1037e2a8c56b8a790a160124354857709ba13e42778acf15a600cc0bb815702c637a656c86d09bcf07f45488de5834a2aba6f1c35306ca11ba6f0c35108dd377e0a881fd152206d40d281b714da2abc56a8dcb80da372a6eec2ed004529ee0fe8a91005e29ea6edcabb03fa06b4548464d885e107a02bc05702dd191632284090c9937662a68574821b043408580228d4f1a9c0034dd7821609ca6eac4fb0ae9374e1b1857a9b93156c23742e385860d8c171435f858213a41f182d0869f0d7c1a7846e83fb07f455d814b1b92056c01d81b114d937260fe8abb09f606cc56a46e78ec21b9a6e0c46906d9015602a841e9b730b0c1714db180ae107a3a9c7430ea52b663b086da8dcb153c2a8846e82db136c011816d09b6008c31480df047d07f60fe8ad902961b9401d815b09f636e2372cdc91b8107f60fe814b09fe056c01d8a6d035206ec55741f9816a07e20fec6e5155e07f456c84ff1b6229b40dc8ad515b6154c2eb85749b8f040c1394db183fa2b64563c4ff0d57052c35546e583fa2b6427f814b035229b4355c03b02b51aa62eb8ada83fb2a8c0fe8ac702961aa41128acd0d562b4c27a815b007629b40de8dc68d5707f45638225159a051428481810cc22b5456d84fb0bae15d42a48553155e072453c80671b621b7435586e503353746161803f0a020b7a6e7c4cf0ae93736161803f0a020b826e5c55303411aa63548aa29b8710c41f846a994f607f45638db7159e0b04274803107c6370c569862f0a1206046e586db0d521bec39d82d10a520cdc2d185670af22b526e5cac703021424361c14502c11abe35786c29b9329b427d8adb0bae37226e1c14b09ea056c01d8dc31b8337045364dc389ea052c0ad803b14da370c6e4cdc51b8f06a455746e38ec21b8a6e2c5530ae9370e53685d31b8306e456a46e98ec61ba21b8c40b047d0dae1b8845706d536fe6cd811a9b7b10bc6ddc48707dd07f66db8acf1b76009453d820d04262b1456c8149016a17bc1f180c303fa1afa6ddc14b02b6084c27d8ad91b73198456a41fd8d521b9c0fe4db7829600fc280815a9b6b157403981a09b6700ec08d457d88fe10b425745798af212fc2be4db1828e01240b14daf8ed61b1a6d6c0470a12058a44bc8970bfe22326d5c07308dd20e62fb84f10c19151e2a3880d1072148441b47078e9a1c1a2a3c5471022147c40745478a46149442645458a8e12f42a24da982fa05c45494da781fa04aa6c6c4951b193696635833b18cd368e5118a21083d368613b8d9f8cb6196426d4107820e008a192c50902c90c7e1928407063d15562ab855508dd367621e80f49b3703fc08080229b3310f407b4d978e5636563b3871a9b270ca41a24d9186660e32337c497083e19bc2374d8f892a0ba419583b7070d3636174838a9b17195c3404d8986560d9a6c3ca9f156e060455e4d85887e03da138c66901f31b34399877281df03e420580ee84df09c4236826e9b0713c429e4d81821204b26bfc2c1075e0ea41664d7d826a35e26bdc48b084211cc2504d7981fa04b26bbc0cd024935d623a83ab068901ae035806f08dd) (q (ReplayFast.packedGroup 6 0x9d278fc08901553c7604481229e3712242374acf865a12241b48367021e2b3a78cc2f5083d3ace0448eb29d4b11e46c98ea507c93bae77581229e2f034c0324f158cae1a12789cee302353c4617483849db3112c1a443438ace3b641a14f0f881210740784f0d807a0b72785c41d01e53c2604080229e0f13f41704f0585c213e41b6408f8266022e045808f00453c0e2928e749e030eec1958ea89dff12246cd81169dfb0b9c76b4d898776362277dc2930d09389602e85251c493be630e867c9def101c20d80f49d1b18647464ef586560e32280c5011b713bce6168bf302ee2f92778c2151072087a777c41d01ed3bb638a872e9dd70ff41bc476387261d8a74cc0d31d313ba62c08ee786fa0dec1fe8ee5889a048a756cead1b390a7612e80ee825b0a740964ee3807a0b7a770c06901053b7e1e48edd890610d42574edb86923b6622586629d5b10ec20d841d06423ab43244ed781121d1276ac7150d953b4e1908ed18832192a767c039006a0daa766c03d05c13b2e22586669d93067413a4e3580d6020a6bbcdaf1be238d46bb4ec7866216241c24ec580da09ba761c6510c26199a760c26d08dd3afe264860c9d7b167c1c44e4181b23902197c07f065d3aae36487130e8937be13e8eab1bdd3aee2b085b89d730b2c7534eb78876106c20e831b0c9213f46dc4ead8bfa3ab2197c32f06d13ad63098e2e9d670b9c1bc4eb180720b72757c4f70ae93ab616483e48e9b0cb423740df81be1d32755c7730d9a04a2754c59707113a9e23985ff1af6365e6cb83e49d4b1c2c38e411589060452751c0d700453a863098e8d8ca2123a740c05b060d39be28e86489c83080405d4dfb89fa0b7a6d6c32b070936a624184ae9b0311341bc43e988e617fc24f8d9707d12b5e27982de860b0c1431847678ab20682182c3fb06091d8e19483768ec307fc11b475d85d20c6a3adc5fd0cc51d5601c83ec8ea3013c20f474d81b2008a3a2c48d1d191d0e21f8e808e7f0e7473747398d0e2b5a39bc13b1c811cce1df8dfa8917122c6c047278a9e15d20fcc17b1b5105260a481f88cd3060c6d641278922049a0afc14502bd129624584a483f705240fd4163828a058a0cdc14703350b3616082cc859f0b0416742d185820b421bcc48d06f10fa61ea83e887cb0f541f244a38916128a247c48f0cd1048e248812282531244094466b891e19aa333c48f0ccd0df6246837c86ef12341bb437b891a0dea35dc7330d751bc63aa86f08dfb1d8c37e46d38ec61b4a385c74d0e151ae63a686b88d5b1d7435647258eba1d6a2f8c7670be111463b384508e131d9c38446f78dee1d12391c6f70e7d1c0e37b87028d631c9c35846f38e861bca360c7430d8112ee3b084ba8d4f1d8435345f18ea217c225dc73709751c8639c84ba88a31c9422844018e461002356c7210801001e35680069d3f14240b2c14502c91276245849c9d3b0334092c4910249127e245849e9d3703f409a80d1025919b6247866c9cf310fc73c4e4f827a393a56ac25715a929ee1ec8a7a86bf00c41af4da78932369a6c5c4971b15364624a8d9085c30b0c17045fb87ba17ea05dc3df0175056e0a5815a82df05340b744b3892612ca258c493096112be24984ae895b124c25643f387b20fca1f6c3d907d90fc61ec83f0866b0b1c19a42dd85860b7216fc2c305bd0e1e24a838685eb0b1417a41a1829e06821c4c49507110e1624a8384871712541c5438d892a0e32342c4970d0919f624b867c8d03125c3404a9183fa2a42105c151041504c624c81309af312646bc412b893204aa096c499025904be24c812e8cff125c33f4683892e1a0a743c4351d0d38463118e109b97053c6e54db5829e36d274cc0231d2f033c0784e95887614ec3244133893204ca1f7c431090e0f641f74e9385d6107a748c2cb060d3a3e1d485671ac13a36091844d06f10fbe30483ee9d170cac1b64e399c7218ca744c4f10c1a132429f450f8a1e150a6efc4970c3a377a743c49309020f0c2574e8583e216ea710c4931c413a0e30e86871cfd386e12e80d51c353a0630e825d0c8e192c3018ad69cff125c6efc6571bbd128624584a09cfb091430b86329cf712041dc83668ed7093c72b47058eba1c123b4c76b091e1da43344e798c42095c3254e7784ba1912737c05d1cdd39d612286170c6d39ce057819101550f9e1ea83e69ce301740594e6f9cca02c4382875d0d6d39b617383088e9316f43ad875d0e91085e0a582169cd718743234e5f8526397a6bbc49104fa35da4b5c49712d537ee1748dfa9cd3106c0784e678766344a37cc0b30d7b1be435e470f8ed61c3a53cc3d914f13996292842b00ba0b9c1ce83088e971d343a54d87994a065c6c34e59877e36323b2ce590ec9397e32b8e5e84e3123c1384e479c8e18ca731c32b08dd3986235836e9cbf040c7004e5d8b2a1a9272dc081023538be24584770ca238ba72cc7670eb108e60ff826f037608de11b841d04713896712863084e309c40924e5781aa395621980f29ca7116422d82729ca30f542ff83e892d70a4c4b54e4f8872392a726c103022d392e06a824f01e539260ff824f043104566cd81149c8f36543ac4dbd87b236f2722c0b303d20a3415a4e4387aa0b2c1f24e41890638fe07e81169c7b121c08b4e3b8b3238da71ccdf10ead1c7e3b5871f0801) (ReplayFast.packedGroup 6 0x126420288251046207c41081ab03520e7c2c085b90e9e1aec12c897b056603dc02d80b292f712542498a5114ba3dec4c346a388c2117c13d819904ea105420b8fdb10be404411f824104a2083435181e7034a06ac0d489df12f63fb47cb895a8d47125c24981a50356277c2e286a2a023118422f827b033209d40e28ff112e9403e24a8497093220d404489109fe3125424c881d133f02244654975834a06ac0d4898d133e3ddc4ba4fe9854e27126f4c9850372291a508c151029e09da4f8c1a5036e2842334c9b7035a26b20a2c1450cd127266f4814292db118422f820d12bb3fc4139495b92ba27244ed818312b525764f8895d02ee25b24f8c175031e27c27f2cfe9136d3f4e7e98fe4a01b118422f8273039e09da805c1ad144d402651b81ad13c9295e4fa8a3702e205ec0be897393ca25cc7fa8a56a00f053c0d084d1004540164d981a5135928f650d81a513c927b650d81ab14b9274e4e989ed13b605cc4f849ed830206344e449d393da28f40bb89d2a00713fc0ad5001a002291c6e58a03034a27547bbc03b1eed40060d581b7140627547ffc06d03423ff601d84bf02b53fee27a86aa9ff3125c249869e9fef3fdc4c181ad12f53fde0da81b113a13fd627a8ff29f7b105424b8493080a3ef27f9c03702b53fc60de82769fdf105424b8493080a1a7c35085dd0c913fb62e981f49fa73f4c4b6818713b53f4e0c48fd29fd714540b74fc79fae3f1a7f4c9ad02e206244d78fd71381287624a849306320f421fbc3290ca20fda4b2c965143a27440c58962943b06440c2895a92cb28744e9818712c93f9e265816b00453f964e88963031e28aa7f1c51102dd3f8620984050a22174418e85429fbf013402581e09fbb02244c54fdb892e12647dfc89d1f7e23527eccfd9143a27440b989ea9fb33f644e4818513d93f660bc817113a53f5e2888fd5809a05ba7e9c19512b53f4615382a9138d3ea620a84171f513f3e7e789eb12c605d44e84fcf9f9e05c40bd895a9f9f25740c389c89f9b292c15989ba9f97160452f82b313893806230845f1c013f2651385d5146d3f1e7d881e49f8b37a47d94fc38b02297a7e0c4271e853efe13e881c9f7b192434f4fbb892e124c3504f97892a12647cb4fb99376259c0738a3a9f6f14142954fb584c20a827d9c0491f5d227e24a849711be09f444f4fb18a1a125424b854d0b7e1682351c6a313c93ebe28581629f5b01a404a4fab809214240b14fa9849a08fa444c3a1076a22227d3c46108a6046a7cbc0691f2d3e9632586470a5e38127d1c4211e611b1e36381289f43194471783f9084237bc42b4f9f811221527cec1631f3714ac7ccc7230dc13e5e02580949f233e4451e8a1d0312274a7cac43909613e4e21f864a9f233e44515818d13a13e460c2819313b53e3e0c4818f156d3e3627d857a9f1704ec0894f8985ce0e641bc458f8b1e0bbc1c242d9890a0cac1dd857105b20d9a7c3c57f07193d8618a84f300720b8278fc13d1dbd3bb61cb8f1e8ee3109c25246358c2e149431a43f7873e16043b8866707ee0fec24f8eed06ed1dc63b887730e2a1cc41bb83f5093d2a4e7b08c79189605fc5494f619ec205cc0c58aa49ec32b240ba8caa8e7f022439f4c45885212947b0872e953f2a7c0c4817d032a2a2254fcc45031e05dc54f4f859f0a3e1a622cc4515193e1e63881b516993e160d681b116413e0e7c181a3035a31627c1cc69034a33227c0cf8118be06d459e4f81835206945904f7f9efe06a40da8c5a9eff2cdc0d28b1e9efb33d40d28c90965f2cbc66f81a916b52cbe0d581b9165d1fa63ff851f0fd13dee1ae83ce98c7318c0d681b31901318e63181b71a113de601b8f7789f6056a7bac6bd0e693dce57f81a515f531160c18c449ee3003c0088e369edf110424f4f6d8d021a0c3128e129ed711d424f4f69807e0fb27b3c56d18793d9613d857f1b153cfe0668617085209f479f8f439e8612827b1c10302353d863a585b89e9b3d3439546c9890e3932223c6cb0e2a1b24248808905ce1ab422383789ebf040c08c4f5d88960dda7adc45908b609d2199c333004529e62178a789b9300f41f64107834236d46e440db9af204c409780db020d047671b86828227044c22d811c9c7719fc71d86809db3198c03e8ed89eb3050c29587230db13d5e23483669eab102c20d83209af3035c6bc4ea381b63a8a7a9c28105753d4614581309c8f17fc72383e4851b0a343414f4f9e9e06b40d281b516513d3e7a78b15035231427a7c1a303622c4a667cb4b0352333a6f9cdf3093d3d3638483489e9706940d68cd08ed31da424f4e3994ba198453143e785960f9a247c6511c72123a752c2cb1d493cfe222844304e13cae21a84b094f7040c79542d785ae29ea6f2c53b04b6379432284190c0e0c8c79f831a8ed31da43944f49887614ec18d4f478ace0d227a2c5531ba93d0e6bb87289e830eec1c44f3f807236e279ec2c708dd3cee10a86591e7313fc3064f378b2a1a0a79ac5951b15095634a82551e65379634a8de49e6707cc14082b69e6311cc24f4f2f8b260e12796ce130cf92b16205840904fe2b12735c68b1cd51c86390870105993ca60058f289e57195c1394f29891201fc6df4f278ca2184c33186310b4a199a792c07702353b960448ee506f53c8e055812300ee03ec08d4f21833e))) (q (ReplayFast.packedGroup 6 0x21bc428877d0c32022479f887307de3e82151c1990546125424b89d1034a06dc4fc8a2f08be073c0ea81d713d62654518850b009220544b18fcf005621d443581630b020dd436e88710d461b4c2e8814309c628aa40ac199054627440d289f908be07544ca849509322054405808910d520560cc82a313a206944fc845f039e3f6407386688efb125c24c86b7904221d222fc19905461aec40f877d08be11841398ff713a206dc51784990d6e20547cb8fc7132a3e448078821901609f442846b7934e104c20a841708a61014107825d1c1628cc35b83e31b460b8e01e84f905c5207e0cc82a31fee20844e881a5036e27e440f8a2e904306641518ff7035a068c0d989cd13be207e6e5828f1c01206e1d388f4902b105c20280f48efb125c24c82a11fb61aee4ea81ad143d1a8e80589d88b1716442c584da8547052c0cc82a30d46083435d815b097e130c27d877d01ce26dc0d989c28efb105c23080bb0efa01b47d3477d88c2117c209841700460684139900d03aa016235bc4970926126448c8913105a22ac79f89168d471adc27d84ff09ea3ef471c42a38d461aec0ad84ff09ea3ef415146bb80763e9a351c46108be125c249820d04ee1a8c3be8fdb04a21a7c15186b788c2114c6d9815a8d4710146db845307da117c109820d08c209dc24b849309320a8411882510d3e066452b8a630c1321cc2ff886c854713ec4f641998d761adc0e581c3093206644f98609054628fc46d89c5054e202a151c499054625b440e46098d6e072c0cc8fe91029066635b8fd10d6e07240de849509321a8c40a882b06ea12642498815105e1aec6db86090332114c2028fa707da00ec416815b08423cc427d84ff0e5237c47508e39106609747f748158d6e06f40e486a30d7636dc30484950926114c202808912160fb44848df511520a3c46546bb8d6e06f435d82a720091aee35d8493092e1adc0de86a114791aee35b81bd0d7627c42eb8a3c8d771adc0de81cb102a07240e18495139a26340d581a913be07d42ec85d313b20dd4435895b13a6039c35d4815942a06944f046b78d6e06643be81bf1332205440d85d91486027c7dc48178bb207d240ac1990d6e28ec5238de9036e40044b689d48d6f20540cc84990efa205c0df81bb133227bc35b80891015205e40a8199092a1df440b886a903720540cc8fbb1495205e0dd86b713dd20560cc8fcc8efb118422f8a0304ea40040d489848c130664304877d102a0acc5254815833226ec3becfd10c111aee4d981ab034a209235bc18102e605fc52289d51fea259a304c1990c121adc0de900f13311ade304900f0d4725d44c9460988c2117c24b81c90d6d0666230845f092e09ec351860903321ade0df827511a9066624b86a3092a18244888493123e07a4229840503321adc1d0899b1f4e01dc03680af0d721cbc7d189191b920fb41ab80828d6f1a8c304900e833306643518609201e264a304c6a3033209ec230845f0c1207140dd82751fe2264a304c6a304f6118422f86bb102a3f6c13982750406067440b8499092620bc3bf877d092a20ac0f48417080a03d402d8fa700ee00d41d080b30046020c35b86b900c21c14397880b104e3e8c732882d1066182470648178932114c202820f1c1620b412e88331ff217fc531481584f6105420b88148d771a8c13d8415082e1aec40ac24f047d1aee13e827b092a118422f84931fb622a44568275038206fc35d88af01120e844cd85e113451aee13e8495103e22a2351c19904f61aec35188211f52205413e889f10aa0ab415989871185205613d88211f5207cc24a84991036070440a46a38d761a8c0cc8817104306ec40dc9b30566286a40bc27b1f52205c40d83a110aa0ab442e82b3104121760f98497037e28244ff89e9044a21740bf818112c2287450648559fba06fc4d9481b892a125c46f481784f63ea424b849910351aee13d846108be125c24c8e0104ea06ec40b86bb1037228440d46bb90aa118422f827b04ea06fc35d82b31fb91aee230845f04f609d40dd81bf1c021aec410c8211185215640b846108be09ec13a81bb1c02125424b88a11179205e230845f04f609d40dd81bf038238040f98495117609f440b88c305663f7442a89b9135e05fc0b9818112b226b47fa89c091b705fc0b9818112e227847fa8a54918712544d189f514823e7c0bf8173030225ca45dc4950932205645d88a1102922ee24c88a11f962062450c81710420acc4dc8225135d2086520822513e9205e15786bb855a271a351c1f304f61254230845f092612643518e0104ea07040df81bb0d7620844248841102e16044f98225147e0abc52f4821892a124c13e88c11176207e2c0808913411aee24a849709261264425894d118602244c78225132e0ab44c546a3892e124c4748493093220840f9827b092a124c13e88e711b622842c080891f52071c0e289a0833309ec24a846108be125c249819904ea1a8c0f986bb11ba23a446d827d0112228440f897491bb118422f827b033209d435181f3092e25dc15981ab035223744bd88ec91bb118422f827b033209d435181f30d7625dc15981a90356261c4ba8495011223744bdc3b512f5261e13e81f304f607340e28fa9113e3f0c4514977834a06ac0d48825935a25dc7bb89c2903f07147d446bb83d2125424b8493082e) (q (ReplayFast.packedGroup 6 0xfca4a8c9510ed9297e235811694af37244d0497b92f63cda1b8c40906e129467628082948703fc7204a3383e60ad24d7c2870569263608181ff1ca609bc10a811b12d701b44b5495599e206ac6b048378bfe25523afc56d00fa0d22228c3bf135d0a46228898d12363a6c23a83ab052222bc214849f0e5a1c9441b875e85230a44468498d866e04d40688da711223e2c01a8ee092d700ec04149558ca2290a407c1230c6b02141c6445188a2246c31686a50c6a22bc4078923106e1944214847509421cac4a8cded1485203e4b588d08c6b114441b891b101e18d23b4c6510ed120de2ff88370866245231ac42908ea23dc1d2849f0e5a1c9431a8870901f114421e880f106f17f42ff8dbb1229203e228891b08ea10a4250872d0e4a1d7e73e887088a311f409d8451109210a43af880f1032094c72b88450bfe295441b88d7887a392a3afc4290ebe1cc45194891827638c2407c4290f161e2409d833704b23e2c0778035149621142ff8e7d101d1fee313828901aa094c09d8f8b01de03cc21e87fa88a304ec19b862d04b23e2c07789d508a203543b58e4b087a263478687fb05121a6c1e988d712a224cc1d382cb1a951fee01a823f0df3013403244519f1604ec12c80ef006a0cdc31688910d360afc0f486f90ffa1fec46089551496388c4a8876f084a17fc39284508df303bc02d807708fa10a4250873507561be2448c28514a2239a228ce7d11210ce66f68d9508fa10942ff83e50672114252ac3a50596365c24f4a5188523e2c09d825901de016c03b847d09421cd435e83ab1c89292e21989c11c7a269c6cd4a4787120e3417483d2948b125c32b8dab04e9290e2b68662948317fc51f43398672198a51fc3ab147528f62ff8a3b9bda1c2423e856d1db10a1614281030cae09d409d825913aa0ad40e08f1494670eac7b548e38296085246bc8e311ae0e9470e4a31886636ea511c07d01551d263a48636943f349c60884ab1a29287660d8d3f095634e23b0c28f0ec1286e31887658eca198a50ac14f022a01b40114a0d98d606946654a098c2e184c4594a03972606945cb49ff858a0f6c20f49f593ea34842e88d2693eb176c2ea8d1a93e7071c0e1868493e325842198dfb1b7527be2058e9893d706f40dd823e93d3080c4ed49e18806104407849df96960f8c57849db819e02ea4eccc65036e343a4ebc403082203ca4eac4091e15274e4ca816e93a3034c02c49cd82a2053411e49c7880e39a24e2c04b138700d403249c192c2121c2198dbb09fa0b7c6e4811293770a5c73f8e5d1e2926e607f8151041613546cd49b3896212bc1e4869c88a30f5423c8450935f165c78849ad843e08542fb820a8ef302346c847778eee1de401149a781a6018407849a388fa0b2c72349a1833a020a4cdc407095d18d612286349333109c75c4997819a37ba3a1c6870e8526560a68fe6932706347c7498f8aa63e322f8c4211d4d0f5e1eb85f092db125c4b6498d849a2b12197c489065d04b606e812c8e67125c399428381a20a0a23fc42d08fd0fa609e83e8930f0814708466b8b023d74335498587160e241788332893b03f409a8116875f12741d7872f0e9616f2141c139050525ee31286231c2637fc340464d87b219321ccc39905ce0dda4bbc627159925d609a8ada92e7087c10a85f70c1925c6161885c92db0f6c162843f0c3a107a4b3cced034634524b2c56d0ad21fc23f4c53d0fd235a24b1c76d1bda198a4b0c487113d256e16182c71cf52566161889e929b197423748ed84be10fc73548df9aaa344c2d48d5691bb004446dc4c302b5220623681168fd31fa43fe41f9953e22040fc8c4b030e2a92461c2c3058a10f419048bd9eaa366245dc153036e3dfa133c26708dd228624b83db058a20963138824913f10cc1f64899887a0c72440ca9f157a31a40ba8ca490ff0b0c1628f4890bb121c1f6485588620fb2429c43f07b60b14310882581aa107a40ac25f1bf91d760448b7c8e031f2416587d08d771a1c77c4669877e1d722dcc21104dd11fe23f83ec8aef07bc22fc5690b710fa62418f94873710a41f442b783320a8c7fb877d1042205435d8669056e372c700845f0aee214c412857913a21df47fb849509260cdc1ae83630d46288c276803302861b5c3808d7f059a0e6c443485383320a8c22f877d1fee20846e588151c0219a415b85770aa6104c24b8493093210142e785d50d2a3f24515885d06c60c6c4298a228aef06b47fb877d1042205435d8553092a125c43f882510aa27847d885a113b612f42db857706ba1a8a43fc77d1042154c7fb85cf0baa1a54351887f09f2374a43fc9db0826125c2498499080a0c6c4eb885385fa2204406887f10f63cfc429485d8af6216627b821e90ab1df47fb8495092620942d78f7b0d45209624b849910b2203c13e8898904320840d181ad139920864e881a513f120561408dca8cd319a40cc90088cd30a8c0cc82b10cd1117e151819908be3f647e7824d102a0ac47f248158332295c22fc2a303323fdc3be845f049a25947c882871f2e3ec47008dcb03c5117e0cc877d1fee0a8c40a8fd312ca144412d816f08be207e00480130105205615181991fae09647c8477d8efa06b40db8a2e8efb27440d989de88bf144427786a906c63f82151c2a303d6207c24a84970926126443a880b10d6) (ReplayFast.packedGroup 6 0x43c237832d06a238dc29b831a9e0b12241f282c91e0739041b44eef8a620c7a103c20701752b4e5698c8902ea32ca1d7c51f075d389e20880d31c4d3b2612780ee9ceb10247774763821a3b2401143ff8a4239d2092c60f07fe0fec30b8125114e09ec342857f0b3e1d8c4544efb8522240a75ec10314211bde3138efa8dc31bdc3704eb382a2053c1374c05834a3012723c0851d791c5e14b8d8a8d9f1c5c36781229c2b13e42ba4a1b8ca2184c50d4de9898e15d26ddc46b0231134e26985749a7f012c011434388fa0d0a4d1c42b1345288e2158f0293d3042c4f449f19e0a0da24d9c4891c99266e0a480b50dd61abc05f80bd006217c24a8c861076202ca3ebc627053634fa3e9c29b1bd11d561ab811280830b6c3aa80408f5b120c72647a980d60cd2020cf6900811dc60078e068ecb10a42504759881a11ba3abc7571256149444247578a42147c43b4749852e29ea38ec4810772266c6d64719877212ba389c3b10ee11c4626d856f0d730cb4280c19f0abd128623b84a086671654753407b8b3e0f32003c07b000e04f419b8501138210e409e833712c2120c2578e1509fa0b7c07880d305860b5c72681170f56366a003c501000e01ec09e84831c9a2332003c07b0872120c09e84af07d2140431683331c9e393435c869d14120f043d688c711961ea4003470b84fa227235cc07b027a120c19984390a0218b44d943e785960f9a326c13d0906393442f455d8afe0a5c34243338aba01ec1f4868d0872120c09e84af071e140472688d10ace109444e833310bd18d6241813d1c991576727807a87cf109423c83e4868b0a3c4c643338c2e07c429082450e9101ee28088cf020627a403d8345115a0f9c2ae89130bfe10941ea80cd0c2e10f423e87d90faa12442b6886f048a39f472387650eae1d64164844b0e3e1c2451d8e6b05ca0e3c1cb891b063a242c399806300c20cca2aec497087a1f643ea83d9090e36ec16b8e39119e040c32b8f6313d211bc035802301a601843268d9d1c6e083c2ae827687cf14041a288ad08fa247c711876d1bda0f9c41b891287cf14041a288ad123e09f403d843d08fa36ec2fe8950868b01ec28080d5049e367403188cf060b07fc10a900304310bee0ff8db7042901ee280847d0fae1f4c248833711ea10ac1d38305115a185c06683e712260f5416585ff000e0f9403d890b0e321c7428f8daf1be21c7c35c870b1236388c17282fb123e164c467834508ae0e340428a22868b3d8c03b8f23068a0c9c31a43e7890e10cc4f88dc91ec6233a182c50111ea0e9c23e833701aa093c4378525060a244c16585ff00f50c16243843313e21d5407a40cb8c4e0a4c78a407b88560c1203cc0d5049e03d2003c479084a0f541cb832909220b9c1658eb30e221c4c3848d950d5a0d141f380c9019601ec03c80069d3307bc2de470d875a01f43868e6a8e0f189c14d8e98860b0f9438e8d950e0e1d641824a458cae2914798c2751e27157419a4d93872e364a785cd9f08dd3be6384875e9de315fc78a49638bfe258a76dc089015d3ace1d383291d653b1614b8f349bbb0b146ee4eb98e1237b476d470d815e1af43864ba3974612ac5c44a5183fe0a3c5284ad7885a372456b4ea78c4e0a6c3424e998d1a3cda73dc5970bcd39ae1d6807d1e8d39a604280ae9cbb159c3314e57921a147c4784e538ca22352003c0070d8202f266ec45919b9391610f84f712e53906235811a9c73182c6dd4d3f8cfe39743424d3d85e6146a440c45911013376236811a8a0318b409d8501090610e42578e4f04b2224472680f31bf23e2c01a80d300ca26e41898219042a25840a584ff1b361354306494d8a3205ba474c4c3099614fa470cc8f1a7a05cc65d489589aa1344163894c8ed71314266853e8a030cdc12c876b1f16224447485010c5a337414885790ace34fc6b98895158e0a143fd88e09a7f34fc2fe862f043e3fec6b548958ace11f47c5813b04b218b46b98ac71de2225266ec76b0276096466e4a33827609645194dab871a17241c3476b84b2140419b862d11223e2c3b5869b050a1fec01a88e911c22b1c0ad8a9f043123a601a801b010523864b98a9f04291dae19b88e105021daa470c68f0a0223a42ff88e091d304ec519856d04f611f44b188e88ed704ec0778f8b1b4636aa280c13b0d92121c4ac8433066e1dac19b85008ed70b5c4d38e3d04b21dac52589b911c5140609d89c0807f00fc2804e31897e131c29f4319863215126dec4bf098219726abc48707e636f46ab8f129c3b12f43154dfb9a4a06b464a4ad7885a38546fd847e85bf0c4c3aa82de8c9b0bb4326434b8aa606821a3c34708820d2a188c31115ad38462d185789c1b10947284e0b8206195c13a48958b4618b434d82b91ad609ec2908963112909fe1768320847309fc11c8e2c9c0317d432e4dff81120de24b1c65112c537be25f84cf0c1937a6521862701be008c0b3823e9ba7167c1e74db3897e25ca6d5cf5b1c99368e01a8ca49b2f13f401e8db89b2306b464b496392c63a826bfc40508dd35a624b8db500da11bc32a81a09aaf13dc27c83f299bb07cc15f47658eca18ca652c06d0105312e7298e4c96fb13dc3064b4b99a206b462f4af185e20e3256dc48708dd254632889511d412b3666e81ab1a7d2b160488022953f13041054a63890e)))) (q (q (ReplayFast.packedGroup 6 0x198a1a2c24f0689266e4558f3f123118ce4838f3f114d0d262b683488c17229479f88fa824b28c421989610c1617f4302899b090e10a4250872d0e4a1cac38487290e1e36bc316849b1422232423b8a3f023603ec235846d01fe3c2c3eb820b1196049439986331ba2090c10a4a3f91920b2403b8ee31aea364c19387331195284624381030cae3d8c14b8a5704e9266e21484a1146217f4395899b147e23224cdc433090e3d8c6e48a51090e10cc7b18dc90e5a1c941518a310c0a17f4305895907b210a4504863304860c142c58e350cb610a43968725141218c428e872b0c5a126c34f857b0bc60e3c4cd8f3f1cfa21d24cdca3b114d25de1ed8f3c92a306a466848e38b263d023e9c4291d69199e12786671c9207fc79d47939e720852333c10303fe37da17dc24f05f625822b1c3a111e112ee1d883b511ed0f5e1d0890886f3232c04483a106f10f56772811a810f112c4884005885200140438fb8875f233472f891882db07bc1d740878e5a1c143928005091204ec21480871ec60ec40648e2510bd03262fe85ff14622332043c005010e093c09d80c902da0c160a888e282db020403f824f01aa05b44bb87af0fa505b6127830511a90326151810f00ee093c21486131c5e09ec0b6879301923acc3d5416d8ca2184c23b87350d7a1cb4392872b1bda10a42ff85f10cc618c40d982fd060202ca064c4290c2638bc13d8651010201fc03b84770e6a1af439687250e5637b417b824f01aa290c2448a31086638e44ac80c90c0a17f407a816d0cc618c402d865b036614944a8400588521284002872f0e961cd435e872d0e4a1cac6f687291be2021c09d842907ae11dc1ea43d7849e03542448f63118e0ed46ce885f00b607c40588ebb133d0f5612780d5148601fc04083d71cbe392418385fd1e4d0c1e25d88fb00c63672002c08702761cac24483d5000a3d8c46688d1118e0f14183400587aa093c06a8a4300fe020400284bb12ee0f5e3d787ab07ae231a25dc8fb0fc61f941ebcd9d00c2008a002c4770e5a1c943958ded1b2a1ca46f88221066e10a430986510cce1e4c70685ff0be2266c3188663058200c427283d70a0a158c16686fb0dfe12ec360800501791e4e7dd88cc87ab093c4b08a7905f6231a183c4731b2a10a42ff8f04810f0c1c043813b085239441ea86c5876a12921eace5108521cb439283ff10be040c15184891ec6020403f89e908521cb439283ff0e5637b43948e731e7e185c06684911cae1b1443683d50e3e0b94239843d085217fc2f885690c620b24331851d0642193c0308a110f26008a72bc1ef08ee15a41d746c58c5a126c352872f0e961ca447d83b503de15a432b8f5d0b7a1b141958e569ce73cfc21484a1146217f453c861709121cb439286310a3e231c47d81031ec6195c24b80c89ca33cfc30b80cd066e12444918e511dd62452728c497091223440818f630cae0322622c6c10dfd1e6e23983e48f2f0f7c1ee820a8deb0cac3ac838c860f021c09d830711391b16237840f146a19fc0e5867c860f12247b18077085222bc23b84a1076a15a40f78735075e311435e88a50afe02bc7b5808911510be61d08eda810f04ec04386170c1e18b4504889d093626ea064c48907b237844b040878276021c21484a10e5a1c1439287290e1e36bc2d18337092222740668f3f1dd623544668961146229e416485fd118e18cc1d882431dfa232c79b82e51d023bda043c13b0546126c2448f63020610a425087290e1e36bc2d183370c5a124404380cd1e7e3bac06489190fa21f3c32b89bb081e10642378f37069a242479a83a11dfa23ca064c103054612247b1842909421cb4392862d09360f6421989611462256471c835706a20d8c2fe846f0c62195c32d851d0d3e1f8c71485910bc5021e2448f63010201fc03b89e90852128439a86bd0e5a1c943958d950e5211dc19b879d0f361e5c3cc80230086034c18388ab1ca217c42ff80310c6618c427082f9019202f435f86c50d5e1a9c38186f5010e0b3412383b11ce50be63cc879d020636bc2d18489066e124417c81970a4a3e9c4528f6911510c1e3cc879d02061c143928489085210cc4b08a3114f20b6416485fd114a22a431983b105ce090c183805b01e93ee61d884a49e830cac7a042d987b2125419583bb0b1e0b62775c42909421cb4392872b1b2a1ca42ff8fb89cc71254731444b874202243878daf089e112c7754fbb83fe12247b18215043202048014fb99cfa0be43184fb1865611427d4c49506560eec2c78d890ae215bc7144fa7874202247914ee981123ba2020c08100812b161ae835307090d0e1648342811b02345624ee5891211ac087836e8a0f3dec77242f988ee10a41ea8e510be21c7c01884e10a0e0be47d0c52b059a1cf637e873c9f3f02247c44f6f9ede1a027cbc72f0e963dba7c8c72f0e9615da772c3a11dc93e3e0448ee69d770cac1db8f6b06da15fc75d4f7b87fa0df274cc5691d313dbe2bf8576861301741844f6b86560edc78846cb8d9636bc38a87291ede0de27a4c4950b1e38a2785c3a108ea127c3948daf0e1e3d2216cc2d91e153da61dd832b0b1e12541748ec71c5215c416a8d889c53136c6cf8e289ecb111424f4f5d811236bc38781291eca3b927a4c3291e8f02247754f3786560eec7974f358832103c2048489092e) (q (ReplayFast.packedGroup 6 0x11041bd46cb811236bc387834904f61a0c2bf8ee6816301740f580b08d8f04ec16c800511a5117e1a4872908bd19b608189b88ccf10843cd4639887a269a31bc43b1bc916262158e24888f0e74223455d873a3bf2283ce1506d10c1e21383b101120c1a238c4071da109c6066827088bf02241d08999094a111422083f5024e3b546ff437b87f20dea1ebc44509450dee04486cf06f50de630e866885f7398c20686f51b5a02141c7850685f3167c33442d988ee0b64002813b05f20bec30e865706e60de422f86f686f304ec16c82f9000a0bec30e837907ae122408184970cae11dc06684710b3e3dac37a84bb010a141e36384a287af195c23b83730aba0f5a238c2d90cae001409d82f905f6187423b837304f61a1422fc57f0b3e0f5e23b890d076a3e44251437985b2001409d82f905f61874457866908ee0ed47cb84a286e702241d08999094609ec39486851b5e1c3c2bf850685f7040c24482fb09361a9432b890f1cc6103c73f42fb88ee126c352865701120e844cc84a304f61ca4340870f1eba15fc7bd42f988ee0b6474182d90cae04ec00282f9066622c217cc00502761f7c244810305b2125c32b8977093603344dd8759081e188c312890f08de19ac19688f909b60f142b882d51e6a0daa16cc00502760b6417c813b124611dc1da84a30e5e1d2c3f187e505f60de448842fb88ee0ed4251848903de11c217cc2f905f6386c1f7875b08ee0dcc6bd8df50e5e22bc3cc879d0e960ed41bcc32b091227a47b1807f0102008c0f7845f05e202447c34373922a19b41da863685f70bec23b892111620ed41a1cd770c6d0be61a18e1b05f10d0e17d899a860f0b9c36542d985b2035417d862104ae38aa17dc2fb0ccd0b66183813b0206122400282d906e60f5c1f7891106560de41a143d79012201c4a78fa906560eec1bc8f490ae213cc2cb85e286e7249421f8477091222cc0668089074219ac25188fb0e521cd41e2853b1b5e1c3c35e8ed705ca0c8c02d8f2285b304ec0818489000a0dcc16c83ef0eb60cac1bc863885b30dcc2c4810309120f844ac82d886e7266c17cc3ef06e611dc24483d70e521cd46bb86bd1ec601dc17c499b88ee22c413e89988f9f0e841a443078276126c34f87cf060d26661d084a306921ca23e7c257091239247b181ff0c0e02040ad82148a03176c2e7836a860f04ec24d869f0206122428084690cb60fbc18383438c7224443f289190fc60eec6bd8f491ed21cd42b8834311f518e623b875b133237d43e787d11ed218e24ccc3bb0f3222ac3ce8f491ed235ec2b888a50e6a0d0e1b683b10d7a01dc1a18ea903d239a2183c13b09361a7c1f7837308ee126c34f810309120f5c39487350cda1af44f4825d060a046c03b807f01020be40668df50fca008c33580d3060d0be617c81eb10a1140609d849b0d3e0fbc280475b8eb62422336c9191aee22aa1ebcd7b07ae128a280c48902061d64280843f020612244f482a304ba0c1410f89771ec601fc0408e27004603d40308ff50c92103c23783270cda2424488875b9bea22a2336c4770eb623ec33688b28eb711dc31c8d7b1bea1ca4452870f1f3d18e64558fc111e5140631c863f0c8210fc081848913d20a8c3038603060a046c4bb858b00fe0204713802301ea013c026841f0a36118c702856f0a011d662cb83388cdb0334335c3a10112109c24582e70e521b2c38787448cd30a5c78a464f8b2a1aea31bc729094518ce16382c306dd0b663ef891705b2243a307cae701462e621fdc66d07f619aa305cd8f039a3daa2f8c32b15e109c630c82708b1322c44928df5122d11c639a86bd05f201dc7b1444d8c920ff62b4875a875f1944044899686f3196c2c4833886931c3c6d780890252049c1fe8d808687165c1a18338868b11dc251434388d20eec6d6858f058a367c2b8836709e6179a19cc49506560eec3ac8dac824b06b46464123883608fa064c03b1dc1021e21e8f5501e9001609d8005010e18b424d86a50852128477d872b0e5e37b43a5812308ee04941a1856706721f5c064864f0cc50d0e21484a10e5e1d2c396872509363bec31686a5024a0ce444e83ff10bd0ce624d8657052e15e43408dd31d1d049646483b50cae0a5c7b74123885212843958ded02460d1406488c91ca611dc72e4123885212843958ded0e1218cc1d48123133628c44b085fd0685048e2b383a908ea17fc76c40878276001409280870246125c332842909421ca4387872b0922035419986271cbe0ebc232864f08d223244cc8339118e113421e87331c1e0de2091c08702760014092842909421cac09188c914822332091c5950276001424d862d1376195c14b86810be23d8c22b84710c1e106421484a10e561c243948daf0b46182c52088ab019a0eac03e8349089a0ca40918909010a36aa305c491114e23fc0668eea8be3040c14b865704ea067c2ca868104e618b424d89bb0c4a183c207841d0812125c21484a10e5a1c94395870900ee04444d0846f001200f401d80351ee20c9c52280f50486083c31b816f0a3a19a428185d703f221a44338475074a0d22043c13b000a049421484a10e5637b404388cd11aa232423b8836810f04ec00281250852128439687250e5637b43948345141218cc4cd85f10bfe266416486310c16147421e86690bfe11d42b68837010e) (ReplayFast.packedGroup 6 0x34c4e38e970d1a294452080bd03aa045c16d846b071a0ef43aa83cd0102401a3aac13d087203c40698f55118600f450a43bd9d1208740fcc1a1099e082a05ec497027a1dac4f0848307d201ec339806b1c9e10e407880d10cf2034c74b868d14a229043aa80bd0a8a3f8c1de81f88eab02041dc89d303f302540f040bd827a2904727876b08723a5c07880d307d201ec34884831c9a034424b89e10ce601ac3468a51017a0f3404a8f55118600f43aa40bd8906126c1de8ad70af207e405e86d58eae151a0fcc87303f205bc264820b03f205bc25e84c90d83183410e42df88fa1d7a05ecc691b02346a03dc13d0ed610e44e38f0f1d2e393c2418e4d07d21a345288a41022e11b434280bd1b9200f401d808105be0c8403d42df9d12143410e8a9f0a7d02f609e876b0906045c2368101087203c40698e4f07d21a3452884970cda0b7c05e85fd043a052c46d89ee817b393c09e843901e2034c24181170cda03bc6038bad181e304c54080b5042600a405e8bdd0d82063c36a879a904b125c412476b890604f408b8101027a044c3b580631d0e020a3a8c0d30ea11d5e00387568ed704f4089813d07d210e401a89c500ca034c027804d092e26d43b5841e9b03069c66448e9897a37a23b8cdef1d5d1dae33b867503c91d561f484971b1e045433c8d8085bf23a43b5811485b710e409e83e9092e25844b887550cf2360416f80f1022a0b6c16b42df890610e471c8961027a0b7c5204755890638cc3028439027a25c471c896114821dc416fc75505bd1dc609e8439092e3c3c07886850ee2363e06780d3027a045450a814d03bd0bd6186804f05e90456241813d01a6301408a4d81829a053c0f04d7586ba15e2602c0cf1c4d2f3e2aa837f06692c7e21e80ef01e6044c08b80630d9f105c36748ed801a082a226c44d09e223b258ac3a30e152c4e07580e3083d1c66240871884a7094c09d8e2c95e3096409d82b895cf18743448e7e8e731d3426d44b1890604dc25846bb8e72194c35d4a5785b226ca528c68907d1291614f8e9a948310e46d44a3f81a2284612e8dfc85170a2c74d4a0981a601846cc49cd8ae2136a4e0c60709de1912390c2c10e4126e614081a0934f13cc17049a184d6378a4cdcc0517d926660d28c00929f06dc6084793862a1e4a0a1cfc50285243647a839d121522ce009800b00c9203e7bf81b903562c4a403c3e319351f8e0178033179d1f7e0258e9b01291e6e27181428f3305cc0a1479389e6150a3bcc43d1bba008c030831c8257165c2f44105820a04aa0a0c1411f291d6e0798f1701dd0b5e4e082d714951d6609d86c88183030462282d08e9f05d40c38ca88e8b007c0088082801f007400780828e6716b42d98d708e6311f419483930ace3d3425146cb9eea02ba0c2c1850d951bf637e8d210b56346237ec5af0b5a356a11dc9d5047504e606881391ea11bde27081450d8f0b3437e86dc8c8f1b1c32346f58ab60682367c46d01fe389a256c48309591b2e5ee8bdf03262f9a097c0fd025d1b1e0d681b7036a2d1a323c647036606e458a464798d606c458f41858c8e06240c28c188c8f303c0c68c08894b146478c43f58e1e36bc7a343d788ea0eac25143778e8e1d3c38787310946129422083f506ed0dee1d0870b0e520f5c1bd41278e52049a2aec483027e12c229cc6570cf9148e18082cc889b097c7c943fd8b0230e21fcc79304310c262c08b88816302c409d82d90e2635ec4638a7911990bee063841b101d077604885f083b7035431083f881630b6409d83490d8e077405888d10c3a1cb438282fb01aa095c18481db118d0bee0ee813b06920b6417d859f1ed6231a184c2570b3e0c2475342fb884e11dc16c813b09120d2436381dd016223441da861d087e1cb438287291b5e125444e859f05f6119418480e310be107c02e85231c3d0c2623684650b3e0ed430e813b0f561ebc21f849509120c243bc841f019e034c72d802286131954213861d05ca0bbc1fe86490a3a0c221fec7ab0f5e381217dc0cd092a1a1413d8e9d01f60bea058c32b11c61ccc05841dd85b204ec46a86c70e5637b439483491aee227422683fc83b7363c7b581db03ba08fa184c30910bd0ff646882570c4210fc24d86a108ee394c1fe8646889b0cac1dd859708a20e24058c8c7010a0ec4058434986920e8437a43f984ae27321a4c2d90d9e04ec16c83491f46233453c8713118d0d2616c813b0f561ebc04486c707f2187421f84890e521cac6d7870f0692112c38586cb1b2a37b413d857f0d0e1a14468846508d211b423b855d14f2233421085390dee19bc1728745019a227412b844c8def038c0708eac8a7314e42998e128abb187421f88c70aba031c066866f113a095c11f816902ce0bd21fcc3f90deb0b64367c13b11950fe63678fa302761b1c16c83ef1199049e094812707f23d92367c729069209ec39a86bd0e5a1c146d780890d8e10fc09d82d909121b3c06a862104ae273411d823f0dea39e4323851d01ea084402d804d056e3e9c055885307f201dc7368dbf00c6231a37ac2d90d8e04ec39483490d9e095c310827b01aa08fc4e687350d7a022424d86a102ce1bdc37a88c68e171c3c6d78f8e8def022405846f5887e12241e2887f01ea016c03180ab1b363c92058c7350d7a02c442f46cf8e1623521bdc4a3094a))) (q (q (ReplayFast.packedGroup 6 0xc221bbc7f10d421a243f9430985161ed423b83a109461cac384875f0f910af61618960844f132c00c825502dd04e623a83f6824f1d1c2bb40c78196049c06382d90272031c09d877e818f04e43da81270022008400f8019018e022470d877706121e041bb878b044e0af43bf4377884e1b14394870f1be20ddc385878e86ef18641cc43098f6a031c04481390032049c1d08e1b09a2132c404878b0eea05bc0f8870b0f1e16842c0837717f216ec0c0822718390af60f986950579089e12f877e818f006400f8139012a1ed4093898b10a6031c38582270f4e262c4298b8b06f616043ce86950e6d089e0638019003e04e404a898b10a61ed41d084cb02de2de422f827d044a1f9412f8b7e818f006400f8139012a262c1618b81087e0044063896d13fe089c40484b10f022e14180806514e5031e00c801f027202544c58853004200443bb8127018e1c2c00c801f012a26243da848d0f1e186411388090f020b9c21384010e3e1c543948f890882122a113c78f0f6a1344265878b0b420c2209ccd7d024f1ed409387bb02721ec41d083450e5210ec26a84cb0042007c00c82270f7e366445080950ef6082c3ca816f01121f3c1a4875d04522de2113c70f1b5e3ba41fd88950ef504e63dd87b502721ca4389413985ce0e84387813906fa1e943d74139810a02243bd81390f5d049e40487b10f5e1ed41d082c3003e006412f828b12c204ec04a877b0f6e3f74044812708e6214c5bf866b044e1e52404c3c510fd1e962bf8581051a1efa1ccc58107311e362eb8c348e17195c24b82c707b6040c78d42538e560ca477c40cb8f7a1ed41618a550f1a2c7c3ff83a112c21fe47d187290e161f3c06587a504fa202414287e0819715fc06588090b02200c12987e0963f18d43de4a558f7a0a0c3f047f58bfe1fd24b8c09501122e2a45dc5ff0fed209626a80210ff62c7a3c2cccd035a31721ffccc7035a315a1cfc39f08520b0c00883db00420b1400f801912c21e147d1872d0e5e1c94382874b07fe1ddc3aa8e650b021e04412878e885f1344261857487e310bc1f84825887a20921e3c3c71171225613d8e9a885b10b44b8480f88422952344c7b509a2132c2d185810b420f3c6b2428d8c3a1a2c146463d9176203a258c43f0022006431e853b00ca03da24cc43709320f6c24180fd09621a2444a4d9d8d260fa26ccc0d112d90f261e4887e9b2710dc3498e209b1f0b0c163848906cd25de2498483020625da3e6c10305411ed63e6813b0f6a040c089811709121d123d6c13f0f592c7e10582c309aa09644b083f89333266458f4119891204626c0c4570719338e2f98e1d0c193116237834d1c692abe235836684a707cc129449d890e12724f0c4390d3215721fdcdf10e1e16041d183fa8d5b03444f044499e3e1d6211cc24d0471111e22386ad08923c72252cdb109490af614082bc8e7711642af430797ea06345ec412781120c1c3e781268a4700b429145878b0e157a144c289047d1aee30e86bb1f251a9e0f98f528b7f13c430685438992150a293c4ef0b7e15d210dce010cba17e410d44e589c20bf42d582cd0e7a149a188c357062108d620f82351299051e282852b155e1cea033c03d1bc238d2022c14700ce011435340c187c6139405a856d018130ae4ea8f928fbf17843524145830605120e6c03500d227140e687df1ed6020a0a2c509060200b427286f7028a15ac7cd48c583562312601c5e103e923160db8bdb0ac228fc563866118050d7e1af803107c623123efc1c90fbd2bfe0bb850900923e72381ca311ec11ace38186b300bd28fe51f8aff03562c2a58fcbdb03562fa256bc3e3185526660db899893a714244e94ad3835206d45ed4aaf95b20512520cc37060230a251fc1b903523002439c873118323040d881a315fd23064398bfd03522c0245fc4cf0af521ce45f88c1034621ca462cc450189230645f8bfd035a2f6a45fcf77117e06cc0d18c00917f2ff40d58c10917304f452048b588763b4a457c07d068f15b41a3475f86521d7a321c43f0c3a1a1c35d8642891f10942ff8613091d0e667658398914709ac7604819887e097407a47a3885617fc75247a183d639c2365c6cb09451d8e06889e103923a6a2abc135147d0cd62ab83348e6f1cdc457475987d201ec34e473795a622e43ac88c1155e1cdc40c47598eb222fc56988b90ec622d4165849b07a60eac09d8c271e1a01f458347638ec60a2c40c4763887a04ec31c8ad708b204ec0898ad311721e843d188c504be03bc0798035019e228c140876295af1e843d1813b04b22c7a3acc75911452b4e244813b1c9a228a462caaf09360a444624aaf918237ac00388c4953f10ec1914a51891236ec1b7423782a2053411b452389c2148a50aca151892060c5694a1582a6063c56949e1826a369a4e9c1631f3214a246dc419080e097432548c399c60c04557487397fa06945ee4871800a001a3b5c29f01261a14234846d071a106c0994757819e2842038cdb50aa601c40d047558a423a121dec151029e09e2096c0fd025901ee03d83e90d221a340fa407b87d21a34348807b05b707ac0f78870822b082c1fc407b80f602f609e811280f71dac09e843901e20fa424b807b0ce602f40a5803b11b6045205ec497027a1dac4f0848307d201ec339806b1c9e393421c80f10cf2) (ReplayFast.packedGroup 6 0x5944fe80011396119c23183d9081a103c20884031fe63fd46db84ff1416281450b864907c618bc447818113ce071c1c681c3128e04cc044884682cb00044e58213142e3fcc27d8661141d017e27181770a1214aa000c00100be07d450c805f0bae1a62051c3010915000602f800113fa0ab44d8402b88ce115408d400180be000437489b0800300044f381c308ce119413a8411038a04cc4c8840d08c6071c1c68a13081e27cc4cf880b105620d40c68581141628642ee8830800300041ec802b09da139c2718a05141e282c1718f61035e25f2015c0010056072402f402b8056017e0d689f6805705cc0b2802b140a00cc4c881431426072c000402b805625f416e86d90e4600040b983d900be028c4af8f6106263ac45058f0706aa142450b8a0f0c5e14a42d285b31426072c4fb40a38146000216ec001007206be4af80a3812e028c4c881c913ed017e015897d02e6281c0d7803900bd06be503897d0db21c8c23183d908aa06bc505850906220bdc4f882dc862314ac29685a30b6216ac3178a0f1426285c0fdc4f71bb106be1ec8f6100bf02944af402b8db21c8c36b86b102e60f6401e81fb140e06bc5058f61134e257c17b802b008e017a0fdc03d07b20c441ab8a0b1b2e0b742848a1705ee18bc29641af87b20b8c507803d0a1216c4295852905ee18bc7838a1682cb05941ec81ae80030f6400081af89da139c27584e3140a283c50b8a0b05c625f40d789f70ba61dc431f8a188003000436e86d302cb1e6401789a480032804112817307b207ec37386d100023a7c0b28a0b096a1e64019802b140a3d844af400182e60f6400080470f321e6c4af84ed14163d8450241fb9402089420782430822057411f817308ce11941ee83df04ea082c4fd86c3097207ea374c2b314310f6e01a83db07be01a469f46c58d3227740d589ca8d3306dc0d28a0e8d13100c6bf466b8cd606e40d58b288cd72d1c0d48cca8c6f0ec41da892a8b770f6456d4587998235bc0c18ae08847108c721453991ea23e40028826867f0eb41da8928867b0cf45b08d4b067e354219ec5391ac20cf45b8453986760d045b3452796a22d5419d8b4e84d31b7437481fa84cf09a413344b193be2d0224cc4831e55123623b84291be63b0a1f3c5ff07cd0b3e18082ce891700b437b411f88fa047a22fc6550b0d113630e844c888311d4407401d803e0072216c54d0a4d100612c830480e701cc78943fb92b600621fbc1ef0e190f2623e8836873f1a5431b401d803a3ca20b4c169047d0e6624484871b710df621c843f0d490106242804086f70dec1be8c6702fa32221bec17702e2344a1bdccb319460624624425384a60dec6c3819303222a921bdc2531542327c0ca8caa84a7094c1bd817b02fa2b221bdc253156e060c682425382f206040bf8abc823f0e5c3af40fb905a17fc41940cb8b3e1daa00cc019019603e6008801f01063e2a065c0f9018f04ec4d9401981f2032c08f80c70c5a1ed426a801f0986006407d87d912ee10b432b860d0fa217fc00380950f9202245d583c70d3903ee06380cb0c5a126c07c811f0f6a007c00c8477000a02543b2808907421cac5c587090d3e1d7c38587c881f31ebc09d80c70196094c3d7837b01f21e543df80fb0d321ee43e9827b03e6093415a40fb86f613443df8253018e18b43da84cb0f761a6c2d08581085a18b426a84c30f6e18342ff8c3e81f31efc16384d109aa0f6c79f87b90926197407c80fb090611ba1bdc0c70f5e18b4412425384a60fa43dc4253818e032c00280cb023e1ed400f801912e1032e065828b04a50dde12180f2861308441f94253819635f43d74227849e1d82093c5ff0fcd032e3bd80cb0efe0a0451940cb8f6a032c063878b0f0e0e7c3ba40cb8efe1eb43bd40c78196031c6f5812704a61dfa093c22706ee0c2409387e486ef1994063825301961ed4268801f0996006418483770d261f742d08581012a02241d18ba286ef0c241bd87b501120064129801f012a031c06582c306ee364c1e487c30e022e7a1bdc42d018d0dde33287b509a2132c3ee85a10b022ea2184c0cb1bd6031a113c0cb018e37ac3d74127818e2b9c06540c7818e1ee406581271002376c3ec4127818e094c3c387b5044e0c243fe83a3162a049a184c0cb018e1f643dc869504be3cca113c0c70fb21ee412980cb0f6a007c00c857f0b021ff4140822703e602540f24253818e094c6be87b884ab01f45b24253826e032c55184988273064c0c68a8c818f031c06587b5003e006418480950272095412943738c3a1a1c29c425386e611dc1d0825306890dce3d98e830fe5095623b8373074219441bb8345132e1cac384875f0f661e7c12a87c886ef134426187830e8a15ec2b6807d15d10dce044878306e61d142b6807d16e21a543bf437389a2130c2bd40998b8617045b380991a3102ae39a86bd015504e609c849b079e006400f80950f6a0e8426884c30ae60df41bb861d0cae0e645d0837b0f161fc423a837286f70e841fb845f06f609ec77843f78ace1e0a1ccc0890efd0dde26184d10ae6126c1e78019003e02543da83a106ee1a847478ba501121e2a09cc49b079e006400f80950f6a0e841be8ddb073202243c1878b02721e3a1ccc4c309a215cc1d0896517410df626184d10ae61ecc3bd87bb0112159c5d04309818e)) (q (ReplayFast.packedGroup 6 0x14542f546e188b6398235acbc31a1e0f8c69244918c3a1e54301879887ef0f8c60543f587620eac4774179832605e45fa4329918a30f2057c1ef00fa022419480af07ee1ad422283f4888f01f4370442b97622b5c620423d8c42035412b823c85cf0b9c2158491019a185c2238eaa90270224409456b9502303c0c78bdc84ab0eb42b58254927f2a046058301181d24f605080a714c924ee0528ae4874b23e41d389048627231454342478626091a1c9c4bd07250e461c889008727131c2bd439187220e941c988f0859f00b4167410589123c0a06bc0d702091f3607e87cc927306fc162814f037a3db2039c38100e50e4647a839112151cf671b873c90fb22241d8860b10f924ae1d58868925313d40ad800900f23f8a493c04f104523fe22d8aae8cf73fcc7fa84ff0c89155622c8dc08267034409945138aaa144c33d85a08be30f442f883d289cf144427348d9806a1be219fc3b3067d22fe09d8116916f0c0402f48a1854e266244ac3a7075621ea3cdc3010f35208e07480e1083d09f613e882290ff052c70248479d4604ca3d4c1110f521b1a41ec26d0bf2082a02ac03106761392028c09500a2015241dcd8b0dea1a0241bc40f08ca19f2412c0b70415203e20786c68e7b146c796405180a20252166c167101d0396026803501c9017e2768033059a1cf402f481784ce1b5a363c111021e11ba18bc14f1b3e1bd2023c4ed006605d402382ff0d8e3eba186c5531c1108d6019814281cb0394032830d062e08d231bc3ab0c6d203e5218022901300f465248018b4a3eda3f9cf6306951fc607381128fcf089474f43cb85ee0f2a2c9c13b0d4d0dce2c983728fcb240448982cb11e91f3e48f827d11591efe27081468f73250c00389568f6f137c4e947b595da2c141f18b0c8f6713046e747af8ab619723d6c80b048a204a3d3c8cd0bfe234a0bdc17b189d1e9626088be82d318a40b446e18ada2dc2138c27d04e1160e28581630dc2160a060c03101811e8e5f8817517bd1e763bb83668eeb118c3ce46b98e2a2612345c65b0d7119663108774859f138416742898c4e0a222c0c6590b0107ee2e081fa889b1a2c226401d80260072020c433008102662e28098828f060c0a346bb8d0e1aea3cfc41718091e7622b8bce8f37138c57f471187221e8a2c5cddd0645109e6cf858b0e21047614f811c877b3a8c1de4157942a055a162c2c5058e109a08ec11d1c75167e14d8ea7046e167a3ccc9870f2b167c33443bd82120a541de808e8e73367c39c474d8c3e385c6cf874c83bf05340a781de8b7b1b942ba43b99c2e3e92149ce6f0b7904c624083b91d15036e3138657052614a2065c29f019635e400c80da81970a7c0658093083a04c23c7cbef181e060c540478b869a0d6c23744e58a0a13922cfc59f0032381a3c3c3310abd1e0e5a68aeb01422d9a3c0ca47079d1dee234846b04e51b2e0f786ca8eef15bc4e644a189ea13fc3244427871a00621cfc61d0d090a0e46c88ff073e0a0c41e439f873e24f43bd893f0eee24e479f8780873f23fc3bb89390f061ca42508345084e0e3c493839f076a24ea3c1c283107a1dec49f8d770f0322dc11c813b11fd1dee47f828511b11dde47f8f8b112200d404181011bf11dd606a825713d51dae147825113191d963b281b703722c723b2cb69036a323a3a3c45b04ed0ffe1ff81a50e8d150e26085428ec30694662475d8eba25445a6407588ae116c03a475f968206a4662475d834606c459e474787fe068c63347238e4606940d68bfc8e472f740d18bda8e3f2d2c7a581a318e11c5616282c7070a0062387c70f0e2a068c0d98c5a8e2b31ac0d58c508e1f06b40db8a0c8e1b080c6eb44798b2214c42f5442388f2108a380c5970032162a37bcccf0362068c59d46f38de6260c0d489f88de7068c0d8897e8cd719ac0d181b303622cda374c16f009a39d236fc8c51835036e04580da8dbb231460046d98656163a36bc6f508dd1b4e0f480a9013a183a368cc3718520bf461746b1897a3afa34cc10304e916762ce86250cd10c1e34c830717e11a6634c8c1902e62f9a34cc17703022f7a067c0f3019e26b2329c3b50b7917ce32985f30d0919fe10a89ad022e00543364651876a0eac44244b3890612ca2c0c2050bf506462c0818b032231a22c0cd05030e31e229fc4af096610dc34e452d8e5a1c943958d95084e199c18086308533034409a80f0815702ac7d142798cae09e206ec0dd0532023a295c52b014202a4539452b9502027c5bd45298d0a172c33f45079262022441d44eb8ca2265a273c4f50a7d047632986551c0e047225cc00d00c912d62f0831e8917141c2bc43db84ba19221b7c9a914b20f8c52643138de61b7a188c4ab0d3d05961178fe2800305944fb83110002272c7bb81b3141d0c460b289f7036225f216ec411080603d20b2c0011396119c22a8165035f2b1c08d4165942e00044e5846708aa05945058ffb023505964d28001139606bc4fe8db7140a0f8c0b2895f0052103420884030a3a0c0419080f1055a0b744be8f77141e083406089fa85bb0f64231845500ee01f44938369102e0dba0d7c1650822100c12180f482cb00044e5814b08c60f642078455080605944fe81af07b625f44d28ff31fea36dc27d84ff14161924502836f141e285c31783e3068224f20d7c9a51322) (ReplayFast.packedGroup 6 0x441de4637802218da046c01101191cf6008873c859b004416647f7802221fa18bc011062d1fd60088846877300441dc473980221ce208ec01102391e76008879c884f0044213474d80221d323bbc0110eed1fb60088e1681bb004406e408f8022023a3f5c01112f51aee00886ba8fd3004475146438022190a3cfc0110f3d0b5e00882d68ef300443bc47e180223ea23eec0111c511f4600889ee81bf004406f410d802204323e4c0111dfd1d0e00887428f87004470247bd802238da3ddc0111c251ec60088dbe8eff00446cd47458022367a38dc0111b41136e00884da80470044011471588f6258a269c4c509a51c2e5458c4302fe314a319c1b918f631340bf8a948c2706dc3098acb02e62a9a309c18b02ea32b22b9c573036e29bc0c58b548ae7299c588817f162d14f629e8c8f034a33ca29ec1b703563162296c1811621147e6aa8cb5030234e226cc1b916c50b1e16381b703722c6a26ac4d5035a06dc68d44d5991e06cc63444d183563312265c843000e254a261cc95036631ba246c1b703722c5a228c63d0382191a217c8a10e1d0fee21f864887cf103c20a8de2878333ec5e083e319d10ede2eb8c7c85cf0b9c59081b9192d0b9e0db81b516e10b1e64581b516c903160dc8b06805f00bc06242c585ce2132161c2c505860e5c1d08940858b0e8c1d683b512690b0e4a483ab126d0af666481b1166909e64628c2e82db053c0a8810304f104de32b8ebc81f3053c0a58f4e815b120c09b8e3e803f11647ab4019843e0864476815a80230af400f80190782130c00884d1015a007c26884c30aea0fea056c5730e8a1362010c71b07cd007e0108019058e02b400f80f90fc21f443e485ff08821f0c22880ad00421f843e885ff01f21f2426a84c30c1a13442b986a51c321f72093c135022503e64cb84d1098615d401080ad0d4a006426584c301f205b46c783b70a7a0b0c09387e0858726946b58d21035624cc67a40f9804202b435284d5098618346b989a51a5624cc0d58cfa803f008405684d5098618343ff87f5003e1ff435280f90ad235ca07cc42f003f265c00f40ad815a03e401087ff0fea1354261860d0032134426582c3132e15d46c783b70fd10b0e056801f81f200843ff87f509aa130c306801109a2007c3f680830af601f45b740f98ad215b43fe89970fd902b626884c30e2a15d40108011003e03e434d80ad01061dfa056c4d1098615d426a80210c1a006416184cb0c6601dc6c7838f076e14f40568d731aa235ac0b681270ff20f8c5eb41278a3e049a0b6c0211176200a056c0210ad2201440187f70fd6184c24688bb1f4614b42bf8735058a1af404281b3015903e626884c30e2a15d400c80f91b1e1c2c1db816d0ad21eea0b6c7bb00421ef423b816d0f611c564cb80f887830f0438a49a791be25a638788dd85662662126c24d041513660ad84d88c67122431948539a4e1f660db8c70804300841618019058e134426187d9091218cc1b483bb0ae91f6601084d1098615ec3bfc8dd09b318f44998646892b10fc4b48f92804309743a280210912006424a88530022237433f4021803200843a2843f09b204ec3ec80b10efd26960f787dc92ff25fc66881ab1a4d136609e87188043004401084d901161ab24cfc20b0431128e2b584a2932f00641dd87158b2e1c524c8c32d0dca0d9a336c4891dfe045c26a866d07f126364b0848707b2125c081865700ce046a4c5c4a1092126264f48489003a3c247b144a18c0e128410f4983822618e44c14987851e380a367c4870866258412c8f8b027610046e482c301e61b3c71e498581a604524c1c0811dfd11366ed825b0276224421f844d1fe6033a149c5fd0cc20a4a3b4c4770ed10ef60ce83bc8b5b07a42d685ae92ff068c0d98cf891bf237c64b81ab18bd237e0d281b719f11bf665d817515b9187e37e8d291ada16dc6b245b58b6a344c68d85a71a3916d62da85b10b56348a2dac61f1a2916be46f85af0b6a359a2d6c5ad0b6e35721c8c563072125f64148005120925de0d58b8e92e325c457181b9172525c60db81b515d125b64b681b7036a2c2a4b6cafb03722fa24b2c1a315de0f8c598495f836206a45df83e31989256e196836c929f256c0d6894e92b72f740d98be892b306e46934957960206b457d45998e1e191c03681a10dea1664753495195a63dca499c1c1037e0b121f9c48507e518de4ed87788887110c138433f8c6e0cfc49983a71281251e07f89ac9097121c4ac8a4a872b10ec1ca483f938a07923dcc18117dd03de203841b01ed1d3e3dc884a8ad711d4239828285cf0a4441f41878756251a0bdc56b030e29f40ca8be682e305c4173874f02f505c61738a9b02e22aa2173cac30e9e31c20c4c08905cd061e2b58189030e2a12390c4b901e918562a685a08c23185430887208973005425c4947876a20fa494c0ef006e087a365c3b50d952006303821e8ac70ec42b1421782a2085a08ace5501de200400a89ad1fe6130408a480181e610f4032800d006e26b230fc5a51a2d0e5630f8e92861336dc18440af872a02ba100c24f04011dd67fa892889bf137c400445d88ba1dd23a6c40f0e9919fe726867e819f392c067408b81260064045465b8cb63c824a1cf4f0696191a3d0cf750f411e564628c20847720d4002892484030354100823a8a2b))))) (q (q (q (ReplayFast.packedGroup 6 0x18f44ac808300de291c3c082c3058b0b140d581b718ad0b1667681a519150a360e280f70242059c0e381bb03e60acc14682b3055e2134494815b097a059c0dd83cc851b0c4c51f88c5170e027c01d8279010601bc3c040f782ce06ec1598999038e0b14146812102ce06ec0f982b3055e36dc273884d1252056c25e80f7079b126446b8fd481ef07140e380f71cea22f477a89f307a2007a162c12103e60acc15782c50d36213421f89290eea056c1bf83fb097a1ba2162c16703762372138ca8b03562a52097c977140504860b381bb056626640f98697056612cc7438545038e1c7415782a902ce1a4416281c5037636dc0978a51158e0f3409088c5186d04862a285470f2a0c4c36f88c5170e30ec32f81211482065c317850704e2216a259c2b302ce06ec51f81bb0906266440f814d0076254a162c1bb096618f401a82c4896700dc162449991b21be401b863c82cf07cc2bc82af056612647bb814d06ca02043e48e4d002a059c4d644998566044a217c42f166a06e4679442f835606a45b443cd829a00ec402436f83560dba1c6ccd7035206945a98f7718f104fe21780ad93c218b44f789fb015a0abc1598579091a25146528483007a11fc72689f0815b04fc4fd89e1093202b41c681c10da90e364f084b309320f342ae840713f602b4241811708d60e340df86d58c5a151424d86d51ef927f662981b5165927ee4f089fa93df27844f789fb827e15e44a749f19b660c924f7c9ef0566044c24189ef0566090c31689f1022e32940368103007a068423f8db293f333dc0d28c9293ef2db40da8c9293e327bc4f0857911b927be4f789e10af127be121813f057206f446f49e78f4a2df24efc1a3168912362468b55036a31ea2cdcb3d03562dc2245c1bb127904c624081310e3a0cac2cd848a93bb006c0068082939b06ac62149cb834a33824e2c9c50356069464049c598aa06dc66f49b186ca39324acc03501dd18ce4ac8b4c8ae715cc3098632934b29fc0d28a7c92a71dfc08b47fd987a06dc5f6448f89ae123a200c5ab080108de11b87fc9237085c4a943bd829e0ef20c4c39d03112136109884c8fcf06043f347ff8bf2246a286c14d0ffd0a3e0a7850c84130a3c759874504e6196c10484da932f05442fb84da8e9b10543a642cd829a0b324c4c4fb09ea178a4c2ceef063e14dc3ee474788b21d1a119c4670f9a035407880f3006a01941198750930700040d181ab145907fe0ff8db492f73d3c2eb863c92cb018476780228d83135c360451580b2008a1b6c36d1b6a18f2288c5110a29258e0c18b8c92af36dc7814945928a314c0db8cd8928b06940d58c7a923709b43d746d38da6273c0d989dc8da706b40db8a2c8143363425c86b8812f025c0fe86d3014100860108ea0891f1f0c2c040a1814229da1bbc377091d065648d8d14812f025c0ca493d952624f43098183032e311a49ec61315262a3c0c08a8883ff07fc3bd493b927606cc0db8a8c92772afc0d68a94923706dc63343a790ce0e9c434405f88020bf402f8a969207240c0d889569207255c0da8bdc91d713bc2bd43b984ba0ee2473cb6503662d0a3ffc06900a6008a369c7ff0da607f245bca29145611ba22ec5ed08ba17923ffc6d31279143628687fe909f07fc127821490931a7c5db484591a6233c002881c86ff18841fd433586fe0cd240dcb07036a2f9240acd1105fa3462307c28307560e5c4a240a18142026c5354097813e025a0cac60f015224ea0c8c191032a063c6304417880a105c0784195832a06423fdc3ab10351fbe3de86688f132ad464e8cf5116e33a2367c5d70ba639e2265c4cb05051aee37284f90af519b62ca86ba8b6b02ec01140978da6183c04b8b428b5f13ec6ec45ad8b6a16b42d985ae8ccf174c2eb8644889b1a7c3ae440189c20bf42828fa08523379c333428b92060a44490428596ba0c045b1418782a2052c12e82148283033c2418deb050a061c0a04285819e0a14003813f08020a2a217c13f0803044c04082c5890604fc08b846d022610e420082590f3e03ca145c0cf0fde0b12142c13f090637ac72688ea819f246c473828115e20a14067869a84bf3abc10f40cf84be04ec40a89d501de034c20080cf020639347c5827d08b200d42bc8ca504ee1a642178ff504220fea067c25f027603bc7c5803513aa10fc06784a102b5061e0c3828b0eb21a920c3c7891062061c42482c59c9e37ac09d863504b222447c589851bf200d43bf427d81021f220c3c49b106204ec3c486cf11223e2c422803508420b14427869b14222b543ab80d30e6e1dfc01187c90c32045c036818708b21da413d869904f90b1641888911f1600d412c86cf02761e243fd844d050a0b144c2866c92bf00c427249538fda19224a4c001034606944e74941815a3efa49bcce706022aca126c10301fe093249acb0103662c2a499c933167e068c5954933836206a466148bb917606c40d18a6891db2ad40d48a70814729c45b08b2701462daa45dca6b03522aaa421c8bb1086346a45dc1a3036633ca258c4b1036206cc5af8b6f07c62bda450c8a10ded12c635a81b9096122864af89650961213627f884c90ff06e46a2484d9fe603ba423c3711c95210e0d58cc8900b01fc1664803817209ac4d647ff8ab2136a3fec62101be08fa008c01113111fe60088982877b) (q (ReplayFast.packedGroup 6 0x28d20f1c25903c5091e3a787150995078e7bb81e3043d088e67883c10c1d048e31481230a35078e27b857b0a9a153c2a982231bde0f6424382470006014c01d81e3022e118471a41e385563b840f1424789ee15ec1118def0a9e15442a98f7707b20adc363899a8447153c2a885530af21a540fd82230d8e3ddc4cd4223880a105415b8ffb0c9507ee201840f0002192c0d181a50ba63ddc4e7406f898e12f40374053850e096c11189690baa000c7a7824707260d8c26685cf07fe1a3c0fd80530d920aac137807f010221741018023080e10240b5c16b0a3504e60cb813880a73d3c1c9836306ca133426484c71292208432e8de307da043c04087c9080e102428d8053009a14aa143c96904461a5412c8e4484b7000c4b48223048e2524410825b09ee0a1c2bd84870dc9096e001825a850f13dc2b7899704b2085212dcf4f021e21ca111c0031e9e25a4123857906ba0ffc1b18eaf0a9e23a411181fb04b61dc423f8a7907da1a6c6c1840708123e0c562868505120aac15280cf030a222212dc969048e000c7a789491042088c2bc84f7051a096c0878081056a0a1c33f42898b6e16ac1448784851b088c2de4289834a31b2123c21f056208de0018872844b09941318de284470d942bc419b990206d45ad418b8b6216ac4fb417f89fe3fca0b9caa703562a720a0c3010a4600b43594131844a091c3f340ad80621002037c4311235000e15981f300060e3c098817f038206fc0c580ad00de36dc1b586ab091212fc14640ad871e0b0c6c6833e80df04c40f980ad02821cdc03782af055205fc0c582b312da01b40a78081046e037c144869a82830abc159818b095201bc0f98003026202b40b98141055206dc5f0822517b1062e0bf81f3000604c4056817300de0acc15785531c12066a0bfc1f3000604c4056817300de0aa415982af118a05040cd82f112a205fc0e6842d03cd05fe4d287a303160c4a0b9c0cf10fa088a056c5690262000c03781f305660abc0b983a3076a0ecc056887b0c16221a056c2af056607cc0378003071e050447480ad02fe1aa431f821f05e30acc11a40ad80de0acc15780ad033708d4183417f860e36dc7bc831e82e7088c2bc814198362fdc0cd817f02e63fd45f4413183e605042b481f302821a5c348800300de0acc157830d07660eb41c7854505e204c443b84390e3104c60cd83070af23ddc09842f187660e8c1c7857d125a24bc43c893108f60bc2186c003071e0acc76e42f18a4210942ff8a1a8447194406783ad110502461788091070d000e1598003044608d627d82488447088c001806f03e60acc157830706320c3427c84dd038206fc11a8d750af2040624481191ebe04041a5423598622e0c5f28bf3046a309a18cc00303e63714159800303e60c32111c00303e60acc277822304920c364a88d7500b109260af815a8447000c0f9830c815b07cc474854080b32ffc0d28be480070acc02c800304920abc426892902b613d4037819b063202b415982af04450c660dc8b0884ff2da45aa81811649092602c82b3055e2134494815b098201bc154884704fe092408b427f85660abc426892902b613d4260806f0552211c448848913aa08646d183fb1eb60452124c10301fe267a0a0c49b028102b60c080ac8473068425f84cf0031066e0cd8c1a844706e4581417f98362fdc0bf8a8683372fdc0c08c3682bf00ec0894115904a0452001c0590566213415782b300b2000c03781f3055236dc10c815f183630846148bf718762ebc11283e31b6e298c42b823910c5057e6db85690ada22140af888d112e30cc0dc87b510ca05861ad8e4c82bf1214184400380b201bc15482b3055e18b400186df18362fc40e081bf037230745bf8b0300923fec60c85a50f6d000e00180ad044a088c60a8c210422198461140ad97e62fdc46281b915fa1aac4b584bf06b60a32001c62d04921bbc56c86e300062fdc0dc8afd158e19845fd400382be1b0c0018049096e142c056819b0db902b60e081bf17110166159896d00b223740a782b3055e04fc4ac843f07fa1d6a02cc2b312da23740b080ad037e070403781f3056602041e6805904fe01942f8851484ff0bdc28a8357063209fc5f48b87187230a45fb8c3709c208d213fc1b717d62ddc5ec8be71f663e6426f405991ba06fc1598161015a070403781f30966141c02c851506ae09fc2f8451597ca06dc617450791ba053c0b0808105661f22273c411081a0f7c28a4059880e102c02c44b3891207cc1598e31051912a65ef81b71835129e69c81b718ed0f3615782b303e601bc1e684a717be06dc69c8cad063205dc47044a7855e0acc0f9806f079a129c183831917c9129e0db818d02e6238418c8cb487fb28243e443cd8c262f7c189cbd902fe29f20b0c2b3055e23744b6813f92b23292056c8dd00de07cc15482b3055e126c0a08313079a04fc056856917d22fdc50e8c21044a0584124413f895207cc348849b02821a5c0e082b30e3215a409f889b07fa222a1e6c49b028215a4617431383e6126c0a0869700de0acc1578313079a3b742a243cd8ad2147a189c69711ba01bc0f982b3055e129c18383191c6215cc146c11702060c920b3c8e1036e31e2090ca03036e04ba07bc9450c2609c4385817f03563132037c1f305660abc0dd81c7038a059c09080f7051a) (ReplayFast.packedGroup 6 0x1aac00c8743017a07040df8ef71032034407b83f307163efc1c8887f16b10c36121806f008207cc0d3863d038206fc17385e10bba0b1c77b838b153e0e420d3c24300de27744d680f784861d8c1f7813f00de0664020810308fe06f40e181c90396006431e8121043e085436281111b2e099471a80351dee03dc05e88df0bc21774162838b0a7a0c3417e830304e22ab40d38ad088ff090c182843f027e01bc0cc804103e6196c3f683b90b9617842ee86490f8611fc7f980e1072a06ec6d1851b058e0bbc1758390872b1b144bd8751072a270a23fc24300de01040f98ef7153e146c0dd81c500320e2c1c882c4803300643558cdd0296010423f85dd0b8e0ee42af83d51c8111fe3558ff30032010423f8495903210741fd447f99ba193c0f982110aae11fc15084858e8e3d8a23fc5b908f73efc59740bd8a7612d445a40199fe61aac6db813f008207cc05e87631dee11c444c81f3008201bc09f8db70d563fcc05e876308e2258423d85dd0b7e150c00c8f631eb62554476833d03920a0c1e0809f03562e9a23dc42f08f606e40d48ab3014a33b223dc47b14de2d7c5b282ff0a7111ee0d58b31166629a419d82fd032e21da238c5df0bc2021c21785390b3606e40d4893687ab115c39d413f8492010409f896c8337066c0dc81b7163104fe0378041027e2662037c04100de0f54213c47b0d56180c0cc81f309121d8c040807f060a085433f8743021e109c7df82a1138a36d43d7879708dd109e38084890406109c008874d132a11c223dc47b0c7a122410a8803023511ee6db8ff306d60fce2ef85e109290f5603783c7008207cc1f9847b1b6e0f54426447b878e07cc1f3863d047216540a781bd0be61a04342860d0bc21ef4242895a87e70664355823912e608541ec8485113e0fcc081806687e71e5c4b989ad090a227c07f8de0847317d4306843314f2085410b820b016e1c8210bc65704da1a7c46f406f878e01040f98217043208e42fc8019084e195c136806f0d3e0fcc35588de80df11b422c821708aa1d34297806f0aaa007c74a8ecc847307ec11c44718a5e34f211cc23908aa01041b58db7043d11562ef85e10c8908e6020823903f60fce31e8db71fe603bc1eac48907a908e610b83c703e607ec1f983e702b60024005801104710fce0de81c1042e1a143118625084e00621f3c69f05cd07ee355821e8083175c2e281fb029e06f40dd855308aa06641f3840708361064206868308e215ec23d804109921ac410c801907e61ffc4d0447183f6053c0dd855308aa11c21f3c1fb029e06ec2a9845507ce11c627b84f909f6298c72243e783f6053c0dd855308aa06642e285d30bae24e42bd847b0992146c204841d081e0104358821900320fcc3ff826b07cd010653c8041090a03d40ad889f09720854401883d069d0fce23d84c903f6154c2bd85c50bae24e40a781bb08aa06642ec821900321ffc135834f07e611c223dc1fb029e154c2bd81990eee0f7423d8219040a17e4244807088f707ec0a785530af61ddc4cb860508f63ddc10a447b83f6053c0dd855308aa15ec2ec84718912255c72244558b8a174c2eb8667138211c43f6851b0f8507ee0fd84550bae174c7c0867b092911560fd85d908aa12247b1811b12ae251a22ac7630bae0fa40fd85d91f0236dc7bc84fb12c23bdc2bd815b13ce3b1c004800b012a23b411181a908632d9c04f8aea83f70c14218839313ba3ddc2e985d70332087c10a89ad09ee07ec4cb87450206154436385bb18563912218cf770bae15bc2b8836506c6227c72283b9887e0ee2216cd31036e31d2212c86f0162202a202c52d1639100e0dd84019922313c0c18a9a87fb158c48643ed925621ba142c31f0ff601f41428a9087b707340f343cd989a323c0c18a94847708ec48f436f86de06e40d58b2c86df33640d48b54869701b40de883a867f070446f43199ae618bc6b54313902622a2146c28d036206d44e7430d901a022443c42b98572000c15a42dd849e01a44ac80ef059f012c01142c188ce0af63a8877e808b01142338455117d01161ec81af1b9a118c22a82bd005600ec0228ac71166020c19b83671806293c4d5835f14c1011602282dc857b13ec15e41fb87ba0f642eb81fb0c19022e5638218808b0f640d78dcd005600ec7bb8ac702b6083425f830d064a00041b7802b08aa119c08b82ad03ea083401d830d1eee11941ec81af1b9a052c23183df081e1044022850d1dc20724045824106ce14a42f08fbf149101160d784550056119c08b80e70076056c25f820d061a0c940008ffb1eee0f646e682c1149a26a451c8a53133a25bc05a8044858300ac01d815b097e0834186832503560002022c2c100620b3c02286fa861b119c232895c835f36dc0d742bd8d5600aa0d7c2bd08ce11540d742bd862600ac15e800108ce103422a84031ff60c8418d8f79022e37e4186813b0fbe06ac52d431380560af47bb8982857b0af44b5430d881e100c1ed4307841a192215ec46708aa046c7fd82bd06ba00ec1e2814b07be10342018321060e260c036806100450c1e56381f50006296c3308a6085e3296c0d98a34858700040d481a313010af62068403063a3fd418d42b383520af20f1c1e31f150abe0d8875e85571d7c0d18b308553277c59a428d930206b44bc4287836a319a12dc9e3035a))) (q (ReplayFast.packedGroup 6 0x1b140078025006a02840a840258d5622e400782c5024227742d1816d1cb21ae47718025013e05cc29e8271030606dc0d2889500be339a0b6c6c502a31ea44cc40bf88d61dfc1c48035007a08e2028c0e30b96178445c80eb005e003c02880bf103e1d8c24b84c70caa05bc294840f08323b1c7d681e71b6a368c3638f0e817f038c2e585e1117203ac017800f00a2207c3b184970bba1aac05681f3064a1ef436282c50a5211a43dd858f1f5a079c02b800f11720ff421e831b064600f46dc88231095014614b81030cb61fba017c0e30bc222e407585cb015a00bc14b816d061900be04080e30bc222e407585dd0d5602b402e81f3005e005c0a8814f09ae0b1410e860d14f201941fe88e30f2209241f9402f8912020407185e1117203ac24b85cb0d5602b40f98051098e133c19686550f3a117c0de81bf037614a41c4840f1ad21b1c07f87f904160b841f083fd03ba00bc35f86e7073206dc6a28bd1017e34b21cccbb518fe31cc05fc229029100be0178bb518e602d405f402f836e00bc5e841dd989206dc65a40518912038c2f088b901d6177435580ad00ba0c941628051002a09f40ee89611b1225cc0738239863e0dba0eec0ad01c6178445c80eb00a203fc00a827d0d560c9436287bd091201fc3b184970b9601740f9835100ce19cc3dd858f012a079c02b8b130472087a028c6ab064a1b143de807f01021d8c24b85e1117217742e5802301a607741cc83b900a210f42c5405186a201fc040849705c210cc0788051094a1b1c201c67303cd0ee601189650ea210cc170439980460774162877906dd0e363a880e9022d0dbe0f983fc861b1a2c3f740eb81c601740f9869e81c702b435588df03820d2c0df81bd00ba07cc1f4876301d63efc081819f01c6177c111803d194a0e6478083511f7e237c0a7836f036e32344f2830c86df3efc52e8d61061b1f7429883fc8447237c1118da305c709cc56f8ba7013e3582139c1b7191a2e5404f8a9a844725840818337003e09cc41c81fb036e198464d41fb9aa235cc0d3c35f17ad038e05686ab11be07040dd81bf0b46178c0ab81451b460cdc0714145828a06dc56f8ba7197a35ac3cd8d5082af0d5c40441459922321c6278a9b028a325a075cc83036e351a071c96103321d8c05686ab11be07041a581bb037e06f402e81f301c6133c345860d1f7e35245e6835f1a85038e1a6835b029e0c944d9810300221f744b980e705c502b602e85d70ba617142ec80e30d56055c38b834b01d60cdc2b7836506c6227c040813f1efa168c3f587bd038619f439e87bb05d60bcc03281fb015a2eda0abc0e301ee1aac0f9805d008217642e285d30bae168c0ab856f06c60d941a9833703321d8c03f8081034e27a44d9810301ce088c0fe814f037e008c3ee82e385e62742111c14d132a1f720fecf7d03f62124056cc99190e323420080ac83f706943c441578ec6055c0d3cdcb05423efc4e58c8282af0664081857b0aa6153c2a8865b03920e242dd815585c6050c4f3860f044606944248807190d050e6468d5b1aca138c0d287e319e206fc0dd8da3174a32e40ab8142827f054436040eb8bae171441b8199001e27742bd87a50a9e154410586c7043a0b5c4f340e38bae038c7c085530af6122400e87f281c7175c2e985c50bb2010408987f101c603ac0cc85a31b6e01140ad819b001215ec4a6855311da04fc5b98b6716c22c9c5b583030f7d04fe0d480a519e103de2ec85d7087212b205ec6f50a5101be4a286ab06dd01760fd805d03fa055409f815300de18b40f9825d07de069c0d283b901ee25144fe85d30b8a0b8c1c68cdb017a0c3466943b980de07ec12e805d02a607cc0a781bd077219b40cf8553085a1d8c7df41fb83fa01740a9806f0bae177412e81fa83fb04fc02e815300de04cc0fe85e10bae097425341fd83e61e44099825d077203dc0cf885e834f17842ef85d9071e01740a9806f04ba39dc0fe81a683f712344a281fb0376109c6d1893c876f33d40c78ab4849306dc0c181bb0dfa063c0bb8aa6830706dc0d281530a7a063c559413f83e619343498437078e01740a9806f04ba04fc2468945095a368c0d3413f8bb212b202ecd9d03e6017442883ef03e621b4099886f1f461ca46f8885f1d0621d47118557101504be0df81c503050176037805d027e09241db85d70bba04bc0df83f3838a09c40c1c53d079a060c4e6412f8bba175c1f98a75025e2e440dd896287e709242eb85dd07e62a3c54a86410cc22a621f9c09f058a06ec0ab43b7991a2a6c1db809f17290ede0df81c511be174c200430d8ff61392124c5d90bbe178420188de834f177c2ec838f091603da09fc05d04ba087c09f81a683fb03dc0fe848c827f097403785d7027e25140fec4271b45069e037805d04ba31f205ec43f0a76236c18d405d80de1aac7f98249034e066c6db81f304ba02f41f9807d120223bc1fa805d03f9069e0cd8db707de09740f980bd169e0fcc3f283f516a1066e6db84890236255c2ec8ee4827f0edc246413383e621bc1d083b107da21ac7d8886681ef25142ec8c77034a3352037c243027e04f403740198486010400c863c80df090c020806f037a00640d3863c80df090c02081f300de3fcc0d38305042a18f40cd8743100606fc099847f1f7d01be121806f008207cc186814b1b6e) (q (ReplayFast.packedGroup 6 0x69c6a841418b0e2b846a981411add05561378155041a2b320aac1511aa22f5c6b9831907c6245a0a8c1ab0cc233ea0a3cfbf064a351c0d58ce081ef30f4612832903723efc58789b312d50176007805509ea13fc27d8db700a201040f9843f00ba00ec12e8e7707f611542e5841d08320c6c50880f7092a044437c80751b1204760a3811d0cc235320a3c3fd1ab1047619b835f0cc22f4a07bc5a3001e010402a84fb09fe13d402e825d08aa39dc2e58db707f6106421f831b007618b426e84950df2019403a8043066e03dc08e80eb0286051c5de895f197d051e19b835f0cc22eea0a1ccb706be2ee208ec337023a34ec1af8bc6823b0cdc08e835f0cc22f2208ecd4112be2f2a07bc06f1a6e198469a406f81d632bc3308cb080bb10fc316800f00aa13d427f84fb1b6e014426e84c5097e07cc2d1806f02b2097473b83fb08aa172c20c831b00ba125422b86f900ca0e1402180f3872203dc0dc80f316a103de6aa8cb50a3e274a079c1b909b22c8c075c18113a501be6db836b0bc239da02ac05500a2003c0f9806f07ce181c071c25d043d01be02a800f03e6175c2e985d909ee13e47c081bf037601bc53181131c8a039c07181b51936100430440e3886229c2037c00f0bae174c27b8e7680ab015400785d309ee175c73b80550bb2003c27c85d3008217142b884bd103e05bc03a831f0bae01440f985a301c606fc0378143112a07f2071c1f300a2003c02a84f90ae213dc53185d90ba601042e284bd103e05bc03a831f0bae15840a180e3074a03ac3fd882881d700143e7824681c7271c1c5842b0c1d01d66d183da80ab014400784c5098212fc25e81f30b46015427884fd0f8618ac34f807511be03cc0df81bb064a03dc0a2405580aa014402081f301d627140718fbf043a097410b40eb801e12fc19281bf00aa014402080eb09e6055c12e807481d7140c2ee85df0a6a088a02ac21f01d6178446f85e1001e13f427884c1097e12f42d181bf03760c9402a862b028a03cc07bcda306b60eec17a819910463932079c9e3036e296a075c00f09e20144303807481c7271434c8fbe80eb07cc34f833f0bc5017e0dc8b9d013634e2028c051117101763d88f63002606840504055801e131425f84bd0f8501462f083e8808307cc150863503e6003c0de81c903960144020805d00be13fc7f780450d3e17742f081c309ba13142d181591b6e18b415080e3085e27a47b180750046010c07581ab03722cc459c8b3300aa2bba075c42f01d606a45cb809b19d903ae13f89d31649038e10c8db71b860a8413282030d72038c2448111103e03ac032829c81d710ec75b80f281c738d4726806b0ef210941fe851f03561984677405f83e6003c0de81c903960144020805d10021a7a02ec05f0bbe017432284ff11bd017626284c1097a18ac46f84ff02b20a844f488df1b6e01144f687cd0432099419480bf00ba01d42388927004502fe0888c4480bf262446f405184ba003c02f84f900a215c44b089dd01ee13ec2ec85d30bae072c0e481c3037a13140f985a302aa050c72c86b9006a07f444a806f880206941db405f80a207cc15081cb038606f413d800f09ba017c6db8ac71ff60834531825d0c6a168c34f806f0652039c2c380e30cc2354456f8301017d038e5ea8d4f1ad6030469740bf9ae232f40a38ade80df21d403787d310dd01be449881110b637d4447405f837a07cc46f85e11172097434f405d8f9a046a028c1f3054206f4028820d090901460de801992f63e02007c0190296002c2f085cd001e01740f980510e2e047403d805e80a300646db800b0bc20e3c00780ad00ba07cc1f48763022625840cd8025847601444be84a3004a1cac4588a3d115501462238900804b25f4251856b06861cac07d8a3a8033002c2f080508017003c00c814f037a01bc00587bd19ba14a2005c06f003206f432a85290832103c20e8409037e070405e8db51d52002c012868d0bba003c056805d03e602fc6f7896107d60db4337841908120b1c07f89ad0fe20c8c1c840bf80de00640de86550a52106420481bf015a003c0e080bd00160b1c6da8ea9004a1a342ee821f0fe20c8c1b740bd829e067c3f7400b803201bc00580250d1a01740f980a38ec62112005c15b00163fcc0de814f109a3c3c3cc80bc80df22e40f9805d0d3e00960128db700a302b400782e6805f039c10f4025815a003c173805d015a003c00c80250382178c7f982131dee258444c85be804b0cf40128af916c20d7c5ba4025837207ea00cc00f015a18f46db8ff306d60064037821314c6014419e8283078200940e385c70352028a012c0ad001e18f46db805103e6017400c806f1fe602fc10680250ec6337401780a10f9a09da05fc5950bc602fc66e867c817f102420c831d0a1d0286150847a80a322e42e5802500ba07cc02880a1052e1a7a050c00f00ba07cc3b1805f908a044a028c763005f02b4007863d003201bc0ad800b00120664022809503ce015c0b78517162628fa012c0ad001e18f400c806f041a084c0a581f3004a0724049826f165e3efc01784690b1e1eea017c5290f0e1ef2012cea9071611a4198841905de17ec26d400f815a1aac07185cb0bc2177445c80eb092e00bc007881f00a206f40e181c90ce61b1416280bf004a0f543c38e3500ce00d411c40258d56) (ReplayFast.packedGroup 6 0x52c0f981e90ec601043558ac700763fec4c48e77108a045c236877f1c6a18e41dd881d11a6217c463873f119501063b181f30226337442280190c9e10fc12e867b00f2009200dc3e90017178400588b9003607cc02f80a10145006e00c8db70bba178418f8ff3098200dc02f80a10296010400d8a4301fe18dc10681148083006401b814b1dbe36dc7f984ff07e20234020836b00fe2592020c8c5185e30ec5d780411851002e02f81f30032178400580a10332011445c869f00ea3fcc01b849900ca12e4260804b03ce0a6c33b820b0ea203b410c40a1930e0324012408d811a1ae203ac1f30032017c0cc804500ea1aac01d80a1130e290c06e87070fae11b406d40dd8d3e36f41e384831c69036e00c814b0076036c0f987070fae1164422811681b703f406e40a18ec6009400c807500be17840058199008a36dc06d80f300aa0282079c48914be0d9a06dc02501921a340f9805f1089032614b8e0a81431aac25e803b103e032471a816f080501d600c8db703e617842ee805f02a60dac0898075004a1a343b18539050a051a03accdd00be07cc2f080748017178400c81f309fe2b1c0058cdd00eb0ccc45c869e80bf1a1c0128621003236dc128807500be126404fc0d5103101d62ee85e11d2a05fc18f405f8d0e00942ee801904a20dfc108823c8033168c00c807501b6172c2f085d70bba0b1429e805f0c5a1a1c21f80250442035412b81db0c4225143248199013e048403c83950f861524050850506ea16143a086f1049502864fc81ab036e317202fc01901e6017c050808100fe0b32050c01900be027c06d85cb00ea01440f981e705361a7a04fc24f038a07240e6837100f1017e079819900ea036c2eb85dd0a7a178416285cb00a200640f9800f004a12f426084c5014213f41a8836105aa017c04f80f706061d8c705821d0416005429c827c813f048404f81e680bf003c260802500ea036c2eb86c50ce60a5c23780ff00bd028600784bd00ea036c2eb85e1058a048c090812f013f3f5404f80a0825f03cc091807501b6175c2f080250b96079c14f829709120d9c235811703e60144422412381b6175c2ee85e101e6007c0128075058a172c028801903e607240e68529063e10646d683fc81e701d406d85d70bba14f42f082c500a2006407981cd1dc203dc01e8303063e04cc124812e81e703cc00c881f001e12f40b781f301b6014434f89dd0bae01d42f082c50b9604840f38297135a027c09180a081e707cc06d80510d3e1d8c2eb80750bc20b142e580d5049e1f5c313829b08d208fc44081c5071203cc0a340db8282036c0a28859001d05160cc80db043e08542fb814109ee1b3c06a80190c1a0f644b084871caa0d8c08786ba81b7093c0a085c50032003c01284c10ae213dc38b80da828301d446f412381ce266206dc9dd00bd01d60df80750246036c2ee85df05c5036e0918075003206ec0df81c10b46036c2f181570289036e028801900da036c0a0415583e61fec0a38f0107f9050603a8019037606fc0e0814f001e009425f849706960c942f086570cd2103c20c89d107163c3c00887a8824700640e081bb0bae0d2c01282271b9501d600c81bb037a070403a81410ba6372c2b88103015a082412781228283006403681bd0376070403a84890282035412789eb081e10540aa8141037a06ec127884682ab043c11381ff0dad050600c815502821d8c0df81bd0376070403a8f0100a207cc0078025097e140c1a583250bc21a1c53d866908121064107831b0912040c08b8167123a295c419416782ce214429c880b031221aa0b3c5390a4a23840b381b7048a0c4c5c84155803206f40dd81c100ea12240aa800f004a12fc24b83250cae19a4081840f00cd05560e081410032055c2f1806d00a2036e32c81f30d3e1f5c06d86f4828300640de81bb038201d42ee85df0696009406a8659028213cc3c983150e06143c0b4820f0481050624481ff06cd04ce43d83ab10ed03de0df81cd014309c40db81a515650066028801880bb23f40448828803300640df81410bb2174c07b81bb00ba04cc050809b036a2e520a3c97d1201050617380f7837606fc2f085d70bba0b1c4b8813301ee1fc412483cd0372027c53340f78eca12340c0818d189a06e420240f38d0e0eac1cb884110e2252a050cb6b164205dc593405d991a06d45b3405580ba044c24480250b2a003c26089dd00aa175c27d871700bf082c10e4055891227740128595001e130402a8503043a177438b820a80ab009402f805d091201540f9896b07fa09e202fc45908ae16541c2838908320724294405d82221224007805500ba175c2ee85030ec6115c0128595098a190c26e81f30b4602840de81bf03763aa44228a7b033a083410181590046010c07980f700be2d5c5a78af30a4e0d7a07bc7ad000a21c448040a18ec6015422c81f301421a6442240a18ec6015401281f3052e211202ec459004a165400789890d0206f40888f8080ab01ec012404187c6183a012c763001e07cc020805100aa13ec27f805d0d3e03dc518814119ba066c012838f1312070434c80a0804b1a7c012414183e6014402e800f00aa13fc25f804109f61a7c07b8a3109ea01146db84c5098200ec0878199028e27a40aa81c1037606744b585e300460cdc05f8043107a0fe407381410cc2)))) (q (q (ReplayFast.packedGroup 6 0x35e68a81b116c9014e0ca80530429027608082be80e706cc3ec402f856e00ba00cc0190001011e7c2871f1b96040c06e809d2012011c0f18da3194a05c401e80e509ee355c10e826104da035c2e181e500e6096c363842b10d9035e7c2871f194a00f406b831f074d039638f8553008e15ea06ec71f0aa6011c475409d8e3e154c02388eb0e3e074c7c285eb02ae011c7c2871f03a617ac6d181d10b46158404e8d1113ea31c469480e5158613b401989930a0a0372072c71f03a63e1480485a30ac234444fa8a3518e234a4276803301ca1414561818f01bb0c047ac409d835a2a6c04e8b94808f011c7c2871f1b960d941ae83530ae215bc7c2871f029e402412d826701ba038e2c884790a2220fa06fc0ef01e5011e7c2871f1b960d4c1b2859306ba0d8c2b8856f056e040c38f814f078e0cdc3f087dd130a164428880df1a222b0c6388d191952011c69440df835a0ff464640dd82061f7206bc1251a31031e24b880f0d0902fe07f802281731b1c1368074815300dc7ea84bd02b5028e74189ba80931424024822904d2058a012c025035a06c458d406f87ba25240a7855309b500be3638722803306944f1401584ba0fea006c00b0032060c07180b90032031c06e800d0e1e1df4369802f0d3e087c081806d01be045c0338595017a3a9c28185370bb6039c020893b00de00247f180a90082276400a8da5067622540ba8ca680df01043878ca5066e02a400ac9d906be05a2006c70f003201b405c802f018e038c34f86d30efa017c03a8599043a07e400a800d0f922772017c01900161c3c369877d005e3b140c6402f814601bc005802f129d028e00c800b0e1e1b4c3be80b903aa028c130821c814701b403a821d043e028c06b819080df0064005870f0da61df410e818d00161b4c081870f04da00643be810f08ae087c08b806f017e17a40ec8273192e06b4693406f88ae09b4081806d00120204037812b08b9043e005870f04da0064369877d0311041e36387fc818f011405cc0b90c8e000c17340b9934e043c652800b09121b4c3be806d043a031c1928075020e133c05c40c7934e043c0638ca4821f002c369877d134e066c0b9821d043e01b40068191057600240408111021e01d413686c700de04ae2cb812b070205940f24173934e066c00581728337065410f41738da61df403685e50bda05cc2c8876702ae1a9c28183170d8d06561588100832308b413081f8831b01d44a741898d8e253a0c1c111129d006600c864682ff0f6478789c7082e10cc3e8841e80d300d403482ce82db05b46b68d6b0b5234820b9c34d066905b63998d270b4a16cc6944169978606dc5d9416789ee37120afc58109b502b6056863282ab06c45b541539a2206c45b041458ae21faa0a0c77b1b6904f60d88a6e827306cc0dc8a6a826706ac663412f83462aca091c843036606ac2d88cc68243331c0d48b42823b0acc1544101800608dc080811d129e372c4d881e2823b08dc0808003023a0a94355820d097e312c192411d80da0ad47fe89b88203000c4608003022a04040f14115822a30440d88b0a822b06e449a40f78b9e170469e877680a704ec02940b9817209ac12689af0415014e0018053129e078c1b280ef022d03ce6e5826d1bc503be236846108ce116c135807081bb03746fd40df8cae1bd206ec1b70985036e12b837e81ab0d0c2228442805b040c2448738805300a40168af4815b06c40d98b70814708b47da40a1801607041cf86a4811b042414a870d077a09d203cc139032101d60368db50dea1b1a02ac0df0481014600581f4808b01141f488b90eb201442ea805f00aa04f421c84830926044c08b89d713aa03bc4ac82bc80bf052c0a7870e80ab01540228449027a10e403d84830926045c119811280ab017c02a406f9e6211ba02fc07b0c6a393c4a04055827a01143ac844911720fa42e480510872120c24981170226119c02a80f101ca20fa02ac13d0906045c236811307d222e42ea80510f3e057c6314045827a120c08b811304ba2844182846d12b21e7a020c195036606b46454025850e2d0a00dc27d0225003e15782aa8017002c00c84fb015a003c2bd8553130e3ddc2eb8e4f0081003e00580191eee066c11a400b8032003c35584bf001601b40d089e90076052c6db8045020625ac24481990376089c0128657188a1de40de8a7b041a070456386430022010c7268763037e3c041e384dd1ff607cc2d1801b02aa0cdc02a811d0c5e01bc075814280ab2f1c1af8d3280370064007800b0d5612fc03681a1037a06ec113802514f60834022810312d6122401d81990cae3114332814b0022010c7fd8ac70382168c02a801b1abd015600c800f0d5612fc005806d034227a401d814b1b6e0114081896b091206640dd8227004a195c622877903822b1c3218e4d0ec606fc1e38154803734ec6b18d59196e152c0c08582801f002c0de81c1003236dc0a581f300a21d8c0898cdd0036003c01284ff09ea190c34085290bc2102420c831b00aa3d8c422401b80a2006c2f08041001606ec113401b801600640dd822701aa06ec0de8db7049e0dc44f580f508323fcc7fa831b097e22cc0d0400b80a2002c2e585c70b2a009473c81cb038e07cc701824f0146211a005c00b0036017c050804102220ca202fc019001602840cc801b008a) (q (ReplayFast.packedGroup 6 0x119c2328a21144a0bf445b410b833a042c011424b91860bf41818aac849333ac67282ff156108de18f807d046e09241338aba84930bf41818ab8846f0c7c124807c82a7054c18082368493344c55e82ff1a1905560aa8d20846f2b0c0d88a708217055c1ef810b102e1c320d6c1ad17c508565f381ad181d083e5f281ad181904f61ff8f8305fa1d8463241399ad62b7c1808d5081cb039409c813c82bf2d745368b6302670c7c12641078266259a056c075131e02b207ec43d00f903d63e187ed02bd023e7ef877e80df1c3c2a78551098e12fc037882108dd00be3878f4f0a9e154426384bf00de00ba03cc25d1b09019e255894e80a70c0417f84d50bb60102006c249008a1b4c323815700a6040c427894f0222023c0068079020e09cc0338409083a258407a8ce3041e1d2203cc04500a61c3c4a7808f001a067c09a884f049224ec02f874304ba1f0c10a852f04c2135463180790495023e02f827100e606e411b825d0115023607e806d01021fa414a808d011e09b405d424980a6040c369870f0c8e055c6d1804500be26cc008806101ce085405c825f06560924020426993b206cc1344273844e06640394271832201ca134c9d9035a3212133cd0b0602344a132cf450eb9097e1ad834d0172045a12dc4ed13910966190807c84af0f1403e42538baa0642128c7bd0331093e2688d0e849b0c0403e40a785d201f204dc43500f902663c180990136029c5cd409981322e92051c00b1cf5000e00180a28143000c050424b80061ada02ec00300b9092600183fc848f000c1f641478006051a122c00310890906001828a847f000c226423d80061e9a11dc0030f9d03ee00180fa8473000c188423780060df2119c0030c1108b60018e52844f000c4dd422380061f6a10ec0030f95086e001886e842f000c3ea405180060142104c003120d080e001886883ff000c41441fd800624120fdc003114d07e600187c483eb000c48041f380061f1a0f4c003121d079e001890883c7000c48841dd800621aa0edc00311950756001882a83a3000c45441cd8006242a0e5c0031231072600188cc838f000c45541c58006244a0e1c003122d06e600186a4836f000c40541b58006234a0d5c00310bd069e001889c834b000c46441a18006233a0cdc0030f550666001869e832b000c34e419180061a820c7c00310650636001882e8313000c4184187800620b20c1c003103905d6001883482e7000c4924171800622c20b7c003124105ae001891c82d3000c48a41658006248a0b1c003123d056e00188d4821f000c4684071800622b200ec01d08b6119c230846d0016043c1b18db71e9e040c038410f801636dc00e810300a500760ad8db7003a002c7fb8647051a0d3a00ec00b02b636dc7a783c7003a250c1368107024a043a06ec5cf01b9056e6db815b06c60d5c00684fd001600342fa83c700be1c3c03686f5062e041c380852f0bcd056e001836302b6058c02886d282c70f640d78dcc82b70d441b0846f02af000c1514151863e01f209fc187027d051600186a50eba02b47a28f84827f13140a5813e827729e403e412f86563c4403e411980060f1c240853e815f061c3a1407d8006046447d8045027602bc243848911e623bc6bd872b1bda01f41e488f880fb155c03e40af815e38fc03e4119948a01f2057c13500fb000c02287c102a201f405787430a7102be0018045027605140a8807d015e0fd41a2872b11de04641b988f90d9228f447941198006011409d80af07ea0d14395870911de047c09740af8006011409d81450206055c413407d800605440a28827008a04ec47b84bb068a1cbc3a5807d023215dc352857f06f101f60018045027623bc1eb872b0e1211d41e988f702a2209c057807d1cd604bc36583271c8d046608182d9023215a461a835d1879054600181450206209c022813b02a2055e24482d9022d054600188fb008a0514413813b11de0fd41eb80d50e5622946f6815111f214e436483c911e505463b581458006231a09dc00311e9049e52181350d5a0b74093404580060112097c00311e104ae60983f71759049610e86410429043e0238646820f000c32b869f00e90406179816a81df1dfc2da409d82061c6a045c61d1315021e001808b09fe084c04e875d0d4a18fc001811d0eba1a94350866b1baa19543d988e902b600247f98db701f212442cf816f04a6021c16d875f11760c04430409d811636dc7a284890dc2046a045cf4f02ce191a03ac04700e7214c0398d90800704ec12c82b90502000a029c6470e1e1b4c3be818c803337547a2854f0aa21bcc161846e800701d40018f771f15000e00c80031e9e014c38f4019803201d2001c075000600666e58f8a8007000c15b807503c600647c0836306a60d7404e82a7055a2b3c363808b060a051410d409d8006266a045c35d06c60adc567825e80eb0274001807511be3e2c04e8ffb01de0444156807500062b3404582110c8a36dc1848151063235cc5eb8d5107c62392045cf8b013a03bc156808a81df027403a8003065101d604e80031f160c9425f86ab0ffa0c9425f81bd0d5606ec0cc82ad00ea0854208840f047e1e5a04ec0ef02760272079c0f3025e2afa079c1ab03662aaa077c19512fe06547c58db5064a3ffc2ad82b70da6041a072c139157d035e06b81b911cd) (ReplayFast.packedGroup 6 0x32029c10306ba0d5c028805912761df436982690f16195c03f8053078e022c0f7806710a5014e039805304e101fe0288257044609c202cc1611ff60d341ae80510d5612f425f84ff00fe016425582870472028c14b80c680ff055c076808100fe01441ae805f069a0d5c0ec81d309ce039c05c80f10b42095c2e4813903662f146888d2b018233fa078c38313a20042076c35d06ae01440798843019203c412780ed0602088c074400f8cd613ec1ac800f066e1d742ea82530e4e06e400c85af010e18b41cf86f7114213a416886ff0ea618042f7893304c60022078c66b06ae07bc0d181b30116339c076c257060225fc2ed884281d306444bf40e7892e195c36340e3882a1e2a061c09b02de030a062c23703460312012c0251e8a048206ec2950212077c3fa402f89de03742ba8dc5005d02ce1b58db70165038640a8d2080c705bc03140db8bd6022a04cc5c101310366073821881a7346c3308d1e819f1fb412840c5818a054204ec09d0011031612582488187022c0dc861e816f067400440b58296134c31e407d84ce09f403e40b3858e1d94228818a8157124400440799c36002202cc16d0bca022a024c40b08360a02005c04900160162024c00b17fe01e413c81a91ef22c1c7fd804906c61e342bc4049985a2a0c0998c2680170124055808b001601e2024c049103502ae2d18049018a3d14617404980f206fc5c180790376070461889bd137e2fcc0558553001606f42bc8dd51c12059c60f80df185a3bcc6198c170bde0122055cc2f0a2a3fec61685a502d101e603c8c0c8147195c0cc409f8bda022a03cc057014601e4391894f041e154c1d880ab1b8a027c2bd40ab8146083c4a7807909de13e410a82fd035901e6051805700f2044c391894f03de083c0a78dcb0116091c10d8103003a0d941d087e103b9028e02b81131eee06cc61780ab00f2086c7bb83b507423fec04580a303b902ae7bb8ffb1b6e1b42054c203013f0f1c10d40798906026c257405790e601e402b8ffb022501e602b894f0aa60374704405783d6303c02b878f17de05dc5ee8f790166015c6078bef02ee2f741098c130cc2304202bc0b300f2083403c80b3013e015c0548db7127e03f412c409f975a301c05a822102921bac6db82130d5e302c0958031018501e60a680b302f6013403c822f046202ac004819d120600d408680d9004501e64da89b71faa132403c809f041602dc0768518813f26d44db887304d609b4481894f1bc60e4a03ccfd5098e12f40268feb029a00243f7809f00f2240c4a7839311d2038c08c8125033102ce06980b3181e30240cb80cf150102ce0c282350165034e0698179183205f45f840d3981e1ee460440cf830a3fcc27d8037009a017c054811510e6073c0368201004502ce0d98c1b032630da058c5ad0bce022a055c26f0011027e0e7887280f309bc0dd8903129e0d746d1406384be033a02dc0a704fa3cba015c32b02c9002600480450341004e1e3808a8013049c24d8009048a10fc015818307de097404f88190392069c20e84731af637d4394872b0e5e056c6d78ded0e9602bc04583b50aee07bc2b480130afe0a4c0d286630692113c19582fa802728ec0f78292801300ac0cd800905ae06940e483d708421cb43928ec9053a0a6a004c02b0336006c004801301a605fc0e48d7b0e5a1c94764807901e2069c0da81ab144603f2015c19b0056044c03b805b034a006c03081ab07621e84389405b833600ac19b82d70392016c11e80aa80b700ac21f8ad514221d5c12e841d135a12847f9402b824e060c01580b1034900ae093849b048a0fbc0e480e700b6060c0598063005502ce1d58d7b0e5a1c142108441059617f4185851d01b61b6c0d380d502b500ae0738127093609141f78337022e0eac0e48d7b0e6a1af4074815700b6060c03081ab016601dc01580e10bfa076c0ad80d5034e18840c080da83b7039c30e86db030309044114117807e20046dc40e189360a441648d7b0e6a1af439687050e5637b43948473084203a40708127048a016c0c1819b0756110403181ab0efe02cc03b8341023600ac3318453045a112c30e81db0302107a059c0b31dda07c40ed810f8116099c08740ab822600d403b8d7b0e6a1af4395805b024e060c0cd83ab08823bb405580f700c2076c04285670efe029c04581170b2e3602093c49d039235ec39687250842066c09385570537069c0da823d1cfa06aa146c0a7071606262cb808a83030b9474880a682d3002c045410f84fa029c14040cf83120a0203ec16f014e01f2045c10f1afa0604067808b02d105960538386811706040b2808b1bbe043a0c0c07b02c903de23e8eb8802f005c07b40a1837a0282098c18102610a2e23082c081ff03fc4ed41238ac2048a143c25d092900a630d848e804f009c014406585ee0192142c2f707a101f6191807c85030c6c03e427f863a01f213ec3bf00f909ce169807c84cf14ec03e425f8a6601f2120c30f00f90186030807c80c7018c03e420785da01f20c4c2eb00f905be21d807c82cb0114067816502d306240b78241000a1224726810e82cb059406783ef02d206246fa87371c36043a06cc0d9040d09362d181b884470f0c03e408b8372088c0c8843f04ba022c0874121824206c40d18b32835f07bc73340019fea06bc000807d0346))) (q (q (ReplayFast.packedGroup 6 0x21c04c8a3706a603b200fc01b0032000c000801d005a002411b80130162027c7678559003e02e40cc80230019006e0018001003a00b4004823700321224009801b0162027c1b38ecf0e1e0cb400f802301720662011c02d00060124197816f0502106402787c3060e03ba00fc013000601fc03181988037000400e802d0006002411b8f790002031c032801909120074009800300ea20844a4815306a600dc6f180ed00c6028a00cc0030002007401680090296053c09e813b027d00260008013000600240a5814f00be085c03a83ff01820ec41d0812f043900262448001003a004c01680030012054406281b1006e03e400c801b07620e740e6401b800600b4046815e8033000400e8489000600b4004803701f205440f5833703ba02a40db839d003d00260f580010026086c004801b0006000400e832f003100260018001003a041400d81eb0006000400e832f010207741d08009036e007e1a4800a8033012c00c80948037000c000801d09120cac0b28369022a02040848091031201a43bf85f901e5006609a86ad0096006a000c00303de000400c83b30ad2345200cc0030002006400f8db70081007e0168001003e00642d88db709a9007e00f8003005a0004058802500da006401e803703b200ac0eb81d306a20d8402f81ef145e34545168ca71a12058423783a319fa022c114805503a1007e00080191b6e1c3a00cc003005a000405881ef003e23fc011870f0246349c02c8407083200b402980470cf2084410686490031008e000800303de00b411b8ecf003e02c402f802500da075c0198125004500ce001802d00c208da000c02503de00b4001811b06c60d4c11b8067009e0244000828100b2102406180e701b9000600181ef005a00941b1823700ce0134025800102060ecc0d78c671a162e641bd8ca30066096c7d54067804a000c0f7802d06c608dc01a800100da040c09c802307be019c1d986a301be03fa033c0010aa600941b1811b005a000c033828100b2102406180e703b200ac0394067804a0d8c016800300920f7c00080370826037c05d4001804a000c0f7802d06c608dc01a83650272046c000871f027a20844a483ff1f060a2402c8207014e0374338806b017e378a02cc02d0006026c140816f04990006012800303de00b41b18237006a0d4c1b28139029205340ab8001011e2642012c1ef005a000c02c802500ce3d3c08e814d09f616ac5a48ff3014a2b02033c00300b2055427c810480b300b400180b2805b01bc016801d00ce016404b810080cf122403a80671eee03c2033c07509ea0074001897f06ce019c147802f03ae0502037c169005b035c016806f00a205dc04bcffb001901be01681770766000c1b582731ec201440f780030c8e039404b80a503b22d1c2d38b48805b01bc05a809d09de046408d805105861bcc016409d80a219aa037c06f00a23fec387406f80a213bc09c811b01c6042c1a9836506c60ecc0018037013a0514037868902ae056c7fa840d04fd035e00181ef00a2289c51280d707fe041c0a584f50232046c01640d780a2000c0bb816d01ad05de277815482db000c0288ffb0081026e04d828081bb168c30a40c38b46030a012c5a30049002606e80088117168c289407d80fa022a05ac5a30169059e2d183ce82cb1b6404540a98152022a02dc05b0115028e051800881eb03d4004402d805a00220b0c8a30011026604c808a815b02b4045408d811a0022057c0af0115007600e808a80eb01d4045415b844a002200bc017011505562d18dc4817b02f400440c981920022014c0290011054e4bd808a829b168c2d741498b4637520a2c699001104de09b80088273168c26941338e920022008c011001104ae4c68008824f0be400441258e1a0022090c65b0011046e2d188e88233168c3d941158f3a022a086cddf0011042e2d18e0882133c0404541038b463d12080c501011503e604587e1001103ce19c808a81e33d8c00440ed8fba0022074ce490011039e73f800881c71d1400440d98cae0022063c56f011503062e0808a8173165404540878b22022a03fc58d011501ce2d185a080cf17a404540658ae2022a02cc5cf0115014e13a8008808f09dc004403782060022017c2050011009e13080088033168c0ca400f8b460642001c0030912046c0018051001e191c6db86e0801f011c028800300a6003c2558112801f0144001804700a60d5424480f9028a094c30e843f005e00647a2800f006e0a2a007c00300a222ec013800e805f1874023800300a2021c017801480a709947c2404786aa014400182570baa15c42e8804702aa3fcc0a940038012011402c810300a20d7402f834d06b60194344807f033e02e40018257011607bc0298191146e28d43c540538206125c2ce829714f6089c06087dc8007040c03280b900a6000c17c828480a7040c032807306ba01441ee805303320bc2029c10300ca02e403f834d06b61a2402c805106ba017c02981d700ce371c38080c1841a128205cc40f01c5014e03f819f069a0d6c032805300b23fd4040805106ba017c08581010fee005203fc10300ca0d74028898300e7055c3c5406580a60204028835d0cae01cc074897f04ae17247ef806480e7014c02c86570ffe3fcc27f80d9136501a607f806880cf022c0c881ef0ad2349a02cc05106ba) (ReplayFast.packedGroup 5 0x1484001403383de000a017c1ed000500b62b28002805715a400140298ace000a013c001041100960008202804700041414021800207fa00fc00103f9007600081fa803700040fc4019800207d200bc00103e5004e1d4800280230eb4001400f876a000a004c24d0005001e0078002800b000c00083ad076a01140fa40038002001400480fd0762000c3568135008a002c04983ca800b000c0028006801300040018299026a044c01a8ee10d59001e022816b000e002407e897480130004022816b093a07140fa86ad026a044c03b871101260732003c001093a01140e281f51d3609ec09a8243000e03f401089a302c6185c0968070800f127402281c5042e3a6c13d80d1026a0a64089803506ee032c0b140058aae000e0228005031a000c0578009047601c40088045015e058c746876d0ee61b341f781c50ede1bb46ca8619019a097400385fd043207dc115815d0252021404481cd02d206240f2802703c1001e0008045015e058c0fa8423000e0ebc0e640118002011405781631d1a1db43b986cd07de07146ca80cd03ea00fc12e8117043e00e42fe8423025201f404481cc80130114002807900050016000800503fe0044004801700020f5c0ff4009802600040ba861903fe0eac0c784290ed200dc004827b0241004e00081ff07560fbc0c38fa30e561c24457811f05920b2c00381d4801300040b480450012066403a803b1f1a020c05b897e8023000400281ff075611d4057818f0852127c3958a3b025603ea002c001002605a40228005041202bc0a380570405001600983ab07ae1cac3848a3b115e047c2fe82c91462001405781e303960b2c003400580260eac1eb872b0e1228ec2fe8a3105be0c9c08f88af000a072c51e8172800b17f451881690032001400881c30596016a00cc0570465004e00983ab07ae035400bc72b0e120eac51d88af023e17f41648a3101d207440e382cb0bfe001c0b840138002004c0fd84eb01aa021402e838f07620a32009c00102d20114101805700f2051a001c003031900460ea800503d10026000823f033202b2001c001000607d2003c16f021d000e003816a800301440018001003a122400c8013005a002400d80e1046e0044027804d002e0d9c1968463001a02c4021801f0cea033c0cc84dd09fe18b431d821901a6008c0128027049d00960118d01194204c4683402380060cdc17e814301d6340a00fc157006e0e3200bc013005a019406380c1019e005c28d8029005e04cc0cc401b8032000c000801d005a004c00d801f00ca031c01180db017a066403180f48047006c0018001003e00dc06380650032002424481d90182)) (q (ReplayFast.packedGroup 4 0x187409b800901560034303803d096100160088003008a058a001c0370006126c005800f0096001c002400b800a000c24d80130015001e0038f668007000c015804e8007001400a8041001e126c003861d0005005600283d70e561c240098077002a0b241a34015822201dc24d8007001e215400a8017005600cc02886b4802f0014007861d0072049c0f34015800a01dc1eb872b002617f4026400f800a00540148037001d000e0938002802300140228665000e014a007c005002200cc007401580aa0012004c0d9019202840734005800a002401b80330056003e0288a1e801300241f78023003211dc00e80070012003c30380170155003e00c800f00120fbc0118fa30e5e1d2c00d80070c3a00fc00a401b80120fbc00d80228013005c004849d008e0122004c0230012006e00c800f1f461cbc3a5872d0e0a1c943958d95084211dc00d8025005e007400f839b0bfe00d401d83e50b12010c318854b006200b4308401d8842155c0108079003a3d0c0868026807f147401f40558012014e0148037009f00cc0288d26809b00a407b404b8c3a049a005c0030015000600080828007000c00081668093000416b40478002051a021c6530005010612a8002807f3a64001403d800200fa01dc755000500e63988002806f00047088002806b) (ReplayFast.packedGroup 1 0x3006e003c002807b0c3a04dc00480c90156003405b81590001000e01b8003001e0fbc002807b038a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24472 : (runProg 6 (evenMask 217) (s24472,get4 s24472 0) p24472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h30 h62 h64 h76 h78 h84 h87 h90 h94 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u62 (R u30 (R u22 Z1528 22) 30) 62)
  have u32 := (R u62 (R u30 (R u22 Z1534 22) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z1283 90),Z6418,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2225 43),(R Z7328 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2970 u26 26)⟩,⟨⟨(R u78 Z291 78),(R Z5389 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1600 87),(R Z6767 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2357 109),Z7464,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3261⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5763 u32 32),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1853,(R Z6920 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z7645,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3639⟩,⟨⟨Z998,Z6054,Z998,Z998⟩,⟨Z2026,(R Z7061 u16 16),Z2026,Z2026⟩,Z2795,Z4220⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5263 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1360,Z6466,Z1360,Z1360⟩,⟨(R u43 Z2243 43),(R Z7373 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u8 Z363 8),(R Z5658 u29 29),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1621,Z6796,Z1621,Z1621⟩,⟨(R (R Z2458 u16 16) u64 64),Z7505,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3314 u126 126)⟩,⟨⟨Z738,(R Z5783 u32 32),Z738,Z738⟩,⟨Z1887,(R Z6945 u64 64),Z1887,Z1887⟩,⟨Z2646,(R Z7681 u64 64),Z2646,Z2646⟩,Z3719⟩,⟨⟨(R Z1093 u86 86),Z6160,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u8 Z2058 8),Z7159,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2834,Z4498⟩⟩,⟨⟨⟨(R Z87 u74 74),Z5293,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1412,(R Z6568 u64 64),Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R (R Z7397 u16 16) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3091⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z5698,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6826,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),(R Z7566 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3417⟩,⟨⟨(R u76 Z822 76),Z5828,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1962,Z6975,Z1962,Z1962⟩,⟨(R Z2677 u84 84),Z7766,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3821⟩,⟨⟨(R u87 Z1178 87),(R Z6276 u16 16),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2083,(R (R Z7226 u64 64) u74 74),Z2083,Z2083⟩,Z2868,(R Z4554 u32 32)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5364 u29 29) u84 84),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1503,(R Z6710 u64 64),Z1503,Z1503⟩,⟨(R u109 Z2321 109),Z7424,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨(R u76 Z596 76),(R Z5738 u29 29),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1781,(R Z6883 u64 64),Z1781,Z1781⟩,⟨(R u49 Z2525 49),(R Z7611 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3506⟩,⟨⟨(R Z958 u23 23),Z5980,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1987,(R Z7021 u64 64),Z1987,Z1987⟩,⟨Z2734,(R Z7839 u64 64),Z2734,Z2734⟩,Z3866⟩,⟨⟨(R u87 Z1197 87),Z6340,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2155,(R Z7299 u16 16),Z2155,Z2155⟩,Z2886,(R Z4580 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4728,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1293,Z6428,Z1293,Z1293⟩,⟨(R u107 Z2229 107),(R Z7333 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u8 Z309 8),(R Z5399 u84 84),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1605,Z6779,Z1605,Z1605⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7474,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3296⟩,⟨⟨(R u109 Z660 109),(R Z5768 u32 32),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1862,(R Z6927 u16 16),Z1862,Z1862⟩,⟨(R u49 Z2579 49),Z7663,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3672⟩,⟨⟨Z1002,(R Z6105 u16 16),Z1002,Z1002⟩,⟨Z2046,(R Z7065 u16 16),Z2046,Z2046⟩,Z2816,Z4238⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5269 u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1371,Z6474,Z1371,Z1371⟩,⟨(R u43 Z2248 43),(R Z7379 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u8 Z372 8),(R Z5665 u32 32),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1660,(R Z6805 u64 64),Z1660,Z1660⟩,⟨Z2478,(R Z7511 u64 64),Z2478,Z2478⟩,Z3318⟩,⟨⟨(R Z749 u16 16),Z5791,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u45 Z1892 45),Z6959,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2650,(R Z7686 u64 64),Z2650,Z2650⟩,Z3758⟩,⟨⟨(R u30 (R u22 Z1103 22) 30),(R Z6218 u74 74),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z2063,(R Z7171 u64 64),Z2063,Z2063⟩,Z2844,(R (R Z4513 u29 29) u32 32)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5303,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1435 u26 26) u32 32),(R Z6626 u64 64),(R (R Z1435 u26 26) u32 32),(R (R Z1435 u26 26) u32 32)⟩,⟨(R u45 Z2308 45),Z7405,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3102⟩,⟨⟨(R u43 Z525 43),(R (R Z5709 u29 29) u32 32),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1731,Z6843,Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z7573,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5843,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1967,Z6979,Z1967,Z1967⟩,⟨Z2681,(R Z7817 u64 64),Z2681,Z2681⟩,Z3828⟩,⟨⟨(R u87 Z1182 87),Z6296,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2092,(R Z7253 u74 74),Z2092,Z2092⟩,Z2874,(R Z4560 u32 32)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5374 u32 32) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1507,Z6718,Z1507,Z1507⟩,⟨(R u109 Z2325 109),Z7429,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z609 76),(R Z5746 u29 29),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u107 Z1815 107),Z6897,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),(R Z7617 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3555⟩,⟨⟨(R u87 Z980 87),Z6006,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1991,Z7027,Z1991,Z1991⟩,⟨(R u62 (R u22 Z2749 22) 62),Z7844,(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩,Z3880⟩,⟨⟨Z1201,Z6352,Z1201,Z1201⟩,⟨Z2178,(R Z7303 u16 16),Z2178,Z2178⟩,Z2890,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5205 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1342 90),Z6436,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2234 107),(R Z7339 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u87 Z345 87),(R Z5408 u84 84),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1610,Z6787,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7482 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3300⟩,⟨⟨(R u78 Z712 78),(R Z5773 u32 32),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1875,Z6932,Z1875,Z1875⟩,⟨(R u113 Z2605 113),(R Z7672 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3682⟩,⟨⟨Z1006,Z6118,Z1006,Z1006⟩,⟨Z2050,Z7077,Z2050,Z2050⟩,(R u87 Z2820 87),(R (R Z4274 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5273 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1391,Z6484,Z1391,Z1391⟩,⟨(R u107 Z2271 107),(R Z7385 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5669 u32 32),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1670,Z6813,Z1670,Z1670⟩,⟨Z2484,Z7550,Z2484,Z2484⟩,Z3357⟩,⟨⟨Z775,Z5801,Z775,Z775⟩,⟨(R u109 Z1930 109),Z6964,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2660,Z7744,Z2660,Z2660⟩,Z3762⟩,⟨⟨(R u30 (R u22 Z1109 22) 30),(R Z6242 u16 16),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨(R u8 Z2067 8),(R (R (R Z7187 u16 16) u64 64) u74 74),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2852,(R Z4520 u29 29)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5353 u32 32) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1443 90),(R Z6672 u64 64),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2312 45),Z7411,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z5713 u29 29) u32 32),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1756,Z6865,Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R Z7577 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5853,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1976,Z6995,Z1976,Z1976⟩,⟨(R u113 Z2713 113),(R Z7829 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3835⟩,⟨⟨(R u87 Z1186 87),Z6304,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2100 u72 72),(R Z7279 u74 74),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2878,(R Z4568 u32 32)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5378 u32 32) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1514 u94 94),(R Z6730 u64 64),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2329,(R Z7433 u64 64),Z2329,Z2329⟩,Z3239⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z5754 u32 32),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u107 Z1828 107),(R Z6905 u74 74),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),(R Z7622 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3583⟩,⟨⟨Z990,Z6020,Z990,Z990⟩,⟨Z1995,(R Z7033 u64 64),Z1995,Z1995⟩,⟨Z2772,(R Z7850 u64 64),Z2772,Z2772⟩,Z3884⟩,⟨⟨(R u8 Z1220 8),Z6384,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2205 u74 74),(R Z7310 u16 16),(R Z2205 u74 74),(R Z2205 u74 74)⟩,Z2916,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5254,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R Z6446 u64 64),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨(R u107 Z2238 107),(R Z7357 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u8 Z356 8),(R Z5414 u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u87 Z1615 87),Z6791,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7487 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3310⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R Z5778 u32 32),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1882,Z6938,Z1882,Z1882⟩,⟨(R u113 Z2617 113),(R Z7677 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3707⟩,⟨⟨Z1042,Z6140,Z1042,Z1042⟩,⟨Z2054,Z7112,Z2054,Z2054⟩,(R u87 Z2828 87),(R Z4474 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5282,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1408,Z6518,Z1408,Z1408⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7392 u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3079⟩,⟨⟨(R u65 Z449 65),Z5683,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1674 u94 94),Z6822,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2496 49),(R Z7556 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3395⟩,⟨⟨(R u76 Z809 76),Z5823,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1949,Z6968,Z1949,Z1949⟩,⟨Z2668,Z7755,Z2668,Z2668⟩,Z3773⟩,⟨⟨(R u30 (R u22 Z1115 22) 30),(R Z6256 u16 16),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z2077,(R Z7209 u74 74),Z2077,Z2077⟩,(R Z2864 u64 64),(R Z4536 u29 29)⟩⟩,⟨⟨⟨Z139,(R Z5359 u84 84),Z139,Z139⟩,⟨(R u90 (R u76 Z1451 76) 90),Z6694,(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,⟨(R u109 Z2316 109),Z7418,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z554 107),(R Z5726 u29 29),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1774,Z6872,Z1774,Z1774⟩,⟨(R u113 Z2520 113),Z7593,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3496⟩,⟨⟨(R u90 Z929 90),(R Z5968 u16 16),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1983,Z7010,Z1983,Z1983⟩,⟨(R u113 Z2720 113),Z7835,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3859⟩,⟨⟨(R u87 Z1190 87),Z6328,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7293 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2882,(R Z4572 u32 32)⟩⟩,⟨⟨⟨(R u8 Z251 8),(R Z5383 u84 84),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1518,Z6742,Z1518,Z1518⟩,⟨(R u45 Z2334 45),Z7448,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3246⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R Z5758 u32 32),(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1840,(R (R Z6916 u64 64) u74 74),Z1840,Z1840⟩,⟨(R u113 Z2554 113),(R Z7629 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3620⟩,⟨⟨Z994,Z6042,Z994,Z994⟩,⟨Z2018,(R Z7054 u16 16),Z2018,Z2018⟩,(R (R Z2784 u86 86) u126 126),Z4208⟩,⟨⟨(R (R Z1275 u26 26) u29 29),Z6404,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u43 Z2214 43),(R Z7317 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2937 113),Z4684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4712,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z1286 90),Z6420,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2226 107),(R Z7330 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u90 Z2976 90)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z5392 u84 84),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1601,(R Z6773 u16 16),Z1601,Z1601⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7467 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3262⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5764 u32 32),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1856,(R Z6922 u16 16),Z1856,Z1856⟩,⟨Z2574,Z7646,Z2574,Z2574⟩,Z3641⟩,⟨⟨Z999,Z6056,Z999,Z999⟩,⟨Z2028,(R Z7062 u16 16),Z2028,Z2028⟩,(R Z2809 u23 23),Z4224⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5264 u29 29),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1362,Z6468,Z1362,Z1362⟩,⟨(R u43 Z2244 43),(R Z7375 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u8 Z365 8),(R Z5659 u29 29),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1656,Z6800,Z1656,Z1656⟩,⟨(R (R Z2459 u16 16) u64 64),Z7506,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3315⟩,⟨⟨(R Z746 u16 16),(R Z5785 u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1888,Z6953,Z1888,Z1888⟩,⟨Z2647,Z7682,Z2647,Z2647⟩,Z3721⟩,⟨⟨(R u30 (R u22 Z1097 22) 30),(R Z6168 u64 64),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨(R u8 Z2059 8),Z7160,(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2840,Z4500⟩⟩,⟨⟨⟨Z88,Z5298,Z88,Z88⟩,⟨Z1413,Z6608,Z1413,Z1413⟩,⟨(R u45 Z2300 45),Z7398,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3099⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5701,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6828 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z7567,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3418⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5831,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1964,Z6976,Z1964,Z1964⟩,⟨(R Z2678 u84 84),(R Z7802 u64 64),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3823⟩,⟨⟨(R u87 Z1179 87),(R Z6280 u16 16),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2086,(R Z7234 u74 74),Z2086,Z2086⟩,Z2869,(R Z4556 u32 32)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5367 u29 29) u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1504,(R Z6712 u64 64),Z1504,Z1504⟩,⟨(R u109 Z2322 109),Z7426,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R u76 Z597 76),(R Z5739 u29 29),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1782,Z6886,Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z7612,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3517⟩,⟨⟨(R Z959 u23 23),Z5984,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1988,Z7022,Z1988,Z1988⟩,⟨(R u62 (R u22 Z2743 22) 62),Z7840,(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩,Z3868⟩,⟨⟨(R u87 Z1198 87),(R Z6346 u64 64),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2175,(R Z7300 u16 16),Z2175,Z2175⟩,Z2887,(R Z4586 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5198 u32 32) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1306,Z6430,Z1306,Z1306⟩,⟨(R u107 Z2230 107),(R Z7336 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u87 Z340 87),(R Z5400 u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1606 87),Z6780,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7475,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3297⟩,⟨⟨(R u109 Z663 109),(R Z5769 u32 32),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1863,(R Z6928 u16 16),Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z7667,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3675⟩,⟨⟨Z1003,(R Z6108 u16 16),Z1003,Z1003⟩,⟨Z2047,(R (R Z7067 u16 16) u64 64),Z2047,Z2047⟩,(R u87 Z2817 87),Z4240⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5270 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1386,Z6476,Z1386,Z1386⟩,⟨(R u43 Z2250 43),(R (R Z7382 u16 16) u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3047⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5666 u32 32),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1661,Z6806,Z1661,Z1661⟩,⟨Z2481,Z7526,Z2481,Z2481⟩,Z3320⟩,⟨⟨Z772,Z5792,Z772,Z772⟩,⟨(R u109 Z1918 109),Z6960,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2651,(R Z7687 u64 64),Z2651,Z2651⟩,Z3759⟩,⟨⟨(R u30 (R u22 Z1104 22) 30),(R (R Z6230 u64 64) u74 74),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨(R u8 Z2064 8),(R Z7172 u64 64),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2846,(R (R Z4514 u29 29) u32 32)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5306,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1436 u12 12) u26 26) u32 32),(R Z6628 u64 64),(R (R (R Z1436 u12 12) u26 26) u32 32),(R (R (R Z1436 u12 12) u26 26) u32 32)⟩,⟨(R u45 Z2309 45),Z7406,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3103⟩,⟨⟨(R u43 Z530 43),(R (R Z5710 u29 29) u32 32),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1742,Z6844,Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z7574,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5844,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1969,Z6980,Z1969,Z1969⟩,⟨(R u49 Z2682 49),(R Z7822 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3829⟩,⟨⟨(R u87 Z1183 87),Z6298,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z2097 u72 72),(R Z7255 u74 74),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2875,(R Z4562 u32 32)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5375 u32 32) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1509,Z6719,Z1509,Z1509⟩,⟨(R u109 Z2326 109),Z7430,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u76 Z610 76),(R Z5747 u29 29),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u107 Z1818 107),(R Z6900 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),Z7618,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3560⟩,⟨⟨(R u87 Z981 87),Z6008,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1992,(R Z7030 u64 64),Z1992,Z1992⟩,⟨(R u22 Z2750 22),(R Z7845 u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3881⟩,⟨⟨(R u22 (R u8 Z1213 8) 22),Z6356,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2198,(R Z7304 u16 16),Z2198,Z2198⟩,Z2891,Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5248 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1348 90),Z6438,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2235 107),(R Z7341 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u87 Z346 87),(R Z5409 u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1611,Z6788,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7483,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3307⟩,⟨⟨(R (R u78 (R Z718 u74 74) 78) u94 94),(R Z5774 u32 32),(R (R u78 (R Z718 u74 74) 78) u94 94),(R (R u78 (R Z718 u74 74) 78) u94 94)⟩,⟨Z1876,Z6933,Z1876,Z1876⟩,⟨(R u113 Z2612 113),Z7673,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3683⟩,⟨⟨Z1007,Z6120,Z1007,Z1007⟩,⟨Z2051,Z7078,Z2051,Z2051⟩,Z2821,(R (R Z4276 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5274 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1393,Z6488,Z1393,Z1393⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7386 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5671 u32 32),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1671,Z6814,Z1671,Z1671⟩,⟨Z2485,Z7552,Z2485,Z2485⟩,Z3359⟩,⟨⟨Z776,Z5807,Z776,Z776⟩,⟨(R u109 Z1931 109),Z6965,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2662,Z7748,Z2662,Z2662⟩,Z3763⟩,⟨⟨(R u30 (R u22 Z1110 22) 30),(R Z6244 u16 16),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨(R u8 Z2068 8),(R Z7190 u74 74),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2853,(R Z4524 u29 29)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5354 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u76 Z1445 76),Z6674,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2313 109),Z7413,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z5714 u29 29) u32 32),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1768,Z6869,Z1768,Z1768⟩,⟨(R u113 Z2517 113),Z7590,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩,⟨⟨Z883,Z5854,Z883,Z883⟩,⟨Z1979,Z6996,Z1979,Z1979⟩,⟨(R u113 Z2714 113),(R Z7832 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3847⟩,⟨⟨(R u87 Z1187 87),Z6312,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2101 u72 72),(R Z7283 u74 74),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2879,(R Z4569 u32 32)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5379 u32 32) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1515 u94 94),(R Z6732 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2330 45),Z7438,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3241⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z5755 u32 32),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨(R u107 Z1830 107),(R Z6907 u74 74),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2551 113),Z7623,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3585⟩,⟨⟨Z991,(R Z6028 u64 64),Z991,Z991⟩,⟨Z1996,(R Z7035 u64 64),Z1996,Z1996⟩,⟨(R Z2781 u126 126),(R Z7851 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3885⟩,⟨⟨(R u87 Z1236 87),Z6392,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z2206 u74 74),(R Z7314 u16 16),(R Z2206 u74 74),(R Z2206 u74 74)⟩,(R u113 Z2921 113),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5257,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 (R Z1357 u74 74) 90),(R Z6448 u64 64),(R u90 (R Z1357 u74 74) 90),(R u90 (R Z1357 u74 74) 90)⟩,⟨(R u107 Z2239 107),(R Z7358 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u8 Z357 8),(R Z5416 u84 84),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u87 Z1616 87),(R Z6792 u64 64),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2435,(R Z7488 u64 64),Z2435,Z2435⟩,(R Z3311 u126 126)⟩,⟨⟨(R (R u78 (R Z722 u74 74) 78) u94 94),(R Z5779 u32 32),(R (R u78 (R Z722 u74 74) 78) u94 94),(R (R u78 (R Z722 u74 74) 78) u94 94)⟩,⟨Z1884,Z6940,Z1884,Z1884⟩,⟨Z2626,Z7678,Z2626,Z2626⟩,Z3708⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z6148,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2055,(R Z7117 u64 64),Z2055,Z2055⟩,(R u87 Z2829 87),(R Z4475 u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5284,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1409,Z6540,Z1409,Z1409⟩,⟨(R u107 Z2276 107),(R Z7393 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3085⟩,⟨⟨(R Z455 u74 74),Z5688,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1675 u94 94),Z6823,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2505 49),Z7557,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3397⟩,⟨⟨(R u78 (R u76 Z815 76) 78),Z5824,(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1955,Z6969,Z1955,Z1955⟩,⟨Z2671,Z7757,Z2671,Z2671⟩,Z3793⟩,⟨⟨(R u87 Z1175 87),(R Z6264 u16 16),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2078,(R Z7211 u74 74),Z2078,Z2078⟩,(R Z2865 u64 64),(R Z4540 u29 29)⟩⟩,⟨⟨⟨Z141,(R Z5360 u84 84),Z141,Z141⟩,⟨(R u90 Z1452 90),(R Z6698 u64 64),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2317 109),Z7419,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z556 107),(R Z5733 u29 29),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1775,(R Z6873 u64 64),Z1775,Z1775⟩,⟨(R u113 Z2521 113),Z7594,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3498⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z5972,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1984,Z7012,Z1984,Z1984⟩,⟨(R u113 Z2725 113),(R Z7836 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3860⟩,⟨⟨(R u87 Z1193 87),Z6332,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7294 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2883,(R Z4574 u32 32)⟩⟩,⟨⟨⟨(R u8 Z260 8),(R Z5385 u84 84),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1572,(R Z6758 u74 74),Z1572,Z1572⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7449,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3248⟩,⟨⟨Z618,(R Z5760 u32 32),Z618,Z618⟩,⟨Z1847,(R Z6917 u16 16),Z1847,Z1847⟩,⟨(R u113 Z2555 113),(R Z7632 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3632⟩,⟨⟨Z995,Z6044,Z995,Z995⟩,⟨Z2020,(R Z7056 u16 16),Z2020,Z2020⟩,(R (R Z2785 u86 86) u126 126),(R Z4212 u29 29)⟩,⟨⟨(R (R Z1276 u26 26) u29 29),Z6406,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u43 Z2222 43),(R Z7318 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2942,Z4694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4720,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z1287 90),Z6422,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2227 107),(R (R Z7331 u16 16) u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u90 Z2982 90)⟩,⟨⟨Z300,(R Z5393 u84 84),Z300,Z300⟩,⟨Z1602,(R Z6774 u16 16),Z1602,Z1602⟩,⟨(R u109 Z2360 109),Z7470,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3263⟩,⟨⟨(R u109 Z657 109),(R Z5765 u32 32),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1858,(R Z6925 u16 16),Z1858,Z1858⟩,⟨(R u49 Z2576 49),Z7647,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3654⟩,⟨⟨Z1000,Z6072,Z1000,Z1000⟩,⟨Z2043,(R Z7063 u16 16),Z2043,Z2043⟩,(R Z2810 u23 23),Z4232⟩⟩,⟨⟨⟨Z35,(R Z5267 u29 29),Z35,Z35⟩,⟨Z1365,Z6470,Z1365,Z1365⟩,⟨(R u43 Z2245 43),(R (R Z7376 u16 16) u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u8 Z366 8),(R Z5663 u32 32),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1658,Z6801,Z1658,Z1658⟩,⟨(R (R Z2460 u16 16) u64 64),Z7507,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3316 u126 126)⟩,⟨⟨(R Z747 u16 16),(R Z5787 u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1889,Z6955,Z1889,Z1889⟩,⟨Z2648,Z7683,Z2648,Z2648⟩,Z3735⟩,⟨⟨(R u30 (R u22 Z1100 22) 30),(R Z6182 u74 74),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z2060,(R Z7162 u64 64),Z2060,Z2060⟩,Z2841,Z4504⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5299,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1422,Z6612,Z1422,Z1422⟩,⟨(R u45 Z2301 45),Z7399,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3100⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z5702,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6833,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),Z7571,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3420⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5838,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1965,Z6977,Z1965,Z1965⟩,⟨(R Z2679 u84 84),Z7804,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3825⟩,⟨⟨(R u87 Z1180 87),(R Z6284 u16 16),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2087,(R (R Z7237 u64 64) u74 74),Z2087,Z2087⟩,Z2870,(R Z4557 u32 32)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5369 u29 29) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1505,Z6713,Z1505,Z1505⟩,⟨(R u109 Z2323 109),Z7427,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3211⟩,⟨⟨(R u76 Z599 76),(R Z5740 u29 29),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1784,Z6889,Z1784,Z1784⟩,⟨(R u49 Z2528 49),Z7613,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3519⟩,⟨⟨Z960,Z5992,Z960,Z960⟩,⟨Z1989,Z7023,Z1989,Z1989⟩,⟨(R u62 Z2745 62),(R Z7841 u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩,Z3874⟩,⟨⟨(R u87 Z1199 87),(R Z6348 u64 64),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2176,(R Z7301 u16 16),Z2176,Z2176⟩,Z2888,(R Z4588 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5199 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1335 90),Z6432,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2232 107),(R Z7337 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2993 u126 126)⟩,⟨⟨(R u87 Z342 87),(R Z5404 u84 84),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1607 87),Z6781,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7478 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3298⟩,⟨⟨(R u109 Z664 109),(R Z5770 u32 32),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1870,(R Z6930 u16 16),Z1870,Z1870⟩,⟨(R u113 Z2602 113),Z7668,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3679⟩,⟨⟨Z1004,Z6112,Z1004,Z1004⟩,⟨Z2048,Z7068,Z2048,Z2048⟩,Z2818,Z4244⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5271 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1387,Z6478,Z1387,Z1387⟩,⟨(R u107 Z2269 107),(R Z7383 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3052⟩,⟨⟨(R u8 Z376 8),(R Z5667 u32 32),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1668,Z6811,Z1668,Z1668⟩,⟨Z2482,Z7527,Z2482,Z2482⟩,Z3323⟩,⟨⟨Z773,Z5796,Z773,Z773⟩,⟨(R u109 Z1924 109),Z6961,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2652,Z7719,Z2652,Z2652⟩,Z3760⟩,⟨⟨(R u30 (R u22 Z1106 22) 30),(R Z6236 u16 16),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨(R u8 Z2065 8),(R (R Z7176 u16 16) u74 74),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2847,(R (R Z4515 u29 29) u32 32)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5307,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1440 90),Z6638,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2310 45),Z7407,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3104⟩,⟨⟨(R u43 Z531 43),(R (R Z5711 u29 29) u32 32),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1754,Z6857,Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z7575,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5846,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1973,(R Z6981 u64 64),Z1973,Z1973⟩,⟨(R u113 Z2708 113),Z7823,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3830⟩,⟨⟨(R u87 Z1184 87),Z6300,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2098 u72 72),(R (R Z7271 u64 64) u74 74),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2876,(R Z4564 u32 32)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5376 u32 32) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1510,Z6725,Z1510,Z1510⟩,⟨(R u109 Z2327 109),Z7431,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u76 Z611 76),(R Z5749 u29 29),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u107 Z1819 107),(R (R Z6901 u16 16) u74 74),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z7619,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3575⟩,⟨⟨Z982,Z6012,Z982,Z982⟩,⟨Z1993,Z7031,Z1993,Z1993⟩,⟨(R u62 (R u22 Z2754 22) 62),(R Z7847 u64 64),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩,Z3882⟩,⟨⟨(R u22 Z1214 22),Z6364,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R Z2203 u74 74),(R (R Z7306 u16 16) u64 64),(R Z2203 u74 74),(R Z2203 u74 74)⟩,Z2892,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5251,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),Z6440,(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨(R u107 Z2236 107),(R Z7345 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R Z348 u72 72),(R Z5411 u84 84),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u87 Z1612 87),Z6789,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7484,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3308⟩,⟨⟨(R u78 (R Z719 u74 74) 78),(R Z5775 u32 32),(R u78 (R Z719 u74 74) 78),(R u78 (R Z719 u74 74) 78)⟩,⟨Z1879,Z6934,Z1879,Z1879⟩,⟨(R u113 Z2614 113),Z7674,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3684⟩,⟨⟨Z1008,Z6124,Z1008,Z1008⟩,⟨Z2052,(R Z7081 u64 64),Z2052,Z2052⟩,(R u87 Z2822 87),(R Z4472 u29 29)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5276 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1395,(R Z6490 u64 64),Z1395,Z1395⟩,⟨(R u107 Z2273 107),(R (R Z7387 u16 16) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3076⟩,⟨⟨(R u1 Z414 1),Z5676,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1672 u94 94),(R Z6817 u64 64),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2490 49),Z7553,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3392⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z5818,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1939,Z6966,Z1939,Z1939⟩,⟨Z2665,Z7750,Z2665,Z2665⟩,Z3764⟩,⟨⟨(R u30 (R u22 Z1112 22) 30),(R Z6246 u16 16),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨(R u8 Z2069 8),(R Z7196 u74 74),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2856,(R Z4528 u29 29)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5356 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1446,Z6680,Z1446,Z1446⟩,⟨(R u109 Z2314 109),Z7415,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z5716 u29 29) u32 32),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1769,Z6870,Z1769,Z1769⟩,⟨(R u113 Z2518 113),Z7591,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3493⟩,⟨⟨(R u22 Z895 22),Z5865,(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1981,Z6997,Z1981,Z1981⟩,⟨(R u113 Z2718 113),Z7833,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3854⟩,⟨⟨(R u87 Z1188 87),Z6320,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7286 u64 64) u74 74),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2880,(R Z4570 u32 32)⟩⟩,⟨⟨⟨Z244,(R (R Z5381 u32 32) u84 84),Z244,Z244⟩,⟨(R Z1516 u94 94),Z6733,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2331 45),Z7445,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3242⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R Z5756 u32 32),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1833,(R Z6910 u74 74),Z1833,Z1833⟩,⟨(R u113 Z2552 113),(R Z7626 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3586⟩,⟨⟨Z992,Z6032,Z992,Z992⟩,⟨Z2006,(R Z7036 u64 64),Z2006,Z2006⟩,(R (R Z2782 u86 86) u126 126),(R Z4192 u84 84)⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R Z6400 u64 64),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨(R u43 Z2212 43),(R Z7315 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2924 113),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5258 u29 29) u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),Z6456,(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨(R u107 Z2240 107),(R Z7359 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u8 Z359 8),(R (R Z5653 u29 29) u32 32),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1617,Z6793,Z1617,Z1617⟩,⟨(R Z2456 u64 64),(R Z7500 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3312 u126 126)⟩,⟨⟨(R (R u78 (R Z723 u74 74) 78) u94 94),(R Z5780 u32 32),(R (R u78 (R Z723 u74 74) 78) u94 94),(R (R u78 (R Z723 u74 74) 78) u94 94)⟩,⟨Z1885,Z6941,Z1885,Z1885⟩,⟨Z2628,Z7679,Z2628,Z2628⟩,Z3712⟩,⟨⟨(R u87 Z1082 87),Z6154,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u8 Z2056 8),Z7133,(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u87 Z2831 87),(R Z4476 u32 32)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5286,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1410,Z6552,Z1410,Z1410⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z7394 u16 16) u64 64),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3087⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z5692,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1676,Z6824,Z1676,Z1676⟩,⟨(R u113 Z2506 113),(R Z7563 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3399⟩,⟨⟨(R u78 (R u76 Z816 76) 78),Z5825,(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1956,(R Z6970 u64 64),Z1956,Z1956⟩,⟨Z2675,Z7759,Z2675,Z2675⟩,Z3794⟩,⟨⟨(R u87 Z1176 87),(R Z6270 u16 16),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2080,(R Z7213 u74 74),Z2080,Z2080⟩,(R Z2866 u64 64),(R Z4544 u29 29)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5362 u84 84),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 (R u76 Z1455 76) 90),(R Z6700 u64 64),(R u90 (R u76 Z1455 76) 90),(R u90 (R u76 Z1455 76) 90)⟩,⟨(R u109 Z2319 109),Z7420,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u107 Z557 107),(R Z5734 u29 29),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1779,Z6874,Z1779,Z1779⟩,⟨Z2522,(R Z7596 u64 64),Z2522,Z2522⟩,Z3500⟩,⟨⟨Z936,Z5976,Z936,Z936⟩,⟨Z1985,Z7016,Z1985,Z1985⟩,⟨(R u113 Z2726 113),Z7837,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3861⟩,⟨⟨(R u87 Z1194 87),Z6334,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7295 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2884,(R Z4576 u32 32)⟩⟩,⟨⟨⟨(R u22 (R u8 Z263 8) 22),(R Z5386 u84 84),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1591,(R Z6764 u16 16),Z1591,Z1591⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7452 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3258⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5761 u32 32),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1849,(R Z6918 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z7639,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3633⟩,⟨⟨Z996,Z6050,Z996,Z996⟩,⟨Z2021,(R Z7057 u16 16),Z2021,Z2021⟩,(R (R Z2786 u86 86) u126 126),(R Z4214 u32 32)⟩,⟨⟨(R (R Z1279 u26 26) u29 29),Z6410,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u43 Z2223 43),(R Z7320 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2946,Z4696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4726,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1292,Z6426,Z1292,Z1292⟩,⟨(R u107 Z2228 107),(R Z7332 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u8 Z302 8),(R Z5398 u84 84),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u87 Z1603 87),(R Z6775 u16 16),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7473 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3295⟩,⟨⟨(R u109 Z659 109),(R Z5767 u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1859,(R Z6926 u16 16),Z1859,Z1859⟩,⟨(R u49 Z2578 49),Z7660,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3656⟩,⟨⟨Z1001,(R Z6100 u64 64),Z1001,Z1001⟩,⟨Z2044,(R Z7064 u16 16),Z2044,Z2044⟩,Z2815,Z4236⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5268 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1366,Z6472,Z1366,Z1366⟩,⟨(R u43 Z2247 43),(R Z7377 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u8 Z369 8),(R Z5664 u32 32),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1659,Z6802,Z1659,Z1659⟩,⟨Z2475,Z7508,Z2475,Z2475⟩,Z3317⟩,⟨⟨(R Z748 u16 16),Z5790,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1890,(R Z6958 u64 64),Z1890,Z1890⟩,⟨Z2649,(R Z7684 u64 64),Z2649,Z2649⟩,Z3756⟩,⟨⟨(R u22 Z1102 22),(R Z6188 u74 74),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u8 Z2062 8),(R Z7169 u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2843,Z4512⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5300,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1434 u12 12) u26 26) u32 32),Z6616,(R (R (R Z1434 u12 12) u26 26) u32 32),(R (R (R Z1434 u12 12) u26 26) u32 32)⟩,⟨(R u45 Z2306 45),Z7401,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3101⟩,⟨⟨Z512,(R (R Z5708 u29 29) u32 32),Z512,Z512⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6842,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z7572,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5840,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1966,Z6978,Z1966,Z1966⟩,⟨(R Z2680 u84 84),(R Z7814 u64 64),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3826⟩,⟨⟨(R u87 Z1181 87),(R (R Z6292 u16 16) u64 64),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2089,(R Z7251 u74 74),Z2089,Z2089⟩,Z2873,(R Z4558 u32 32)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5373 u32 32) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1506,Z6716,Z1506,Z1506⟩,⟨(R u109 Z2324 109),Z7428,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u76 Z608 76),(R Z5743 u29 29),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u43 Z1789 43),Z6895,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),Z7614,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3553⟩,⟨⟨(R u87 Z979 87),Z6000,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1990,(R Z7026 u64 64),Z1990,Z1990⟩,⟨(R u62 Z2748 62),Z7843,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3875⟩,⟨⟨(R u87 Z1200 87),Z6350,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2177,(R Z7302 u16 16),Z2177,Z2177⟩,Z2889,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5204 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1337 90),Z6434,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2233 107),(R Z7338 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2999⟩,⟨⟨(R u87 Z343 87),(R Z5405 u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1609 87),Z6783,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7479,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3299⟩,⟨⟨(R u78 Z699 78),(R Z5771 u32 32),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1873,(R (R Z6931 u16 16) u64 64),Z1873,Z1873⟩,⟨(R u113 Z2603 113),Z7669,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3680⟩,⟨⟨Z1005,Z6116,Z1005,Z1005⟩,⟨Z2049,Z7069,Z2049,Z2049⟩,Z2819,Z4252⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5272 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1388,Z6480,Z1388,Z1388⟩,⟨(R u107 Z2270 107),(R Z7384 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3067⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5668 u32 32),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1669,Z6812,Z1669,Z1669⟩,⟨Z2483,Z7548,Z2483,Z2483⟩,Z3326⟩,⟨⟨Z774,Z5799,Z774,Z774⟩,⟨(R u109 Z1925 109),Z6963,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2659,(R Z7726 u64 64),Z2659,Z2659⟩,Z3761⟩,⟨⟨(R u22 Z1107 22),(R Z6240 u16 16),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2066,(R (R Z7184 u16 16) u74 74),Z2066,Z2066⟩,Z2850,(R (R Z4516 u29 29) u32 32)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5309,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 (R u76 Z1442 76) 90),(R Z6650 u64 64),(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨(R u45 Z2311 45),(R Z7410 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3105⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z5712 u29 29) u32 32),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1755,Z6863,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z7576,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5851,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1975,Z6994,Z1975,Z1975⟩,⟨(R u113 Z2712 113),(R Z7826 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3831⟩,⟨⟨(R u87 Z1185 87),Z6302,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2099 u72 72),(R (R Z7277 u64 64) u74 74),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2877,(R Z4566 u32 32)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5377 u32 32) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1513 u94 94),Z6727,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2328 109),Z7432,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3238⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z5753 u32 32),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u107 Z1827 107),(R Z6904 u74 74),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),Z7621,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3581⟩,⟨⟨(R Z986 u84 84),Z6014,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1994,Z7032,Z1994,Z1994⟩,⟨Z2763,(R Z7848 u64 64),Z2763,Z2763⟩,Z3883⟩,⟨⟨(R u22 (R u8 Z1217 8) 22),Z6372,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R Z2204 u74 74),(R Z7308 u16 16),(R Z2204 u74 74),(R Z2204 u74 74)⟩,(R u49 Z2902 49),Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5253,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z6442,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2237 107),(R Z7347 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u8 Z354 8),(R Z5412 u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u87 Z1613 87),Z6790,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7485 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3309⟩,⟨⟨(R (R u78 (R Z720 u74 74) 78) u94 94),(R Z5776 u32 32),(R (R u78 (R Z720 u74 74) 78) u94 94),(R (R u78 (R Z720 u74 74) 78) u94 94)⟩,⟨Z1881,Z6936,Z1881,Z1881⟩,⟨(R u113 Z2616 113),Z7675,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3688⟩,⟨⟨Z1009,Z6132,Z1009,Z1009⟩,⟨(R u8 Z2053 8),Z7103,(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u87 Z2823 87),(R Z4473 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5281,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1407,(R Z6492 u64 64),Z1407,Z1407⟩,⟨(R u107 Z2274 107),(R Z7388 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z446 65),Z5681,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1673 u94 94),Z6819,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2495 49),Z7555,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3394⟩,⟨⟨(R u78 Z807 78),Z5819,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1943,Z6967,Z1943,Z1943⟩,⟨Z2666,Z7752,Z2666,Z2666⟩,Z3765⟩,⟨⟨(R u30 (R u22 Z1113 22) 30),(R Z6248 u16 16),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z2076,(R (R Z7201 u64 64) u74 74),Z2076,Z2076⟩,Z2859,(R Z4532 u29 29)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5357 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u76 Z1449 76),(R Z6688 u64 64),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2315 109),Z7417,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z551 107),(R Z5721 u29 29),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1772,Z6871,Z1772,Z1772⟩,⟨(R u113 Z2519 113),Z7592,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3495⟩,⟨⟨(R Z907 u26 26),Z5867,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1982,Z6999,Z1982,Z1982⟩,⟨(R u113 Z2719 113),Z7834,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3858⟩,⟨⟨(R u87 Z1189 87),Z6324,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7289 u64 64) u74 74),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2881,(R Z4571 u32 32)⟩⟩,⟨⟨⟨Z247,(R Z5382 u84 84),Z247,Z247⟩,⟨(R Z1517 u94 94),Z6736,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7447,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3244⟩,⟨⟨(R u76 Z616 76),(R Z5757 u32 32),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1837,(R Z6913 u74 74),Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z7627,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3613⟩,⟨⟨Z993,(R Z6040 u16 16),Z993,Z993⟩,⟨Z2017,(R Z7053 u16 16),Z2017,Z2017⟩,(R Z2783 u86 86),Z4206⟩,⟨⟨Z1254,Z6402,Z1254,Z1254⟩,⟨(R u43 Z2213 43),(R Z7316 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2928 113),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5261 u29 29),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),Z6464,(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨(R u107 Z2241 107),(R Z7371 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u8 Z360 8),(R Z5656 u29 29),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u87 Z1618 87),Z6794,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),Z7502,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3313 u126 126)⟩,⟨⟨Z724,(R Z5782 u32 32),Z724,Z724⟩,⟨Z1886,Z6942,Z1886,Z1886⟩,⟨Z2645,Z7680,Z2645,Z2645⟩,Z3716⟩,⟨⟨(R u87 Z1083 87),Z6156,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2057,(R Z7157 u64 64),Z2057,Z2057⟩,(R u87 Z2833 87),Z4484⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5288,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1411,Z6560,Z1411,Z1411⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7395 u16 16),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3089⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u26 26),Z5694,(R (R (R Z482 u12 12) u14 14) u26 26),(R (R (R Z482 u12 12) u14 14) u26 26)⟩,⟨(R Z1677 u94 94),Z6825,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2507 113),Z7564,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3412⟩,⟨⟨(R u78 Z819 78),Z5827,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1959,Z6971,Z1959,Z1959⟩,⟨(R Z2676 u84 84),(R Z7765 u64 64),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3800⟩,⟨⟨(R u87 Z1177 87),(R Z6272 u16 16),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2081,(R Z7215 u74 74),Z2081,Z2081⟩,Z2867,(R Z4552 u29 29)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z5363 u29 29) u32 32) u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u76 Z1458 76),(R Z6708 u64 64),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2320 109),(R Z7422 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u62 (R u30 Z3165 30) 62)⟩,⟨⟨(R u107 Z558 107),(R Z5737 u29 29),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1780,(R Z6880 u64 64),Z1780,Z1780⟩,⟨(R u49 Z2523 49),Z7608,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3503⟩,⟨⟨(R Z957 u23 23),Z5978,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1986,Z7018,Z1986,Z1986⟩,⟨Z2731,Z7838,Z2731,Z2731⟩,Z3863⟩,⟨⟨(R u87 Z1195 87),Z6336,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7297 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2885,(R Z4578 u32 32)⟩⟩,⟨⟨⟨(R u78 Z282 78),(R Z5387 u84 84),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1599,(R Z6766 u16 16),Z1599,Z1599⟩,⟨(R u109 Z2356 109),Z7462,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3260⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5762 u32 32),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1850,(R Z6919 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2557 113),(R Z7642 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3637⟩,⟨⟨Z997,Z6052,Z997,Z997⟩,⟨Z2025,(R Z7058 u16 16),Z2025,Z2025⟩,Z2787,(R Z4216 u32 32)⟩,⟨⟨(R u90 Z1281 90),Z6412,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2224 43),(R Z7326 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u62 Z2958 62),Z4700⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24472 ok24472)
