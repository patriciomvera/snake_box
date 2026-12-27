import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s20665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100062001102902) (lf 57349) (lf 57349)) (node (lf 4362477609) (lf 1153055654153191432) (lf 4362477609) (lf 4362477609)) (lf 134704470204565) (lf 16577781943)) (node (node (lf 1812045835) (lf 954873078608461896) (lf 1812045835) (lf 1812045835)) (node (lf 105015911276715) (lf 1153014973027663892) (lf 105015911276715) (lf 105015911276715)) (lf 794719) (lf 3326245)) (node (node (lf 1777813) (lf 1062965520469164052) (lf 1777813) (lf 1777813)) (node (lf 13490512007) (lf 1153035864822644772) (lf 13490512007) (lf 13490512007)) (lf 1908841) (lf 3244397)) (node (node (lf 57727112241189) (lf 1098994320709419076) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510062301325) (lf 140749837844530) (lf 121510062301325) (lf 121510062301325)) (lf 17114734831) (lf 13422362654))) (node (node (node (lf 1089541) (lf 131953610063926) (lf 1089541) (lf 1089541)) (node (lf 1089973376418857106) (lf 936825693676109836) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 2023641) (lf 1144052310303654074)) (node (node (lf 11610988677) (lf 116562057658446) (lf 11610988677) (lf 11610988677)) (node (lf 1564735) (lf 140749837598740) (lf 1564735) (lf 1564735)) (lf 1990885) (lf 3391797)) (node (node (lf 1269901) (lf 122606686961702) (lf 1269901) (lf 1269901)) (node (lf 128106595147973) (lf 8781496947082539794470) (lf 128106595147973) (lf 128106595147973)) (lf 1080992019110461608) (lf 3506553)) (node (node (lf 128104447385737) (lf 1152999579059339272) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858300559) (lf 140750643200068) (lf 114912858300559) (lf 114912858300559)) (lf 62129722695761) (lf 11544100904))) (node (node (node (lf 13221601413) (lf 954865382027067450) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503578646) (lf 1153029266142167052) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8120901705) (lf 9445881521099197104318)) (node (node (lf 3288440841) (lf 139646433427552) (lf 3288440841) (lf 3288440841)) (node (lf 35738356260913) (lf 8560036937906308562980) (lf 35738356260913) (lf 35738356260913)) (lf 7852630117) (lf 3293509)) (node (node (lf 319523) (lf 1098994318964588586) (lf 319523) (lf 319523)) (node (lf 7969930299079227113608) (lf 140749434142768) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040943819) (lf 1335360)) (node (node (lf 12550758539) (lf 7674611221371986198536) (lf 12550758539) (lf 12550758539)) (node (lf 5436465225) (lf 8781587031169715273788) (lf 5436465225) (lf 5436465225)) (lf 1153054011731837160) (lf 918826689403387944))) (node (node (node (lf 11208351879) (lf 113256140750912) (lf 11208351879) (lf 11208351879)) (node (lf 9076626847213796245654) (lf 8707709957593427836942) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827019) (lf 3293449)) (node (node (lf 1220741) (lf 1044951121154342920) (lf 1220741) (lf 1220741)) (node (lf 125907840344261) (lf 1153019372147982372) (lf 125907840344261) (lf 125907840344261)) (lf 9003074085041038983332) (lf 3440993)) (node (node (lf 1026915284114751620) (lf 17181696184) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162629) (lf 1062963868517138480) (lf 59928820162629) (lf 59928820162629)) (lf 1080994218401956012) (lf 1144006672784883742)) (node (node (lf 1062952877763625100) (lf 7674692286165279014920) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 132505178579145) (lf 1153052359242137662) (lf 132505178579145) (lf 132505178579145)) (lf 134706416615636) (lf 12215222326)))) (node (node (node (node (lf 548875) (lf 900819987475267638) (lf 548875) (lf 548875)) (node (lf 1369155863667154984) (lf 7010402336126691033100) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 9003002017000365523092) (lf 1693419988264583256)) (node (node (lf 9597722763) (lf 131954818023496) (lf 9597722763) (lf 9597722763)) (node (lf 138001260109995) (lf 140747420860436) (lf 138001260109995) (lf 138001260109995)) (lf 1827023) (lf 3326247)) (node (node (lf 1777849) (lf 116009482977316) (lf 1777849) (lf 1777849)) (node (lf 1646665) (lf 6936741474914936373286) (lf 1646665) (lf 1646665)) (lf 66527500509225) (lf 3211631)) (node (node (lf 26940786647049) (lf 140753327874156) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306960629901) (lf 1153024870645727282) (lf 130306960629901) (lf 130306960629901)) (lf 140203773452495) (lf 113256140750878))) (node (node (node (lf 1409392645) (lf 954865381221597242) (lf 1409392645) (lf 1409392645)) (node (lf 7852236851) (lf 7674647252368028483596) (lf 7852236851) (lf 7852236851)) (lf 1728663) (lf 14093884496544902398014)) (node (node (lf 2080497675) (lf 131955220676686) (lf 2080497675) (lf 2080497675)) (node (lf 35738356211743) (lf 9002857866071852417044) (lf 35738356211743) (lf 35738356211743)) (lf 1990887) (lf 3359035)) (node (node (lf 1548437) (lf 1044957720237375526) (lf 1548437) (lf 1548437)) (node (lf 128106595147913) (lf 140748897255466) (lf 128106595147913) (lf 128106595147913)) (lf 1080992018976014504) (lf 3359103)) (node (node (lf 1044928033423917192) (lf 738665108900970504) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405532717199) (lf 1099008063799459948) (lf 131405532717199) (lf 131405532717199)) (lf 13577312605488242360368) (lf 837761893963087912))) (node (node (node (lf 7231862348606289805445) (lf 102262635233338) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101717107957911) (lf 1153051256375050252) (lf 101717107957911) (lf 101717107957911)) (lf 761931) (lf 2105598)) (node (node (lf 1225023082331226124) (lf 17046683768) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 175926223028272) (lf 801730896981262372) (lf 175926223028272) (lf 175926223028272)) (lf 7852564517) (lf 3391821)) (node (node (lf 1368227) (lf 122608163455024) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443753096) (lf 17181376560) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1941613) (lf 1597536)) (node (node (lf 130303739125925) (lf 936823494652854280) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 1153049060572987452) (lf 53331750395977) (lf 53331750395977)) (lf 1990771) (lf 8855364989270316662824))) (node (node (node (lf 7305658333200028598407) (lf 14227767360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416630952) (lf 1153025967741452302) (lf 12416630952) (lf 12416630952)) (lf 2056403) (lf 3326221)) (node (node (lf 3691241495) (lf 950340894631034892) (lf 3691241495) (lf 3691241495)) (node (lf 125908377247941) (lf 1098979475154960420) (lf 125908377247941) (lf 125908377247941)) (lf 7449927719) (lf 3539297)) (node (node (lf 10847144904496058220550) (lf 1044951124644003900) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344237589254090412032012) (lf 1062977062656868400) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69826572574799) (lf 12214255646)) (node (node (lf 12819193999) (lf 1153024867827154952) (lf 12819193999) (lf 12819193999)) (node (lf 131955422757064) (lf 8781695128555888640080) (lf 131955422757064) (lf 131955422757064)) (lf 134706416615636) (lf 1080976072298594380)))) (node (node (node (node (lf 1204357) (lf 927841585239539766) (lf 1204357) (lf 1204357)) (node (lf 7718002739) (lf 7674512144379207122956) (lf 7718002739) (lf 7718002739)) (lf 778263) (lf 8523833459)) (node (node (lf 13624270987) (lf 8855365009061525962828) (lf 13624270987) (lf 13624270987)) (node (lf 9224227824150619963546) (lf 7674647256766074994708) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1585320401457348688) (lf 3326251)) (node (node (lf 3959676955) (lf 950362886474530852) (lf 3959676955) (lf 3959676955)) (node (lf 57730333745221) (lf 140748628820006) (lf 57730333745221) (lf 57730333745221)) (lf 132506789404873) (lf 3457393)) (node (node (lf 101716168335525) (lf 7010393326728413020168) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898132620) (lf 1153049059901898802) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9372026984762366017742) (lf 131948912312350))) (node (node (node (lf 4630683653) (lf 1144016568389730362) (lf 4630683653) (lf 4630683653)) (node (lf 4093943829) (lf 1098979473544347660) (lf 4093943829) (lf 4093943829)) (lf 1630359) (lf 141304358985967)) (node (node (lf 13892706439) (lf 1144030862041153620) (lf 13892706439) (lf 13892706439)) (node (lf 69823216705591) (lf 1153035863748902932) (lf 69823216705591) (lf 69823216705591)) (lf 1990851) (lf 3375425)) (node (node (lf 12684796045) (lf 950362886877184042) (lf 12684796045) (lf 12684796045)) (node (lf 128107668906181) (lf 140749837778986) (lf 128107668906181) (lf 128107668906181)) (lf 8255299691) (lf 3506559)) (node (node (lf 1342104577679573002) (lf 8560027915313891016712) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 8781650092566125297806) (lf 1153025970828460092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192107217) (lf 954855485616947240))) (node (node (node (lf 2617368583) (lf 1144016568390189114) (lf 2617368583) (lf 2617368583)) (node (lf 135802505339063) (lf 7674584203072756809742) (lf 135802505339063) (lf 135802505339063)) (lf 614427) (lf 3162371)) (node (node (lf 1812127763) (lf 950352988990685192) (lf 1812127763) (lf 1812127763)) (node (lf 1630403) (lf 1044925280483147812) (lf 1630403) (lf 1630403)) (lf 15638241477) (lf 3457359)) (node (node (lf 10773348921001831055364) (lf 17181696048) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893214411) (lf 1071960072789655600) (lf 13893214411) (lf 13893214411)) (lf 132507057873101) (lf 17047249022)) (node (node (lf 103915460010125) (lf 7674647250169005228040) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965261) (lf 1153052359107919932) (lf 7583965261) (lf 7583965261)) (lf 16443662515) (lf 1080956277062631464))) (node (node (node (lf 9740205152082650513412) (lf 786496) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33539064487979) (lf 6567779561946705330196) (lf 33539064487979) (lf 33539064487979)) (lf 2056347) (lf 3359007)) (node (node (lf 12282159251) (lf 140751649472524) (lf 12282159251) (lf 12282159251)) (node (lf 8412634141899923931268) (lf 8560136017098110894116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577798375) (lf 3342691)) (node (node (lf 15503532199) (lf 1071972722408276028) (lf 15503532199) (lf 15503532199)) (node (lf 130306155323595) (lf 140753326932016) (lf 130306155323595) (lf 130306155323595)) (lf 13503584177088541540430) (lf 12482723870)) (node (node (lf 16040583335) (lf 1153029265873731592) (lf 16040583335) (lf 16040583335)) (node (lf 1990867) (lf 1153052360450097232) (lf 1990867) (lf 1990867)) (lf 8121147447) (lf 139649520484448)))) (node (node (node (node (lf 1335431) (lf 1080963973644025910) (lf 1335431) (lf 1335431)) (node (lf 133603213598867) (lf 1153012773467504652) (lf 133603213598867) (lf 133603213598867)) (lf 103367511432038938879508502) (lf 17114816747)) (node (node (lf 5167489035) (lf 13690994764) (lf 5167489035) (lf 5167489035)) (node (lf 4362575931) (lf 882806691967041556) (lf 4362575931) (lf 4362575931)) (lf 843811) (lf 3326257)) (node (node (lf 1532059) (lf 1044951123033391140) (lf 1532059) (lf 1532059)) (node (lf 99135164195684672269221896) (lf 7231970444888118886438) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132506789388457) (lf 3375481)) (node (node (lf 128105521160359) (lf 639585917098639368) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028331806735) (lf 1098981675520393276) (lf 61028331806735) (lf 61028331806735)) (lf 62129856946225) (lf 16107044894))) (node (node (node (lf 11074084997) (lf 112162668904506) (lf 11074084997) (lf 11074084997)) (node (lf 1387172460260261908) (lf 8781496932788888633356) (lf 1387172460260261908) (lf 1387172460260261908)) (lf 5973385289) (lf 140204578824383)) (node (node (lf 5435940877) (lf 139652204838996) (lf 5435940877) (lf 5435940877)) (node (lf 140200551866551) (lf 1153055654958497812) (lf 140200551866551) (lf 140200551866551)) (lf 7315726437) (lf 3547567)) (node (node (lf 10551960982613777399830) (lf 950373881993625642) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 119311039013001) (lf 1153024870108856362) (lf 119311039013001) (lf 119311039013001)) (lf 16846266603) (lf 112161729380387)) (node (node (lf 12550774955) (lf 7674593206973476683784) (lf 12550774955) (lf 12550774955)) (node (lf 53331750412365) (lf 8781532987974186729532) (lf 53331750412365) (lf 53331750412365)) (lf 141303419347177) (lf 1144006672785080360))) (node (node (node (lf 10134560903) (lf 13422362688) (lf 10134560903) (lf 10134560903)) (node (lf 135801968418983) (lf 936826793187737614) (lf 135801968418983) (lf 135801968418983)) (lf 1810643) (lf 3252619)) (node (node (lf 1220629) (lf 950362884595482632) (lf 1220629) (lf 1220629)) (node (lf 97926681079912863791333380) (lf 6936777502612443775012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676901) (lf 3359067)) (node (node (lf 774711505958748292) (lf 140752455090226) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893197963) (lf 1071961172301299760) (lf 13893197963) (lf 13893197963)) (lf 132507057823917) (lf 918826688060915742)) (node (node (lf 846771849111306380) (lf 1044936277747367944) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7584096337) (lf 8781695118660283990078) (lf 7584096337) (lf 7584096337)) (lf 9224480056519836713138) (lf 1080956277599633448))) (node (node (node (lf 13490004101) (lf 983104) (lf 13490004101) (lf 13490004101)) (node (lf 105016045559987) (lf 7674584206371291693076) (lf 105016045559987) (lf 105016045559987)) (lf 6241820749) (lf 3178789)) (node (node (lf 1515671) (lf 140751649488910) (lf 1515671) (lf 1515671)) (node (lf 5302198343) (lf 1153025969217847332) (lf 5302198343) (lf 5302198343)) (lf 16040911015) (lf 3309929)) (node (node (lf 8486322021408760414342) (lf 140750105600060) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886871693) (lf 882806693980307506) (lf 130305886871693) (lf 130305886871693)) (lf 140203907735783) (lf 139646432968734)) (node (node (lf 130854635782310) (lf 9002947931467330224136) (lf 130854635782310) (lf 130854635782310)) (node (lf 102762974726248130400632900) (lf 1153052362060709992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783987) (lf 837769590544482358))))) (node (node (node (node (node (lf 90117) (lf 12214337590) (lf 90117) (lf 90117)) (node (lf 62126769446953) (lf 639588116121894924) (lf 62126769446953) (lf 62126769446953)) (lf 9003002018649834406084) (lf 1144050111280365750)) (node (node (lf 2885787659) (lf 116561655005256) (lf 2885787659) (lf 2885787659)) (node (lf 105015911211163) (lf 801722100888240148) (lf 105015911211163) (lf 105015911211163)) (lf 778319) (lf 3162407)) (node (node (lf 12416360585) (lf 140752454844436) (lf 12416360585) (lf 12416360585)) (node (lf 15503843527) (lf 1153049058962374692) (lf 15503843527) (lf 15503843527)) (lf 66528037642313) (lf 3309933)) (node (node (lf 26940786663433) (lf 1071972723750453328) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323533) (lf 7010609522600271380530) (lf 130306155323533) (lf 130306155323533)) (lf 16175194319) (lf 112156629106718))) (node (node (node (lf 872488965) (lf 12214796342) (lf 872488965) (lf 872488965)) (node (lf 8929061901273685835922) (lf 1098955282677366796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1777815) (lf 2089087)) (node (node (lf 13758734477) (lf 1080977167783559246) (lf 13758734477) (lf 13758734477)) (node (lf 35738356244535) (lf 7010609506107596963860) (lf 35738356244535) (lf 35738356244535)) (lf 1876163) (lf 3359031)) (node (node (lf 1548443) (lf 950362886608748582) (lf 1548443) (lf 1548443)) (node (lf 110514274869385) (lf 1153024869840420902) (lf 110514274869385) (lf 110514274869385)) (lf 8855486620552901755048) (lf 3187075)) (node (node (lf 128105521160329) (lf 7674512142180183867400) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405666967751) (lf 1098992670636671056) (lf 131405666967751) (lf 131405666967751)) (lf 62129722695729) (lf 819747495453573160))) (node (node (node (lf 11074183301) (lf 954865383637680186) (lf 11074183301) (lf 11074183301)) (node (lf 11437512784544503480342) (lf 9002947933666353479692) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 14564368585) (lf 9445881518900173848766)) (node (node (lf 5435924489) (lf 17046683744) (lf 5435924489) (lf 5435924489)) (node (lf 1441187619047702576) (lf 1153012775078117412) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7315693637) (lf 3342661)) (node (node (lf 352291) (lf 140751649718314) (lf 352291) (lf 352291)) (node (lf 8560226109437932765320) (lf 103366441533488) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943787) (lf 1597504)) (node (node (lf 8633913990596238000266) (lf 1153014972222357512) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192783) (lf 1153035866433257532) (lf 62128917192783) (lf 62128917192783)) (lf 1085498367919587536) (lf 8855355982071061905448))) (node (node (node (lf 13355835527) (lf 1080977167783411776) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651826838) (lf 8781496933888400261134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2056415) (lf 3178765)) (node (node (lf 1745045) (lf 1044957718224109576) (lf 1745045) (lf 1745045)) (node (lf 125908377215173) (lf 846777896021753892) (lf 125908377215173) (lf 125908377215173)) (lf 1892455) (lf 3473761)) (node (node (lf 1368103) (lf 950367286131720252) (lf 1368103) (lf 1368103)) (node (lf 59928820162573) (lf 1071971067906097200) (lf 59928820162573) (lf 59928820162573)) (lf 1067481769849749676) (lf 1409054)) (node (node (lf 12819194023) (lf 8560136001704948105224) (lf 12819194023) (lf 12819194023)) (node (lf 114912791199944) (lf 1153055657777070142) (lf 114912791199944) (lf 114912791199944)) (lf 16443654372) (lf 954865387127341114)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109963377180726) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 7674485122781442850828) (lf 1466419) (lf 1466419)) (lf 729159) (lf 1693419988264484952)) (node (node (lf 10403029131) (lf 13422755912) (lf 10403029131) (lf 10403029131)) (node (lf 7010609527555859234970) (lf 828760197903564820) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 2089183) (lf 3162411)) (node (node (lf 14564139145) (lf 122606552743972) (lf 14564139145) (lf 14564139145)) (node (lf 57729259987013) (lf 101166210220070) (lf 57729259987013) (lf 57729259987013)) (lf 108807751488355205487820872) (lf 3244399)) (node (node (lf 57727649128485) (lf 5239505895649074839560) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898132676) (lf 1153025970157371442) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114718439) (lf 1080977167783411742))) (node (node (node (lf 2483134469) (lf 102261024358458) (lf 2483134469) (lf 2483134469)) (node (lf 3422855189) (lf 1153019370537369612) (lf 3422855189) (lf 3422855189)) (lf 2023647) (lf 14093884496544365527102)) (node (node (lf 2080497671) (lf 13825409102) (lf 2080497671) (lf 2080497671)) (node (lf 69823350956087) (lf 1153024868632461332) (lf 69823350956087) (lf 69823350956087)) (lf 1892547) (lf 3391803)) (node (node (lf 1548429) (lf 116009885630506) (lf 1548429) (lf 1548429)) (node (lf 119311039013061) (lf 828760199379959850) (lf 119311039013061) (lf 119311039013061)) (lf 1925227) (lf 3383707)) (node (node (lf 1044936279962468488) (lf 828752500516749320) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532684431) (lf 140753327554668) (lf 131405532684431) (lf 131405532684431)) (lf 13577312604388730732592) (lf 837761896110571560))) (node (node (node (lf 1105927) (lf 12483035194) (lf 1105927) (lf 1105927)) (node (lf 135802102669491) (lf 1153052355886694412) (lf 135802102669491) (lf 135802102669491)) (lf 1007709) (lf 17249059056)) (node (node (lf 1225023082331226120) (lf 950349690455752712) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 175926223011888) (lf 101166076002340) (lf 175926223011888) (lf 175926223011888)) (lf 6778560549) (lf 3457357)) (node (node (lf 1400995) (lf 127557509644336) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 936852081955274800) (lf 1663051) (lf 1663051)) (lf 1639371844329750628) (lf 1335416)) (node (node (lf 103915460059277) (lf 1044909887320358920) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843418185) (lf 8781713131959281877052) (lf 62127843418185) (lf 62127843418185)) (lf 7852679219) (lf 927833890268758056))) (node (node (node (lf 1122313) (lf 1144030862041055296) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 1153035863346249742) (lf 1531963) (lf 1531963)) (lf 1728667) (lf 3457297)) (node (node (lf 1237139) (lf 950352989259120652) (lf 1237139) (lf 1237139)) (node (lf 117111747289221) (lf 140749837729828) (lf 117111747289221) (lf 117111747289221)) (lf 7986798631) (lf 3162467)) (node (node (lf 88859811120682653817520134) (lf 1044957721713770556) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827885064449117683724) (lf 1071984262045827120) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 13503584177088541573222) (lf 1144014369366392862)) (node (node (lf 16040583339) (lf 7674701293364533772296) (lf 16040583339) (lf 16040583339)) (node (lf 696403) (lf 1153049061915164752) (lf 696403) (lf 696403)) (lf 16443539668) (lf 1144027566593523790)))) (node (node (node (node (lf 1335429) (lf 113261912113206) (lf 1335429) (lf 1335429)) (node (lf 92487031319406406267060242) (lf 1153002877862707212) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 974919) (lf 8523833451)) (node (node (lf 13624500363) (lf 113263388508236) (lf 13624500363) (lf 13624500363)) (node (lf 9224218816401005428890) (lf 9002812830075578630164) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1585320401457315920) (lf 3178801)) (node (node (lf 10404224882845061103626) (lf 1004406082002976804) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 57729259970569) (lf 846777896155971622) (lf 57729259970569) (lf 57729259970569)) (lf 132506789404841) (lf 3482023)) (node (node (lf 92919941079177) (lf 7674476113383164837896) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854107422429315212) (lf 1153055656971763762) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1974385) (lf 8053850142))) (node (node (node (lf 4630814725) (lf 900822186498523194) (lf 4630814725) (lf 4630814725)) (node (lf 7852236837) (lf 140749837533196) (lf 7852236837) (lf 7852236837)) (lf 2023575) (lf 141304358985919)) (node (node (lf 113259295359110) (lf 1080980466855444564) (lf 113259295359110) (lf 113259295359110)) (node (lf 69823216705567) (lf 1153049057888632852) (lf 69823216705567) (lf 69823216705567)) (lf 1990819) (lf 3440961)) (node (node (lf 14832607381) (lf 1004406082405629994) (lf 14832607381) (lf 14832607381)) (node (lf 119310502109321) (lf 7674692304856976687146) (lf 119310502109321) (lf 119310502109321)) (lf 7449960491) (lf 3539327)) (node (node (lf 1342130966965346338) (lf 1153011673687425032) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8781650092566125265038) (lf 7674728343549600366652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419363561) (lf 92365419708456))) (node (node (node (lf 2617434119) (lf 139650460008506) (lf 2617434119) (lf 2617434119)) (node (lf 101717107859607) (lf 6936723447322287325198) (lf 101717107859607) (lf 101717107859607)) (lf 1007643) (lf 3187075)) (node (node (lf 12013707411) (lf 116007603929096) (lf 12013707411) (lf 12013707411)) (node (lf 1663171) (lf 1098968476816900132) (lf 1663171) (lf 1663171)) (lf 15638241445) (lf 3391829)) (node (node (lf 95119098552453) (lf 116010826219570) (lf 95119098552453) (lf 95119098552453)) (node (lf 15772262603) (lf 140750105313328) (lf 15772262603) (lf 15772262603)) (lf 132507057873069) (lf 819747494782369822)) (node (node (lf 130304812884133) (lf 1153019370268934152) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192777) (lf 1153055657642852412) (lf 62128917192777) (lf 62128917192777)) (lf 16846348531) (lf 92367030583336))) (node (node (node (lf 11342520455) (lf 139646433230912) (lf 11342520455) (lf 11342520455)) (node (lf 34638576115755) (lf 828752501322055700) (lf 34638576115755) (lf 34638576115755)) (lf 9224371956932425629850) (lf 3440927)) (node (node (lf 12282159239) (lf 140752454778892) (lf 12282159239) (lf 12282159239)) (node (lf 8412670170696942895236) (lf 8707709969688055742500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257863) (lf 3178857)) (node (node (lf 12282290311) (lf 1098994320172548156) (lf 12282290311) (lf 12282290311)) (node (lf 114912724082829) (lf 140753461166128) (lf 114912724082829) (lf 114912724082829)) (lf 140203907735787) (lf 1144016568389681182)) (node (node (lf 16040386703) (lf 8560226073697495678984) (lf 16040386703) (lf 16040386703)) (node (lf 1728659) (lf 1153055658985029712) (lf 1728659) (lf 1728659)) (lf 8523800691) (lf 16107536496)))) (node (node (node (node (lf 1597575) (lf 100063611977782) (lf 1597575) (lf 1597575)) (node (lf 837769598262853778) (lf 1153014972490792972) (lf 837769598262853778) (lf 837769598262853778)) (lf 1777875) (lf 17114816699)) (node (node (lf 1207006482449645572) (lf 1144026463994642508) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 173727132655674) (lf 936849887495585812) (lf 173727132655674) (lf 173727132655674)) (lf 106994141370981130044981282) (lf 3162419)) (node (node (lf 12550627475) (lf 1044957720103157796) (lf 12550627475) (lf 12550627475)) (node (lf 99135754527527676485877768) (lf 7674692302657953431590) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 128108474212521) (lf 3408249)) (node (node (lf 128104447402121) (lf 6936615357632695353352) (lf 128104447402121) (lf 128104447402121)) (node (lf 100948774286038799349235726) (lf 140750106329148) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129856913489) (lf 983070))) (node (node (node (lf 13221568645) (lf 927843784262795322) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 1153024868095590412) (lf 1499191) (lf 1499191)) (lf 8120901717) (lf 140204310388927)) (node (node (lf 3288457225) (lf 16107044960) (lf 3288457225) (lf 3288457225)) (node (lf 17114325179) (lf 747687701318516772) (lf 17114325179) (lf 17114325179)) (lf 7852597349) (lf 3178821)) (node (node (lf 10551960982613777399822) (lf 1044951123436044330) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035209) (lf 1153025969620500522) (lf 128107132035209) (lf 128107132035209)) (lf 15906726091) (lf 112161730093132)) (node (node (lf 11611234443) (lf 8560036922513145774088) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434573) (lf 1153029269363392572) (lf 62127843434573) (lf 62127843434573)) (lf 132507057856721) (lf 7527172394363048755240))) (node (node (node (lf 11208302727) (lf 112156629106752) (lf 11208302727) (lf 11208302727)) (node (lf 7010591510958326464662) (lf 140747018207246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810635) (lf 3318163)) (node (node (lf 1220755) (lf 1004406080123928584) (lf 1220755) (lf 1220755)) (node (lf 97926681115941660810297348) (lf 7010564478907416199204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547845) (lf 3318163)) (node (node (lf 1026915284316102818) (lf 127558315606120) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8634004080183119200394) (lf 140750239547440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507057627309) (lf 92365419511838)) (node (node (lf 1062952877763674276) (lf 140749837500424) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912858317001) (lf 1153049060707205182) (lf 114912858317001) (lf 114912858317001)) (lf 2007157) (lf 9372026945722454507560))) (node (node (node (lf 13490266249) (lf 17046683712) (lf 13490266249) (lf 13490266249)) (node (lf 105016045559979) (lf 9002749779680795328532) (lf 105016045559979) (lf 105016045559979)) (lf 14832804045) (lf 3195173)) (node (node (lf 12416376969) (lf 950352989795991572) (lf 12416376969) (lf 12416376969)) (node (lf 6912811079) (lf 8560226089090658467876) (lf 6912811079) (lf 6912811079)) (lf 16577781927) (lf 3342697)) (node (node (lf 1384489) (lf 140752455172156) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 936849889508851762) (lf 130306155323589) (lf 130306155323589)) (lf 132507192058063) (lf 918844280247222302)) (node (node (lf 130853293572238) (lf 1153035862943596552) (lf 130853293572238) (lf 130853293572238)) (node (lf 102762089264516544363790356) (lf 1153052362329145452) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880247) (lf 7379535399074901999670))))) (node (node (node (node (node (lf 90119) (lf 1144014369366474806) (lf 90119) (lf 90119)) (node (lf 7583703081) (lf 828740406157099020) (lf 7583703081) (lf 7583703081)) (lf 8117540287063797563540) (lf 13872496543863466164312)) (node (node (lf 5033271307) (lf 13422559304) (lf 5033271307) (lf 5033271307)) (node (lf 138001528610987) (lf 936830091722620948) (lf 138001528610987) (lf 138001528610987)) (lf 1040479) (lf 3211559)) (node (node (lf 1515657) (lf 1004393987374891044) (lf 1515657) (lf 1515657)) (node (lf 13893165191) (lf 1153055656032239652) (lf 13893165191) (lf 13893165191)) (lf 66528037642281) (lf 3342701)) (node (node (lf 57727649128487) (lf 140752455336016) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306960629957) (lf 7674692309255023198258) (lf 130306960629957) (lf 130306960629957)) (lf 140203773485263) (lf 1080976068271767582))) (node (node (node (lf 2483101701) (lf 139650191573046) (lf 2483101701) (lf 2483101701)) (node (lf 4094058533) (lf 140746883989516) (lf 4094058533) (lf 4094058533)) (lf 1728711) (lf 69827243663423)) (node (node (lf 918828891447050372) (lf 13825212494) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35738356244511) (lf 7674692292762348781588) (lf 35738356244511) (lf 35738356244511)) (lf 1876131) (lf 3424567)) (node (node (lf 12684845205) (lf 1004406082137194534) (lf 12684845205) (lf 12684845205)) (node (lf 128107132035271) (lf 1153055656166457382) (lf 128107132035271) (lf 128107132035271)) (lf 1049465172316979368) (lf 3219847)) (node (node (lf 828755251310133384) (lf 1153002877594271752) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912858267791) (lf 140751448506448) (lf 114912858267791) (lf 114912858267791)) (lf 62129722499121) (lf 819747497601056808))) (node (node (node (lf 13221666949) (lf 116560715481146) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091763) (lf 1153035863212032012) (lf 105015777091763) (lf 105015777091763)) (lf 1777877) (lf 9408965512754617893054)) (node (node (lf 5436219405) (lf 16107110512) (lf 5436219405) (lf 5436219405)) (node (lf 175926223028284) (lf 7674611236765148987428) (lf 175926223028284) (lf 175926223028284)) (lf 7315693605) (lf 3375433)) (node (node (lf 417827) (lf 14966784048) (lf 417827) (lf 417827)) (node (lf 8560262138234951729288) (lf 114361557975088) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15772246187) (lf 14228414548)) (node (node (lf 103915460059301) (lf 101164196954120) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223439) (lf 8707908141265799938108) (lf 6510223439) (lf 6510223439)) (lf 1153054011731804368) (lf 918826691014000680))) (node (node (node (lf 11208417415) (lf 13825065024) (lf 11208417415) (lf 11208417415)) (node (lf 9076653868811560468630) (lf 1153024868229808142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1826971) (lf 3244301)) (node (node (lf 14295408773) (lf 140751649439752) (lf 14295408773) (lf 14295408773)) (node (lf 117111478853765) (lf 936849888569327652) (lf 117111478853765) (lf 117111478853765)) (lf 7449944167) (lf 3490145)) (node (node (lf 10846928731713944436742) (lf 950373883201585212) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 59928551661581) (lf 1098992666072973360) (lf 59928551661581) (lf 59928551661581)) (lf 1080994217999302828) (lf 837769590141796382)) (node (node (lf 11476983951) (lf 8707709954294892953608) (lf 11476983951) (lf 11476983951)) (node (lf 131955422773452) (lf 1153035866970128452) (lf 131955422773452) (lf 131955422773452)) (lf 16443654356) (lf 1409088)))) (node (node (node (node (lf 1106053) (lf 918834385984782390) (lf 1106053) (lf 1106053)) (node (lf 3959873587) (lf 1152999579327774732) (lf 3959873587) (lf 3959873587)) (lf 974937) (lf 1693419988130267224)) (node (node (lf 11476770955) (lf 139651399532616) (lf 11476770955) (lf 11476770955)) (node (lf 9224227824150620029098) (lf 6936777493816350752788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 12986944728738600517712) (lf 3195179)) (node (node (lf 972878684649324680) (lf 116010826104868) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 57729796874309) (lf 846767993437683750) (lf 57729796874309) (lf 57729796874309)) (lf 108807751488355205487820840) (lf 3342703)) (node (node (lf 57727112224777) (lf 630578717843881992) (lf 57727112224777) (lf 57727112224777)) (node (lf 8117504253868195217548) (lf 9002947954557074407474) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040911055) (lf 1080980466318344222))) (node (node (node (lf 4630618117) (lf 1080966172667019322) (lf 4630618117) (lf 4630618117)) (node (lf 7852154917) (lf 846777894411141132) (lf 7852154917) (lf 7852154917)) (lf 1826967) (lf 14093884494345342271550)) (node (node (lf 5301854223) (lf 139651802185806) (lf 5301854223) (lf 5301854223)) (node (lf 69823350956063) (lf 1153025968144105492) (lf 69823350956063) (lf 69823350956063)) (lf 1990891) (lf 3195197)) (node (node (lf 1810573) (lf 950357389318963242) (lf 1810573) (lf 1810573)) (node (lf 128107132035269) (lf 1153019372550635562) (lf 128107132035269) (lf 128107132035269)) (lf 7449976939) (lf 3408255)) (node (node (lf 1044936279962452104) (lf 6936714436824497684488) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8781650092566125297862) (lf 140753461772398) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192107241) (lf 102265856147496))) (node (node (node (lf 1006706695) (lf 1144016568389992506) (lf 1006706695) (lf 1006706695)) (node (lf 105015777091751) (lf 1153055654421626892) (lf 105015777091751) (lf 105015777091751)) (lf 761883) (lf 17249059056)) (node (node (lf 1225023082331209736) (lf 1004392885984198664) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 565315) (lf 846766893926055972) (lf 565315) (lf 565315)) (lf 15906709733) (lf 3359055)) (node (node (lf 1466531) (lf 127558314950704) (lf 1466531) (lf 1466531)) (node (lf 5302231115) (lf 1044938474622779440) (lf 5302231115) (lf 5302231115)) (lf 13429734148749317144652) (lf 1597560)) (node (node (lf 130304812884139) (lf 1098953083654111240) (lf 130304812884139) (lf 130304812884139)) (node (lf 5436448841) (lf 9003074060844199149628) (lf 5436448841) (lf 5436448841)) (lf 16577896691) (lf 9371873823335123632168))) (node (node (node (lf 4899020807) (lf 131948912312384) (lf 4899020807) (lf 4899020807)) (node (lf 34638710399027) (lf 1153055654555844622) (lf 34638710399027) (lf 34638710399027)) (lf 2056395) (lf 3522833)) (node (node (lf 1237127) (lf 950357387305697292) (lf 1237127) (lf 1237127)) (node (lf 8412670172896167502018) (lf 7010609514903689986084) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 6912794663) (lf 3195235)) (node (node (lf 12282306727) (lf 1062965523153518652) (lf 12282306727) (lf 12282306727)) (node (lf 100344827939109294114947084) (lf 140753058463792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13503521126143666995278) (lf 102258876825630)) (node (node (lf 16040419471) (lf 1153025967338799112) (lf 16040419471) (lf 16040419471)) (node (lf 1745107) (lf 8781713142954398154832) (lf 1745107) (lf 1745107)) (lf 2023543) (lf 14228488276)))) (node (node (node (node (lf 1138823) (lf 954863183003811894) (lf 1138823) (lf 1138823)) (node (lf 102816619585683) (lf 7674584201973245181964) (lf 102816619585683) (lf 102816619585683)) (lf 581655) (lf 8523833403)) (node (node (lf 7453250302387237781643) (lf 116561923440716) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227823600260169882) (lf 1153019371074240532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 843877) (lf 3211569)) (node (node (lf 1269907) (lf 950373881590972452) (lf 1269907) (lf 1269907)) (node (lf 57729796874249) (lf 1044936279760633894) (lf 57729796874249) (lf 57729796874249)) (lf 128108608430249) (lf 3506545)) (node (node (lf 128104447402149) (lf 9002641686692668473352) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898083468) (lf 936852088934760508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856946281) (lf 786462))) (node (node (node (lf 9463472261) (lf 109963645616186) (lf 9463472261) (lf 9463472261)) (node (lf 7852236821) (lf 7674692288364302270476) (lf 7852236821) (lf 7852236821)) (lf 9076798002143725928598) (lf 141304358953151)) (node (node (lf 1006739465) (lf 131955623329876) (lf 1006739465) (lf 1006739465)) (node (lf 69823216672799) (lf 1153051256911921172) (lf 69823216672799) (lf 69823216672799)) (lf 8929278100447367282850) (lf 3506497)) (node (node (lf 990895282450497676) (lf 950363986388828202) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 128106595131529) (lf 8707709972986590625834) (lf 128106595131529) (lf 128106595131529)) (lf 7181262891) (lf 1335326)) (node (node (lf 1342130965958639626) (lf 747672308155727880) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092016033906830) (lf 8560172059089269456956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192074449) (lf 1080956277062369320))) (node (node (node (lf 4765048839) (lf 109957605818432) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669479) (lf 101164599607310) (lf 135802102669479) (lf 135802102669479)) (lf 104576584825608356753915930) (lf 3219847)) (node (node (lf 12013723795) (lf 122604673695752) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 140748494602276) (lf 1613893) (lf 1613893)) (lf 16443613413) (lf 3359063)) (node (node (lf 125905692598437) (lf 950367285460631602) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758980235) (lf 1044939574134423600) (lf 13758980235) (lf 13758980235)) (lf 130307900154029) (lf 837761893560287262)) (node (node (lf 130303739076749) (lf 846777894142705672) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 1153035866567475262) (lf 6510223433) (lf 6510223433)) (lf 16577880243) (lf 11275075624))) (node (node (node (lf 13490004103) (lf 16107044928) (lf 13490004103) (lf 13490004103)) (node (lf 94905178124558541550665754) (lf 6936714443421567451156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6510321749) (lf 3473695)) (node (node (lf 1237141) (lf 950352989393338382) (lf 1237141) (lf 1237141)) (node (lf 8412670172895966150788) (lf 9002857874867945439268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257831) (lf 3211625)) (node (node (lf 15503646887) (lf 140750105501756) (lf 15503646887) (lf 15503646887)) (node (lf 130305886871749) (lf 140753863868464) (lf 130305886871749) (lf 130305886871749)) (lf 132507192090831) (lf 6442975262)) (node (node (lf 16040583311) (lf 8707800026287440527368) (lf 16040583311) (lf 16040583311)) (node (lf 1744981) (lf 8781713156148537688168) (lf 1744981) (lf 1744981)) (lf 7986896951) (lf 1409144)))) (node (node (node (node (lf 1204363) (lf 12214599734) (lf 1204363) (lf 1204363)) (node (lf 1089973376620322978) (lf 101164465389580) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1827033) (lf 16846315707)) (node (node (lf 11610988683) (lf 13691191372) (lf 11610988683) (lf 11610988683)) (node (lf 12685107373) (lf 1062950677062189076) (lf 12685107373) (lf 12685107373)) (lf 1892581) (lf 3195187)) (node (node (lf 12550627467) (lf 140752454975524) (lf 12550627467) (lf 12550627467)) (node (lf 99135754527527676485861384) (lf 8560136018197622521894) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 132506789159081) (lf 3424633)) (node (node (lf 101716168319113) (lf 7010402333927667777544) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858300615) (lf 140750240546878) (lf 114912858300615) (lf 114912858300615)) (lf 62129856913457) (lf 17046683678))) (node (node (node (lf 10000375941) (lf 113262180548666) (lf 10000375941) (lf 10000375941)) (node (lf 34638307680295) (lf 7674701295563557027852) (lf 34638307680295) (lf 34638307680295)) (lf 6510288969) (lf 9445881521099734106334)) (node (node (lf 5435940873) (lf 1144046255204073568) (lf 5435940873) (lf 5435940873)) (node (lf 17114325175) (lf 828753601907441700) (lf 17114325175) (lf 17114325175)) (lf 7047258181) (lf 3195205)) (node (node (lf 10551960982613777367054) (lf 1062965521945559082) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107668906121) (lf 936846584397054000) (lf 128107668906121) (lf 128107668906121)) (lf 15906726059) (lf 12483584058)) (node (node (lf 15772000427) (lf 1153012773199069192) (lf 15772000427) (lf 15772000427)) (node (lf 5436465229) (lf 8560226102284798001212) (lf 5436465229) (lf 5436465229)) (lf 141303419347153) (lf 900812290893873192))) (node (node (node (lf 13355786375) (lf 1080976068271767616) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925158) (lf 936849887092932622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2056413) (lf 3350935)) (node (node (lf 14295408787) (lf 950373879711924232) (lf 14295408787) (lf 14295408787)) (node (lf 97926681115943859833552900) (lf 7674647265562168016932) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443547813) (lf 3375457)) (node (node (lf 8412490009117514285188) (lf 134154580066420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 140750642249776) (lf 1679437) (lf 1679437)) (lf 130307497500845) (lf 1080956277062172702)) (node (node (lf 1062944631225090188) (lf 7010609499510527197192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178595533) (lf 8781713133058793504830) (lf 132505178595533) (lf 132505178595533)) (lf 66528306159701) (lf 11275272232))) (node (node (node (lf 900812293645844612) (lf 8855355999663247949896) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103916399648939) (lf 1153011674492731412) (lf 103916399648939) (lf 103916399648939)) (lf 1810645) (lf 3227941)) (node (node (lf 1220745) (lf 950362885400789012) (lf 1220745) (lf 1220745)) (node (lf 13893181639) (lf 8781587017975575740452) (lf 13893181639) (lf 13893181639)) (lf 15503777959) (lf 3178861)) (node (node (lf 26940786663461) (lf 140752455188542) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 1062950679075455026) (lf 114912724033677) (lf 114912724033677)) (lf 16175194343) (lf 109957605818398)) (node (node (lf 130854635782286) (lf 1153049057083326472) (lf 130854635782286) (lf 130854635782286)) (node (lf 102762974726248130400632852) (lf 1153055660864077932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783975) (lf 102266795671606))))) (node (node (node (node (node (lf 548871) (lf 7822320307239519846454) (lf 548871) (lf 548871)) (node (lf 7583834161) (lf 6936615359831718608908) (lf 7583834161) (lf 7583834161)) (lf 9003002018649834406036) (lf 1693419988264583272)) (node (node (lf 2885804043) (lf 1144024264971386952) (lf 2885804043) (lf 2885804043)) (node (lf 102816351084699) (lf 1098959680723877908) (lf 102816351084699) (lf 102816351084699)) (lf 778271) (lf 3227943)) (node (node (lf 1777801) (lf 950352990869733412) (lf 1777801) (lf 1777801)) (node (lf 15503777927) (lf 6567806593440074252326) (lf 15503777927) (lf 15503777927)) (lf 62129453998121) (lf 3162479)) (node (node (lf 57727112241161) (lf 1099008065611399276) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 9002857882564526833714) (lf 130305886822541) (lf 130305886822541)) (lf 17114718443) (lf 13690830878))) (node (node (node (lf 4630585349) (lf 927843783054721082) (lf 4630585349) (lf 4630585349)) (node (lf 4094058517) (lf 828760197366693900) (lf 4094058517) (lf 4094058517)) (lf 2023635) (lf 69826975227967)) (node (node (lf 1171471) (lf 1144027563506270286) (lf 1171471) (lf 1171471)) (node (lf 69823350956091) (lf 8707709960891962720276) (lf 69823350956091) (lf 69823350956091)) (lf 1925351) (lf 3506487)) (node (node (lf 1220749) (lf 950373881725190182) (lf 1220749) (lf 1220749)) (node (lf 114912455614601) (lf 846770192460939306) (lf 114912455614601) (lf 114912455614601)) (lf 1080992019110232232) (lf 3416479)) (node (node (lf 1044936279962468516) (lf 6125057697579801018376) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 131405666967695) (lf 140753059119208) (lf 131405666967695) (lf 131405666967695)) (lf 62129454063665) (lf 100066832859176))) (node (node (node (lf 13221798021) (lf 1080966172667281466) (lf 13221798021) (lf 13221798021)) (node (lf 101717107957927) (lf 1153049057351761932) (lf 101717107957927) (lf 101717107957927)) (lf 1777865) (lf 17249059056)) (node (node (lf 5436219401) (lf 139654083887216) (lf 5436219401) (lf 5436219401)) (node (lf 1441187619047702576) (lf 1153014974101405732) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7852564549) (lf 3424585)) (node (node (lf 1351843) (lf 116011093688368) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769480) (lf 127555697705008) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9224444023324234301610) (lf 1335392)) (node (node (lf 95119232770189) (lf 846751500763267080) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965263) (lf 8781695117560772362300) (lf 7583965263) (lf 7583965263)) (lf 1153054011597586640) (lf 927833888658145320))) (node (node (node (lf 13356032135) (lf 1080980466318344256) (lf 13356032135) (lf 13356032135)) (node (lf 12416639145) (lf 7674701296663068655630) (lf 12416639145) (lf 12416639145)) (lf 1728715) (lf 3293453)) (node (node (lf 2080563219) (lf 140752454746120) (lf 2080563219) (lf 2080563219)) (node (lf 125907571875973) (lf 1044936279626416164) (lf 125907571875973) (lf 125907571875973)) (lf 7047274535) (lf 3514795)) (node (node (lf 10847144912192706764834) (lf 1004417078730031164) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 100344827939109294114947140) (lf 140751447654448) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1957999) (lf 100059853537310)) (node (node (lf 16040419495) (lf 8781496930589865377800) (lf 16040419495) (lf 16040419495)) (node (lf 131955422773448) (lf 8707908152260916215888) (lf 131955422773448) (lf 131955422773448)) (lf 134706416615636) (lf 918844286689706056)))) (node (node (node (node (lf 1138821) (lf 112162400469046) (lf 1138821) (lf 1138821)) (node (lf 7717969971) (lf 828743704692031500) (lf 7717969971) (lf 7717969971)) (lf 729111) (lf 2056315)) (node (node (lf 13624254603) (lf 927853679867445324) (lf 13624254603) (lf 13624254603)) (node (lf 9224227824150620029082) (lf 7010564470111323176980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1585320401457348696) (lf 3244331)) (node (node (lf 1269787) (lf 122607895871524) (lf 1269787) (lf 1269787)) (node (lf 44535120437257) (lf 1044926379994775590) (lf 44535120437257) (lf 44535120437257)) (lf 108807456308923179341512744) (lf 3375473)) (node (node (lf 57727649128457) (lf 6936606350433440595976) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707800064226900869260) (lf 1153035865762168882) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114718415) (lf 14227767326))) (node (node (node (lf 2483200005) (lf 12482773050) (lf 2483200005) (lf 2483200005)) (node (lf 7852154901) (lf 936849886958714892) (lf 7852154901) (lf 7852154901)) (lf 2023623) (lf 141304358985975)) (node (node (lf 13892706443) (lf 14227865684) (lf 13892706443) (lf 13892706443)) (node (lf 34638576148511) (lf 9002947938064399990804) (lf 34638576148511) (lf 34638576148511)) (lf 1925283) (lf 3350935)) (node (node (lf 1810621) (lf 116010826154026) (lf 1810621) (lf 1810621)) (node (lf 114912455598217) (lf 1098979475557613610) (lf 114912455598217) (lf 114912455598217)) (lf 7315742763) (lf 3441023)) (node (node (lf 1400875) (lf 7674584199774221926408) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 140753864425588) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141303419363565) (lf 9371783751342576058408))) (node (node (node (lf 2617319431) (lf 12483231802) (lf 2617319431) (lf 2617319431)) (node (lf 105015777091735) (lf 6936714440123032567822) (lf 105015777091735) (lf 105015777091735)) (lf 1007691) (lf 2105584)) (node (node (lf 3422724115) (lf 1004393985495842824) (lf 3422724115) (lf 3422724115)) (node (lf 1614019) (lf 936838887815643172) (lf 1614019) (lf 1614019)) (lf 16443580645) (lf 3440975)) (node (node (lf 1351717) (lf 17181597744) (lf 1351717) (lf 1351717)) (node (lf 5167996939) (lf 1062952873400696880) (lf 5167996939) (lf 5167996939)) (lf 1639371844329701452) (lf 17046986878)) (node (node (lf 130303739125901) (lf 140746615554056) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223437) (lf 1153051259596275772) (lf 6510223437) (lf 6510223437)) (lf 16846332147) (lf 8855392010868080934952))) (node (node (node (lf 4899282953) (lf 8053850176) (lf 4899282953) (lf 4899282953)) (node (lf 34638710399019) (lf 738671705970737172) (lf 34638710399019) (lf 34638710399019)) (lf 1663131) (lf 3244315)) (node (node (lf 1499287) (lf 1098994316951322636) (lf 1499287) (lf 1499287)) (node (lf 7822338331541218279556) (lf 7674692301558441803812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040927463) (lf 3228003)) (node (node (lf 11342766215) (lf 1062972120223285308) (lf 11342766215) (lf 11342766215)) (node (lf 100344827939109294114897932) (lf 1071986461069115440) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13503584177088541573198) (lf 102261024309278)) (node (node (lf 12819161231) (lf 7674728314962298044424) (lf 12819161231) (lf 12819161231)) (node (lf 1728707) (lf 1153051260938453072) (lf 1728707) (lf 1728707)) (lf 8523817079) (lf 1409120)))) (node (node (node (node (lf 1204359) (lf 116560447045686) (lf 1204359) (lf 1204359)) (node (lf 133603213631667) (lf 6936723446222775697420) (lf 133603213631667) (lf 133603213631667)) (lf 974871) (lf 17114816755)) (node (node (lf 1155085) (lf 1080976068271931468) (lf 1155085) (lf 1155085)) (node (lf 1548349) (lf 846777894948012052) (lf 1548349) (lf 1548349)) (lf 876647) (lf 3244337)) (node (node (lf 1269899) (lf 1004417077119418404) (lf 1269899) (lf 1269899)) (node (lf 99135754527527676485877828) (lf 140749837746214) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132506789388489) (lf 3252619)) (node (node (lf 101716168335497) (lf 1152998479547695112) (lf 101716168335497) (lf 101716168335497)) (node (lf 1695823) (lf 1062952878501363772) (lf 1695823) (lf 1695823)) (lf 62129856946257) (lf 139646433230878))) (node (node (node (lf 10000343173) (lf 918836585008037946) (lf 10000343173) (lf 10000343173)) (node (lf 7852040213) (lf 8707709956493916209164) (lf 7852040213) (lf 7852040213)) (lf 6510288981) (lf 140204578889919)) (node (node (lf 3288457229) (lf 14228062292) (lf 3288457229) (lf 3288457229)) (node (lf 12819325111) (lf 1153052356423565332) (lf 12819325111) (lf 12819325111)) (lf 1876069) (lf 3522881)) (node (node (lf 10551960965571011592206) (lf 950367284923760682) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107668971721) (lf 8781496949281563050026) (lf 128107668971721) (lf 128107668971721)) (lf 16040960235) (lf 1597470)) (node (node (lf 10994736881380117200906) (lf 6936723444023752441864) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1712209) (lf 8707746011679214305340) (lf 1712209) (lf 1712209)) (lf 141303419363537) (lf 11274813480))) (node (node (node (lf 9597689991) (lf 1080973869248479296) (lf 9597689991) (lf 9597689991)) (node (lf 105015642841255) (lf 846754799298150414) (lf 105015642841255) (lf 105015642841255)) (lf 1827037) (lf 3227907)) (node (node (lf 7748434236364146507923) (lf 122607895642120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734412161093) (lf 828760198977306660) (lf 46734412161093) (lf 46734412161093)) (lf 15906676933) (lf 3424599)) (node (node (lf 125905424130181) (lf 1062965522482430002) (lf 125905424130181) (lf 125905424130181)) (node (lf 15772278987) (lf 1062953972912341040) (lf 15772278987) (lf 15772278987)) (lf 132507057823949) (lf 92363272028190)) (node (node (lf 130304812884109) (lf 936849886690279432) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583965257) (lf 8707908142365311565886) (lf 7583965257) (lf 7583965257)) (lf 16846315699) (lf 1144006672785342504))) (node (node (node (lf 11342520453) (lf 1144046255204073536) (lf 11342520453) (lf 11342520453)) (node (lf 94905178124558541550600218) (lf 7010501419716539875348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6510321741) (lf 3490079)) (node (node (lf 1237129) (lf 1004406080526581774) (lf 1237129) (lf 1237129)) (node (lf 1630279) (lf 1153024869706203172) (lf 1630279) (lf 1630279)) (lf 16040911047) (lf 3228009)) (node (node (lf 15503515783) (lf 140751649865788) (lf 15503515783) (lf 15503515783)) (node (lf 112713566560397) (lf 846777896961278002) (lf 112713566560397) (lf 112713566560397)) (lf 16175194347) (lf 524318)) (node (node (lf 104465014505614) (lf 8781587002582412951560) (lf 104465014505614) (lf 104465014505614)) (node (lf 64327135043605) (lf 1153051262549065832) (lf 64327135043605) (lf 64327135043605)) (lf 8523800631) (lf 17047060606)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144014369366736950) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1089971177395601554) (lf 846753699786522636) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1777863) (lf 16846250171)) (node (node (lf 13758472331) (lf 139651667968076) (lf 13758472331) (lf 13758472331)) (node (lf 12685099180) (lf 1098979474081218580) (lf 12685099180) (lf 12685099180)) (lf 1925349) (lf 3227955)) (node (node (lf 1269909) (lf 950352991003951142) (lf 1269909) (lf 1269909)) (node (lf 114912455614661) (lf 8707709970787567370278) (lf 114912455614661) (lf 114912455614661)) (lf 1080992019110461640) (lf 3449251)) (node (node (lf 128105521160357) (lf 7674485120582419595272) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405666967755) (lf 1098986073566904388) (lf 131405666967755) (lf 131405666967755)) (lf 62129856716849) (lf 918828893258481704))) (node (node (node (lf 11074117765) (lf 9371873833230728282170) (lf 11074117765) (lf 11074117765)) (node (lf 34638307581975) (lf 1153025967607234572) (lf 34638307581975) (lf 34638307581975)) (lf 8120967257) (lf 9445881521099733975230)) (node (node (lf 5436219407) (lf 983136) (lf 5436219407) (lf 5436219407)) (node (lf 139650796044470) (lf 6936723459416915230756) (lf 139650796044470) (lf 139650796044470)) (lf 7047258149) (lf 3227973)) (node (node (lf 303139) (lf 1071972721200316458) (lf 303139) (lf 303139)) (node (lf 8560262142083443769540) (lf 1098976173398310960) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846282987) (lf 13087752250)) (node (node (lf 129205167038635) (lf 6936741458422261956616) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412361) (lf 8707800054874742849596) (lf 53331750412361) (lf 53331750412361)) (lf 141303419314385) (lf 7822338313941447966760))) (node (node (node (lf 10134610055) (lf 13690830912) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361651925142) (lf 7674692289463813898254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810587) (lf 3178761)) (node (node (lf 14295408787) (lf 1004417075240370184) (lf 14295408787) (lf 14295408787)) (node (lf 117111747322053) (lf 9002812838871671652388) (lf 117111747322053) (lf 117111747322053)) (lf 15369543845) (lf 3408225)) (node (node (lf 1026913085091496068) (lf 17181597880) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 42336231399437) (lf 1044949469739221040) (lf 42336231399437) (lf 42336231399437)) (lf 1080994218402152652) (lf 11274616862)) (node (node (lf 1062952877763674252) (lf 7231970428395444469768) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 132505178595529) (lf 1153051259730493502) (lf 132505178595529) (lf 132505178595529)) (lf 8121131093) (lf 139649252048936))) (node (node (node (lf 1006739467) (lf 113263120072776) (lf 1006739467) (lf 1006739467)) (node (lf 103916399648923) (lf 828755799856988180) (lf 103916399648923) (lf 103916399648923)) (lf 1810637) (lf 3309861)) (node (node (lf 1515669) (lf 950367283447365652) (lf 1515669) (lf 1515669)) (node (lf 15503794375) (lf 9002947946860493013028) (lf 15503794375) (lf 15503794375)) (lf 9076870068535266164902) (lf 3195245)) (node (node (lf 22542605918217) (lf 950373883738456132) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960662733) (lf 1098979476094484530) (lf 130306960662733) (lf 130306960662733)) (lf 140203907735759) (lf 1080973869248479262)) (node (node (lf 130854635749518) (lf 1153051256106614792) (lf 130854635749518) (lf 130854635749518)) (node (lf 134704738771141) (lf 1153055660998295662) (lf 134704738771141) (lf 134704738771141)) (lf 17114783927) (lf 9371783759039157452854))))))
set_option maxRecDepth 524288 in
private def p20665 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c1b281b68983001c0ab89f9050e083c4e089f50982272426989f30b46306437e86530d16322a295c147008e137c0af428793ea27240a38c5902b605644f784d3007e27cc4c9838f0b460d943f485650e7207cc2e1423d82ae27e44fa89c9028e14b429789f71382083c0ac803f03da1592107c147038a2784114823513a2268c02180d302be12840dc822082af27d40a384dd02b6057c0088021007e011c021899313de268c10781570a5e27040e289e1044e27440dc8c5c841f27d44e485930b46023c4f984ef0a41055e4fa84c306ca0b3426e854d0e021c0c32c865b0d7e199c16e83f50136020c4e081c513c2089c62189d0800f275c14389d102ae001c0e289e1044e03fc4d141558d06194c37e854a800f055c0cf89f3032226e4273828713a205ec4e08c8d1916083c34686550d0a05a4003815513ea12e43494155832226e40cf89f309ce05ec0ab89c119161a3432a868502d2001c00280010d1e1964377868b0ca6198c14389d1191a083c0a9815503a607544f08993044e08a44d189f9047a27bc618835d013508f633184bd093614ac29989f7047a026c1ae855e847b16bc4fd4157833e27cc0c889b909ce0a1c4e8817b028e172c0078011004200fc02381570086264c4f789a3059a12f4113822f13c227e411e89c1190631fc628820f0d1e0d741b2865913ea1bbc24d852b0ac508f606789ef097a0b3427386f10a7a070c2b1827b06ba27ac11e81670d061a1432986550d761a7416e821307ea17242f346f193de264c4fa838f06ca1cea2e5c19f13e606444dc84e7050e27440a38161096e136426f84dd13ea27bc4fc82cd0b9608a411789e113461a4c4e081310d591a5e34b81670d0f196434346ad828e058426f89ef09b227d44e48993071e0d943cf85648d273204297869109361974378429b86ba0d9461889ee850f27240a382871346010c0698c8f02c2128426984d9044227cc4fa85a3190a05ec10486930d2a194c32a868b0d5a32044e0827d05362782642c2871346051c0218c8f02c21284601823b01a608844e48c9113c209f464289c099230b044eb824513d5323e14389a301a6010c0bd8147191e270464889d70322067c64689b913e608ec64584e718061a3434784b10b92174430e86550cb227e434286ef097605a462380070096267c24d801f0a6614bc08e89f713ea074c0fa8290992f157c649c5390a7611ca648cc8f050e268c0698147043608ec64689d6826704cc2394c8d938205ec6464c8f850e268c06989c9028e07144f081b90436275c12289eb058220ba625c2090d061c8c34942879896270414381c502aa3242143c147050e127c25084dd13f208d44f0827d044200740e14287828e05840078011050e088425681c2850f051c0b0803f01b209f414389e1046a27e4621847d0269312e647823b1926275c0cf89f3032226e40bd89c9028e325c25084d909be055c625821f13ea27bc1ae801d06ca02944c94c9789ce051c0b08011004200fc023821f132627bc2568c5106ba0d942b189f4992727240aa89d7033e27cc64989f50a5e12e42d181b3192b1a2c32986fd1831324e0e98c9193c208d46444c8f82f632144eb8c8d8322067c4dc89f309ce059c34286550d1a322e63f81b3132614bc0ea89f4991327e4643c5d10bc532164eb8c8382f6051c0c8819f137227cc27381670d0a19543468c7f132600fc0b084d913ea320629781b298ff020c0d84c7d8d0a31ee392868c98ef051c63b4c79828e058263bc03f02c131d61ca866298e70b3c02384df05e131c6167804709be0bca637c14102cd0e56391868a871f0e5422d838e98db0b3c17a801f08fe0d541c84c6b888e0d1a634cc2b0269319e36d866698cb110c631c47d080d06de0db8c4f8d16194c6274c618cca317e38b86be98bb17441104c5b8106026a62cc147008e137c0ae4c578e02315638b867c8e771cec11589d7135e05840ad89c9033e064439c89f298a7151404981c28f3f140439d816109b227d40f685a30b861fa239cc9b90a0206143cf84e70e721cec0088021007e055c4c9856518a227040f689f70b3a1fa42e1853d0ac531460418c4f0ca61a0c3458167036208ec106826b04362742627c6630135313632c86ef0935312e25b84d913ea14bc2d181b31893153434587230df915964c980b7133d15862b0849f0ac9311e0a1805102d131163958670988717442f34c41935e278411889a2987f013c2738168987b174461dc4cf0bc130e62f7860b0a530b2438e871f0d65149e294849d0a4d26c60c2817d1361308e2448c22986f0cc41908434986b10d423985d3096a18643014c3385260d2630f861d09690d0e1a4841f068530c6167840109b60bd2617c14709be058229fc5410a7e11ca616c447021930ae08a8117003d30a636f86d38e4e1b4a613c48b086a18bc2394637891610d431b84728823105c2088628984b122417e835107b60eba611c2fd0765308630d8640983f0d441c54c1d8c36175c1104c1b8c5219dc3738730851b180425a428b851a11c41454c198a5e152a60bc4e50a6615b260ac4cf0a3d304e14c82c4982308341204c0f80f60d12606c2a91811302e240843708ea123a604c0e90271023e4fb89f50b322722045c08b011e11ca603c4af093e010c0b04c05828609bc0d94c0381a6087a600c13f02a1) (ReplayFast.packedGroup 6 0x19c4394873893df302c4ebc2c513931b944e0c6e70d6926e636e89af8e561ca24d1c4850bee0aac314499f890a17dc15a8628932718a446fc7290e561ac416248dd81c2036c00f47e985fa0d1a3cfc487054a044409c473b87d610dc1fe8c2918151ce609c84170c511c1615d863e8def1b9c33b46f18c121bbe37286e70e411bb616286c18ce21cac35846bf81de17fc12f41518066054235dc44308fa1012356c47b05be101234fc4fd09f610d2345c61b0bfe18fa32ec14909fa1972341c4cd0a4119f62688c370a49001e003820f841e2782003c08f13a2001c11289ae841f023c4e88007135e08ac107408f811e275a12cc14d0baa096434181788ccf14cc32a465980be10d232ac0870369100612c843487131b6c3604379898219e217ac379071211ca160c4d50bc5083e09489a283630ddc239416789e212d20b0c301003d055e16683f705b5023e4e48007135e023c0be89b902f6091c0a6818b13e613d40bc806500ce005c46e88df043e12842ea8435088e1492047c14d000e26bc09f8167048e0b04135808f1382055c107816102f227840cc866713e606c42e485d113f20bd433c87230d161bac35d8655010e19644fb42f5800e26bc09f840102a106c600389af029a04fc601867d134627dc01781f302a2267c33c80870e461a2c0d8420f800e26bc25484f909ea27dc4f984bf0cf9055e13580610d3e267c2e882f513f1023e4e481670582079c0f1827d13ee27ac4f081570b26023c2ce89f3099a0664107467d829a001c4d7813f0a6606cc34787170cfa05440178c0313451a7e123869d829a005c10f42f5800e26bc264813f010e06c434787170cfa0bd40a889e1080308dc2004683802e088a32ac53309ca19520b0c2f50cf21c8c3458161010e267c0f981ef13ee27ac2998c048583059c123814d000e26bc10e821b0ba2034c4fc82371345055e17a82c10cf6055c1044161800e26bc09f81b50d7614cc137816113ed059e00389af027e059c391867905ea27843338151005e100601589a30262264a17ac007135e04fc14b823313f2174417a89f5098a0544620803313de136c20085e685eb05342e8869d000e26bc09f88dd11be135417a81511882132c25f8c0313de27cc12582cf008a100461b82f285eb135400389af004200cc017802b13de268c4c982cf08020bd20b3c9b913921a7c3458683000e26bc09f823b02ce059424b84e9000a01444fb899f036a07b44e0469f9372053434f821b043e17444fc8007135e09ac09f86ad138209f411989e08d5b1a2c34181b30362125c00281688d3f1a2c0a68007135e034c4d186ad0d3e09ac00389af027e06cc35f46ad800e26bc069868b0d0626e409f849702d20014356826b0d761afe4e0827d18811aee09f81b08d5b001c4d780d31346053434fc21d0ba208dc4fc4167800e26bc09f823b048e26e40be81668d3b092406a821e8d37133c64346978b261482349c44308691a362d685228ccf001c4d784b70992322232ec06702f1196e0228c308cb307cc4cf4655836a002424d46538e2e1bda08ec11d0236007a328c30906ba31ca2e5c68f0d0e311a2b1c65100150e1616782f5870e0bd21bac38506ea11ca14dc7230d350a1e34f87170d1d057e0a384d302bd08f626c8211828e057a107c4f50a4106de16782f482c307c44f54159828e00fc0e8815882b714bc0a1821082af1c9434a4007828e083c003826b02c2056c0db815f002208f44fc815718ba07240e989d1138209c44f0423d82c2051c0db815f0086268c01f89930042056c29589ef041e08d44f081c503a627044fa823d01060d9462781b4836f056c0b0820f000e051c26c81b713820a1c4c981d113c209c44e8865313ad0a1e0b084d9036e27044e484d313e627d42d1823d096e14ac4f7820f0423020c1b285ca82b705840a3815b09b20a1a0b0c9d70536083c003826b028e084426e81610022010c62e89a313a2089c14f89e08423067c4f9829b041e001c0a389f9042227442b189e10ca608d44e08655134508460cf89f3097606444dc84e7053605ec1078007028e0844106822f1346010c0b084d909be27d44f782cd0caa2704297816709361a1439286ec8cab301c021820f000e09ac0a381c3011a1ab22b1c29b041e001c135829e8537083c00389c9028e0a6c4e0856313a2275c0cf89f30ca627840e881d3132627d4041852f0972168c64a81b48ca709ac13789eb048a087410d85d101a627e411a89a28ac70a6c4e0820f000e083413889e103a2074c4c989f5010614bc2b189d68b97153437e86530d1606d22b1c9c102f606440cf89b913e6139c0b38c7d03690a6e0a9817b041e001c4e481c9038a071c4fa89e11326158c4e88227045208344d189d713f206440cf829b137227cc27381670972168c344854f8a9e159632e87048ac7083c003829902f609ac4e481470aca034c4d1823513f2275c2e88191033e08744dc89f30476158a2b2c20f000e0a640bd826b1392051c10d823b13ae06440cf89b913e6158e27385a30d2e0822260c7230d05083e0a089b9041e06444eb420f828627040a381b709b207240ad41b782ae0a1c10789f8800f001c0a381b709b2056c0af81d3008627844d18235044e27e464389d0836f001c29589ef028e27d40ab89f9047a0a1c10789c10982057c010803f1326)) (q (ReplayFast.packedGroup 6 0x16042e049f381d227ca68cc1150435345e37b86a69a2b2fcc5c7822d160120962f885ef1049344e26e8c789a23177c4584045808a06da687c44b091d343623c83fc9a1713cc27884349a1311d41fe45e789ba179a683c14302a133c6678848c9a0b13640ea8c78989f313c2424d038c121bbe377848c9a0317bc2f8881e99ff24744bd822512b1306e226844b183533f60dc8290991b06e41494c318be23234158820d18621cba67dc2fd07be0d1a67cc3d9092133de15480e909020b1267ac2e501ca1aea679c5650a9933c639486dc9813302436e4cef87ba0ec2676c5810c8530762c08c1c99d711d42464ce98afe0eb2673cc070c791a9635386a50dee267e397899e99cb17bc3044ce382da069a670c5150a3612d266fc1891691337633786808b132d741fb8a888b0b16242c284b499b7135c1784c6d815a31b266cc00d0165330620c872e826f330409b4cd786aa0e4a66ac5cf0bc5334e30d864499a332f409a440785fa0eb218bc47b080e10142ed82d5062d333e227836c999b1b5c3638316999701041774cc988de0e42632c475086e0f2416b8c64983f0f7460f45d9842e1762663c58f0769331626f81b6998717c412e4cc1882a0e6a62ec2af0222317265fc2fd07c927ce15789f2997b01041784cbb8b0219121d7c3df075d32e623683928da302b424146758da219d265bc4170c1132d601d8035071d32ce1a984b49963114c24241c183820a42604cc45135e267e4cf8c088aeb0d5c2ba83ac995f14b425c850f195b153436c86f499570adc5ea4ca98dae1822653c6730d9e120a650c615192b17bc24243a98a7e0ea41ad43af85fa0eba636c2f907351bfe01d82ee81e703cc37f4c2998520fe21fdc3fb0da61b7c2474c6587f61b4c36f848c987f133c60a8c2f8952178a4d8c4db05e1268e63283f88bd70d441d645e58bd612842f2445188a20e6a395c4bf18011c9e26882f08c0b05b41314317862e1812392c16d03551c8e0238c2e8e3f1bbc249431788260c5a38ecc450dba124a38bc04505e11c4e1b884728017002c332470d85fa0cfa383c0370076101202ec05d08691bfe078801e8df70114636448389063282240c481134519c6240867080df10e403746eb846a325235cc3df0d71054626581508cab050432a46db830626c2314c187187d04ee243813a82cb05040b244938902124a109c145042505a60a08168836b050c0da41b3828606ca16cc2cd05b10b6e16682da85bb0b3416e439b89060e6a1fec3eb07f90fe61f583f8892312042484485890a18a209bc487026d04f6243813c8c571214315400b8e2e002a35ec7250d7919ee392867a8db31c9437f46cb8e261b2a335c7130cd5106638f84188daf1c7c38e46c98e4e1b22350c7270d41115639584548d531cac35446af8d5e1c32361c6af0df519be35786c28cc31b6c330449b8e46126a2b1c7230ac5195e391870689371bac24d44558db2115220cc6d70831044e33781128017195c0054c898c2a0444644416b828205aa652c4cf0bc531760748139890e04e2246c481091918b6242862c981b121c60649f5829a27d235dc3ed0d75096627d82588ccf050c3334c21829a317260ec48b184127460a68c1c85db0b3c17642f3859e0bca2ecc3f10bb1035e1f980d682bb051c0ae4179829205e2204c3ed081110161f6840486b70b4c1ad42ef859e0bba178c2cf05e10ebe24483ae8387052c0e143b189120ec21d6c48907590ece24483b2876b12241da46458916191231ec48b0c7919062458640811f023c4e84221829a0882111c14d0445087e0a6821e8437053410d421d829a0872601c14d180518fe245863e8c87122c32149c18bf22702629c14b18a501be1e6806e994700ec1c64ca1826e11441cd4c9f869a0d9a627cc4f0c11327626785e1193712a42904c9989120bf421a4c95846e2b8a648c4d30a451c16245861b0e09123e240848e991f17c430446c78e3e1b1a640c4850c2a3202394c72b090a1ca43144579891615e2646c615090a0ac42fb8628863b0fcc21a406f8a1201bc16b831c87f70fac1fd4c7f890e31fa645c20516d9320e1198ae49813121c15a8c089833122c64146b985fa3062336c6b90cd91b3639586cc8d5b0fb4356479f8dd21adc16547118e261c42376c4870dd91b0616286c10f3d32261598c1b890a306a4c9c48513250ae62ff848b05711a2e1a8847285730ae4345861b0c8a32162c0864e84bb10fc60585df0de1096e12d843304b9306e60d813899070ae43454c818bde0a9c4c94c7f82721b041644c658da61c6a631c5df0c1131661f68c648d571c9c3554c5187d60b5c1fc46a38e561a8a2c3c587188d313e4d787188dab1cac36a8418988f17e42fe84b498830fb4631499f88a6267a608c5db0c111cee23a85df0e751ade35c86b68da31c4c36849f38be23042373c3f108e51b96045801e8ce31ac435a872b0dce19c437289f3027130c612086a58e3e1a9239cc2c50c2a0444358872b0e711bb6376813893471ac435a872b0dce19c43728139089a123a46fc2ab11be268a60cc57f0759301e30c8617096927061f886170bb119de33b89c1058d101e1f6847b080d30161f6840688070fb420149f78dce1b924fac0d304351a3627784cd0d1927ce207848e8b17161c2c584b48af3160431e45738ae615e425a4739890a) (q (ReplayFast.packedGroup 6 0x3bc1314903923a240c1158958998b011c6624dcd85de0bb4639803b09a206b26e5c5b10c79372624f84a70a411a9635282b5048130c62ef88b1108230c440a4621893e12843104dc7808204d26d6c0d30441334623e840918b236b46684dc5865e1c1c1784dc3828e052c0ec436f844a2ba21b5c36b08920dba6dfcaad04622be230fcdbf09ae11cc30f855e8e4f0cb43934dc18232186c1484dbf89ae14ec2af4dbd8066132c16d8dbb871219fc09f453d8a7a157a6dcc4a70abd36de2e786209b6b05bc0d44db3893e12b42f14db1815a0e6a160c881058136be12d826301e20882629c041036d2eb65a48bad0b3a2e9a20ec41d08e5070e2458c53011a11cc30c81c29b5b135426b840891031284256855e887710ec22088809b57136463c4da9811a02926c8c4dd0421267e23e8c591b21178626a85e08ce719cc4cf4da7860a0ed26d2c47d08e5368e24482fd0d2536860dc81f89b3f11f469acd351881268e284847905ae268a6cec0b1003d366e2e0858307c5365621f84771b2936662f786f095830f7c5604ce58dc21b5c67245738ae633b2672c43f19c9365e2a984b499430acc6504d958bbe0f2265fc345197e0d0a6c9c4d7008930a602d807c87930f2416b8c2909190a3e26e85e2842f33542f18217051d364663984089903176c3ffc44517cd1dce14c8c808ed70aa415287fe8ecb1d943b5877298730ab4394840f1871080e10187a0999f0ab43768453132531fe2258cce81cb037c072801e8e5317bc15682c918fe1ac422987289b1f31144d7813b08a632526c6c5130a32301a6c5c581057a07fa6c4c2bb0c3633f26a3c5df10d133f608c829d19f9268e21d89a2936326d422289b117cd34c65d08bab06ca28ca674c49f094e1492631c0eb01ad0d660768068812b045c1ac80948ed70a943b54c2389a206da5f4c057006a01f2382c2bb0e0a321466947a584021e92258c115029a088c2588c2a8c1b10ec63146078c0e103430649a393461832302c2bd0bfe03bc133860497cf038c6204ac18b06308a3b5c2a3054e1daa1d4c45b07510ac615582b08d7313bc6a3415189161ae209fc13f02a1190630a82a719290ec61d983b1060a34c22b9c5fd0bf2301c2b986408d270fb434949cb88e60ea604883a8936b11f44da49bb859e12c425184450bc6100a4d3cbe716be16645f446db934e272c36d8ac1031226ea587c48515a3105c09c4283850611ca4dac44513691b2e36586e285a70b4c1688ce89397269c4e58ad102fe2c3a202c47d08091c361ef870c8f4705b415b82628afb1ee43ab82b50f450e1602084d7070915de2be8577096909860b682609a8b12246a24989891226144c48d4511e523560a6814b052518a60a08628919b233446a4b3b807e2cea6c3c79f1815360e29981b29af7122c324491b8336360a471c46508c633f2255c1bd037612ac6bd8178919b23344718189123523360c588cc928b13d4341490f89f205e2341c5b90d05235e4a2890f0312235a4a6c33b00f9242e6b981fc895712ac0bb801e91ab242c46a818d1299361627a81789aff016c02b81fa9063122c6bf8d8505621de641887789b0b35fc2458767100a1fe615987f882b7130c0ad4d8389ea248602d8178920b14bc0da48cd831e2332467c8cf124223540bf890a919f233c0be81831199233e467818912093606296854c925336046c18905031624a26c1c18502fa246a6c0c90b129a06044904d7f9afe1d9615682ab054e1d926bfc48b1afe1ffc152876a9aff122c15182a90ee535f6245864a991b1194231848b191a0afa6bdc01b096935e615987b88edb0a9c3b042b1856a0ac43b64d77809e3592418c2af1061354e2978d529aeb021c0da416b809e05aa6b9c4890112356a6b8c533036935be2ce8d6d89ca143a6b5c281057d35a60288d648f5f0ab43d74d6780a205a26b2c4e902d1358e2aa84b49ac302240594d5f80a2139c0b44d5d878a0f643e44ceb886e33aa6adc0570165256e4ad89450316243a4e2c18b031a27126acc0251801355e2628d5518ae1532690c4e5097e34846aac02b1801125624a84970a99354e04181b49517354c545823115ad354e113822514e51c7605683c50e3a04ea5bdca9b15ca08ac5bd4d518a6e157a2bdc57b06060eb223dc47b06a20f742ab82e90715353e19a84d100760bca6a6c43d0925333623f80a30269140e220850319992aee01d84d1066a0bc24dac0e3080926a6184851e934f26a40c58185031e269a4d4c9a9031a06044da49a9957626a26a5c30905b135260c081851599351e2d686829a8b0e0c1f240198032006c6234b3b89b20572138c2711675350e33686e88ddf08b455c460b8dde182a55dc187157535065bf8a8b046e2b5a69fc4f10c0534f632086430bfa301a67dc51d19f534ee1f185c78b8e0e9c2e04c1b8086011c2024c0981d217c421f82b5183630242474d39843a175c2ea863e9a6f02ec5324d358bc6136c2024d3388ba117c1484d3186b2007a356c4430d5934be29d835a9a5b110c1a34d2b81ae007a01ec03d00821012694cc470c85341601f8d049a4f301c2c3c63f0b0e1902692cb6701822912691c4a10439348628786c30d01347e21184310689345e053816303f5337666e82d898bb0e9c1f249f393e6345c62e4d1d83720a2a08dc11b043d2a3e1128a8e9a37) (ReplayFast.packedGroup 6 0x1a843fe471f887e097440b87ff01c61ab42ed880b0c120f5438f474388fe10fc4018741117a1d0c07485f104ba046443487ff01c61ab423d85db10b222c44328c8f015a0be436b8ca6838324740e087fe923b351c64741b188fe0fb40d889b491ab028c3f248bd900627cc41748b18e82216423d83bf10c922be0ba81f88af70d44677447b87da12241a883dd0af611ea345c4890d1504de1e280ad0d9a3114229844f026d0e366058493071a22e210bc4db042d229e0578d9c910f11fc23781210725213635e86f4908f36243f047298e5204d2246c35107b6101a1a6c3c508ee123436e8c450d9a0d3223dc47b18d915d61ee83510af6122417e85750dce155c1708c1e8dcf12d41a486e6869b0d340568136871b11fc1db83c507aa22b4446835105be1ab4093838c90270f141ea881310160d440a8484188fe0fe41fe82d501b220ee6ed838c906722e46ca888c851b03bc22282e9086a17ec14646e5885203b4372482b9a1614820e0c5db191d047608e81c1003d207e26b81b6903b046446a481987a6124a40ac6af0d11204607782be8f5f0a943d7470981521f0236cc6d90e111c8621f8720901317b421a47218d621ad44d789f70e41201e0a6814904c91dae156876a8ff337cc2ed85df0ffe201a3f9c1831aed1fc60728c588faf1ba4350c6b70875090621f82a919ee1a8411482408fab05340a5828a8f5701840bc47a589ae1354201472f85f2209a394c47f08de328c615465980c61962392c057003d1c866878c948e370df4665420384061fca20bc4170589128e251801e8e3317fc15e8c848d9f186c29446bf814e04ea359c08b06b519de33b81388d4f162c6f546a58a12181a351c2df13690b2e10082ca8ce70a6442542418be203a412086a713ee1bdc33946a1991e1c643908c4513ee19ce606844d091d0e2e236845d19aa0ba41c54613853e156c0518390871713541c5460d8d5e1a022b1c43f1a0514a62c08dea8933103c65b4417882e1bb223cc3a3086911060dc81dc882f1acc207841688770a9460943698b5e334a16bc43f19ed0a6e4e886be84730ad43fc40a9853608e40548d890fdd08e64388df5109502a60548239109a21c46fb82390152213443888b10487177c6fa42398152090c2ed87ff04722472121c87101521cbc4254239815221c411c85db0ffe1c9211cc5ef01520acc306887106ba1cbc2948833040211043d586091c061c6c42086d31bdd02a630688710152221c11c82d7103e03a46ee8d01088220643678609114e1c642c18c450d461fc409e82430372345a11cc0a904720b5e2ed87ff1a2108e630680a9110e04641ae8239116220ac073423981de110423c89a305ae1f5c1fc82670da61c6c7048608815302a408c860d04720a6e2ed87ff1bf108e643882ad0bde0d74654829701ce10ec30487190e361b5c4d786d30ce6121440a880908963142073c9b5136211f40718dc6815728944e780b514b502a605488710c1a0d7444280ab0faa380c6fc40ab8402142461c40a990e20ab42948201040e08ec2f7826b0c1a0d743ea8e030876182438c871b188a26bc6c786a10d9218b424280ad015602a405b80bf08a6112c22786130c2231fc09c836901ce0b34261854b0dfa1c0414d865718aa084c2b6813f093208e401885628c1b111c35285db17ce344422386a50bb62f9c30688710e4b177c3b988408d4b183415988710e4a1ca422386a50e5e14a4207840b040e080445e88470f5620ec03d8cfa8e4b183443887250e5337d4426472590e21834159872f0a52081c10088470e4a1eaa294c5ef0e52103c294460d888e383430646a59bba340422387a51032182403d8cfb1021183660e8d01118621c408c84471952207414b80e90ce61a943f786d7041606e43068293115e18744da8de717cd30762238c1d1c1b176c5f38df8983b1924461887102320ab46548297056e2f8c10b85e505c626d245ec0ad069a3072392c07b04ce147439248199bba340430485290dae081c40c86731179382e10087d090231c646228811103e229c07480ad0279204636b87190ce6363c05688108f4b377468086090a521b5c10087a50ce61f5a704c5ed0f45381e0e38da89c0b0a7409a4e0388fa111407189b10e0e37fa700c4d705d937fe0778267021932a615685ef199e0b142078ca90d6537f6077807b04ce30b26fdc2bf17162ab41158af89bf3177c4574df7888a2f9c2ed8df582220a9414c8df3081e1bb26f9c2a502220a6460986ed082e1aca644c6b718251cbe2f7864119121cbc2078ca8983b04f433a8c1c8d9f110436745058a0a181a294c5290c1137c62a2835a98db0d242394417882e32a260ec3bd07351b3e60e8ca90d9d30761e6834d18d90926124843485a30aec60e416185a205826f7c47918a137b626b84cd067d37ae2ff82bd0c8933b62ff82bd19d937a604e80f29bcf0b8c2f14de582da362a6f1c4cd0a3d378607486ec9bbf16bc0fd4ddd855a0aa440f4dd588ba37526edc46f0269321631f8c850c8920ae14e87f085670acc41582ad10990ace15282b310e5376625284b30bc5375e2ff858102da191430b8dae9bab11c409a4dd3807e3642617c49d185d37465cc823115d12a2e5458ae316ee08ac54b4dcf88ce0ed26dcc5df116930c634f817892b312746dc491d8bbe30c4074881484c7)))) (q (q (ReplayFast.packedGroup 6 0x54421f86490382080c23b848f0dc21ba436b86b70876085442985ef04ba18246408844842b10fc23b848f0dd21adc37086d701de046415b8215042e1d3c3fb829d11c606e467e8d3308d2187438f809f013a028445c883302c209742238808842f17bc1568609058a08d45564203913e17bc15687210ee609741628839112a0a5c10b41c1887e20940e083cf09261b8436b82410c12176c3ff86a082a310fc08b86dd135e080c1358111051a217c45e834d0bfe0af438c886508da185c2c7809f0c8621a43278d9502a22162146cca110f5080e21f81170dc21b5c101882f0e0a17fc2fc8803013e2472101c43f022e1b8436b887b0bde080c12e8868840730443ff41c38a2212d20e0c80f1812227a08bc48f08ee217a033c0ed0219006e033801b054a070408b843f0e3211b423886170362027c10181c30571080e135847f087e1f5c605849304060edc3094203813e33343f641c399121ba200dc117038210fc00d8c0b09260edc2ff87050e3221141c587fe8037070408b801b0c9e306407785ff00ce0af438c8643100e11b430b858f0e7e162c10181b10385080e23f80a30aba0e441c982e107cd070e38c8617013e1794327860518321f8c2ef820316e9006e0e08117003606c606d80ff057a0a6c38c401b8dbe1b4c0e081170bfe11fc382871919da11b430b801b0256184c2de839305aa0a7c422809f888a367a00dc71908e211a407785ff057a201c2c08ced0e0a122c23f8135199a027c0d881c30fc60a7c16a82eb0b7a0a340fe801b05a602ca175cc1f03f207f40b980b2853f10fc14f428d8b020af42ab88af180d045e08b80670382192414682f905d61b8436b85e51172231c2ef8baf0a0a099c3ef42f988fe10fc2f782ad05721b744d78d8f192a190431680a70c1e159c18b8db90ad20be42448351076a109423981190633177c4224317887e17bc37882b99816124c1ec88b4851b192408b806703820a3418b82b9087e045c0e080670c920a3417586e10dae1b7c36985e50d4a22e215cc1170382019c324828d05720c5e2ef88b885d7302c45c42b98382019c08b8649051a0ae46fa88528573179423f8119111a0f845f987510e9e0f142ba88ac851b10fc2f782ad051a0ae436e8d99135e363c31680a70ace15ec05682f885730f54249428d887e17bc156828d091e302c249844d0896220c1e2848511421cc41a882b9075d0a36156843f0bde1b7437089af1b1e1b5c64a86410c5a029c22985670af60a341f0860905d60be41cc8caa85f3177c45042eb815a20f2146c71d10fd045e08b87ff0bb61a8c21f828d05d60be440c88c685f31a8c3ff85db136a0b5414686e1118e0f4c28142eb8d461ffc2ed888d051b10fc672849307aa0f64444411780ce10fc1a5838d00ce038c35187ff136a0b3c0e0834b111a0bac22283ed08fe1ba435b831706ee0be418c848906a20f741c885511b6e11cc08b81151b3e12cc00f830505190be64da82d501c60be21bbc3170dd21adc03386a306962234324812106ee0c6424481b0863310ec41f431780ce038c35189b5059e07041a5888d05aa111423f811907361c7c6cf84b308f61fac17cc6e10d8e111421f83bf05f20c5c18c850900d637fc3ef439b838204ac10bc2b7042d0dde1df8376842f04644da82170ffd0d2e3ff85db05ef10fc2f782ad19ca123c2258c4e85731bdc35f429f8bbe0fe2130c2ad0589019e21f80670926302c43483d50bd904de1ea83d910ad019e15c83fd0dc21b5c36f86d30dba1b3462281c108fe10fc46a826100ce17946a3886908ea0fe468482d5026e210430380d9026a193c2de8886827316f46e54137887e1b7c36983f90dc21b5c14f81370c9e181a09bc55b0dbe1b4c36e86cd087e0fe416a8c1f07260d2c09b872f073504de23a83eb0dba121c0888455026e2192033c5ff091603bc23f83ed0ffe11144da80e313760ba417585db1b3e10d466a84b30ba20bdc0878c2b00ce04e217bc2f70bfe122c077847318c60d2c1aa8351003e0e6c03381110273099415084990271098615c83fd0dc21b5c36f86d30dba26bc0e0843f0c9209842f28d4709061a961fc86078c0e2ebc1898105140109863ff844501c6176c6cf86a50bf6174413087a919421ee2130c0ef04ce09820d8c7ff136a0ba466a81b08573070415c83fd0dc21b5c0e086ad0bca351c35287b704ce19245d746ad81de1ffc22280e30bb6367c2fd86a50f6e099c3d1448390d63284414439b904e02b41e2839a842b085463143fd8dc21b5c36f86d30dba1b3462281c1087e17b46a3885910d2111c23a83f907fa0b5406c8dfd0f6e141412e84990c0e21d420985010e1a219405683c5090517b64da82df10b10c5e36386d7088a0c5a0e0c6ad048217b421f81c107b2124a0e0c6ad087e1b8436b81c08bdb1ab460485f10bda11fc43b848b13e6097441688670232186c1f6847306a2218c21f87ff078a176c37884928e3f046470246ad8fc217b43278803087e1d0c38f8ccd02320454410821b07b2124c37086ad0bca1a845c98bd3044e2ae2356c9b50ffe1ab416a85db0a061fe43fd4743887e0a5c410820707b21e7c249471f81c603fc2f28baf0d43177c40b437788fe0fb44da87ff05d20df41bb8cd5130a11ca1fcc47507f117b63a182410e8610fc38f85ed104a204c24987050dd2) (ReplayFast.packedGroup 6 0x6242648679098224bc49f87f3123e02ec0cc84f511ea1fb42418599127918a646886290c5b0304475462991a2062401284c9017623d433c84c1125e18a449d87ef0fc6120c313c5b518b9120e49d83b711a200940c484c90cf21304497846907da24fc3f9891f12860664030862d0b7e1f3c1268deb0fa21f6c3ec8475126a189c24147e38b26317449f87f30b32247c4a1893d03322512314c189004a132405d88f50d021b0c33c84c1097e35bc49f81f30c52247a0a7c743029e1c6c3f181dc8fdf0d741be8727126d1fb626685bb0a451fae06389388fc70fb41848313126e0dec70044c99802132425f89410e4a24ea38dc3ed0e351c961f883ed18751c6e1848313062a24dc38d893887df00d41f783f301121c9220ec41b08391f8640a856c8ceb13541f5465587aa0f6443e464187da369231dc42f0c760eb21b7c6550c820dba32ac6550ce905ae274816a8faf30b41f442858a6635dc63e81b485070a1414141678bf6059a367c30d0e4d090615682408bdb10cc2f6440f8d9e103a393c0330fad0f2623b83c885bb132c16e44c7848a1c9a0abc4c702ad19de2e68ca486ef119c1bb41d583aa2cea049c0931be1103e15e8dd684730ab411c42dd80660b72163c1a7020a06a2064c3cf019105461038677058e103c0a8434d8c3a0d323efc47f08fa06da3ebc4cb19ba04fa3dcc041070a0e1c6968cda8f471314600472f845608bc58245898b122dd2205c72f0f46102a397c72f15791e8e0be8181168d1bbe3778a7c8f3f13146ac474d8942326a3a4cbeb17de16545f847378e921d3400d8736879310dc1e443fd8f3e350411683fc8ceb0dbc33a86408267049409946718ce20b123cfcd41153e08ac57444138342104a2b8c46908c610d22b7c45708b2342a2a5c52d098a152c62b8d58892f15bc24b85708ed715646cb44bb89760c4c0ab476586fa1b5a3b1c0b714c91d466918210823b207408e47438ec61fd400d87ee8e7f0cec1f447318bf208721dfc027077d1cbe58a818b1615101e1ef84068e4f09e410e472186fa1c9a38ec43504aa30c2372c4e50a1e1b9437947058cae15b2201c4450805055e01881568def134c63b46f180820bc462c81b68dd700ec66d46e5898218a2121c2ad04851b5e4d882ee8a83038c222810c889f18543154449887e17bc227844919e10d6e2a0835a8da7134c415425b829a052412d43bf897a0efa281c4e90a66140a368c4cd0abd1b3614c87708d8314bc041809b18ea06d22efc3f1044114fe3cd85df0f1d022e2458631011614fc23946bf96aa2d642ca8b568d5b318404d46a78d6611ca352cd4710f11a860a4814b03f51a2607586e48a7f14fc1cf835a87530ea43758dd08ceb08cc56b465584520dba320cae3045a2dda316c1991b09182e08480f9086905ae012816b06f23002304c2990d8110360fa85c484831ac41208671135e103465845cb8b961952303c52f1ae917b6211825300c917662688c528af713d4032c65d02f2019421a44b1866a12c22bac5d90aea15ec1198225152517662ec85ed15ea08bc56c45ed844e08d456f45d994e229d41148a7a8af715d4546822d155115d611b823104562e1a2b4c5991b01155e2cb8d808a13095448d45058d121a44281c169000a06d2258c4d10a4912ae550822b1701128e0bf81891621126624c84a314fa089c57044a38462089454a449995ee2aac1158b88892727a41898bba890f136c65e435786ae0ed2242c59d0b462fea241c43f0c151206295821109a60d12064c3f91a86032223dc14709460842229c45316da166c5b344538b3e16745f544518ba2087221dc4b909ce0c542d0850e86df2dfc1b78b98882b10544dc8640882b10fc24944138072057a208c18b1aa9102e5658ae7030a2af21feca73045e2ba21fcc477079e12421f5c3ed07e217a21eec5ff0c890f4e2678c2f0a490efe18982d8875f07246d54137826e21541eb886c87532a5c54f823314e50e6e103879f19f10e6608882a5027504f6156813c8363301c353413d935e311409e40ad878a06c436e80ac871b0464258438b8ed61d921bbc46f07510d362fd85d88697052425543198036213a18bc5c506f61702175c3530a8d02b605683c505d6124c2268449081604ec33a8db0827b04ec09e845308210be61ea8d4c85d70f1424881b10db90b4e2ad83e107210ae608c829d19990a7e051855b03720a740ef429b8b1a0ed2146c2bb19a5090e62289af0c5618b42298ad084830ab435886b5090226bc4fb8d0f0821085e0ef823d03b1085650580c114b1070e1f983f1043d07061a88da683631b3462280ad027a04ec20a845082a30f644e48492822f145c0e1406f807e381a00dc01b00de054408b80e301fe07040d8843f042e1ba435b85e50c9210ec18c8bae822f01bc06c801b022d0546037801b02a2038c07f81c10362192415b8214842f123c6058477112908562f28baf173a177c15688b8838308540e0415181b2045e21f811710be1b7c36980e302a234344344203884609920a8c5db0ffe351a037c01b087e0544101821501de18142ff87190e0a11a430b809f042e11dc24786dd0dc21ba462286cd0dae1b1c35b843b0f5a21141e7806f0bbe097441a84990826111c64c86d11079085e41c82431129085621f8241101e11dc24786e90d6e10ec42387fc8407)) (q (ReplayFast.packedGroup 6 0x3145e1409986120d8c26188250712031416e80b70e062f0c0418a6501322ce220acbd109da2ce203fc793147602041848af7099601fc5e78b53018a2f0c19d8bc90822062c34086c3016e0d7e6b78a6517a20bee2d88c5c85bb00b4356407f805a0c241b18825071219bc38186690136020c03f8b3914ca0264089c7ef1785026619d81ed1792209c5e840818f2602045dd86ff007626c2040c79316a628ec04c808081a304145cd4099807202dc532805700fa02160ce8b9a810320342c982fb14762d4c1598af70996149433c867f0d0219ec62a83950cae319c1c486c30d2a03145e185bb0b620f8c5e48bd1072e062c2728d6f0a1a0c2c21e80b714ca25d44bc82f90dba1b8400d808108ee0d7c04c8d71167207a45d88497041210542f78625083211540688112810300b44ba897901360b74040808508ea1154298856c8a4b2bdc09f841102f605f45e48b23099a13d429242fb94761e4c4008bc3101a0bec5a983e30ec600e402b85c7034201f217dc80d100228ec3c9806b056607845e7836516a61f9c21e85931786130c1f180b705f20e5c53286e1074e171c3638bd10a0214b43df831b0dfa0bec382480d90020fa45e1479789de1e5a400ca3b0fdf03145a94797834232423c9cb53147603044f446ad8d5a0b623c8c4d719791ce62af86d111050d8e1b18365178617de1978bba89db07b453242d18fde2f4215bc52b17750ad618483e280ab13b402a816885670acc15a82d10f2a17dc15b87388bef1e54168880d12561e4c07485f7199d1ce65d8892b055a1e4a15ac2b30e8636245a988010f221ce45d882b504ce2e6a39ccb53100205ec159874303722ce439c839704d6206c53281f503de2f4459185331b0613a4282868f0d5e1a1c46887f30b3e1e5a40dcb53100202fc05d87968f231e441038774900322b443682050f651f4e0638bc2856b377443982b510011e5e5e189e900f60fa231cc615109515fe2bf86390c791dbe2498bc88e730f945e18739112e0ef4451473987ca2f0c1e8892c856724c440d876f0566212449587390f251c2638487d28f27226c05488c08edf206c3ba87970f261dcc3b7481b8f2a21240888ced12560a946f0880d901a02a440d493196a622ec1038870925f226405488be909320dc0548848925b0f9444783c7178524ae42d891f815221ba48ec1e91761246663a8d708e0f1c1c0d4491183062b0a463c445118e301212fc44501de1fd460285fb0ba2097a483c591074e07da47dcb4104562b5247ac9c7016a295a475c533009e23862748169102a15aa46accdb03c11d96020876491a313a42b643b18e6e0ec2413c4b9104d17b621485ec8877061c21d481d804a2072412c3651049104625f84108e430104390437788c20dda372c1870dc91a2621686889043139441048cb82c20d1a463c5d10fe922f634f884c916b02dc4d048b18bf215e2409cb5b016e29a22c3cc070c890a46409858682370a2c08d8290915b081c70548a193ae0fe23d2c3ed0f4a325a06ec0dd18c50b86444838f07220b84659488d811207ea444c55d1ac5220e26b83428c87193c321438186e60e04239458b8e6e162a43fc77105461da243eca25141a02fc522487b8b362d32435c37d03c121a66dd82dc90b300fc0af4857829a051c2ba48558b9a180a427c84f1701214e11b8b3e909f2bac1168bae909b15dc0fc484795d6337c4ed45778e6e15da420ca7f165e08bc59544ab89562baa41fcd0b0a4920f65d78aa1046e2baa419cd2513f520be06380bb042920b608c82909057185c2e686448f870f641e787c28c7311b431c83b490532d1c0c48ae6852b186c14a467182220a9433848278b2a3602412c4c3005a0b62410c595195d207625f818d1801147e2688c370a3d206639b8d270b21204e30b86190b1634a2405cbb110162e22407c149029607e2405c273167120263d2855e900f0dbc07f8574900710fc21b88b68ff7004403e47f985462ec23fbc4b502ea36ba3fac4451a691fbe0f98b228fdb0a9415487fc8fd7010c0af45df87e6177a3f1c32f0dfd1f6e26187bf8b3214b41b2854c8e4724440c589688e371c6c0c5818911c11c6e465818f12311a460c28d5e8c5b0fb4212841b103e380401d8346847b16c46a8422989d231ba0acc5331ae2167427286910d5e15aa0a7c14f120e0564209814f120e056401c892b08ce0fc41f683f308b224ec3168937045223ac2f38941125e040c0ce88fb047a0fdc49e839306ca1efc0c2822f123e24b4123821e8bcf0fc41f685e6845304ac114462d829e241c11484df0fb60fb40a7890718e205641978cc50452119c22c839103a61c8a0acc14f120e08a449788d112561c6c0cf81590c591c6e468892b12761c6c316449587121c0c37c84950a1d1c6e49588d1031e053c4838229125e00fc0e8871b02b234140988c791a261c8c0c8893d11f612dc4a08937123e168c25d84e7109a143a3edc03f03a231e2114c3f307e211a423582290526087c1488245125d1f66093810c8fa30fb4212841b068a0d1c1be8cc4845324c41f883f3044224b40a7890707da08a42f389408c5316f42af414f925e04140a744c98076207a0ccc4bf0302139c287414f925623443f588d1029e02ec47a414f91a218a40a7893b033216d41848483874e0f9a0ccc8d10c52053c49d8309004a) (q (ReplayFast.packedGroup 6 0x14c51d809904522f4412a8b23030a139c18d8b39061707b43b14229979e01fc052805505f6014c51d809916a62f242d1835d0a5a139441386fd0aca13041ca86570d32095459181850d22140c114856b0412299459c82ab1239095601c805b032601f204cc0a516a602642fb4053979e2f241ae837d00a612e45a985a306ba0954591818509ce0c6c59c81c7173606743d04255807225dc4bd805b0326243c03e80ef064e0ce421a82551735014e5dd8bcf17922d4c4ba897917a20d7c59181850282139429682cd0972168c410882706220c2c37e87010aca130432b849b0ca61a6411481690ad617d4308850d04120aac0298cc119290d7e01c8bcf00b6064c03e8309006312e441387011736317c081803085f701540fac4130149021e19d808680ab2bdc5a981f51792062c02a8bcf17861694262807f06ba0bec59184e7056602fc5e8834f94ca07b459c831b8a5e33cc28242fb95ee2d4c0fa8bc9031601545e780a500fe32d418d81e703b60bec3d0431b814a016c5a98bc9031601fc1ae8bd110420c2403e82fb832e2e6a0facb5300aa2f0c0fa82cf818a28ea0facbcf16a601545e185a500fe2bdc262835d03ea2c8c0be82b317a202fc53281ed167214bc2a686fd0e020e5462a890500061e8a159c17d098a155c37e8701098231546b280010f4507d65e78b5300aa2f0c2d28af7098a029403f835d033607d411fc1f303ce299459c852f1892181a0fac0a516a6015403f81f101122fa42468d5a83e308445e14055979e2d4c57b807f06ba015451d81f1164607d45e485a30316355c296852f17a2079c59c41f180562d4c262807f06ba05f43d186790d020e542b28d5303e107d6052891b075e2e6a0f8c0b70ad2105202acbcf16a62bdc26280a500fe0d741be8bbb006601545e485a303161e8c2a7868080ab2bdc0198bcf16a6131428080d1164605f43d1872710d219e43408439098215942b48bd100aa076c0b2c7a103462e6a02ac3b700d625d44bc81ed14ca01446b3805502ca13ac18d86c50daa08fc0f58bb081a3016c0cd8362814b02944f48b5301a21f4a0aacc2503e22062068c07f07060552052c9e916a605544f48b530fa62f3c06889e916a601fc1ae837d1776130c05286f71792168c0c78493092a0efa068c9e916a601fc068815516a60e0c3e940d193d22d4c0688155818228ea068c07f06ba2d4c5e78af7098a27a401281890f461a042b2856917a2029469b8af716a627a40c480250f4619e41ca84c103da07cc59c8b230a5e013c0d981650fca07d43fc40a5814601fa043c5b50f2d01fe159807f01a2341417d808717862d4c01a8155014a0224108415585f6021c5e18af716a600d40e7809d16720d3c5e485a70316055429b836d06120d7c5dd82cf070a135c3ef8497164611542af44978316066222ac97712f6016c22a8210833312fc27381990de61bd4260867b02d200046004455829213e4615876b0fe2173c4e5436d83161bac5dd830d06bd05565e484bf16a6062c5e18bd10b8a05541848d6f0de61bd41ca867b1ae2000c600434f839e2ce455d8bbb069e2f442d6836d02f61ae21b6c15506122aec1af8bba869f25dc4bd834f06120ca419e835f02fa2e6c591850901f610d21afc3cf0e4d0d3e01a81b502f605f403e805b164506d6683867909820e542818667164629940cd8be8810f2bdc5a98035010e36a459c835f17a216c42b04087869e2f240c583b70a92025c0e78b3906be2f442d88c5d07d22994184832f010e2eec6838dbd0e4e19e423a8ceb072a1b7c0da86c90a6a0db21afc34f179212fc0c5835f06120cbc6b78bbb0dea19ec683435f869e2f242ce818b07c61bac1cb8bbb182e1834683434f8b761cfa17dcd0513d22d4c3e989e916a62bdc17d8bc9069e0c2440e84bf03121a0436180bb06bd0d3e57b84bf13d22d4c0c483e90b622f443c88bbb092635bc37a867b027d0bee57b8b530e422eec26585bb07d20c241db81890a92025c6ac8dbd0e4e19e423a8ceb09820e5436f80bb0d9229941b682fb069e2f446b887f305b62ce2089c25508690346068811280630b640188aaa883303ec03e832706721c721d7c247020612621b1c0351299084605f8a6482ab0f3c32a411380fe044c01f89e916a605540bd818f02be2f220aacb5313d205543e98b5313d208441848d37179e2f2425c8b530b4600fc04480a5038e2ce42978325164607cc5e885c11ade13941f286f3072e1c12192c4e70a1e1b0c282421196a627a469b8d3b07d105565a989e9179e1f4c5a989e91a6e27a41088337064a1c845dd84c3007e189c5e881551646065424041558a5a16640aa87f2842334dc269803f07d20f8c3138593072e2f4429682d11646065410842d18fe62054468411393d22f3c57b84c516a606243cf86810d86044c18480bb14ca0d8c5e485a31ade066416843638fa6062405d8a650c4e2f442cc854a85b70794591411393d2044c16d8d9b07d10b6e57b8b5303122f3c08983e90b2616d42a58bd082271f4c5a940818b2a35b203fc07f1776020451d8793065e044a03fc0810f260c2403f8a3b16a602645e7836306762f2425e83b7005a0b3415983891672050c04182dd08ee02dc53282fb17a2167429984e51ae20564347865318be313428582db0be617742b1438980720eba1b1cb531476) (ReplayFast.packedGroup 6 0x12961e383d107b2223a14ac8a3079e224204fc7410966129439e850d0e6a027c08c814b029a0a8415682950e9d129639a84b3054a143404fc09f094a0a5c3a389ef0e8914363a380d901c61d1439d874a894b12cc0a384a5029a143407185e9100d177609483fc8ba703bc13245cb8e5e1bba24cc6490931171e6e1874283b7076c3a145a199fa1d0a1dfc3bf149910fe6c4874283bf077c3a1441595922b4c1178a6e84eb10fc1518415041a1ac435a86a913ee09d42474261848209822cdc2a501d2182213ac44d089609d20b0ccf502c21a4a2c3c5870b69114e2298b7317f2169c5f8449389262d7c5b4859716d5124e24985a10b362dba249c49316c116d64d3859f0b4a2fd22c3c59d0b4e2fb22b6c56d016e02fc517456d94ba0314502456987ae2d9a201c4450a56306c6c884028ac3306c01e81e08aaf02846f44389813a0e2212dc25b0fed15461e783d50ef510461e2878a815702ac20880bb0182283217dc0a305f633322a7c01b0ed10bee2ad82fa8a9737e445f453588ee158a292c47708ea225226cc3cf09b114366ec8856802300443a8427184e22e2a251c5250a1a128c488453196b627b40608a3e87ef28044f883f71349149628689b302fa26f2286c9cf09462b52285c37b10d5142649787948a071c243ad4217842e1c7a27cc0a3199a085e10b804303b113b6576822b1705087e10f836e89d7005c3fd44d987b21e1225ec5710c8912561e2886288f700e423d44938b2a2d8a241c4210bf234d222fcc7311a911560b881e70b0d02660c18098810f065c04341998302066221dcdc50fc5020625c8080887310b42f6417f870e1e420b5c17f02d5090615682408833006c42842418d62090462289af089a112c58743c18e6e0f0220ac2a305890f3651283cd16e1104645a8996881327c44cb836513fd0f361b28b5c87830af414843bf94da02dc5ba438b816e03145354239871608e21d7ca3f17aa03145ad4389837602521b6ca4313f203045b242b18eae35e43d4423984721de4402423984720ac21afca11045628a2158c2b10ecd0a7614e8742869f02fc062898a867b030c50142db85b60cf2129c09d1856049c695411384a6044a15bc73702960ada19ecbbd13c20c4c5d9421b88fe20ea008c01104350ce623f872886530eb431d830319cd066e623819a84ab1734147422980aa08a44e3416582ca095218ac52d11c10c4625c843b0a5e32b2114c2291695017618483e880b3016402e430d821603ec685430b88ba32e217dc45f19910bc658989d502fe2b8a16dc2db176a0c544ef42dd81060b7216dc30d061e278a16cc3cd079e1ef2167c2ff06060f8a15bc1eb05210a2635d8c150811095647a8a1e847f174c3014229817a295a111c10701ee10d2108cb8515de08ac55241f5825a1acc018415798be055a02ac05513c202fc4cd41f38512175c11141f1884e11a431e41b5884e00c20cdc4ff19cd05960b2898f016e266a0b2c0bb0182281a0aec05f016505564b9896307ee23f2052c3950a05026662587f2810f016c01a8418810b13942748b1c80ff0c241784055818e02ec52f405389d21f846bb4031825a0484239402d8a5e172a015c7c907b21f1a002cb53000a2f0c0168bc9005600c4052807f059e2d4c2d3835d070e07545dd817b032612f41868b2309ce143c37986f509821af40b4800105b100b60fa802b95ee2d4c0158bc9031600145e1803100fe0d74016402b95ee2d4c03f80a5006200ac0028bc3059e2d4c0298b2302fa16b4277835d070e2eec39383091bc5014e2d684ef099a14dc0a4819b0d1a07cc0aa402b800a2f0c5a98bd10b3e00c4052807f005607d45e48053167214cc167838703aa2eec0bd8193061a12f41928b2280a700ac0188389014900ae0028bc300622d4c03f835d15ee00ac5e4818b005b031451d83870d9e2eea015caf7000a2f0c5a98211000a2f0c5a98bd10062029403f835d00562c8c0be80c514760e1c0168bbb16721c9c18481b4805b073c0b2402b8e6e2f4401880a500fe0d744bb897b03ca2ce40168a3b0056014a016c19b123613d40a484cd006a02245f480f306520cf429084350aa217ec08b400580620014052807f070628ec1bd8bbb005a2d4c1ae805517a216c40438bc9097a021459c808301360b7433283090d0e0954591869109062992042c05517a200c403f838314760c2c5a940558062001426c80a5007201fc1c18a3b06f62eec016835d00a62ce40e4808502b9014e041891901350016018807f070628ec1bd8bbb005a2d4c1ae8af7099600143328c5518be352c2924005800a2f44018807f070628ec1bd8bbb005a2d4c1ae80b7013629940418098800b00c403f838315ee28ec1bd8bbb005a2d4c1ae80531792062c20884e50cf219fc2608c67016e026c532800501062ce40b482da80a700c403f838315ee28ec1bd8bbb005a02945a9835d0676149433c867f0982319c05b809b14ca00140418b3903ca2c8c0be8d648063014c5e18bcf05f62f2425c8b530b4601fc1ae803100aa2c8c0c284e7017e0d3a04cc1ed1671015611f8bce80632f3c5e8852d00a60bec5e18b531792168c052805500fe0d740f888270dfa195c0188b23030a23441e088208063015c5e8803906ba064c03e830900620ada029cbcf05f62f2425c8b530b460154052807f06ba))))) (q (q (q (ReplayFast.packedGroup 6 0xdc048801e835b0494097801d026e07340e9809f107a25845d280d3006e16c46bf801f053a36b4048c5d707e227d4099809103fa095c0fd4125803a04dc09285bb0b722e92092c12f0416007409b81d3035a0b3c2de808f0c9200742d785bd026e07340e981d70c4604945a2818907550b3e097801d0ab2321c0e985ec825f00740e9812f0b7a04a416784aa873323ec54442cf8252007409785bd0b6215642a981d3013e0b1433a8903053a0e64332863d0c160b3c32a439983a6007409785bd0252240c16286750b6215642a981cd1b6e0d7c09181590bc617942fd860b0c820e940488d2e86bf08e46fd4159887a07f2097c137025204bc0ac8b3d04562a120acc12f03ae04dc094835f03a604dc0948b7b01820414003412f83a604dc00e815907320a7433a8553039a075c50a8917159e10342e285811b6e048c09789cb016e2942206c5af024a0f163118648873304dc0e985b9160216e409b8129073105660e981370789049650a8ac5159e2bec57e808302b1007609b81d3003a049432782c11a290f1609482c2824b00740e9864f081a0f14092841108860fa2208c47d0a1a1e92206c1d3003a193c44085e102520b121e2c2c105890eae3af80e90f6d0b162e58ae1058a2e4a00ec29d039a074c1e2864f003907de0c78828803b2204110801d002e36b42ef840d058220f4125824703ee07e428680b30756182a206c2bd048a192c160883c878b0a74440821c877b08e41d7cbe315f208dc55642c385862bfc56e822f14f10b0e1618b8d04562aba1cccab104562e3a16bcb0117e608dc55842c5846e2a52161c22d046e2a420a8c559117a1a3209bc2c505ae226416b813701d20b0c2ad88bb07ae0544246877c85af0b1416b83d9075e156c1cc43af878a224a16bc13701d20b0c16b8419091a136216bc2c5026e03a42ad8786858b0f3c1e18137826e0f3c48f8774826f0b0c09b855b10bd04de1d78137058a0b5c246841685af0b5c24a42c59176216c24682d685870b0c20683bd058a104220cc3d907aa1dfa162c2c30b06075c04f858d0d2211fc1f882c50c96048c094868b0bae173c37780c50dd510462c18411082f0f6442e441181d21362206c871078703a43ca43bd8586160c1d7c3cf07a222ea161c3c305860f141e7889285870a7416283c30822159c0eb88bb0b5a16bc16183bd11490b0e1db8297113620dc42d8639054e18ac1d78733081a1adc43e80c50585104629b859312b216421e1c55b07860e6445d43c387b20f1c4524399878a22a2162c5810b1e0b1443a82d790e20f0c43242c58b1e160407482c507b205461e38150858b104445d41518f1203a443041118f06216c074c11102a2105c16b8df50bb60a5c15289ef0ffe0444074881682a303a4411411185ae105c08882a5052e0e640a882c48733105c14b839904c223221ccc2d7082e0a9414b8df50ee627bc2ed87ff11710b1616b841702220a9414b82bd0e32183c16286b1188a1aa41cc8277014e06bc373858103f9105e16b82a5117e044414b8419082d10f612681fa8833176c3ff854a85af0a7407487fd05ae212c30287190f5a117430b82cb0d6a27dc605884501c61fd216bc84b05ae1062165c29705950b5e14b8261109503a62cd82970c120b5c14e82a919ee27bc21e8843055203a4376844d058a1ad44fb8491106a1a8c1e788388c1303a41548609053a212a37fc6ff057e07fa37fc1fb04f607fa2dac09f039a22bc346453f81ae007a287c5db0ffe14fa0c3c4b909ce061c2874587905e085405a8a208927124c2c385a30b691bde27f84b48ddf28ac509822f14991bae5448b41045e2dd217bc8bb05ee1e3400d88b28dcf231400d879885ef1ffc2ed8875118a0bdc3cc438987121d0a2abc5570e8515862b0874285c30b843a142d385a61d0a370cd1d0e850bee17d8742842f085c3a144f989f21d0a285c50b0e85117e22f8742888311043a1425384a61d0a348c6910e851a3634687428dab36843a142b985721d0a14fc29f0e851b3e38f87428d8f32343a1434b86961d0a362c8e30e851aee66687428aab15543a141d383a61d0a0a9c1530e85075e0eb874283a307443a141c7838e1d0a0e5c1cb0e85073e0e787428147028c3a140a181421d0a0e6c1cd0e8507260e48742838b07143a141bd837a1d0a0dfc1bf0e8506ee0dd8742813b02743a145538aa61d0a2adc55b0e8507860f0874283bb07743a1455d8aba1d0a2acc5590e8507660ec87428d73135425a46b386aa007a052c4c10149155e39b855685c31cdc170425b8e6e096a356c737114d06c639b81b088ab1cdc22a42538e6e094a0cdc73703350ca639b832886731cdc19c46958e6e34f2348c737111115ce39b857285231cdc14841678e6e059a346c7370ed51a2639b87f08d0f1cdc344411d8e6e047208bc737022d1a0639b86e68cff1cdc6c640e58e6e0392079c73701e519be39b8ce08b0b1cdc2c246698e6e2372332c737188d195639b8c068ca71cdc634463b8e6e30aa1a4c7370691189e39b8c348c1b1cdc61944b58e6e12d200fc737003d06e60dc87428c0f320c5d145238612148a301c4d5188517de486895d045a254a2fac4730d16122c2c845ed825220f22f4c12308e5143624483e5052a2612259ca9d16fa08bc5d444a5922a245c2394295894a0a541de83c5112d) (ReplayFast.packedGroup 6 0x1924652864f0b6620ac2df848b08fa024466a8725003a004423980dd026607740f481cc826726d423e809f0826100c02385410a3a1b5c07686b2826302a43248ca50c9e16cc41585bf091619dc61785e50e4a00744da812b020a03e433e819f03ba04be0f48138815302a409887ff0022193c2df8479026604a40974133882607441b68995018e288a097c2c3025e04ac08280c7132904c6054864f0b7e1ffc23c8097020a0db406280c3139902a6094864f002219244e08091013e04c432a80a9096904c600883fd03a20b840e28841003a12cc2c985130a5604c2054c01107fa0714420864f0b66007425981d105c21924054859319d20bac4cf8dcd0263056c11740a980222704245801d013e0c2408b851d0c3204c41fe84b3038a074429580a8826300443f58131003a17dc0ee8545026502a642082e105ba08ba048c12909a2133c269801107fa193c2df822d0a2e1ffc21e40118d361ffc23c864f0c92004428e83dd0d361ffc2df812b0842104c638836d045a02a2008c3dd0c920a743278421012214a40084421825616fc00e829d03ba10a40e643dd8c9e16cc2df8649013e0f74134819f034619fc14e801d02560774210813887bb1a6c3ff864f0b6616fc14e8649013e09141ee845d08da185c30c8613022e10f6082843d08f3143c07486a4887b04ac1b680a981521544284409189a6186404844298b66108431786170c6608740f28dae884307a41ee44198cca19121eec64507ba1cc2117cb9f153208bc5bc42e18832283a0c3c47f05c1009e2d1804f004e0c4c0c386f90cc201c220dc2451ad508961128a9104622b72112c227044a29e220cca31045e289a20bc64b05890ade15b863c83af075c5b88b730b2e2d9a20ac0f304c910460a3814b03b510363568da7003d0ec635683b0877b0aec6e042f5825a324c17a81f4843f1ef41e787ba81a709a4069821e87731ddc43c801b10e10c6618c8770875f232400d879c873f153c41143918cca18f2154c2ab05521d82066c3cf019a19ac37183f8871b174c13443898942367a1bfc0ed01d6223400f436f8a8614dc0ed42e181460e4a169c057003d088623580590c75072625c84e70635010e02183ed198a08840e8846708b200741c8832f05a60722110c22100860fb4662846b01fe1aea110c36f05c21f44110436f80f614ac02142e180860cb41f68cc5028e0fc422c852b0a2a028c170422187da010c662846708b20b4c1b74195813a007a0a7c14f04020814433414f8f62081c3e740438086065418483f107e611641cf85e7003a07140a786cf04420dfc1c6838905bb130c1b282dc873f11640ca846b008604d21c6c8e911de08bc47643899202261c117895686ff260447f822f12a90dbe327895e80870654212841b008603f41a284810a3a072632788f1129e030447241959a0a00fc0e4814708d2119c1f8842508360dbc1a28341090214743378195038e151c62e809d04fd0dbe0a3803f07e6027403a801e8393051c233845901460e4c00e81c90aaa11ac1f88425083613e43378c0e828b05040a18145160d034e1d480d306dd05de0bb84fe86e31f0c45d83d10f8109fe214842507e609fa1b4c5bb03c10c76079831d003d0d6e1dc8c9e869f024c69781da867b1fb443f428988fa0a2212dc14904b502be0578388865305342e884b4864b027c37d42d7830a0c92129c0a104a50b3e194869484ff01a400f422d8146156c1c741cd8ada287452a80b9168906b6050815303c104e609c8007039a08b44cc4139835a04e213cc0c3139d096e0448061003d080e2108202845b20bc1a74215873e0d6a105cc550f4507de2ee836e83af075c2cf85a517f5075e5f7859917e1074e33283690ae5044632a8644815303a40e9886f015204420e9c01b10f1073605f80b9131906b605e858682730854063833c826f122c3248902825f10540978a83045a2a1a097c22b10a5049641481f7031a2b2a01bc48908f10076094801d0ab6193c01b4091813e199430b863304b60872024c37f0e2500de00e85550aba156c0e681d3013e00dc1bf837100920244643883d024a12a41f885d7025e17d413f8d18825f091c1e08245120d049600e803706f615740e9855b00920244643883d013e1a44277858d09ee0494082834507cd049622383e681230dc41bf80908093007401b837106fe15740e9804901230b144818675011f178c2e785e88093007401b837106fe0dec0e681d303ae023c25483f10bae17442ea863d107a049413c81f903fa0ebc03087ab032e0124048838d08e5024614e8830811f00742ae81cd03a6027c34885e3107a0494263809103f100de00e855d026e074c5808ab1046e08ac5f98c87171d007609b81d3013e00742ac812f006e16bc2bb85b10ba204a416b4037806e04bc0e68125011e0a744fa4125848e09140fc408f825e04942ea85d7006e082c00e813703a6075c13481ad04f218f409c85b9058e065c0f78587011d06b609781250baa17442eb81d30c8a19240d6427984f20afa0d6c29d0779049601b812f003a15640e6809f0d1a131c42685b5012305c41344037825e00742ac8c87025e007409b81d3035a16f42d7809101a600dc1108c0304f216d201bc125039a00740d685af03a604dc2de8091025e35ec14e803681232b9454d8237174500de6bf809f01a6)) (q (ReplayFast.packedGroup 6 0x2d3c005817b010f063c42c8bc480672164017c00b15e600bc0548033024a279402b81e1001605ec4b6896f06c62f140c08086824b002c0c48b4e8067002c068800b024a00cc58f4125801600bc0f281da8067002c0f08b4f01522bcc3f98379006502a600580a901a32794067c105019d02a60058b4f0016020e0638bbe805f002c5308b4f005e02ec4f240338016207409f8bc50e422eda017c00b169e008457980d1005e012c02d8b1f02fa3594342867b027e2edc1be832f090e02a2017c00b01a200cc0108a6101062f14272800b08222d3c579818b03b602343348aa7005e1cac005896d12de19e42608d67010d03460058b4f01a22982019c00b169e298401980d1817e2efa019c00b006603440cb8b9681a3002c019817b004229845798b1f00a23594342867b001604fc5db837d065e0fa2019c00b00422d3c5308af300662c7c028817d1aca1a1433d813f176e0cbc3b240338016008401a8b4f15e603446148bc506120cbc25f818b1ade2edc37a80330cf63002043cb1f010e2e5a074c26b1841033e0058b9681532f3400582cb0137049c553408f899e0ca2041c00b0b7e2f3a016c00b0306079458f4029884e09d2013c00b044a0842011c2d9043e0f543e040218016078200ec445007a1a1a008c1250265002e09480a9039a0074013800b040627fa005c027036608b409580e90326074400e80230a5636441478029004217440608011028a07345948a89079a2d745888b410106316c166804f019e002a011c1d1003a00440e6802d0052008c0608b29079a058462d4029803a02a400881cd1386269420480290d8100b60cf8153032613740548011039a00b44e189a5139e26f44fe852f005212e42d186c105ae0d7403f402d82a6064c26e87df033e05ec1f581d10022073401180c112a22ca45b68b110106139c142802d16e6296c0b0809b06ba0ddc0474161839a0044594801d0cc60e540b04027836603a40e8801d025602a400881cd132e286c5248a25143214bc0c181a7033e0bac52384b909ce009c16b831b0ca229020d3c0e903a2073451280a9132e06cc50c8183003a2924479822d0256064c29581a71482009c52341b3845a04ac074819303a2007400881cd032209a4147823b048e09342e481c5143629245098a3f145614bc13980cf04260a1c0d941c5825603a40c8822d03263644010852b03a2072c00e80a9002207344e181c513fd072e116812b01d2064c0c88d91004214ac0e8801d002207340e580c11651072e0e5820381822dc20e5c6c101820f320c9c1d10325071620486c0832702a40e68a0116ea0304526412b815207344ed812b146603045a44161944a354c5b840e9825603a20adc3090e2d02a608280a9039a04ac5194137806a022416940e9802203a2091c7f50bc903a600e81dc8153025c0828011039a2d24598801d03ba2eac2098ba70b4602a4295815b174102a65d584b90b4614bc0bd8193162e139c16b831b06120d746398d30802306e41dc80e900220734054833d0ed21dc41068b8b045a34e4228827a81530ee407480a90f320ee4074879502460a5c1cd4123877203a400880a9003a072c04f81cd0f2a1dc43cc847708ea1e1c3c781230f3a17fc31f830b05d20f02091c44b089a00740d781cd052e0a9c5ad8bdf04ee1664355872d089d004600881c50bca048c09481cd080620f2091c0110bca07140e6824502520b1426381e30942175c2ea81eb056e07a437f401183d60044094847d039a120c31e86170fe9004611581e303d607a40dd81c500221bfc20d824f04a202a40e2809f0252048c20b813701ae058461f41a3881e2fe45fb859916d902a610187ff040602a40e2801d039a09f411d847916ea2ff458284c5058607b40f285c117fe2c940b5817d1402068c1d542c3839a072c1df427d8152080c0de801d013e0734134847904f6346c33f85810c7a1464332427b839a0afc11c8be28407179400e81cd04f617040f381eb015204a40dd81c508fa09f4463809f040634d42e6838d0e0e105213ec1c5039611441b6427b825207140e684cf0cee335415b8c8706be02a409481c5099e321c09b8267034f179433b83d304d226d407783210d2502a60e2801104f6071400e81cd0b82346c0f3840b034e02a45ce427b838a00740e681eb00221702122c1cd109e20f413e89f4845709ec094801d039a07ac2e081e3038a0fd415f8421048a0e64115826705ee0b0c1008876845707341fe840f172208ac5814421803a07342e08ce308162eb4161440f890a2dc42ca85a316e5100e12282c487fb2ad455b859515650f765a5887b16a10e06046812100620e046f843c7975e08d455043c38752073441e436d803a073409484411a360d7a175ca490b46291a170cbef17d6168c5b342dd969e2f142ce8bca805700ac6ae83c711750b2e11a823715e504c635f81310b4616645ec413182622f5a161c75d01d21ed214ec52f05ad09d621283f10ded08be10e86170baa32ea0e6c3b907860ee4074879b039a1da4074829704ea0a743b841cd8c9203a4327822f0f1e038c23e81cc845f03a43cd8cc30ed2302c37486b705961d7c133840e845b176c3ff8478839b1fd430b8718826727644e289aa826316745ee40a9856203a4048c76d0ea900460948011107a1a6c25580118256048c05485e50262) (q (ReplayFast.packedGroup 6 0x369c334433d879208d4632400b80160f7216dc00b05b5086e005821a8673002c20840d38016034a18dc00b06dd0c3600583bc8617002c1b441ad801606b217dc00b069d08a6005822885ef002c35d42f180161dba175c00b09310ba600585c685bb002c2b042d980161b82169c00b05f5085e005821685a3002c28542cb8016117a0b2c00b02c90b160058338810b002c0424055801601520aac00b02a9046e005811a8587002c67f42bd8016202a0efc00b03bd0476005811c856f002c2ba42b380163752158c00b0fa90a5e0058a8a8527002c668428f80161b1a145c00b0d890a1e0058d3283b3002c0ec427d8016194a13dc00b0c1909de0058a1684eb002c55f42738016244a131c00b12490966005896a849f002c58e424580162eea117c00b13bd08b60058b188457002c5dc422780162f02112c00b16a1087e00589e6843b002c5e34213801628e2108c00b164108360058af683b7002c0ed420b801624ca101c00b128d07ce005894883c3002c4b341d1801625920e6c00b1555072e00588d8838b002c46d4135801604d20dac00b13b906ce0058bbc834f002c4f1419d80162d320cbc00b1731064e0058b0c8323002c566418f80162d2a0c4c00b163506160058a348307002c4c7418180162bba0bec00b136d058e0058b9482c3002c50f415f8016271a0aec00b11ed0566005829282af002c145415380162cda0a2c00b166504fe0058b08826f002c5934133801626fa095c00b168504a60058a2c824b002c4ea411780162f0a085c00b1735042600589e881cf002c5e940d180162d4a067c00b176102a60058b530ec628ea04dc00b1059012e2c5804a81230ac43d78090813303ac00f408b801607641c181da800b002c00240878016021c2768aa2810f021c53b822715b5021e1188a8e8107002c12682571515012e3328642807f002c44386ba8067185c458402f8caa1922011c00b1a922d340be8af08003164c01685810096020c000800b0c4607fc3198b5315ee2c8c0be80868003002c016841103c2076c046804b0002049c041802f0c2e11c423681bd0b0200cc1d48a8b0bb607cc00b808b014602cc20380e7004600fa045c00b05e2102c08b84ea8067002c0ed802d08220784046804b0002020c134802f801611a42c0848b0b2608ec6c585ff057a098c077826513a2028c05080170c160414059830305fa0e5c1d286550dae12dc019802f018e2d44566816b161900ce0058bc10a5a00ca041c00b0002078402581270c2e117409180d30aea091c1d440518a5a13a42a686d90ad5012e00585811bd6076c0de81e10822000402585c300a2028c05085811bd6122c090812d03ea049c34383b118c6020c2678c3d0cca368c4d840838016049c041405180160fc439280d28097002c0f080a103b6023420885810c46164c0168051084e0fcc4bb894712e2191400f85bf03c6012c39183151245020e13483a880a3002c245841103c2076c05180a10b02000402885e5037206f43118593005a0e04018812707be0e841ce857507521b5c082860b0cca096427085bf0946021a028c9b107be0e0201fc5030a4a1f7400d85630be21d4a000c0210002002c0ed81e9082216040de81b9007e146433f8418807f002c0ed81e903ca023420881a9006a04dc02b86050c7608bc01f40018016076c2c0817b0c46164c016808303c6021c0008b5114c60b1c00585bf017e2f02000c00b02f6164c2968051149e294c27488e10ad60004105870a80a3002c0bd859300a22c3405f8b1b0b7e0b1a043c00b17a22994591805180a20c52041c00b0b0200840ed84110106116c23685450c8a19942fc85190b860dcc0498ac1024e1d9409184e08107002c2c081ff02de379401081db0016023420881270242020c30b861b035a007c10e8c628107122c0da8644807f005c3348c628067002c4f08bc116360b445a5402f8016279c4db89ad138e277c1b082b2805b002c0168bcb169e00bc53080b7146e02a45e785b712da00cc090812d0116192a019c00b169e00bc53080b7014628da017c00b005a2f2c0f6800b005a2f2c0548bcf0b6e317405181de805b002c01f8bbf005a28dc06180d0805b002c017803f177e00b42b3808313ca00cc2e1808701460dc2019c02f034200ca041c00b169e020c01fc00b005e026c01f8b1f03222e5a01fc00b169e033c4f28163013600bc0608a37007e051c2b381c7021202642c982dd033e0dfc09380a30fad042600580cf13ca2d3c05d8a6102121fcc3428c7b005e030451b81c7166a360c1358533013600b410388eb00a6188c1cb82bf011205741338127014630b41f1410980162d3c06789e502c6159c01780c1146e071c0fc409b8016033c4f28b4f02122c7c3f986850d7a030451b802f0136002c01f815f0a56374c5e28bb709762f32084c00b019e27945a780bb14c200bc0608a3700c2051c4b6896f172e03e40848c310207091c1294087833a2e5a016c00b02f600bc5a78125005a021c4f2402d805e04940e3800b172e042c0bd80fb169e00b42b3896d12de2cd40818bc5030a2c7c02d81591861040e0058b9702062a9c085817b005e049401f80fb1b222f340168a6112da25bc269830d0cce12c441f868f176e0c240ab4125801600b45308b4f016e28da016c00b005e033c4f28125169e00b40ef41258016) (ReplayFast.packedGroup 6 0x193414a898880e3076425384af03b614ec29c849f055a001c0e1803080df028c0ec400783b2028c0ec831b095e155c03784af03b2076c29c853b000e0fbc6b98030800f01c424f81d903b6020425684a7095e06c411d85390a760c6c003801707e600c42448d60800f02841d8825b052a048409680970a92001c25280850c9a2622042c121025a107401887a5124e260c1c2816b099625fa040c1db0aa6076c0ec85390a76351401884af03b2076c0508117070614ec18d83f3081a0f92038c55303b501be0fd81fd02e6095c129406d894635a4588405388ea0fea016c2a3055e1d5a001c003005901460f18454809f04ac09480c10249012e3a6864d1b92012a011c34506c900261f0836480070d0c11285a30439000601185bd000600043244003804616dc028800306fa0f841b2822b045a16f42c98009009e071c099404f805a14b403683c511c10026028802306fa0f841b2822d0b6e08ac1ae85bd005a164c0d7813701ed000e02880230b7a00b42db859300de014c18481090006064c108824f027e14b404280810972050c37986c3072a195c34c89051b0615ac10480090c2a0a9c24d85f31325000e001819d044a12e43724003809e14bc001404f826e054a001c04f01ae087414280a50006197c038410982be05f40d3813309720a72029c36518e60f8c116822b072e14b4042805302662344357850480a3008c2de802d0b6e164c0ef8021021201440a08225026f013c09b4141809e03041098137878a0c52028c1650b26057c0d3821f0972139c2968137008e014416583091ade07a437986c3036a130432b869918de15ac155820880a314b427384b90b260d74028854d03d21bf42b281b509821a643128144826f087c29684e70972057c0a0822f04ea04dc16680510dfa159424d84c10d3218440a2cc6f11be082209bc15f045e060c3ed821e821305f40c980c104ed041e322864881af12e416b402385b608a405f80410112008c682814709be170c0838c73198a110c1a388cb08620c0408a80df01ae1a242e88576820f02fc682802d0b260d740e380f7020e06740c9818f062204da083c0c7031206cc0e4814481ef05f40d381c90265008e11480bf0352008c2e181ed03b502fe05f80f7031e030c0b040f7818e03040c240bf82be083c062818280ab008426a837e806b19141328238805716f432640238242049c09680230b7235f401584cd0b720dca015c5b907da080c1c2814f193a0552011c0230056073c105402b8c9e00ac2de810905e208a43dc82fd032100ae09381d5013e00ac082817f052e0f0c4da8602805704b409085bd020e00d4649812703aa041407b829707861354015818b193100d621283ed070a0cfa015c4d5025a048464982f5065211b417f8c270c91008e02a810700aa00d40d7802317d2377c32740238732075401a8023025a048405f802b02ba0bf46f6833f070e06020aec0a3017e0c240ae41818c5a325a0aec1d5006a008c0158121052a063c0e881b30302062417a84970c9a167431882268057122401581e0817f0c2401a81d50b2602fc13981f304b2125c13140bf80aa04b4093812103aa02fc19f870d084a0bfc17a8c93060e041404f86b9078502fe2d78055006a06bc1c3862d064607e411180838c6a192202ac109017e05740418055068e1fa40c8c3011ac1020e2de8d45010502fe08481d5006a07cc101819d0322064c223812d0242324c084830901060b6c1c387390b260662041c12d02420e0c2de8cbf0f4a0e1201ac12d024200d40f982031926020c084815d017e10c468f8347070e135c314415d888e042205fc109025a04846498149017e003400a80170602232c1a284350b7a135c081c6650c9902fe6188149024e040c0864083820a04aa01ac149038a00d402d8c29020e03dc04185bd064e35140ca825307e610046184083838a04140b181af038a03dc0838105025a049c05f815d0146016c01a8c2903aa072c19f82fd0cba0a546b085af010607f20e5c62d039505766b9815c8397132402d8c310106097a0e2c149025a049c090810906da0edc063805505b6072c0e2829286db0424096812702420e640a4805505b607840e882938112018405080a30f720e1426b8c93003e10c417f836d05250e662de864e82130d940bf810905b60e0c1f440f3884603cc2bd418b8cca1922011c0230316093a178c2bb0213042417843438b3216540ce422b843e08ac189821c845b05f41168313049d0b6e1a182db06c90e06303816286ff008429e81d886f30bf41b243778c9a00121b9c0a3192d0dc60f681d886df156c323436d8652035a1b4ca5b01722d9a021c3ed008631c215dc34306c901ee03d83648237186c29482bb0372046a178c2f10b7a0b6a17dc11705f50d963c0888b003622120cac0a103290c3e3278004821316e42dd810884eb08bc1b281828317008c0c9818b04e90c1e2eb85cf056d045e04e811682ef0c1c0bb427b865209ea11bc55b039b028c01040e781ce073211ac2350419039e11b80e6848b091c34e8178822f06ec0ec4109848a0424187811686c718ec29f4235846608c455c420d960a083411a8a7c855b046413d42178372085a120c2ad04820b221b0c2ad1192006c15688c2867b0cf445b41f1891607c431e8c930cc90d7e2378134869f038406d80af0d5a)))) (q (q (ReplayFast.packedGroup 6 0xf942c7822f06ed01860d18060819f076c1c281d88137301407280f500d1022603e87ff003a1a7c21a85cd0969018603086a103f600540ec804103b60e1426b8007006606d40d88161022e02246da81710c76007c07284b5188217446314089802a07640ed84d7031a022409386f0811300540ed854903b2001c04d818d02260edc16a8089091612240a34089870a0fb426b803304f2070c66a81f480c3027c0198015031a076c26b81d9070a01043ef808901620f942de8015031a00cc0d8800703b6076426b838500821f7c0da809b00c207bc0d480890162044c2a4819305aa066c1db8146811302241f6863b016612240e18c9680c3076404481db000e07e4407806101ca18a46df80ce813700540c6809b000e076c26b86290009026e00a818d02b6026c1508015031a001c0ed81d903fa07e4407811709ae0e1403080e50c522b1c1188a808137068c150826f04220ac4143828b05b200540c6803302c2046404d84690c3a076c0ec81fd03f2187c020825b01aa05420d5c2a90af9068e00a818d02b7076c26b823c822700cc0da81b1002a1b6c01981b5036200540ad8015006606c40b08193036a2334008811302f609a207bc0f703b10636051837b03b9056e38d894b121206344694159805602aa0a3c503010a11dc24886df0d9208241b387cb08921f32019c015028e05640d1847d0066056c073855904bd056e00a80210d9e135c0ad41a3802a037c0f98559004100ce01987fe82cb11bc08a840c806711f40ac82b5028e005426d83ff01ce01fc16e843b0616076417485530b7a02ac01981e903ca14c436d81a90121056600a82d0828f0054168805c816b23c447280b511f1039e020816481bf010405181e0801706cc00585a70b3e087204ec31708a6053a031c2e1008f0f441ec8898802f005c06f827c8087068c1084015808e137c0a387df01ce0274051855b002a18ec13e807d01b607c40048324802b051c295809d014601dc07384df008e098c021801501da05640f880e30ffe0ae4095821104aa10d403181a385320ee20acc009032208ea04ec4df008e1f7c131852b0086051c662807f01c61ffc03d8dff0346071c04e80eb0242231c12a8cd506c60564099821109160a3c324827081cf137c02387df04c614ac021814701ce331403f80e30ffe01ec6ff81a3038e0274075864f061e231c12a8363044e0a3c09941a3828e04ac13e82550265039e26f80470fbe098c2958043028e028c03b80e703e2038c3ff812b04fa193c12a86590155019e033827c81cf06bc0a3852b014601dc0a784df008e1f7c13181ab04fa03b40aa810d0c9e067c05580e70346077a0d5c1470a5601dc07f81af029e193c05580c306f606d40ef81e50355030e2f288330186099410386a4834707b40d14285829e193c22942798146157a138c227057908a64098a3e844f09c411441b3801606cc2ce822684ef024c69781de8187293450080c317e5029605282ba84eb01c4108427184ee09c20a6c14d02960ac410882bd04ea09de137826d165909d60a6814b0562084413882bc84e728fc57c8be11a422f6a132c279144901c6298826d00e1098e037844503e1054e0a9818f0045093e03c824e84bf06e40ed4259887e0842127c075003d087e0dc8210826703b410f40b9817204ca075c0ed01d60652125c15303a102961eb80a4823b010408e4249834617040a7424583b60e1c0ec423b82aa074211ac61b0c9108be14c87b683a715640e9422d89421274122422b8926170c0a7422982ae0842095c4570255089622d835e841f17fc245831c80a31994028407780ee01cc23f814280fb038c107405980b210d403e819c8443160c0a7421f82aa10d2109c45908d604d2108c31910950596051807e80c7059405f8063074a02ca091c12305d61734245860a841f11f409a420d86f20eca0e5c1d11846072a105c4650441074e15881d280a710dc029420988ee0d6a03ec30900f9080e18483e683e70c2417641f186120bca0f0c30905dd0756184852683a30d1c1b241cb86820d920e4c2e506c907161ed836483870f7c1b241b5865a0d920d8c32f06c906be16f8364834f0cc41b2419d86460d920ccc32106c9064e18f8364832314741b2418f8a2a0d920c4c51106c90616171836483070b9c1b241818a360d920bfc33706c905f619a836482d70cec1b2416186560d920afc33306c901d603a836480f301e41b2415d88860d920aac30106c9054e17f836480a30524028414f8dce22ea0a2c3030535050e07e827c814b02944fd4141946603044ed413f8b26193a09bc4251b9d02f614c8670817302f44c880b9133902f605e80c3141104ce5338a3d016a27aa095c465026904a624585fd0869049604283cf0a050426125824881ef079405540e7998a31c41bd8c6a81af0dec40f40a597d60c4c5f24007837a001a042c5030eb2006c3e24081841a08d4073407193a62d040608a2a80670a440198581096a199418185790afe11b40f782cf0b76066a037c44706c9001e0ec812d095e129c25681db0d1a01bc00385390636127c03881fd03b2048404081da80e3076c29c81d90242028425784a7095a1a44346806f000e0c6c24f807104b607e4040c2bf0c9e07c2038c01707e635842448c9680df01bc18681db03b212b425784a7012e152434680710912) (q (ReplayFast.packedGroup 6 0x2c1598419005f00bc1bf86490b8900be000802f0455002e01680670002005c11580350daa08446c9855b0016053a01ac015058d005e00b8127002a001c000803100ce203c00b802d03f2073c0738035031e0644019814f0c8e075a01ac0170146000401886f1002a019c2ec80e7034e00b46cf85cd0ba20e3414b4017805a019c0fc81bb0daa07fc407800100620054003807b006a066403883ed08fa06bc0e48017003e0ec402f827700e610ac27881670106189c08f8c4080e70fb432c846500f901c6000817d017e0664018807b002a008410880731b26156c2f580b300be01c42b88645002a00846c9855b029e00041b780c280e319940b38d3f020601c2039c001017e00c403d8015004204ac1098225075a02cc0068659036e19940b38d3f06de01c201ac015004200b403381f9037607fc0008031006a07cc039855b09e626a201ac001006200b403381ff03f206ec03d80150daa203c003847d01c604ac1598c41026a11bc04180b3075a10c421784f3065200d4043408387da017c32c8d0b0cca059c42a407b883e069c222807383e607c42f58cd880e317540384067805a019c00a80010062001c03980610082028c0db4073802a033c0a58001006200ec6a781f1036e08ac014815f0ab608ac01d8031013a040c326820b091618cc1ba400b845e002a033c067007611f400a8117000200c4071826300f60ba400b807d04fa093c105807300fe020c16981d5013901ee000803105aa025c05180e7157601ec042822a80cf11f41f6802d000200c400a806700c2025c02080a301ce0574090808904560ce40ed819901d6000c0f483b306b2024c12986370835022616a80858a920214281812506d61b2c1fc406180020054010806103b1019e23e80010062005400381a9034a019c0ed81d9048a039c0ae81911011019e0008031029606e40f481390146039c0ae820d0332024c23e83ed04ce03ac15f81210c6d01860e7812e805b00040188015000e016c01681e303b6091403f80611afe05f42af85c5002a001c0f182450002016c03f819d019e05741f681d90292045c3ef863b01ca065400e8105052e0ca406a81290c91018600a800100b600b40f180cf0062091403f815d03b2001c0308117024e1bc403384f50495019e1f68149096a019c19485cd02e60a3c0324067829203940ca817901e2095c1b1406183de000400a805b0062078c122807f041a033c1f68149000e05b40b8816f096a045c3ef863b01ca0bec00e85cf06520a3c239405b808200ec0ec81e5027100b60168149000200c400a87df00c207640f2806704fa016c09c4067802a07640f2800101fa02e2030c1270146000401886f1036e0fb4073815d005a005400380610652021a030c4fd09f613d4125822b039e242c111402f86de0272016c06102ea05c43d3802d005e0842030c2a1029200040188015000e12d4019805102da05bc11c81b902ae0d2410c811d03b10146150809106921682019c665022100c626b84d1045500be21f81aa803b1bc409a400381c611f42a080eb00cd0006019801500c206f40dd801d05a2000c00084d701ae003405981c30abd000600a8033036206d4030800303ca06a40f681b90422044c12480010c9d000e00a8061037a052c01981b5032606c40b080030352079c0f1802f0062135c010805101d612f2028c061029606ec01981b1002a06d40018db5037a06a401780310306007c1f984d703ce0924010848b05a218bc32781c303e900c60a58050805f000c0178033036201040ac81ac805f018400a8033036206d400181a903ce007406b86490491000e00a82d1003a01840dc81bb0296044c01981b1005e035c0db802100060f94049808903ce07ac2db858104fe0244310897d00610226030801505a2000c1f2801d0066044c0dc802f01ae08440da81b1049202240f1800081130054019801d05a200bc06b8021036e136c0ff8127056e08b41e14003802a0074019811300c206e4168802f01ae08440da81c3029e02241178002811300cc244801d002a0b4403081b9005e06dc06b80210376052c0d881e7042a163c13f8621006100be0d880410306008405585bd06fd007601981af005e0f9400a8161036206d40898061037606e40c281c9028e052c0c9808908fa059400e8017026a1ab432d809a803b00cc0d881b5002a02240d481af005e0f940a78161022601840dd81b9030a07240a382110296064c0e7801d03d202c40988091005a083c3d3401d802a00cc0d881b5011211f40b0811300c206ec0dc8185035e051c0a5802f07ca064c0d483b508da026c32d848907da0d6400e810d04a604241344089806606bc01783e5091200540b081b1036a044c03081bd037606e40c2814707da052c0c981e5076a116c236846f011100be01981af039206140308113036a064c0d88161002a164c0de81bb0372051c0a5847d005e008400b85bd003e03dc0cd80ab1b6a07a40488272805f00bc0e781b9037a0924108814b01a6078c0c58106805f073c12481b9042200bc0a881e301a706a4000c22f000100be0dc81bd029607940d4802f096a13fc30085fd1b6e034a0a8c46307da06f40a581ff02a212d4075869e82a3052c017c4a9005d051e0a581e703d608540d481470b6216dc2c0857700420244090812712fa0c1c32041478422) (ReplayFast.packedGroup 6 0xa007c5a90005002e2d580028013000c0028046800f05742024003877200a400180070532001428787870f360f3c29a85ef04b21e72003c005000e000c04f83b90a1e1e1c1e781630216065c45080130c9217946178db3054200cc07184450711001e0028003000e26d423e80e3002a00043c388c7079e009a003c00500060ee428787870f361e3c1e4825d1b0e01bc2f880ff020a0e7c1008dff0ebd000e00283b90006149405e8003000e01bc004801b067a0042004c0090771001e1dc800700130964002826106c2228444f40078772000c00780070bca002c00483c68017179400283b90a4a200c24786e90d6e1b7400d8105116e002c1b08649075e0b241fb80bb0279003e07f80fd000a1494401848f0dd21adc093800b06c219240a082c8801309643244007800a33142f280010012001c24f8019002e1bc40ee4009800a331416a80d900a622541e780ff0701001e00280070002331400685e5013e02041e18649009203e4082848b0012003c09680a101be072c21283790d4d003e0078020801300140f984b5003a15bc1254007800a33142f284a1095a00d402286f1036e02041e182b703b219241348009009606b2001c005013e0ee41f689b50ffe11f40718445071230bc6d988c70036001c006804100fa0374046803d003e01fc03a8155002a048c0014007854a02b400388aa8053001428440078442001a008c005113a006c3c3400b802200ec2fc8030800b015400580a3000a015c00a800706e204e443e802900b215a202bc0550016028c02b8005014a03f410d405780b60154005800501460ba402e805f1066015c07e82c480bf081c10283d9018e03142cf87b3132e292c0d0837080bb00145b383d70052099202dc055000a028c43e836900b300141c54055827e002e00280a30015001605180048017002c0a740518b260172027c59307c9012e0a781d30421012611a82108087164c02a404184f6084201fc593061d00ee108811b029d00e62c98288806f164c28f4035869a0842018c28d042100be2c986d0805b164c369402b8b260b0200cc553029d004e2db814e802316040a7400f8ab2053a006c119042100261408210800b027c002801100520714004800d001e02cc32780aa800b0044014806f0002004c0aa80ed004600ac0028019030e119c2308353086a342c01684b50baa077c05581b903d209d2016c4d303990066009801100de00a4076800102aa008c0158005005a047c07f895f12c215542ae84350092342c0b38019047d00b615c804280570044004864e80270044004864f000211fc13e866919ae15542ae83550c760044014806f0026085c0a9868111e6239c0608950805311fc03a8079013e050a008c47f000200a410183510726027c2aa855d00221994015810101ea027c244802d060a10d41f88585069d00b604f80af0cd100ae0148203013e00442c7847f00020d441c9855d013e155433282b30c9e18f2008c029040600ac1d38377014e0d441a782f70572043c1088011005a0a941dc402d8276311436e82f90ce621c2015c47f000200a41018351072600ac2ae814f005a053405580770452051402885230a0e322a016c47f000200a41018351072600ac2aa855d091200bc15c8119005a040407e80e101b603d404a809f016a007c34083050d3e01a2017c47f000200a41018351072600ac2ae8211057e20440578145013e1a441f885fb005e0bdc08a80310382103405580a9006a01dc082803903c6148c205822e806b02ac045807708f500c624483a3044602aa017c34f020200da016c28311e223e405b894e805300042ad803f01fe03f414f8043009d002e2ad800a802f06fc108400b80160e3a009c0430009004613586cd0eed002e00a8020800f000400a800b0026001c01d805b0db5001e0008013001605ec0188015000e12a400b84fd09f605d4014802f005a182c008402d802a002c0098007002e05d4016802f82f609a44ad402d8002004c018800b02f6001c254801702ea00a427d84fd044500a600a83f307da0d2c0674017802a1b6c082840a800f0004009800b02f600c400a8007002e24a436d840b005a098c07d8059013e00a2016c03104d209442fd880f0969005e0008013050a00040188015000e052425a80130456002c0bd85c50ab606dc03f815d005a35ec00b402d885e17ec49081d0802f0004009822b0ab6005c01881b700fe05742e28015000e052425a83f1001605ec21a8065033a004412680330c91005e0008031036e01fc0ae8015000e052425a83f1001605ec216843301de0192009c00b02f600040188015000e004c0168abb036e01fc1f68017005e052425a8035008210b421c80f3108e06ec4a281da80830fb40bd867d0916235c13482470c920b0a01ac1670baa173413481f6805f05ec0cc81a7002a001c46784a30d060ce40ed81bb005e062c21a402f919e10cc0998098802f004c0008031005a01fc55d8016805b002c0bd8015005a08dc0ea402d802a002c0bd8001006200b411b8520805b05f400bc015001613d40c4864f0945004e005817b000200c400a8013008200ec02d802100c2128c2dc804a801700b403381f90002005c11581cf101e005400380310376002c0178665006610640bb80e50565002e016806703f2000400b822b039e00c44078015000e))) (q (ReplayFast.packedGroup 4 0xc43718711001615241e640038772001c0bf81b502d6009c04f8009136a03ac3ec878f0006049c009858880130ee404f80090a02009c1bc800f076a0d5c006846d0302004c014839104820eba007c0110772001c01383b70ace003c3878715048627dc1fc858f11850036004800702fe05ac1bc8489026e0d5c01783b9013e009c009802101d600b2004c3b90022025c01380a7019200a2003c3b90022009c00d800580262d9a000c1d10002008a001c5e50006133c6178017033e00e43928677013e004c0048127006a001c4c280eb0065000e002803f00120acc112812b002600ac2f28641001a045407489b5006e0054000802503ba07ac001403f81c61792002c1270bca00ac0098005000f00f40008006804b2f541368b8e80432b540ed81bd043e296c5b884c501a2273c012804d007e2c442518c010cf21304036816916e6138c0f58020807f06f410f80d109ea078c010cb5b04da2d04047823316e90046008802080071d240014005800a018c001403d800a0144001403b800600140274039800600140214037807e000a01ac039000500ce01b8002805f00140178002805b00b4001402b80060014015403199f2000a013c207000500860028898803f0eec001401d8796000a00dc3d1000500661ec8002802f1a5c0014013827e) (q (ReplayFast.packedGroup 2 0x42001c01d002100061dc80070c92000c013837900de00040828b48800f0ee4008800706f2000c004800b004e0edc01483f90dd219b406580a700de000407e8225198d002e035806f0001002600883b9012e000c013837900de000403580cd0051000e00381b5076e000c1dc80110a02009c009802908ee) (ReplayFast.packedGroup 1 0x401e800900060012000c001000e002401d8004800f006400388a48013009c1dc4007803e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20665 : (runProg 6 (evenMask 217) (s20665,get4 s20665 0) p20665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h62 h64 h76 h78 h80 h87 h88 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5667 u96 96) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u8 Z1218 8),(R Z6883 u64 64),(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2201,(R u107 Z3045 107)⟩,⟨⟨(R u1 Z199 1),(R Z5802 u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1503,(R Z7226 u64 64),Z1503,Z1503⟩,(R u45 (R u43 Z2383 43) 45),Z3496⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z6218,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u107 Z1819 107),(R Z7478 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2628,Z3813⟩,⟨⟨Z993,Z6646,Z993,Z993⟩,⟨Z1984,(R (R Z7696 u28 28) u64 64),Z1984,Z1984⟩,(R u87 Z2822 87),(R (R (R Z5283 u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z5703 u62 62) u126 126),Z35,Z35⟩,⟨(R Z1305 u90 90),(R Z6976 u88 88),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u107 Z2229 107),(R Z3153 u126 126)⟩,⟨⟨(R u78 Z290 78),(R (R Z5841 u62 62) u126 126),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1572,(R (R Z7256 u28 28) u64 64),Z1572,Z1572⟩,(R u113 Z2508 113),Z3564⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z6356 u88 88),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1866,Z7536,Z1866,Z1866⟩,(R Z2676 u124 124),Z3863⟩,⟨⟨Z1031,(R Z6747 u64 64),Z1031,Z1031⟩,⟨Z2026,(R (R Z7753 u28 28) u64 64),Z2026,Z2026⟩,Z2852,(R (R (R Z5325 u22 22) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5738 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1383 u28 28),(R Z7021 u64 64),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u43 Z2250 43),Z3261⟩,⟨⟨(R u8 Z365 8),(R (R Z5867 u112 112) u124 124),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1627,Z7406,Z1627,Z1627⟩,(R u49 Z2527 49),Z3639⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6442,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1885,(R (R Z7642 u64 64) u88 88),Z1885,Z1885⟩,(R u113 Z2719 113),(R (R (R Z4582 u62 62) u96 96) u126 126)⟩,⟨⟨(R u87 Z1082 87),Z6812,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u8 Z2056 8),Z7784,(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R Z2888 u88 88),(R Z5392 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5769 u96 96) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1410,Z7141,Z1410,Z1410⟩,(R u109 Z2319 109),Z3357⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z6010,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1769,(R Z7443 u64 64),Z1769,Z1769⟩,Z2574,Z3760⟩,⟨⟨(R Z934 u90 90),(R (R Z6568 u28 28) u64 64),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1955,(R Z7674 u88 88),Z1955,Z1955⟩,(R Z2784 u126 126),(R Z5207 u79 79)⟩,⟨⟨(R Z1147 u88 88),Z6850,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2087,(R Z7816 u64 64),Z2087,Z2087⟩,(R (R Z2993 u124 124) u126 126),(R (R (R Z5452 u22 22) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5675 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1223 u22 22) u23 23),Z6893,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,Z2206,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z5812 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1510,(R (R Z7237 u64 64) u88 88),Z1510,Z1510⟩,(R u109 (R u107 Z2419 107) 109),Z3506⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R Z6302 u88 88),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1837,Z7492,Z1837,Z1837⟩,Z2648,Z3820⟩,⟨⟨Z1001,(R Z6700 u64 64),Z1001,Z1001⟩,⟨Z1989,(R Z7704 u64 64),Z1989,Z1989⟩,Z2830,(R (R Z5293 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5711 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z1314 26),Z6986,(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u107 Z2234 107),(R Z3234 u64 64)⟩,⟨⟨(R u8 Z302 8),(R (R Z5848 u62 62) u126 126),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1578,Z7263,Z1578,Z1578⟩,(R u113 Z2512 113),Z3589⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z6384,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1873,(R (R Z7577 u64 64) u88 88),Z1873,Z1873⟩,(R Z2680 u124 124),Z3880⟩,⟨⟨(R Z1038 u88 88),(R Z6781 u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2038,(R Z7764 u28 28),Z2038,Z2038⟩,(R Z2865 u64 64),(R Z5363 u96 96)⟩⟩,⟨⟨⟨Z87,(R (R Z5744 u112 112) u124 124),Z87,Z87⟩,⟨Z1389,(R Z7033 u64 64),Z1389,Z1389⟩,(R u45 Z2299 45),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126)⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R (R Z5872 u62 62) u124 124) u126 126),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z7423 u88 88),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u49 Z2531 49),Z3672⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6460 u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1889,(R (R (R Z7651 u28 28) u64 64) u88 88),Z1889,Z1889⟩,Z2734,(R (R (R Z4704 u62 62) u112 112) u126 126)⟩,⟨⟨Z1128,(R Z6823 u88 88),Z1128,Z1128⟩,⟨Z2060,(R Z7790 u64 64),Z2060,Z2060⟩,Z2893,Z5399⟩⟩,⟨⟨⟨Z139,(R (R (R Z5777 u62 62) u96 96) u126 126),Z139,Z139⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),(R Z7151 u64 64),(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,(R u109 Z2323 109),Z3380⟩,⟨⟨(R u43 Z531 43),Z6034,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1774,(R Z7451 u28 28),Z1774,Z1774⟩,(R u49 Z2588 49),Z3764⟩,⟨⟨(R Z959 u23 23),Z6582,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1965,(R Z7678 u88 88),Z1965,Z1965⟩,Z2795,(R (R (R Z5256 u62 62) u79 79) u126 126)⟩,⟨⟨(R u87 Z1188 87),(R Z6855 u64 64),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R (R Z2101 u72 72) u112 112),Z7834,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,(R (R Z2997 u90 90) u126 126),(R Z5484 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5688 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1261 26),Z6911,(R u26 Z1261 26),(R u26 Z1261 26)⟩,(R u43 Z2221 43),(R u45 Z3117 45)⟩,⟨⟨(R u65 Z233 65),Z5819,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1516,Z7242,Z1516,Z1516⟩,(R (R Z2459 u16 16) u64 64),Z3525⟩,⟨⟨(R u45 Z634 45),Z6314,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1851,(R (R Z7511 u64 64) u88 88),Z1851,Z1851⟩,Z2660,Z3829⟩,⟨⟨Z1017,Z6723,Z1017,Z1017⟩,⟨Z1993,(R Z7726 u64 64),Z1993,Z1993⟩,Z2834,(R (R Z5303 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5716 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1324 26),(R Z6999 u28 28),(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u107 Z2239 107),Z3239⟩,⟨⟨(R u87 Z345 87),(R Z5856 u112 112),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1585,(R Z7282 u64 64),Z1585,Z1585⟩,(R u113 Z2518 113),Z3614⟩,⟨⟨(R u78 Z714 78),Z6414,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1877,(R (R Z7596 u28 28) u64 64),Z1877,Z1877⟩,(R u49 Z2692 49),Z3885⟩,⟨⟨(R (R Z1063 u22 22) u23 23),Z6788,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2046,(R Z7775 u64 64),Z2046,Z2046⟩,Z2869,(R Z5376 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5751 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1393,Z7076,Z1393,Z1393⟩,(R u45 Z2310 45),Z3317⟩,⟨⟨(R u1 Z417 1),Z5978,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7429 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2551 113),Z3684⟩,⟨⟨(R Z906 u22 22),(R (R Z6492 u64 64) u88 88),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u109 Z1918 109),(R Z7657 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2763,(R (R Z4732 u62 62) u126 126)⟩,⟨⟨Z1138,Z6833,Z1138,Z1138⟩,⟨(R u8 Z2065 8),(R Z7795 u64 64),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u113 Z2928 113),(R Z5408 u112 112)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R (R Z5781 u62 62) u96 96) u112 112) u126 126),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1471,Z7191,Z1471,Z1471⟩,(R u109 Z2327 109),Z3460⟩,⟨⟨(R u107 Z554 107),(R Z6098 u64 64),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1780,Z7456,Z1780,Z1780⟩,(R u113 Z2603 113),Z3774⟩,⟨⟨(R u87 Z969 87),Z6590,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1972,(R (R Z7684 u64 64) u88 88),Z1972,Z1972⟩,(R Z2812 u23 23),(R (R (R Z5266 u62 62) u79 79) u126 126)⟩,⟨⟨(R u87 Z1192 87),(R Z6868 u64 64),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7841 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3009 43),(R (R Z5502 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5698 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1299,(R Z6958 u64 64),Z1299,Z1299⟩,(R u43 Z2225 43),(R u109 Z3145 109)⟩,⟨⟨(R u8 Z251 8),(R (R (R Z5830 u62 62) u112 112) u126 126),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u26 Z1520 26),(R Z7250 u28 28),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u49 Z2498 49),Z3551⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z6330,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1859,Z7532,Z1859,Z1859⟩,Z2667,Z3858⟩,⟨⟨Z1024,(R Z6736 u88 88),Z1024,Z1024⟩,⟨Z2006,(R Z7739 u28 28),Z2006,Z2006⟩,Z2844,(R (R (R Z5308 u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5730 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u26 Z1331 26) u28 28),Z7006,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,(R u43 Z2244 43),Z3252⟩,⟨⟨(R u8 Z357 8),(R (R Z5862 u62 62) u126 126),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1611,(R Z7292 u64 64),Z1611,Z1611⟩,(R u49 Z2523 49),Z3620⟩,⟨⟨(R Z747 u16 16),Z6426,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1881,(R Z7604 u64 64),Z1881,Z1881⟩,(R u113 Z2712 113),(R Z4337 u22 22)⟩,⟨⟨(R u87 Z1070 87),Z6800,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2051,Z7779,Z2051,Z2051⟩,Z2877,(R Z5381 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5759 u62 62) u96 96) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1401,(R Z7112 u88 88),Z1401,Z1401⟩,(R u109 Z2314 109),Z3322⟩,⟨⟨Z459,Z5994,Z459,Z459⟩,⟨Z1754,Z7435,Z1754,Z1754⟩,(R u113 Z2555 113),Z3733⟩,⟨⟨(R Z930 u90 90),(R Z6532 u64 64),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u109 Z1931 109),(R Z7664 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2773,(R Z5200 u79 79)⟩,⟨⟨(R Z1142 u88 88),(R Z6843 u28 28),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u8 Z2069 8),Z7809,(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2942,(R Z5412 u124 124)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R (R Z5786 u62 62) u96 96) u124 124) u126 126),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1493,Z7196,Z1493,Z1493⟩,(R u45 Z2334 45),Z3488⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z6166 u64 64),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u43 Z1789 43),(R Z7467 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2614 113),Z3799⟩,⟨⟨Z986,(R Z6599 u64 64),Z986,Z986⟩,⟨Z1979,(R Z7690 u28 28),Z1979,Z1979⟩,Z2818,(R (R Z5276 u79 79) u96 96)⟩,⟨⟨(R (R u87 Z1196 87) u88 88),Z6872,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2176,(R Z7847 u64 64),Z2176,Z2176⟩,(R u107 Z3037 107),(R Z5653 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5670 u62 62) u96 96) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1219,(R Z6889 u88 88),Z1219,Z1219⟩,Z2202,(R Z3047 u124 124)⟩,⟨⟨(R u1 Z200 1),(R (R Z5805 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1506,(R Z7227 u88 88),Z1506,Z1506⟩,(R u45 (R u43 Z2393 43) 45),Z3498⟩,⟨⟨(R u76 Z605 76),(R Z6232 u64 64),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u107 Z1827 107),(R Z7482 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2645,Z3816⟩,⟨⟨Z995,Z6662,Z995,Z995⟩,⟨Z1985,Z7697,Z1985,Z1985⟩,(R u87 Z2823 87),(R (R Z5287 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5705 u62 62) u124 124) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1306,(R Z6980 u88 88),Z1306,Z1306⟩,(R u107 Z2230 107),Z3211⟩,⟨⟨(R u78 Z293 78),(R Z5843 u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1573,Z7257,Z1573,Z1573⟩,(R u113 Z2509 113),Z3572⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z6366,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1867,(R Z7538 u64 64),Z1867,Z1867⟩,Z2677,Z3866⟩,⟨⟨Z1035,Z6758,Z1035,Z1035⟩,⟨Z2028,(R Z7757 u28 28),Z2028,Z2028⟩,Z2853,(R Z5353 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5740 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1385 u28 28),Z7025,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u107 Z2270 107),Z3262⟩,⟨⟨(R u8 Z366 8),(R (R (R Z5868 u62 62) u112 112) u126 126),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z7410 u64 64),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,(R u49 Z2528 49),Z3641⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6446 u64 64),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1886,(R (R Z7643 u28 28) u88 88),Z1886,Z1886⟩,(R u113 Z2720 113),(R (R (R Z4584 u62 62) u96 96) u126 126)⟩,⟨⟨Z1093,(R Z6817 u64 64),Z1093,Z1093⟩,⟨Z2057,(R Z7786 u64 64),Z2057,Z2057⟩,(R Z2889 u88 88),Z5393⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5770 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1411,Z7142,Z1411,Z1411⟩,(R u109 Z2320 109),Z3372⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z6012,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1771,(R Z7444 u28 28),Z1771,Z1771⟩,Z2575,Z3761⟩,⟨⟨Z936,Z6574,Z936,Z936⟩,⟨Z1959,(R Z7675 u88 88),Z1959,Z1959⟩,(R Z2785 u126 126),(R (R (R (R Z5220 u22 22) u62 62) u79 79) u126 126)⟩,⟨⟨(R u87 Z1185 87),Z6851,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z7817 u64 64),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z5458 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5678 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1254,Z6895,Z1254,Z1254⟩,(R u43 Z2212 43),(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1513,(R Z7238 u28 28),Z1513,Z1513⟩,(R u109 (R u107 Z2420 107) 109),Z3517⟩,⟨⟨(R u76 Z611 76),(R Z6304 u88 88),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1840,(R (R Z7502 u28 28) u88 88),Z1840,Z1840⟩,Z2649,Z3821⟩,⟨⟨Z1002,Z6713,Z1002,Z1002⟩,⟨Z1990,(R Z7711 u64 64),Z1990,Z1990⟩,(R u87 Z2831 87),(R Z5294 u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5712 u96 96) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1315 26),(R Z6991 u64 64),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u107 Z2236 107),(R Z3235 u64 64)⟩,⟨⟨(R u8 Z305 8),(R (R (R Z5850 u62 62) u124 124) u126 126),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1579,(R Z7264 u64 64),Z1579,Z1579⟩,(R u113 Z2513 113),Z3591⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z6402 u88 88),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1874,(R Z7578 u28 28),Z1874,Z1874⟩,Z2681,Z3881⟩,⟨⟨(R Z1040 u88 88),(R Z6783 u28 28),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2041,(R (R Z7765 u28 28) u64 64),Z2041,Z2041⟩,(R Z2866 u64 64),(R Z5368 u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5745 u62 62) u112 112) u126 126),Z88,Z88⟩,⟨Z1390,(R Z7035 u64 64),Z1390,Z1390⟩,(R u45 Z2300 45),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5970,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z7424 u28 28) u88 88),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,(R u49 Z2532 49),Z3675⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6474 u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1890,(R Z7654 u88 88),Z1890,Z1890⟩,(R (R Z2756 u22 22) u62 62),(R (R (R Z4722 u62 62) u124 124) u126 126)⟩,⟨⟨Z1129,(R Z6824 u88 88),Z1129,Z1129⟩,⟨Z2061,Z7791,Z2061,Z2061⟩,(R u49 Z2902 49),(R Z5400 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5778 u96 96),Z141,Z141⟩,⟨Z1466,(R Z7162 u64 64),Z1466,Z1466⟩,(R u109 Z2324 109),Z3395⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z6050,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1775,(R (R Z7452 u28 28) u64 64),Z1775,Z1775⟩,(R u49 Z2590 49),Z3765⟩,⟨⟨Z960,Z6584,Z960,Z960⟩,⟨Z1966,(R Z7679 u88 88),Z1966,Z1966⟩,(R Z2809 u23 23),(R Z5257 u79 79)⟩,⟨⟨(R u87 Z1189 87),Z6857,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7836 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z5493 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5691 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1280,(R Z6916 u64 64),Z1280,Z1280⟩,(R u43 Z2222 43),(R u45 Z3119 45)⟩,⟨⟨(R u65 Z239 65),(R (R Z5821 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1517,Z7246,Z1517,Z1517⟩,(R (R Z2460 u16 16) u64 64),Z3545⟩,⟨⟨(R Z639 u14 14),Z6316,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1853,(R Z7522 u28 28),Z1853,Z1853⟩,Z2661,Z3830⟩,⟨⟨Z1018,Z6725,Z1018,Z1018⟩,⟨Z1994,(R Z7732 u64 64),Z1994,Z1994⟩,Z2840,(R (R (R Z5304 u79 79) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5720 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1325 26),(R (R Z7000 u28 28) u64 64),(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u107 Z2240 107),Z3241⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z5857 u124 124),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1588,(R Z7286 u64 64),Z1588,Z1588⟩,(R u113 Z2519 113),Z3616⟩,⟨⟨(R u78 Z716 78),Z6416,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1878,Z7599,Z1878,Z1878⟩,(R u49 Z2694 49),Z3886⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R Z6792 u64 64),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2047,Z7776,Z2047,Z2047⟩,Z2871,(R (R Z5377 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5752 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1394,Z7086,Z1394,Z1394⟩,(R u45 Z2311 45),Z3318⟩,⟨⟨(R u65 Z440 65),(R Z5982 u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7432 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2552 113),Z3708⟩,⟨⟨Z921,(R Z6494 u28 28),Z921,Z921⟩,⟨(R u109 Z1924 109),(R (R Z7659 u64 64) u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2764,(R Z5196 u79 79)⟩,⟨⟨Z1139,(R Z6838 u64 64),Z1139,Z1139⟩,⟨Z2066,(R Z7796 u64 64),Z2066,Z2066⟩,(R u113 Z2930 113),(R (R Z5409 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z5782 u96 96) u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1477,(R Z7192 u28 28),Z1477,Z1477⟩,(R u109 Z2328 109),Z3463⟩,⟨⟨(R u107 Z558 107),(R Z6100 u64 64),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1781,Z7457,Z1781,Z1781⟩,(R u113 Z2604 113),Z3793⟩,⟨⟨(R u87 Z979 87),Z6594,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1973,(R (R Z7686 u64 64) u88 88),Z1973,Z1973⟩,Z2815,(R Z5267 u79 79)⟩,⟨⟨(R u87 Z1193 87),Z6869,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7842 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3011 43),(R (R (R Z5504 u22 22) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5699 u112 112) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1301 u90 90),(R Z6970 u64 64),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u107 Z2226 107),(R u109 Z3147 109)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z5831 u112 112),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R (R Z1543 u14 14) u22 22) u62 62),(R Z7251 u28 28),(R (R (R Z1543 u14 14) u22 22) u62 62),(R (R (R Z1543 u14 14) u22 22) u62 62)⟩,(R u49 Z2505 49),Z3553⟩,⟨⟨(R u109 Z663 109),Z6332,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1862,Z7533,Z1862,Z1862⟩,Z2670,Z3859⟩,⟨⟨Z1025,Z6739,Z1025,Z1025⟩,⟨Z2018,(R (R Z7740 u28 28) u64 64),Z2018,Z2018⟩,Z2846,(R (R (R (R Z5310 u62 62) u79 79) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5733 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1360,(R Z7008 u64 64),Z1360,Z1360⟩,(R u43 Z2245 43),Z3255⟩,⟨⟨(R u8 Z359 8),(R (R (R Z5864 u62 62) u112 112) u126 126),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u87 Z1613 87),(R Z7399 u88 88),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u49 Z2524 49),Z3632⟩,⟨⟨(R Z748 u16 16),Z6430,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1882,(R Z7611 u64 64),Z1882,Z1882⟩,(R u113 Z2713 113),(R Z4338 u22 22)⟩,⟨⟨(R u87 Z1071 87),Z6801,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2052,(R Z7781 u64 64),Z2052,Z2052⟩,Z2878,Z5382⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5763 u96 96) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1407,(R (R Z7117 u64 64) u88 88),Z1407,Z1407⟩,(R u109 Z2315 109),Z3326⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z5996,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1755,Z7436,Z1755,Z1755⟩,(R u113 Z2556 113),Z3756⟩,⟨⟨(R Z931 u90 90),(R Z6552 u28 28),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1939,(R (R Z7666 u64 64) u88 88),Z1939,Z1939⟩,Z2776,(R (R Z5203 u79 79) u112 112)⟩,⟨⟨(R Z1143 u88 88),(R (R Z6847 u28 28) u64 64),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2076,(R Z7811 u64 64),Z2076,Z2076⟩,Z2946,Z5414⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R (R Z5788 u62 62) u96 96) u126 126),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1494,Z7200,Z1494,Z1494⟩,(R u109 Z2360 109),Z3489⟩,⟨⟨(R u76 Z599 76),Z6182,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u43 Z1792 43),Z7474,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2616 113),Z3800⟩,⟨⟨Z989,(R Z6600 u64 64),Z989,Z989⟩,⟨Z1981,(R Z7691 u28 28),Z1981,Z1981⟩,Z2819,(R Z5277 u79 79)⟩,⟨⟨(R (R u87 Z1197 87) u88 88),(R Z6873 u64 64),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2177,(R Z7850 u64 64),Z2177,Z2177⟩,(R u107 Z3041 107),Z5654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5671 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u8 Z1220 8),(R Z6891 u28 28),(R u8 Z1220 8),(R u8 Z1220 8)⟩,Z2203,(R Z3073 u64 64)⟩,⟨⟨(R u1 Z201 1),(R (R (R Z5809 u62 62) u112 112) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1507,(R Z7232 u88 88),Z1507,Z1507⟩,(R u45 (R u43 Z2394 43) 45),Z3500⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z6296,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u107 Z1828 107),(R Z7488 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2646,Z3817⟩,⟨⟨Z996,(R Z6672 u64 64),Z996,Z996⟩,⟨Z1986,Z7699,Z1986,Z1986⟩,Z2827,(R Z5288 u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5707 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1312 26),(R (R Z6981 u64 64) u88 88),(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u107 Z2232 107),Z3226⟩,⟨⟨(R Z296 u72 72),(R (R (R Z5845 u62 62) u112 112) u126 126),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1575,Z7259,Z1575,Z1575⟩,(R u113 Z2510 113),Z3575⟩,⟨⟨(R u78 Z703 78),Z6368,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1869,(R Z7566 u64 64),Z1869,Z1869⟩,(R Z2678 u124 124),Z3868⟩,⟨⟨(R Z1036 u88 88),(R Z6763 u64 64),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2029,(R (R Z7758 u28 28) u64 64),Z2029,Z2029⟩,Z2856,(R Z5358 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5741 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1387,(R Z7026 u64 64),Z1387,Z1387⟩,(R u107 (R u76 Z2272 76) 107),Z3263⟩,⟨⟨(R u8 Z369 8),(R (R (R Z5869 u62 62) u124 124) u126 126),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z7417,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R u49 Z2529 49),Z3652⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6456 u28 28) u88 88),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1887,(R (R Z7646 u28 28) u88 88),Z1887,Z1887⟩,(R u113 Z2726 113),(R (R Z4686 u62 62) u126 126)⟩,⟨⟨Z1126,(R (R Z6819 u28 28) u88 88),Z1126,Z1126⟩,⟨(R u8 Z2058 8),Z7787,(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R Z2891 u88 88),(R Z5394 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5772 u62 62) u96 96) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1412,(R Z7144 u64 64),Z1412,Z1412⟩,(R u109 Z2321 109),Z3375⟩,⟨⟨(R u78 Z503 78),(R Z6026 u64 64),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1772,(R Z7447 u28 28),Z1772,Z1772⟩,(R u49 Z2576 49),Z3762⟩,⟨⟨(R Z957 u23 23),Z6578,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1962,(R Z7676 u88 88),Z1962,Z1962⟩,(R Z2786 u126 126),(R Z5247 u79 79)⟩,⟨⟨(R u87 Z1186 87),Z6852,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z7822 u64 64),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R (R Z5471 u22 22) u62 62) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5682 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1255 26),(R Z6900 u64 64),(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u43 Z2213 43),(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R Z5816 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1514,Z7239,Z1514,Z1514⟩,(R Z2457 u16 16),Z3519⟩,⟨⟨(R u76 Z615 76),(R Z6310 u28 28),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1849,(R Z7503 u88 88),Z1849,Z1849⟩,Z2650,Z3825⟩,⟨⟨Z1005,(R Z6719 u88 88),Z1005,Z1005⟩,⟨Z1991,Z7721,Z1991,Z1991⟩,(R u87 Z2832 87),(R Z5299 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5713 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1316 26),(R Z6992 u28 28),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u107 Z2237 107),(R Z3236 u64 64)⟩,⟨⟨(R u8 Z309 8),(R (R Z5852 u62 62) u126 126),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1582,(R Z7271 u64 64),Z1582,Z1582⟩,(R u113 Z2515 113),Z3599⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z6406,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1875,(R Z7587 u64 64),Z1875,Z1875⟩,(R u49 Z2682 49),Z3882⟩,⟨⟨(R Z1041 u88 88),Z6784,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2043,(R (R Z7767 u28 28) u64 64),Z2043,Z2043⟩,Z2867,(R (R Z5371 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5746 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1391,(R Z7036 u64 64),Z1391,Z1391⟩,(R u45 Z2301 45),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z5972,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7425 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2549 113),Z3680⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6476 u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1892 45),(R Z7655 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2757 u22 22),(R (R (R Z4724 u62 62) u124 124) u126 126)⟩,⟨⟨Z1130,(R Z6827 u88 88),Z1130,Z1130⟩,⟨(R u8 Z2062 8),Z7792,(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u113 Z2921 113),Z5402⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R Z5779 u96 96) u112 112),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1467,(R Z7172 u64 64),Z1467,Z1467⟩,(R u109 Z2325 109),Z3399⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z6058,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1778,Z7453,Z1778,Z1778⟩,(R u49 Z2591 49),Z3767⟩,⟨⟨(R u87 Z967 87),Z6586,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1967,(R (R Z7681 u64 64) u88 88),Z1967,Z1967⟩,(R Z2810 u23 23),(R (R Z5258 u79 79) u96 96)⟩,⟨⟨(R u87 Z1190 87),(R Z6862 u64 64),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7837,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2999,(R (R (R Z5497 u22 22) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5693 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1292,Z6940,Z1292,Z1292⟩,(R u43 Z2223 43),(R u45 Z3121 45)⟩,⟨⟨Z244,(R (R Z5826 u62 62) u126 126),Z244,Z244⟩,⟨Z1518,(R Z7247 u64 64),Z1518,Z1518⟩,(R u49 Z2490 49),Z3546⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z6326,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1856,(R Z7526 u28 28),Z1856,Z1856⟩,Z2664,Z3831⟩,⟨⟨Z1019,Z6729,Z1019,Z1019⟩,⟨Z1995,(R Z7735 u28 28),Z1995,Z1995⟩,Z2841,(R (R (R (R Z5305 u62 62) u79 79) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5723 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1326 26),Z7003,(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R u107 Z2241 107),Z3244⟩,⟨⟨(R u8 Z354 8),(R (R Z5858 u62 62) u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1591,(R Z7289 u64 64),Z1591,Z1591⟩,(R u113 Z2521 113),Z3618⟩,⟨⟨(R u78 Z722 78),Z6418,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1879,Z7601,Z1879,Z1879⟩,(R u49 Z2700 49),(R (R (R Z4246 u62 62) u79 79) u126 126)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z6794 u88 88),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2048,Z7777,Z2048,Z2048⟩,Z2872,(R Z5378 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5756 u96 96) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1395,(R (R Z7108 u28 28) u88 88),Z1395,Z1395⟩,(R u45 Z2312 45),Z3320⟩,⟨⟨(R u65 Z446 65),(R Z5984 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1731,(R (R Z7433 u64 64) u88 88),Z1731,Z1731⟩,(R u113 Z2553 113),Z3716⟩,⟨⟨Z922,Z6506,Z922,Z922⟩,⟨(R u109 Z1925 109),(R Z7662 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2770,(R Z5197 u79 79)⟩,⟨⟨Z1140,(R Z6839 u28 28),Z1140,Z1140⟩,⟨(R u8 Z2067 8),(R Z7807 u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u113 Z2934 113),(R (R (R Z5410 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R (R Z5784 u62 62) u96 96) u126 126),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1489,Z7193,Z1489,Z1489⟩,(R u45 Z2330 45),Z3464⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z6118,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1782,Z7459,Z1782,Z1782⟩,(R u113 Z2605 113),Z3794⟩,⟨⟨(R u87 Z980 87),(R Z6597 u64 64),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1975,(R (R Z7687 u64 64) u88 88),Z1975,Z1975⟩,Z2816,(R (R (R Z5272 u79 79) u96 96) u112 112)⟩,⟨⟨(R u87 Z1194 87),Z6870,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2155,Z7843,Z2155,Z2155⟩,(R u43 Z3015 43),(R (R (R (R Z5506 u22 22) u62 62) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5700 u62 62) u112 112) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1302 u90 90),(R (R Z6972 u28 28) u88 88),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u107 Z2227 107),(R u109 Z3150 109)⟩,⟨⟨(R u78 Z281 78),(R (R (R Z5835 u62 62) u124 124) u126 126),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u78 Z1553 78),(R Z7253 u28 28),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u113 Z2506 113),Z3555⟩,⟨⟨(R u109 Z664 109),(R Z6348 u64 64),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1863,Z7534,Z1863,Z1863⟩,Z2673,Z3860⟩,⟨⟨Z1029,Z6740,Z1029,Z1029⟩,⟨Z2023,(R (R Z7747 u28 28) u64 64),Z2023,Z2023⟩,Z2847,(R (R (R Z5312 u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5736 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1371,Z7010,Z1371,Z1371⟩,(R u43 Z2247 43),Z3258⟩,⟨⟨(R u8 Z360 8),(R Z5865 u112 112),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u87 Z1616 87),(R Z7401 u28 28),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u49 Z2525 49),Z3633⟩,⟨⟨(R Z749 u16 16),Z6434,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1883,(R Z7637 u88 88),Z1883,Z1883⟩,(R u113 Z2714 113),(R (R Z4546 u62 62) u126 126)⟩,⟨⟨(R u87 Z1072 87),(R Z6805 u64 64),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u8 Z2053 8),Z7782,(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2880,(R Z5385 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5764 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1408,(R Z7131 u28 28),Z1408,Z1408⟩,(R u109 Z2316 109),Z3328⟩,⟨⟨(R u76 Z489 76),Z6006,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1756,Z7438,Z1756,Z1756⟩,(R u113 Z2557 113),Z3758⟩,⟨⟨Z932,(R Z6562 u28 28),Z932,Z932⟩,⟨Z1943,(R (R Z7672 u64 64) u88 88),Z1943,Z1943⟩,Z2779,(R Z5204 u79 79)⟩,⟨⟨(R Z1144 u88 88),Z6848,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2078,Z7812,Z2078,Z2078⟩,Z2949,(R (R (R Z5415 u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5792,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1497,(R Z7201 u64 64),Z1497,Z1497⟩,(R u109 (R u78 Z2362 78) 109),Z3491⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z6198,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u107 Z1815 107),Z7476,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2617 113),Z3810⟩,⟨⟨Z990,(R Z6628 u64 64),Z990,Z990⟩,⟨Z1982,(R Z7693 u28 28),Z1982,Z1982⟩,(R u87 Z2820 87),(R (R Z5280 u79 79) u112 112)⟩,⟨⟨(R (R u87 Z1198 87) u88 88),(R Z6877 u64 64),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2178,(R Z7851 u64 64),Z2178,Z2178⟩,(R u107 Z3042 107),(R (R Z5661 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5674,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u8 Z1221 8),Z6892,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2204,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u1 Z206 1),(R Z5810 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1509,(R Z7236 u88 88),Z1509,Z1509⟩,(R u45 (R u43 Z2395 43) 45),Z3501⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z6298,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u107 Z1830 107),Z7490,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2647,Z3818⟩,⟨⟨Z999,Z6694,Z999,Z999⟩,⟨Z1988,Z7703,Z1988,Z1988⟩,(R u87 Z2828 87),(R (R (R Z5290 u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5710 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1313 26),(R Z6982 u28 28),(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u107 Z2233 107),Z3229⟩,⟨⟨Z300,(R Z5846 u112 112),Z300,Z300⟩,⟨Z1576,Z7261,Z1576,Z1576⟩,(R u113 Z2511 113),Z3578⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z6378,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1870,(R Z7569 u88 88),Z1870,Z1870⟩,(R Z2679 u124 124),Z3875⟩,⟨⟨(R Z1037 u88 88),Z6779,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2032,(R (R Z7762 u28 28) u64 64),Z2032,Z2032⟩,Z2859,(R (R Z5361 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5743 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1388,(R Z7030 u64 64),Z1388,Z1388⟩,(R u107 (R u76 Z2277 76) 107),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩,⟨⟨(R u8 Z372 8),(R (R Z5871 u62 62) u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7422 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u49 Z2530 49),Z3654⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6458 u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1888,(R (R Z7647 u28 28) u88 88),Z1888,Z1888⟩,Z2731,(R (R (R Z4702 u62 62) u112 112) u126 126)⟩,⟨⟨Z1127,(R Z6820 u88 88),Z1127,Z1127⟩,⟨(R u8 Z2059 8),Z7788,(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z2892 u88 88),(R Z5398 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5775 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u76 Z1447 76),Z7146,(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u109 Z2322 109),Z3378⟩,⟨⟨(R u43 Z525 43),(R Z6028 u64 64),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1773,(R Z7448 u28 28),Z1773,Z1773⟩,(R u49 Z2579 49),Z3763⟩,⟨⟨(R Z958 u23 23),Z6580,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1964,(R (R Z7677 u64 64) u88 88),Z1964,Z1964⟩,Z2787,(R (R Z5248 u79 79) u96 96)⟩,⟨⟨(R u87 Z1187 87),Z6853,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R Z2100 u72 72) u112 112),Z7833,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,(R (R Z2996 u90 90) u124 124),(R Z5473 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5685 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1258 26),(R Z6907 u28 28),(R u26 Z1258 26),(R u26 Z1258 26)⟩,(R u43 Z2214 43),Z3105⟩,⟨⟨(R u65 Z227 65),(R Z5818 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1515,Z7240,Z1515,Z1515⟩,(R (R Z2458 u16 16) u64 64),Z3521⟩,⟨⟨Z618,(R Z6312 u28 28),Z618,Z618⟩,⟨Z1850,(R Z7507 u88 88),Z1850,Z1850⟩,Z2651,Z3826⟩,⟨⟨Z1008,Z6722,Z1008,Z1008⟩,⟨Z1992,(R Z7722 u64 64),Z1992,Z1992⟩,(R u87 Z2833 87),(R (R (R Z5301 u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5715 u62 62) u96 96) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1317 26),(R Z6995 u28 28),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u107 Z2238 107),Z3238⟩,⟨⟨(R u87 Z342 87),(R (R (R Z5855 u62 62) u112 112) u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1584,Z7281,Z1584,Z1584⟩,(R u113 Z2517 113),Z3613⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z6410 u28 28),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1876,(R Z7595 u28 28),Z1876,Z1876⟩,(R u49 Z2688 49),Z3883⟩,⟨⟨Z1042,Z6787,Z1042,Z1042⟩,⟨Z2044,(R (R Z7768 u28 28) u64 64),Z2044,Z2044⟩,Z2868,Z5372⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5750 u62 62) u124 124) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1392,Z7073,Z1392,Z1392⟩,(R u45 Z2309 45),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126)⟩,⟨⟨(R u1 Z414 1),Z5976,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7428 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2550 113),Z3683⟩,⟨⟨Z883,(R (R Z6490 u64 64) u88 88),Z883,Z883⟩,⟨(R u45 Z1899 45),(R Z7656 u88 88),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R (R Z2760 u22 22) u62 62),(R (R Z4730 u62 62) u126 126)⟩,⟨⟨Z1131,(R (R Z6828 u64 64) u88 88),Z1131,Z1131⟩,⟨(R u8 Z2064 8),(R Z7793 u64 64),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u113 Z2924 113),Z5404⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R (R Z5780 u96 96) u112 112) u124 124),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1468,(R Z7190 u88 88),Z1468,Z1468⟩,(R u109 Z2326 109),Z3445⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z6094,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1779,Z7455,Z1779,Z1779⟩,(R u113 Z2602 113),Z3769⟩,⟨⟨(R u87 Z968 87),Z6588,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1969,(R Z7682 u88 88),Z1969,Z1969⟩,(R Z2811 u23 23),(R (R Z5263 u79 79) u112 112)⟩,⟨⟨(R u87 Z1191 87),Z6863,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7839 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3005 43),(R (R (R (R Z5501 u22 22) u62 62) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5696 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1293,Z6950,Z1293,Z1293⟩,(R u43 Z2224 43),(R u109 Z3143 109)⟩,⟨⟨Z247,(R Z5828 u112 112),Z247,Z247⟩,⟨Z1519,(R Z7248 u28 28),Z1519,Z1519⟩,(R u49 Z2495 49),Z3547⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z6328,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1858,(R (R Z7530 u28 28) u64 64),Z1858,Z1858⟩,Z2666,Z3854⟩,⟨⟨Z1023,(R Z6730 u64 64),Z1023,Z1023⟩,⟨Z1996,(R Z7737 u28 28),Z1996,Z1996⟩,Z2843,(R (R Z5306 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5727 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1327 26),Z7005,(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u43 Z2243 43),Z3250⟩,⟨⟨(R u8 Z356 8),(R (R (R Z5860 u62 62) u124 124) u126 126),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u87 Z1609 87),(R Z7291 u64 64),(R u87 Z1609 87),(R u87 Z1609 87)⟩,Z2522,Z3619⟩,⟨⟨(R Z746 u16 16),Z6422,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1880,Z7602,Z1880,Z1880⟩,(R u113 Z2708 113),(R (R (R Z4248 u62 62) u79 79) u126 126)⟩,⟨⟨(R Z1067 u22 22),Z6797,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2049,Z7778,Z2049,Z2049⟩,Z2874,(R (R (R Z5380 u62 62) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5757 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1397,(R Z7109 u88 88),Z1397,Z1397⟩,(R u109 Z2313 109),Z3321⟩,⟨⟨Z455,(R Z5992 u28 28),Z455,Z455⟩,⟨Z1742,(R Z7434 u28 28),Z1742,Z1742⟩,(R u113 Z2554 113),Z3719⟩,⟨⟨Z925,Z6518,Z925,Z925⟩,⟨(R u109 Z1930 109),(R Z7663 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2772,(R (R Z5198 u79 79) u96 96)⟩,⟨⟨Z1141,(R Z6842 u28 28),Z1141,Z1141⟩,⟨(R u8 Z2068 8),Z7808,(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u113 Z2937 113),(R Z5411 u112 112)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5785 u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1490,Z7194,Z1490,Z1490⟩,(R u45 Z2331 45),Z3465⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z6136,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1784,(R Z7460 u64 64),Z1784,Z1784⟩,(R u113 Z2613 113),Z3795⟩,⟨⟨(R u87 Z981 87),(R Z6598 u64 64),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1976,(R Z7688 u28 28),Z1976,Z1976⟩,(R u87 Z2817 87),(R (R (R (R Z5275 u62 62) u79 79) u96 96) u126 126)⟩,⟨⟨(R (R u87 Z1195 87) u88 88),Z6871,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2175,(R Z7845 u64 64),Z2175,Z2175⟩,(R u43 Z3018 43),(R (R (R Z5508 u22 22) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5701 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1304 u90 90),(R Z6973 u88 88),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u107 Z2228 107),(R u109 Z3151 109)⟩,⟨⟨(R u78 Z282 78),(R (R Z5837 u62 62) u126 126),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z7255 u28 28),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,(R u113 Z2507 113),Z3557⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z6350,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1864,Z7535,Z1864,Z1864⟩,(R Z2675 u124 124),Z3861⟩,⟨⟨Z1030,Z6742,Z1030,Z1030⟩,⟨Z2025,(R Z7752 u28 28),Z2025,Z2025⟩,Z2850,(R Z5319 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5737,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1377,(R Z7015 u64 64),Z1377,Z1377⟩,(R u43 Z2248 43),Z3260⟩,⟨⟨(R u8 Z363 8),(R (R (R (R Z5866 u62 62) u112 112) u124 124) u126 126),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R Z1621 u79 79) u96 96),Z7402,(R (R Z1621 u79 79) u96 96),(R (R Z1621 u79 79) u96 96)⟩,(R u49 Z2526 49),Z3635⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6438,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1884,(R Z7641 u88 88),Z1884,Z1884⟩,(R u113 Z2718 113),(R (R Z4548 u62 62) u126 126)⟩,⟨⟨Z1077,Z6809,Z1077,Z1077⟩,⟨Z2054,Z7783,Z2054,Z2054⟩,Z2883,Z5391⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5766 u62 62) u96 96) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1409,Z7139,Z1409,Z1409⟩,(R u109 Z2317 109),Z3351⟩,⟨⟨(R u78 Z492 78),Z6008,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1768,Z7442,Z1768,Z1768⟩,(R u113 Z2558 113),Z3759⟩,⟨⟨(R Z933 u90 90),(R (R Z6566 u28 28) u64 64),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1950,(R Z7673 u88 88),Z1950,Z1950⟩,(R Z2781 u126 126),(R (R (R Z5206 u62 62) u79 79) u126 126)⟩,⟨⟨(R Z1145 u88 88),Z6849,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2081,(R Z7814 u64 64),Z2081,Z2081⟩,(R u26 Z2962 26),(R (R Z5417 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5800 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1498,(R Z7217 u28 28),Z1498,Z1498⟩,(R u109 (R u78 Z2364 78) 109),Z3495⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z6206,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u107 Z1818 107),Z7477,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2626,Z3811⟩,⟨⟨Z992,Z6630,Z992,Z992⟩,⟨Z1983,(R Z7695 u28 28),Z1983,Z1983⟩,Z2821,(R Z5281 u79 79)⟩,⟨⟨(R (R u87 Z1199 87) u88 88),(R Z6880 u64 64),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2195,(R Z7852 u64 64),Z2195,Z2195⟩,(R u107 Z3044 107),Z5662⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20665 ok20665)
