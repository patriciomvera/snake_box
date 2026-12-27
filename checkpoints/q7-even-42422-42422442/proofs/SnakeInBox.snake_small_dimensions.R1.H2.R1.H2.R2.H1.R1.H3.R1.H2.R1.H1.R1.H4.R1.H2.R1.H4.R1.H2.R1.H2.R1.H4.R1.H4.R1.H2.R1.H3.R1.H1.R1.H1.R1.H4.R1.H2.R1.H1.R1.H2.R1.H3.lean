import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s33225 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 15101075617) (lf 927820693310242832) (lf 15101075617) (lf 15101075617)) (node (lf 140200686117051) (lf 7379517383576880857140) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321741) (lf 12751364158) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261111943) (lf 3260741) (lf 110512261111943) (lf 110512261111943)) (node (lf 15637749925) (lf 819747494782369820) (lf 15637749925) (lf 15637749925)) (node (lf 57729796874309) (lf 9298167919530025418806) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 1071944681640542220) (lf 7852564549) (lf 7852564549))) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 7822176178857304195102) (lf 1450033) (lf 1450033)) (node (lf 61028331806795) (lf 138552693194836) (lf 61028331806795) (lf 61028331806795)) (node (lf 1135037413930598572) (lf 12751994942) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3691175955) (lf 1135014320561684532) (lf 3691175955) (lf 3691175955)) (node (lf 11437512784544503480342) (lf 7084369471799921393704) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 974937) (lf 14161182740) (lf 974937) (lf 974937)) (node (lf 206715971502168) (lf 8781505959779352690736) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 1597587) (lf 3391773) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 92368640737296) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028272) (lf 7822284277342989189172) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 950373883738456132) (lf 1826911) (lf 1826911))) (node (node (lf 13624254603) (lf 3424597) (lf 13624254603) (lf 13624254603)) (node (lf 1053944578863022218) (lf 954862082686615580) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262142083443769540) (lf 8265096210403906191418) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 8707745985290935238668) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697059469) (lf 1008885487810928656) (lf 114908697059469) (lf 114908697059469)) (node (lf 105564995944616) (lf 98966650126366) (lf 105564995944616) (lf 105564995944616)) (node (lf 8191291231262545068174) (lf 950363984107126792) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 6494001601647080685604) (lf 1990771) (lf 1990771))) (node (node (lf 10805747849) (lf 1144021519950659638) (lf 10805747849) (lf 10805747849)) (node (lf 1499305) (lf 9371783751342576058408) (lf 1499305) (lf 1499305)) (node (lf 1728663) (lf 116011228725310) (lf 1728663) (lf 1728663)) (node (lf 16846315707) (lf 129757942218856) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 13221568645) (lf 13221568645)) (node (lf 100616656707719) (lf 8264961079325340647440) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 139650057355316) (lf 1663171) (lf 1663171)) (node (lf 15101272273) (lf 10738532360) (lf 15101272273) (lf 15101272273))) (node (node (lf 81000834017453136398098436) (lf 3490145) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130303739125925) (lf 927843783054671900) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162635) (lf 116561118134336) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108474212521) (lf 114358739402766) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 6493974569610265067656) (lf 123158389325852) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 133603213631667) (lf 9371783745845017919518) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573325) (lf 1004407179904008204) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852433461) (lf 93469628776486) (lf 7852433461) (lf 7852433461))) (node (node (lf 12550660251) (lf 13423370312) (lf 12550660251) (lf 12550660251)) (node (lf 138001528610987) (lf 116559507521576) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 1044957720103157796) (lf 14564368585) (lf 14564368585)) (lf 139104664527069))) (node (node (node (lf 11208351879) (lf 3506487) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 123154966773776) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 7527172402059630149686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 114358336749576) (lf 1990887) (lf 1990887))) (node (node (lf 43432789811215) (lf 3482023) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228259879) (lf 1135019264605519900) (lf 4228259879) (lf 4228259879)) (node (lf 112713566560397) (lf 113263388508236) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 855774099891798052) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190509573) (lf 1008898686447255592) (lf 46731190509573) (lf 46731190509573)) (node (lf 12148170901) (lf 123155906297886) (lf 12148170901) (lf 12148170901)) (node (lf 1728707) (lf 1004399483456716814) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 7010555475006696325162) (lf 2023543) (lf 2023543))) (node (node (lf 88521357615247) (lf 1135030264486920288) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956087) (lf 8264979109117012951084) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810643) (lf 1004410480452206634) (lf 1810643) (lf 1810643)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 1143993478645252112) (lf 319523) (lf 319523)) (node (lf 140200551866551) (lf 100067638165556) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369941) (lf 14161576004) (lf 8389369941) (lf 8389369941))) (node (node (lf 13490004101) (lf 3408201) (lf 13490004101) (lf 13490004101)) (node (lf 15637749897) (lf 927833887449874460) (lf 15637749897) (lf 15637749897)) (node (lf 99135754527527676485877828) (lf 9372080996614564446262) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 6567833600744187363340) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175854089) (lf 3383707) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288670225) (lf 9371702681051725103134) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929465358) (lf 139653010145376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413527748780) (lf 15839002732) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1237139) (lf 900819985864507427) (lf 1237139) (lf 1237139)) (node (lf 12819292327) (lf 7822239234749645635624) (lf 12819292327) (lf 12819292327)) (node (lf 679959) (lf 1044951121959649300) (lf 679959) (lf 679959)) (node (lf 8389615675) (lf 130853829984306) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 8264916043329066860560) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581247) (lf 7527172400960118521908) (lf 1581247) (lf 1581247)) (node (lf 778271) (lf 1062977070374420584) (lf 778271) (lf 778271))) (node (node (lf 11476885643) (lf 3408215) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416811) (lf 864791188308672540) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 9298167921729048674362) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 10738581518) (lf 16577847527) (lf 16577847527))) (node (node (lf 114909770817679) (lf 1135014318145765392) (lf 114909770817679) (lf 114909770817679)) (node (lf 864788446778294416) (lf 7527091324072197799966) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1712209) (lf 1004380791624548364) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 9002758795676143108132) (lf 16443662515) (lf 16443662515))) (node (node (lf 1319049) (lf 13087752250) (lf 1319049) (lf 1319049)) (node (lf 1581225) (lf 9371810772940340330536) (lf 1581225) (lf 1581225)) (node (lf 2023623) (lf 127558315409512) (lf 2023623) (lf 2023623)) (node (lf 68727732084845) (lf 7674728344649111994430) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 11074183301) (lf 3244337) (lf 11074183301) (lf 11074183301)) (node (lf 1035920284480454790) (lf 8264979093723850162192) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 8264979114614571089974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 6493992579054663139336) (lf 876645) (lf 876645))) (node (node (lf 95117487743109) (lf 3260771) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 1135009369000722460) (lf 130304007577741) (lf 130304007577741)) (node (lf 59929625501773) (lf 9298167925027583557696) (lf 59929625501773) (lf 59929625501773)) (node (lf 128108541313192) (lf 10738630676) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7674638256168252833928) (lf 139651063988252) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8929043885775664726162) (lf 9298023791147809767454) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085573265) (lf 1062965519932293132) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104664576181) (lf 8560081975002093977638) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1279038238836817932) (lf 1008918479804039244) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1126004372998078634) (lf 9298167911833444024360) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777865) (lf 1004396186532397094) (lf 1777865) (lf 1777865)) (lf 14093884496544902398014))) (node (node (node (lf 7305658333200028598407) (lf 3440955) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 756691601501437980) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 9371846809433940754486) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 7674701293364533772296) (lf 1925315) (lf 1925315))) (node (node (lf 113809185431691) (lf 3375481) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449600049) (lf 14227767324) (lf 7449600049) (lf 7449600049)) (node (lf 130306960662733) (lf 9298167931624653324364) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 855775199403425830) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645083369476) (lf 11274838056) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702322573461) (lf 139648580960286) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 950367283044712462) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 129753781469226) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191075032088930599054) (lf 16912769148) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341815) (lf 7822320301741961707564) (lf 4228341815) (lf 4228341815)) (node (lf 1827019) (lf 1099000916034355242) (lf 1827019) (lf 1827019)) (lf 16980385985)))) (node (node (node (node (lf 1138823) (lf 3440913) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 8264852992934283558928) (lf 1368227) (lf 1368227)) (node (lf 1144019871287689398) (lf 7600896326860307644468) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 8389369885) (lf 15839420524) (lf 8389369885) (lf 8389369885))) (node (node (lf 13490266249) (lf 3391821) (lf 13490266249) (lf 13490266249)) (node (lf 3959775243) (lf 1134999473395925020) (lf 3959775243) (lf 3959775243)) (node (lf 114912455614661) (lf 9371810782835944980538) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 8707655913298387664908) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361882121) (lf 3506559) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416605713) (lf 6715425577628246376478) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405666967751) (lf 1004379691844468744) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485263) (lf 936853186835775550) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671546515) (lf 954870335600754742) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841255) (lf 9371765736944066543656) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038938879508502) (lf 122606553661476) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8255266875) (lf 129755123646526) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 7084360451406527102992) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953460897) (lf 9298077846437966217268) (lf 12953460897) (lf 12953460897)) (node (lf 1826975) (lf 720652915320127496) (lf 1826975) (lf 1826975))) (node (node (lf 15944059559941) (lf 3359067) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941055082509) (lf 954863182198259740) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181279307) (lf 8265042170506912530496) (lf 7181279307) (lf 7181279307)) (node (lf 15503777959) (lf 90169483231246) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697043081) (lf 107214463729692) (lf 114908697043081) (lf 114908697043081)) (node (lf 63225878470707) (lf 100066161770526) (lf 63225878470707) (lf 63225878470707)) (node (lf 53331750412361) (lf 122606285062156) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 97867541135396) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 1008911880586788928) (lf 1269787) (lf 1269787)) (node (lf 11584834533905444192282) (lf 8265060171711282511912) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1777753) (lf 1004396186398179364) (lf 1777753) (lf 1777753)) (node (lf 1711436586065690716) (lf 9003056047545201262654) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1105927) (lf 3309875) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 7527136352371890192400) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840344261) (lf 7379562420672666271798) (lf 125907840344261) (lf 125907840344261)) (node (lf 942147) (lf 91268592222216) (lf 942147) (lf 942147))) (node (node (lf 774698310208405636) (lf 3309929) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 954868679756480540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 112163608428616) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 93468420816916) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403094675) (lf 10603749406) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 8265060166213724373022) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085524113) (lf 950340894765252622) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664330421) (lf 104464745218086) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164980977407000588) (lf 13826023502) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227823600260169882) (lf 98967589650476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 680011) (lf 14966636582) (lf 680011) (lf 680011)) (lf 17114816759))) (node (node (node (lf 9740061023700435124228) (lf 3375425) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104984289447) (lf 900806791724777500) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893181639) (lf 9298077847537477845046) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 78074720927756) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113810124955787) (lf 3473785) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449436199) (lf 16912449564) (lf 7449436199) (lf 7449436199)) (node (lf 130306960629901) (lf 116562057658446) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788191944845590572) (lf 11409817642) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14295408787) (lf 878301994975412276) (lf 14295408787) (lf 14295408787)) (node (lf 134702322458773) (lf 7084360464600666636328) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1071972719321268238) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 104465416306736) (lf 16577781943) (lf 16577781943))) (node (node (lf 8191210140077751713934) (lf 17047249022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341883) (lf 9371873825534146887724) (lf 8523341883) (lf 8523341883)) (node (lf 2056403) (lf 950367285326413872) (lf 2056403) (lf 2056403)) (lf 17047486656)))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 6715371526736136437776) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 9297996781644673400884) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 16376291444) (lf 14832804045) (lf 14832804045))) (node (node (lf 5033517067) (lf 3457359) (lf 5033517067) (lf 5033517067)) (node (lf 837764100167843978) (lf 819754091852234780) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107132035269) (lf 8265060181606887161914) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 127552744914956) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389090457605750792) (lf 107212047613968) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318390276241) (lf 7527082316872943042590) (lf 97318390276241) (lf 97318390276241)) (node (lf 113813078204559) (lf 1004392885984198664) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407344877774) (lf 1044949473497514064) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10805764245) (lf 12215148598) (lf 10805764245) (lf 10805764245)) (node (lf 12953510069) (lf 7822257249148155150376) (lf 12953510069) (lf 12953510069)) (node (lf 2023641) (lf 122607358967856) (lf 2023641) (lf 2023641)) (node (lf 16980598971) (lf 127556503011396) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 4630814725) (lf 4630814725)) (node (lf 3691323431) (lf 8264952072126085890064) (lf 3691323431) (lf 3691323431)) (node (lf 1597507) (lf 123157382692916) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 6493893499862860808200) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42334217805837) (lf 3375457) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 1144014369366392860) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 7822347334334842257472) (lf 13893197963) (lf 13893197963)) (node (lf 7047274537) (lf 7010555459613533536270) (lf 7047274537) (lf 7047274537))) (node (node (lf 97317584773257) (lf 107215269134364) (lf 97317584773257) (lf 97317584773257)) (node (lf 102816619602099) (lf 7822257243650597011486) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535388905489) (lf 1004399483322499084) (lf 44535388905489) (lf 44535388905489)) (node (lf 8389566549) (lf 129753378816036) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080595979) (lf 12885450816) (lf 2080595979) (lf 2080595979)) (node (lf 94905178124557991190806554) (lf 113260972589096) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288969) (lf 950363985986175012) (lf 6510288969) (lf 6510288969)) (lf 16980599021))) (node (node (node (lf 9597689991) (lf 3522869) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128487) (lf 8265060158517142978576) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377247941) (lf 8265006136212335362102) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 96766150443016) (lf 1990885) (lf 1990885))) (node (node (lf 918828891447050372) (lf 3244397) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288686631) (lf 13422362652) (lf 3288686631) (lf 3288686631)) (node (lf 100344827939109294114897932) (lf 9371900862525073948744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 129752305074196) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 864783498371137576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 9298086841542593069086) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229322158224) (lf 950350790370050062) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1135041812513849524) (lf 134151559610406) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10551960982613777399830) (lf 1144030866671910996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244511) (lf 8264961094718503436332) (lf 35738356244511) (lf 35738356244511)) (node (lf 614427) (lf 1004399485335765034) (lf 614427) (lf 614427)) (lf 17114783935))) (node (node (node (lf 92918464454791) (lf 3506497) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879653541) (lf 1008893184392282140) (lf 11879653541) (lf 11879653541)) (node (lf 13893165191) (lf 116560447045686) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 792721504743063564) (lf 7047258149) (lf 7047258149))) (node (node (lf 927820697673220230) (lf 3219847) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228177935) (lf 6862945487022662680606) (lf 4228177935) (lf 4228177935)) (node (lf 8707854109071898132620) (lf 139651802185806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 1044931881311469616) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136283269) (lf 1008905283517022260) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437260579116744491030) (lf 98967321215016) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9002984002601856041108) (lf 950349691261059092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716105818216) (lf 129754184122416) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 106113677910161) (lf 810727101253779472) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823216672799) (lf 138550008840236) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056347) (lf 1062965522348212272) (lf 2056347) (lf 2056347)) (lf 3260675))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 90119) (lf 90119)) (node (lf 123708011454609) (lf 1008885487810871312) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691372703) (lf 7527091336166825705524) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389402717) (lf 14161526846) (lf 8389402717) (lf 8389402717))) (node (node (lf 9731907717) (lf 3293509) (lf 9731907717) (lf 9731907717)) (node (lf 128104447385737) (lf 837761893560287260) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 9371954895824997842998) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 1098966279404814348) (lf 7852564517) (lf 7852564517))) (node (node (lf 9346855575561) (lf 3506557) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477613) (lf 8264898036627138740254) (lf 4362477613) (lf 4362477613)) (node (lf 61028331806735) (lf 139652204838996) (lf 61028331806735) (lf 61028331806735)) (node (lf 1067481769849749676) (lf 13154648132) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2080563207) (lf 1144021519816441908) (lf 2080563207) (lf 2080563207)) (node (lf 12819292339) (lf 7379517376979811090472) (lf 12819292339) (lf 12819292339)) (node (lf 729111) (lf 14966489108) (lf 729111) (lf 729111)) (node (lf 2056315) (lf 9003056039848619868208) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 9371702673355143708688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028272) (lf 8265006135112823734324) (lf 175926223028272) (lf 175926223028272)) (node (lf 794719) (lf 1062965523690389572) (lf 794719) (lf 794719))) (node (node (lf 10403045515) (lf 3490133) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 1008905279020367900) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 116560715481146) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 747685508603494414) (lf 16577798375) (lf 16577798375))) (node (node (lf 88520417992841) (lf 1008885487811190800) (lf 88520417992841) (lf 88520417992841)) (node (lf 97318323159184) (lf 9297969747952281223198) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781650092566125297806) (lf 1004407179635572744) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 91270471270436) (lf 7852679219) (lf 7852679219))) (node (node (lf 1319061) (lf 864793393975787578) (lf 1319061) (lf 1319061)) (node (lf 12953493673) (lf 7379562412976084877352) (lf 12953493673) (lf 12953493673)) (node (lf 1827015) (lf 122608298491966) (lf 1827015) (lf 1827015)) (node (lf 16846250171) (lf 134155988795496) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 10000375941) (lf 10000375941)) (node (lf 127005875314855) (lf 100065222246416) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 9372080995515052818484) (lf 1613893) (lf 1613893)) (node (lf 15101272225) (lf 855771899257929736) (lf 15101272225) (lf 15101272225))) (node (node (lf 95117487743115) (lf 3514795) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125901) (lf 954865381221548060) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710733) (lf 9298113881832055013440) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108541542600) (lf 129751902421006) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7674566190327676371080) (lf 1335324) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 133603213598867) (lf 7600923336363444011038) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858316945) (lf 950367282910494732) (lf 114912858316945) (lf 114912858316945)) (node (lf 68727329169461) (lf 7010528451209908797478) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12550627475) (lf 1135017070347386952) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 9298113868637915480104) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777877) (lf 1062965521542905892) (lf 1777877) (lf 1777877)) (lf 1139548161054703836))) (node (node (node (lf 13355835527) (lf 3522871) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128457) (lf 9298167898639304491024) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412634141899923931268) (lf 7822320307239519846454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 127552476479496) (lf 1892547) (lf 1892547))) (node (node (lf 5301739535) (lf 3277173) (lf 5301739535) (lf 5301739535)) (node (lf 3288653839) (lf 1144026463994478620) (lf 3288653839) (lf 3288653839)) (node (lf 130305886871693) (lf 8265096220299510841420) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 1044925284241702948) (lf 16846250155) (lf 16846250155))) (node (node (lf 46732801187861) (lf 1008913530189774888) (lf 46732801187861) (lf 46732801187861)) (node (lf 16443154611) (lf 9298167906335885885470) (lf 16443154611) (lf 16443154611)) (node (lf 1990867) (lf 9530138638) (lf 1990867) (lf 1990867)) (node (lf 1040503) (lf 104465013653546) (lf 1040503) (lf 1040503))) (node (node (lf 105014166282395) (lf 1144037461594194016) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592287) (lf 102266124582956) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 1044957720505810986) (lf 1810635) (lf 1810635)) (lf 17114833121)))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 6198817656675055681552) (lf 352291) (lf 352291)) (node (lf 140200551866527) (lf 9297978767246163886132) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820701) (lf 14966882372) (lf 6241820701) (lf 6241820701))) (node (node (lf 11342585993) (lf 3424585) (lf 11342585993) (lf 11342585993)) (node (lf 8560081976655523119240) (lf 954855485616750620) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527523827993837576) (lf 8265006138411358617658) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241477) (lf 96766418878476) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898505) (lf 3408255) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477585) (lf 7822194193255813709854) (lf 4362477585) (lf 4362477585)) (node (lf 100949364644900102929432590) (lf 9372081019704308629600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 15973220462) (lf 1957999) (lf 1957999))) (node (node (lf 1302679) (lf 900819985864613942) (lf 1302679) (lf 1302679)) (node (lf 16577454263) (lf 8264961092519480180776) (lf 16577454263) (lf 16577454263)) (node (lf 974919) (lf 1062965520469164052) (lf 974919) (lf 974919)) (node (lf 8523833451) (lf 134152364916786) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 94567664025616) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691323553) (lf 109963242962996) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843423) (lf 1099005866588143720) (lf 1843423) (lf 1843423))) (node (node (lf 13624500363) (lf 3424599) (lf 13624500363) (lf 13624500363)) (node (lf 24741897609229) (lf 900819985864507420) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443753096) (lf 9371954898024021098554) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 855771899660582926) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844559503) (lf 1144021517400522768) (lf 114910844559503) (lf 114910844559503)) (node (lf 1466419) (lf 7600878300367170224158) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 950340894631034892) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880243) (lf 93469494558756) (lf 16577880243) (lf 16577880243))) (node (node (lf 1777825) (lf 900827140743299136) (lf 1777825) (lf 1777825)) (node (lf 105565331554472) (lf 7527172394363048755240) (lf 105565331554472) (lf 105565331554472)) (node (lf 1630359) (lf 130856850292846) (lf 1630359) (lf 1630359)) (node (lf 14020088513050675347548) (lf 8560226103384309628990) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221666949) (lf 3162419) (lf 13221666949) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 102264245534736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 102266795671606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 90169080578056) (lf 942181) (lf 942181))) (node (node (lf 112709673787525) (lf 3309923) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 1144016568389681180) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 9371954901322555981888) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108407095464) (lf 855771900063236116) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1204243) (lf 918841536971112478) (lf 1204243) (lf 1204243)) (node (lf 8929061900174174208146) (lf 9371810767442782191646) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085556937) (lf 1071979316256817164) (lf 123709085556937) (lf 123709085556937)) (node (lf 134706483601589) (lf 8781442903887011250214) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164980977407000588) (lf 13691805772) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126004372998078618) (lf 9371954888128416448552) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761931) (lf 950356289538883622) (lf 761931) (lf 761931)) (lf 14093884496544365527102))) (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 810734797835190300) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302198343) (lf 7822338321638029361206) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 8560226073697495678984) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365063) (lf 3408249) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449485327) (lf 1135023662652096540) (lf 7449485327) (lf 7449485327)) (node (lf 121510062301325) (lf 138552156323916) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792478797) (lf 1044926383753330726) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 83418980840616371454885892) (lf 13087604776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12148056213) (lf 94569274638376) (lf 12148056213) (lf 12148056213)) (node (lf 102762974726248130400632900) (lf 1004410478573158414) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 130853293113386) (lf 16577880247) (lf 16577880247))) (node (node (lf 8191210140627843104918) (lf 16912449603) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576148511) (lf 109962706092076) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056415) (lf 14161412144) (lf 2056415) (lf 2056415)) (lf 17047716064)))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 86871082516496) (lf 1400995) (lf 1400995)) (node (lf 1144019871287689374) (lf 7822257255745224917044) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101305045) (lf 15839518828) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379454313395251101828) (lf 3457357) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 90068884532266470469812234) (lf 1144006672784883740) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035271) (lf 8265042167208377647162) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 97865930522636) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398541) (lf 3539327) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416572945) (lf 6862999530218191224862) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858267791) (lf 950337595827666952) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773452495) (lf 1044939577892864062) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671546503) (lf 1008906383028650038) (lf 10671546503) (lf 10671546503)) (node (lf 105015642742935) (lf 7084387486198430908456) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777875) (lf 122606687879206) (lf 1777875) (lf 1777875)) (node (lf 17114833147) (lf 130854635290686) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 7379508356586416799760) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581233) (lf 113261777895476) (lf 1581233) (lf 1581233)) (node (lf 1843297) (lf 6493884492663606050824) (lf 1843297) (lf 1843297))) (node (node (lf 24740957921293) (lf 3391835) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416805) (lf 1008906378532012060) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893214411) (lf 109964048269376) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266164902) (lf 91268994875406) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97317584773261) (lf 107214597963804) (lf 97317584773261) (lf 97317584773261)) (node (lf 92484965266054652776169490) (lf 9297978755151535980574) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523123217) (lf 1004392886252634124) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679253) (lf 104464611000356) (lf 7852679253) (lf 7852679253))) (node (node (lf 2080612379) (lf 1008913531800387648) (lf 2080612379) (lf 2080612379)) (node (lf 11585104751532957909034) (lf 112161460944936) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510288981) (lf 1004399484933111844) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050675347548) (lf 8560226106682844512324) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1006706695) (lf 3326259) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 7600923328666862616592) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 7527136373262611120182) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 8560036922513145774088) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918813498284261508) (lf 3342697) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062946280693907596) (lf 1008911876090232860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827885064449117683724) (lf 113263120072776) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7181262891) (lf 96766955749396) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013707411) (lf 13087522846) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 112160789856286) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229322191048) (lf 122606285078542) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 134705544077493) (lf 127554489745446) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1279072873654419468) (lf 1008922877850550356) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1564735) (lf 6863008545114027376684) (lf 1564735) (lf 1564735)) (node (lf 1007699) (lf 1004407181648838694) (lf 1007699) (lf 1007699)) (lf 17114816751))) (node (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11342766217) (lf 918821190502694940) (lf 11342766217) (lf 11342766217)) (node (lf 15503794375) (lf 113261912113206) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 7674485122781442850828) (lf 1876069) (lf 1876069))) (node (node (lf 113810124955783) (lf 3506553) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228210703) (lf 17046683676) (lf 4228210703) (lf 4228210703)) (node (lf 8707854109071898132676) (lf 9371900865823608832078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429720636300764741676) (lf 11812470832) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12147925125) (lf 878307492533633076) (lf 12147925125) (lf 12147925125)) (node (lf 1098977826827436180) (lf 7379508369780556333096) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406084) (lf 1071979316391034894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050111280365750) (lf 107763951239216) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10805829777) (lf 1144052856904466556) (lf 10805829777) (lf 10805829777)) (node (lf 69823216705567) (lf 116559775957036) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 950373882396278832) (lf 1728667) (lf 1728667)) (lf 16913268928)))) (node (node (node (node (lf 1335435) (lf 3293461) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 6862945479326081286160) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223028272) (lf 7379562419573154644020) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980353237) (lf 16376389748) (lf 16980353237) (lf 16980353237))) (node (node (lf 9597722763) (lf 3539279) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578930204834) (lf 837768490630152220) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912455598217) (lf 112162668904506) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 129751768203276) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79724190736521) (lf 878301992559493136) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751766673) (lf 7600869293167915466782) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405532717199) (lf 1004393985495842824) (lf 131405532717199) (lf 131405532717199)) (node (lf 139654017663182) (lf 1071971071261786192) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 1237141) (lf 12214362166) (lf 1237141) (lf 1237141)) (node (lf 12282405033) (lf 8264979106917989695528) (lf 12282405033) (lf 12282405033)) (node (lf 1777815) (lf 1310803) (lf 1777815) (lf 1777815)) (node (lf 17114816755) (lf 129755526299716) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 9463472261) (lf 3227941) (lf 9463472261) (lf 9463472261)) (node (lf 30239321546759) (lf 98965710602256) (lf 30239321546759) (lf 30239321546759)) (node (lf 565315) (lf 9298167918430513791028) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 78074452492296) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 864793387331960860) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772246155) (lf 8265069192104676802624) (lf 15772246155) (lf 15772246155)) (node (lf 7047028777) (lf 7674638246268285353998) (lf 7047028777) (lf 7047028777))) (node (node (lf 114909770817673) (lf 112163272884252) (lf 114909770817673) (lf 114909770817673)) (node (lf 133602945179827) (lf 8264979101420431556638) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750395921) (lf 14161117196) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566517) (lf 130852890460196) (lf 8389566517) (lf 8389566517))) (node (node (lf 3959676955) (lf 13087801408) (lf 3959676955) (lf 3959676955)) (node (lf 105015911276715) (lf 9298086847040151207976) (lf 105015911276715) (lf 105015911276715)) (node (lf 794713) (lf 1004407181514620964) (lf 794713) (lf 794713)) (lf 16980549869))) (node (node (node (lf 11208302727) (lf 3359031) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 112159850332176) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 105565330604086) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 8560081958509419560968) (lf 1876163) (lf 1876163))) (node (node (lf 918828891648401540) (lf 3309933) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228259883) (lf 1144024264971190300) (lf 4228259883) (lf 4228259883)) (node (lf 114912724082885) (lf 123158724870216) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 134150351650836) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 900812289282998307) (lf 1220629) (lf 1220629)) (node (lf 1387172460461703188) (lf 8265096195010743402526) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008921229187940496) (lf 1004393985898496014) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1103514964915290292) (lf 8560226090190170095654) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551960982613777399822) (lf 15033172003) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956091) (lf 100067101294636) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007643) (lf 14161362986) (lf 1007643) (lf 1007643)) (lf 17114718399))) (node (node (node (lf 110510650499207) (lf 3522881) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121808009) (lf 10603446300) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503777927) (lf 9298113876334496874550) (lf 15503777927) (lf 15503777927)) (node (lf 7852630117) (lf 10738565132) (lf 7852630117) (lf 7852630117))) (node (node (lf 927828394321764490) (lf 3375485) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7449600039) (lf 7084306415907579953182) (lf 7449600039) (lf 7449600039)) (node (lf 8707854107422429315212) (lf 123159530176596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 1071953479075741744) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087049461892) (lf 1008913530995081268) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503578662) (lf 9297969753449839362088) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002017000365523092) (lf 950350790772703252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716105818200) (lf 130853695766576) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 123705863954577) (lf 819734300642738192) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523341855) (lf 139649520484396) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956932425629850) (lf 1071979318672736304) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3285391))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453079184) (lf 9663905808) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200686117023) (lf 7600878312461798129716) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321693) (lf 14966833214) (lf 6510321693) (lf 6510321693))) (node (node (lf 92918464454789) (lf 3342661) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879653513) (lf 900812289282998300) (lf 11879653513) (lf 11879653513)) (node (lf 57729259970569) (lf 138550679928886) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 90169349013516) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854093) (lf 3539325) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288702993) (lf 92369580261406) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929465414) (lf 9372081013107238862932) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413930401964) (lf 13959954512) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3691241495) (lf 864791194952532022) (lf 3691241495) (lf 3691241495)) (node (lf 12282388647) (lf 7527091329569755938856) (lf 12282388647) (lf 12282388647)) (node (lf 680007) (lf 950363984912433172) (lf 680007) (lf 680007)) (node (lf 8523849851) (lf 104465550524466) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1089541) (lf 3473693) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 6715389541134645952528) (lf 99517413531813) (lf 99517413531813)) (node (lf 21475369008) (lf 105565196386356) (lf 21475369008) (lf 21475369008)) (node (lf 778319) (lf 1062972120760156228) (lf 778319) (lf 778319))) (node (node (lf 11476787339) (lf 3539285) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131685) (lf 12080021532) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 9298113878533520130106) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 765699907113009166) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059465) (lf 1008913528579162128) (lf 114908697059465) (lf 114908697059465)) (node (lf 105564995944592) (lf 6863008537417445982238) (lf 105564995944592) (lf 105564995944592)) (node (lf 8781650092566125265038) (lf 1062972116733624328) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 7674593222366639472676) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220745) (lf 1008908582051905594) (lf 1220745) (lf 1220745)) (node (lf 1581237) (lf 8265006128515753967656) (lf 1581237) (lf 1581237)) (node (lf 2023647) (lf 116011631378500) (lf 2023647) (lf 2023647)) (node (lf 9372081034555501134010) (lf 130857722298476) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 11074117765) (lf 3244331) (lf 11074117765) (lf 11074117765)) (node (lf 819747502366670982) (lf 9297978747454954586128) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 46734412161093) (lf 7084387493895012302902) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101206689) (lf 1044923083607834632) (lf 15101206689) (lf 15101206689))) (node (node (lf 112709673787531) (lf 3539297) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390243469) (lf 1008908577555300380) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 9371900858127027437632) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542568) (lf 130851414065166) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7674638256168252850316) (lf 1597468) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 6863008549520194945170) (lf 7822284265248361283614) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085573321) (lf 1004410478438940684) (lf 123709085573321) (lf 123709085573321)) (node (lf 112434676543674628493180980) (lf 96768163708966) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12550627467) (lf 1144024269602144328) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109995) (lf 9371900844932887904296) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272265) (lf 1071972720797663268) (lf 15101272265) (lf 15101272265)) (lf 2089087))) (node (node (node (lf 11208417415) (lf 3359035) (lf 11208417415) (lf 11208417415)) (node (lf 97318121824421) (lf 138548129792016) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670170696942895236) (lf 8265042165009354391606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 129751499767816) (lf 1892515) (lf 1892515))) (node (node (lf 5301854223) (lf 3309941) (lf 5301854223) (lf 5301854223)) (node (lf 7449485351) (lf 13825064988) (lf 7449485351) (lf 7449485351)) (node (lf 130306155323589) (lf 116561923440716) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 792724804620124198) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182836931262867980292) (lf 11274616867) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 9371954882630858309662) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728659) (lf 14161133582) (lf 1728659) (lf 1728659)) (node (lf 974903) (lf 114360618450986) (lf 974903) (lf 974903))) (node (node (lf 105014166282383) (lf 1144037463741677664) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523358271) (lf 105564659515436) (lf 8523358271) (lf 8523358271)) (node (lf 2056413) (lf 1062972119015325738) (lf 2056413) (lf 2056413)) (lf 17114833089)))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 6346391609265000529936) (lf 417827) (lf 417827)) (node (lf 140200551833759) (lf 9371765743541136310324) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369933) (lf 14161674320) (lf 8389369933) (lf 8389369933))) (node (node (lf 13490069641) (lf 3457353) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 1008898681950502940) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 105565599039546) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 7231916387398939181068) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398543) (lf 3441023) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416605737) (lf 8264916051025648255006) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644899552838074382) (lf 139654889193596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735143) (lf 16375873652) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237127) (lf 900827140072210486) (lf 1237127) (lf 1237127)) (node (lf 12282290327) (lf 100066832859176) (lf 12282290327) (lf 12282290327)) (node (lf 581655) (lf 1062972117538930708) (lf 581655) (lf 581655)) (node (lf 8523833403) (lf 114361960628286) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 6715425569931664982032) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575601) (lf 7822338320538517733428) (lf 12953575601) (lf 12953575601)) (node (lf 1827023) (lf 1099008066416705644) (lf 1827023) (lf 1827023))) (node (node (lf 1155085) (lf 3490135) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 918834384642424860) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 138550948364346) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1071944681774759950) (lf 16040911015) (lf 16040911015))) (node (node (lf 88520417976457) (lf 107212987154460) (lf 88520417976457) (lf 88520417976457)) (node (lf 32439284441139) (lf 7822239229252087496734) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750412365) (lf 1004384090159480844) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315699) (lf 96768029491236) (lf 16846315699) (lf 16846315699))) (node (node (lf 1777801) (lf 918841539252813888) (lf 1777801) (lf 1777801)) (node (lf 1531963) (lf 109962437656616) (lf 1531963) (lf 1531963)) (node (lf 2023575) (lf 134154579869812) (lf 2023575) (lf 2023575)) (node (lf 1711436586065756268) (lf 8707800055974254477374) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 13221798021) (lf 3227955) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 9297996761853464100880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 9297996782744185028662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 8560027915313891016712) (lf 942187) (lf 942187))) (node (node (lf 112711552868493) (lf 3342691) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 900825483422728220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928551661581) (lf 138551351017536) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 1098966279941685268) (lf 1925227) (lf 1925227))) (node (node (lf 3422724115) (lf 10603487262) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 109961766567966) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912724066449) (lf 1098994316951322636) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664461525) (lf 9002803832771928522790) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1279072873654468628) (lf 1135019269370642508) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1126004372998013082) (lf 138549740404776) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007709) (lf 1004399485067329574) (lf 1007709) (lf 1007709)) (lf 14093884494345342271550))) (node (node (node (lf 40134925950983) (lf 3522875) (lf 40134925950983) (lf 40134925950983)) (node (lf 11879653543) (lf 819741997224149020) (lf 11879653543) (lf 11879653543)) (node (lf 6912811079) (lf 8265060179407863906358) (lf 6912811079) (lf 6912811079)) (node (lf 1990851) (lf 720654015100207116) (lf 1990851) (lf 1990851))) (node (node (lf 113809185431687) (lf 3424633) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228210727) (lf 15033171996) (lf 4228210727) (lf 4228210727)) (node (lf 130306155323533) (lf 139651667968076) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792429645) (lf 1071947981517602854) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10182981059645553156100) (lf 1134999473396146216) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16443154597) (lf 6715425583125804515368) (lf 16443154597) (lf 16443154597)) (node (lf 102762089264516544363790356) (lf 1004417075643023374) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 134151828045866) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140627843104910) (lf 16913031292) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216705591) (lf 112161729380396) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826971) (lf 14966718512) (lf 1826971) (lf 1826971)) (lf 17047716032)))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 9297870661063897497616) (lf 1466531) (lf 1466531)) (node (lf 1144019871287656606) (lf 8264979113515059462196) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101305037) (lf 15973638254) (lf 15101305037) (lf 15101305037))) (node (node (lf 1006739467) (lf 3359055) (lf 1006739467) (lf 1006739467)) (node (lf 102815948431499) (lf 819749693805658140) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455614601) (lf 109963645616186) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 107761535320076) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398537) (lf 112163272884259) (lf 44533509398537) (lf 44533509398537)) (node (lf 11215908654132547092496) (lf 7084360459103108497438) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 131405666967695) (lf 1004380791356112904) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712696983758) (lf 1071961175657136190) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12282224791) (lf 1008913531129298998) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 7527109343968265453608) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827033) (lf 122606956314666) (lf 1827033) (lf 1827033)) (node (lf 16980599027) (lf 134153170223166) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 7527082309176361648144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581217) (lf 8265096207105371308084) (lf 1581217) (lf 1581217)) (node (lf 12986944728738600517712) (lf 76974940848136) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143965709) (lf 3490139) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416781) (lf 12214255644) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 7822338327135587500096) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 93468018163726) (lf 1908841) (lf 1908841))) (node (node (lf 114909770817677) (lf 102265520603164) (lf 114909770817677) (lf 114909770817677)) (node (lf 92487031301390908245950482) (lf 9371765731446508404766) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412305) (lf 1004393985764278284) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679221) (lf 114360215797796) (lf 7852679221) (lf 7852679221))) (node (node (lf 3959660571) (lf 12885426211) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957909018) (lf 9371864816135868874792) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 5973385289) (lf 14161313828) (lf 5973385289) (lf 5973385289)) (lf 1711436585663037532))) (node (node (node (lf 2617319431) (lf 3391797) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241189) (lf 105562780467216) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377215173) (lf 7600923349557583544374) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 9002758780282980319240) (lf 1892581) (lf 1892581))) (node (node (lf 7527046280383705464964) (lf 3178861) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 12885426204) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 116561655005256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 97866467393556) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 1134996726899245086) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412501) (lf 9298077834343338311710) (lf 64324987412501) (lf 64324987412501)) (node (lf 941365585509941392) (lf 950349690858405902) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1135041812513980628) (lf 129753513033766) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 7084369473998944649260) (lf 35738356244535) (lf 35738356244535)) (node (lf 679963) (lf 1044957720237375526) (lf 679963) (lf 679963)) (lf 17114816703))) (node (node (node (lf 9740205152082650513412) (lf 3440961) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15637749927) (lf 927828389891653660) (lf 15637749927) (lf 15637749927)) (node (lf 13490512007) (lf 9371873831031705026614) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 6493920523659648335884) (lf 7315726437) (lf 7315726437))) (node (node (lf 711647915559436422) (lf 3539321) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449600043) (lf 6641584558137745408030) (lf 7449600043) (lf 7449600043)) (node (lf 8117504253868195217548) (lf 123159127523406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 855780696961564720) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14295408773) (lf 918841538447507508) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 7822230227550390878248) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 1098994317085540366) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852597337) (lf 114361021104176) (lf 7852597337) (lf 7852597337))) (node (node (lf 12953329823) (lf 711647907975233552) (lf 12953329823) (lf 12953329823)) (node (lf 4228309023) (lf 123156845821996) (lf 4228309023) (lf 4228309023)) (node (lf 2056395) (lf 1044951123838697520) (lf 2056395) (lf 2056395)) (lf 3162371)))) (node (node (node (node (lf 1597579) (lf 3326229) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 7084306408210998558736) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 175926223028272) (lf 7527136372163099492404) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980353229) (lf 1044957721847988286) (lf 16980353229) (lf 16980353229))) (node (node (lf 10403029131) (lf 3375445) (lf 10403029131) (lf 10403029131)) (node (lf 1053936882281627786) (lf 864790088797028380) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595131529) (lf 9298077849736501100602) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 130851279847436) (lf 7449944167) (lf 7449944167))) (node (node (lf 88520417992845) (lf 878307490117713936) (lf 88520417992845) (lf 88520417992845)) (node (lf 106114751733905) (lf 7822230222052832739358) (lf 106114751733905) (lf 106114751733905)) (node (lf 131405532684431) (lf 1004399483054063624) (lf 131405532684431) (lf 131405532684431)) (node (lf 139654017630414) (lf 1099005863165591656) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1319063) (lf 13087719478) (lf 1319063) (lf 1319063)) (node (lf 1499317) (lf 102265856147496) (lf 1499317) (lf 1499317)) (node (lf 1728711) (lf 1728672) (lf 1728711) (lf 1728711)) (node (lf 17114816747) (lf 127557308317776) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 10000343173) (lf 10000343173)) (node (lf 6912663591) (lf 9297969740255699828752) (lf 6912663591) (lf 6912663591)) (node (lf 1614019) (lf 9371954894725486215220) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 738678308946083848) (lf 15101305041) (lf 15101305041))) (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 900822184887795740) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634004080183119200394) (lf 113262583201856) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282128667113555558440) (lf 97866064740366) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114910844559497) (lf 116559171977244) (lf 114910844559497) (lf 114910844559497)) (node (lf 102816485367955) (lf 102265185058846) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750363153) (lf 14966423564) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852564565) (lf 134151425392676) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671579283) (lf 1144021520621748288) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276699) (lf 9371873823335123632168) (lf 105015911276699) (lf 105015911276699)) (node (lf 729161) (lf 1004417077119418404) (lf 729161) (lf 729161)) (lf 16980549853))) (node (node (node (lf 13355786375) (lf 3408183) (lf 13355786375) (lf 13355786375)) (node (lf 26940786647049) (lf 113259361976336) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377182341) (lf 9298023804341949300790) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876131) (lf 104462731952136) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (node (lf 3288686607) (lf 954875276826345500) (lf 3288686607) (lf 3288686607)) (node (lf 130306155323595) (lf 138551887888456) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846282987) (lf 792723705108496420) (lf 16846282987) (lf 16846282987))) (node (node (lf 46731190509587) (lf 900812289283219496) (lf 46731190509587) (lf 46731190509587)) (node (lf 1387172460461588500) (lf 116558836432926) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 696403) (lf 1004396184921784334) (lf 696403) (lf 696403)) (node (lf 9298262528114529304756) (lf 9003056034351061729318) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960982613777367054) (lf 15033172035) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592311) (lf 9371765739143089799212) (lf 4362592311) (lf 4362592311)) (node (lf 104576584825608356753915930) (lf 14966669354) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204578824383))) (node (node (node (lf 11342520455) (lf 3547567) (lf 11342520455) (lf 11342520455)) (node (lf 128104984289445) (lf 1144001175226662940) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486430125394151096454) (lf 9371900852629469298742) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 882793497290637324) (lf 7315693637) (lf 7315693637))) (node (node (lf 927828394321764486) (lf 3391869) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449403407) (lf 7527028273677414498334) (lf 7449403407) (lf 7449403407)) (node (lf 8707854109071898083468) (lf 9298167936022699835476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 11946688562) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 9371756729744811786280) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729171) (lf 1004396185324437524) (lf 729171) (lf 729171)) (node (lf 1693418338862825560) (lf 134152230699056) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 12953329809) (lf 837748699420655632) (lf 12953329809) (lf 12953329809)) (node (lf 106115691405495) (lf 6863008549512073887796) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810525) (lf 1098994319367241776) (lf 1810525) (lf 1810525)) (lf 3293443))))) (node (node (node (node (node (lf 1106053) (lf 3293449) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 1134986279256293392) (lf 303139) (lf 303139)) (node (lf 105015911309471) (lf 8264961099116549947444) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820749) (lf 13154017348) (lf 6241820749) (lf 6241820749))) (node (node (lf 11342520453) (lf 3375433) (lf 11342520453) (lf 11342520453)) (node (lf 15637815465) (lf 918826688060915740) (lf 15637815465) (lf 15637815465)) (node (lf 57729796874249) (lf 139650191573046) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 93467883945996) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898509) (lf 3359103) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477609) (lf 9297915704756752678942) (lf 4362477609) (lf 4362477609)) (node (lf 100948774286038799349235726) (lf 138553498501216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298226494919463764140) (lf 15570567272) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3691175943) (lf 878307492667850806) (lf 3691175943) (lf 3691175943)) (node (lf 16577388723) (lf 7600878305864728363048) (lf 16577388723) (lf 16577388723)) (node (lf 974931) (lf 950367283447365652) (lf 974931) (lf 974931)) (node (lf 8389615731) (lf 129754318340146) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 872488965) (lf 3490077) (lf 872488965) (lf 872488965)) (node (lf 99517145063557) (lf 7084324422609508073488) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575601) (lf 9298023803242437673012) (lf 12953575601) (lf 12953575601)) (node (lf 1040479) (lf 1062965524495695952) (lf 1040479) (lf 1040479))) (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131661) (lf 837769590141796380) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 123157785346106) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 792721504877281294) (lf 15638257831) (lf 15638257831))) (node (node (lf 97317584773263) (lf 13087408144) (lf 97317584773263) (lf 97317584773263)) (node (lf 105564995911824) (lf 7084369466302363254814) (lf 105564995911824) (lf 105564995911824)) (node (lf 8781650092016033906830) (lf 1071972718918615048) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 8560036937906308562980) (lf 16846332147) (lf 16846332147))) (node (node (lf 1777813) (lf 12483584058) (lf 1777813) (lf 1777813)) (node (lf 1482921) (lf 105564391079976) (lf 1482921) (lf 1482921)) (node (lf 1826967) (lf 127557510103144) (lf 1826967) (lf 1826967)) (node (lf 2072701) (lf 134156257230956) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221601413) (lf 3260715) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981128999074) (lf 7084387473004291375120) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 46734412128261) (lf 7527109351664846848054) (lf 46734412128261) (lf 46734412128261)) (node (lf 8302034753247350751392) (lf 6125057697579801018376) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 112711552835723) (lf 3162467) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577765) (lf 12482723868) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 123158187999296) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 8781587005880947834894) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7674638256168252850312) (lf 138551552344092) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8929061901273753084066) (lf 105563719991326) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912858284177) (lf 1044957718492545036) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104664576213) (lf 7010555472807673069606) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 837756402512576650) (lf 954875284275494988) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855786745484361882) (lf 123156577386536) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843417) (lf 1071979317867429924) (lf 1843417) (lf 1843417)) (lf 14093884496544902529118))) (node (node (node (lf 13356032135) (lf 3391803) (lf 13356032135) (lf 13356032135)) (node (lf 11342766245) (lf 139647641436176) (lf 11342766245) (lf 11342766245)) (node (lf 8412670172895966150788) (lf 109963377180726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 134149546344456) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365067) (lf 3252619) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228259855) (lf 1008922871206674460) (lf 4228259855) (lf 4228259855)) (node (lf 114912724033677) (lf 123158993305676) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 11141382182) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981046450943836164) (lf 11275624488) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134702322573477) (lf 138549069316126) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 1004407180038225934) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 127554758180906) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014032031887) (lf 16912449571) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956063) (lf 9371810775139363586092) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 1071979318270083114) (lf 1810587) (lf 1810587)) (lf 17114603713)))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 7084261372214724771856) (lf 1351843) (lf 1351843)) (node (lf 864796144299327646) (lf 7084387492795500675124) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241755165) (lf 15570985064) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261177481) (lf 3375437) (lf 110512261177481) (lf 110512261177481)) (node (lf 3959791659) (lf 11274616860) (lf 3959791659) (lf 3959791659)) (node (lf 99135754527527676485861384) (lf 9298023806540972556346) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 7674638245168773726220) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175837705) (lf 3473791) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941055115281) (lf 94568603549726) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912858300559) (lf 122605076635662) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735119) (lf 882809991307231294) (lf 8523735119) (lf 8523735119))) (node (node (lf 1499287) (lf 918841538581725238) (lf 1499287) (lf 1499287)) (node (lf 16577388711) (lf 9297978760649094119464) (lf 16577388711) (lf 16577388711)) (node (lf 974871) (lf 1071972719723921428) (lf 974871) (lf 974871)) (node (lf 8255332411) (lf 127556100358206) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 6862999522521609830416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575585) (lf 112162266251316) (lf 12953575585) (lf 12953575585)) (node (lf 2089183) (lf 5239505895649074839560) (lf 2089183) (lf 2089183))) (node (node (lf 42333143932939) (lf 3539287) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403964941) (lf 927841584031383580) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 139650460008506) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 1098966279539032078) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316510998665) (lf 92369915805724) (lf 97316510998665) (lf 97316510998665)) (node (lf 32439284424723) (lf 8264961087021922041886) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535523155985) (lf 87970326142988) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056519836713138) (lf 8560081973902582349860) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972865490509791368) (lf 954870336271843392) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 34638576115755) (lf 7822338313941447966760) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002143725928598) (lf 1004393987374891044) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1711436586065756252) (lf 8781587032269226901566) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 7231862348606289805445) (lf 3277107) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1384489) (lf 9371783738148436525072) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 9371783759039157452854) (lf 117111747322053) (lf 117111747322053)) (node (lf 876611) (lf 6494001586253917896712) (lf 876611) (lf 876611))) (node (node (lf 112711552835717) (lf 3211625) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907620) (lf 918839882200645660) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114947140) (lf 139650862661696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 90169885884436) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422740499) (lf 10940039198) (lf 3422740499) (lf 3422740499)) (node (lf 1482805) (lf 7822338308443889827870) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 1099000914021089292) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664461493) (lf 97867675353126) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1279072873654468620) (lf 1144026468625399884) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1126002723126591642) (lf 139649252048936) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761883) (lf 14161330214) (lf 761883) (lf 761883)) (lf 115457101795695841518534718))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121824393) (lf 864777994168942620) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302181895) (lf 112162400469046) (lf 5302181895) (lf 5302181895)) (node (lf 1990819) (lf 6493893502061884063756) (lf 1990819) (lf 1990819))) (node (node (lf 113810124972175) (lf 3449251) (lf 113810124972175) (lf 113810124972175)) (node (lf 2886000655) (lf 1135030259721961500) (lf 2886000655) (lf 2886000655)) (node (lf 130305886822541) (lf 8265096221399022469198) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 792727003643379754) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147925139) (lf 13087637548) (lf 12147925139) (lf 12147925139)) (node (lf 16443154581) (lf 6862999535715749363752) (lf 16443154581) (lf 16443154581)) (node (lf 102762974726248130400632852) (lf 1062972117136277518) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783927) (lf 97868346441776) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191210140627843072142) (lf 17046986878) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 113261241024556) (lf 4228341791) (lf 4228341791)) (node (lf 1728715) (lf 1004407182319927344) (lf 1728715) (lf 1728715)) (lf 139654889996480)))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 9371657637358869921808) (lf 1351717) (lf 1351717)) (node (lf 1144019321196298398) (lf 102266661453876) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16980386013) (lf 15973736558) (lf 16980386013) (lf 16980386013))) (node (node (lf 2885787659) (lf 3440975) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 11543085084) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311039013061) (lf 7822338323837052616762) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547813) (lf 114358605185036) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035389090457605750796) (lf 139651063988259) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751766697) (lf 7379508364282998194206) (lf 106114751766697) (lf 106114751766697)) (node (lf 131405532717255) (lf 950340894362599432) (lf 131405532717255) (lf 131405532717255)) (node (lf 139654017663206) (lf 1098982773421408318) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12282159239) (lf 12214255651) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 7600896320263237877800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777863) (lf 116010289201200) (lf 1777863) (lf 1777863)) (node (lf 16980599019) (lf 114362363281476) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 7822230214356251344912) (lf 1368103) (lf 1368103)) (node (lf 12953460897) (lf 116560312827956) (lf 12953460897) (lf 12953460897)) (node (lf 1585320401457348696) (lf 720654014831771656) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217707533) (lf 3318163) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 1135007169977434140) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 112163071557696) (lf 13758980235) (lf 13758980235)) (node (lf 7047274569) (lf 96766553096206) (lf 7047274569) (lf 7047274569))) (node (node (lf 114910844559501) (lf 107214866432028) (lf 114910844559501) (lf 114910844559501)) (node (lf 92487031319405306755432466) (lf 7084387480700872769566) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750395977) (lf 1004396184787566604) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566565) (lf 127554355527716) (lf 8389566565) (lf 8389566565))) (node (node (lf 2080595987) (lf 12886237248) (lf 2080595987) (lf 2080595987)) (node (lf 11585104751532957843482) (lf 8265069178910537269288) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 729173) (lf 14966620196) (lf 729173) (lf 729173)) (lf 16980599029))) (node (node (node (lf 4764852231) (lf 3506485) (lf 4764852231) (lf 4764852231)) (node (lf 26940786663433) (lf 109960827043856) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 7822284278442500816950) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 93467615510536) (lf 1925349) (lf 1925349))) (node (node (lf 918828891648401546) (lf 3195245) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1062946280693858444) (lf 954873077803057180) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939107644646129676) (lf 9298113886230101524552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846266603) (lf 104463537258516) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013756563) (lf 1135014319085289502) (lf 12013756563) (lf 12013756563)) (node (lf 64324987297813) (lf 113260301500446) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008921229322190992) (lf 1004392886386851854) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1135041812513980596) (lf 130853024677926) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10551960965571011592206) (lf 1135023667417153620) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592315) (lf 7527091331768779194412) (lf 4362592315) (lf 4362592315)) (node (lf 1007691) (lf 1071972720931880998) (lf 1007691) (lf 1007691)) (lf 17114783983))) (node (node (node (lf 9731907719) (lf 3473729) (lf 9731907719) (lf 9731907719)) (node (lf 128104447402121) (lf 954849988058529820) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503843527) (lf 8265096208204882935862) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 81373255860236) (lf 7852597349) (lf 7852597349))) (node (node (lf 7600770206283894702214) (lf 3187075) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449436175) (lf 6715371534432717832222) (lf 7449436175) (lf 7449436175)) (node (lf 8707800064226900869260) (lf 138552290541646) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639725) (lf 936845490254381104) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295670933) (lf 954870335466537012) (lf 14295670933) (lf 14295670933)) (node (lf 34638307680295) (lf 8264952085320225423400) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406036) (lf 116009215361044) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693418338862825560) (lf 127555160834096) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 15100813471) (lf 756683904920027152) (lf 15100813471) (lf 15100813471)) (node (lf 8523341879) (lf 9371954890327439704108) (lf 8523341879) (lf 8523341879)) (node (lf 1663131) (lf 1044957720908464176) (lf 1663131) (lf 1663131)) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3375389) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 8264898028930557345808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 21475369022) (lf 7600923348458071916596) (lf 21475369022) (lf 21475369022)) (node (lf 1135030266232471756) (lf 1071979319612260414) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 11476770955) (lf 3391829) (lf 11476770955) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 918833285130780700) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668971721) (lf 113262180548666) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 134149814779916) (lf 7449927719) (lf 7449927719))) (node (node (lf 97316511015053) (lf 918841536031588368) (lf 97316511015053) (lf 97316511015053)) (node (lf 864788446778294416) (lf 8264952079822667284510) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8781650092566125297862) (lf 14161084424) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696983758) (lf 1099009161700474990) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237129) (lf 1135014320695902262) (lf 1237129) (lf 1237129)) (node (lf 1581239) (lf 9297996775047603634216) (lf 1581239) (lf 1581239)) (node (lf 2023635) (lf 1826976) (lf 2023635) (lf 2023635)) (node (lf 17114816699) (lf 129756331606096) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 7084369458605781860368) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 138550545711156) (lf 1630403) (lf 1630403)) (node (lf 15101304993) (lf 792721504474628104) (lf 15101304993) (lf 15101304993))) (node (node (lf 81000834017453136398098442) (lf 3473761) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 918836583665713180) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 8265096213702441074752) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 104463134605326) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114910844690577) (lf 116561319460892) (lf 114910844690577) (lf 114910844690577)) (node (lf 102816619585683) (lf 9297996769550045495326) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858317001) (lf 950363984375562252) (lf 114912858317001) (lf 114912858317001)) (node (lf 7852564533) (lf 8560226089090658467876) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671579275) (lf 1008916280780783688) (lf 10671579275) (lf 10671579275)) (node (lf 105015911211163) (lf 8265096200508301541416) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 1044951123033391140) (lf 15101272277) (lf 15101272277)) (lf 16980484317))) (node (node (node (lf 10134610055) (lf 3424567) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128485) (lf 116557896908816) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172896167502018) (lf 9371810780636921724982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 107761266884616) (lf 1925351) (lf 1925351))) (node (node (lf 2080514063) (lf 3285391) (lf 2080514063) (lf 2080514063)) (node (lf 7449485355) (lf 13690830876) (lf 7449485355) (lf 7449485355)) (node (lf 114912724082829) (lf 139651399532616) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 11007164452) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004465157) (lf 954855485616971816) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170917) (lf 9298113863140357341214) (lf 12148170917) (lf 12148170917)) (node (lf 1745107) (lf 950356287928270862) (lf 1745107) (lf 1745107)) (node (lf 1135041811574325428) (lf 96768432144426) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 86441664369572064459407374) (lf 15033983072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356211743) (lf 7527109346167288709164) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827037) (lf 1004407181917274154) (lf 1827037) (lf 1827037)) (lf 140204310388927))) (node (node (node (lf 13490004103) (lf 3178821) (lf 13490004103) (lf 13490004103)) (node (lf 11342749833) (lf 810740295393411100) (lf 11342749833) (lf 11342749833)) (node (lf 1646665) (lf 123157516910646) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 1062937482385784844) (lf 7315693605) (lf 7315693605))) (node (node (lf 927828394254614662) (lf 3416479) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449600015) (lf 7600815249972386922526) (lf 7449600015) (lf 7449600015)) (node (lf 1695823) (lf 9371954912317672259668) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598604) (lf 855781796473192498) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080563219) (lf 13087703092) (lf 2080563219) (lf 2080563219)) (node (lf 11437512780695877238806) (lf 6863008542915004121128) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 729159) (lf 950356288330924052) (lf 729159) (lf 729159)) (node (lf 206716105719896) (lf 7674701315354766327856) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 15100813457) (lf 864770297587531792) (lf 15100813457) (lf 15100813457)) (node (lf 106115691405471) (lf 7084369478396991160372) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321749) (lf 14161428530) (lf 6510321749) (lf 6510321749)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p33225 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3efa73fc0b51cfd3f263b28fc8a28f16ec3028636a28b188c3b2878d07da40763e490ed0c6d233680e83cc90a70f5420f414f8cee194c466886f10a60b941bd8381029e0cda8a1c32d07913f36318840b1f9945060bb8576a27f158c2fd513d9f76008a89dc71b1b5544e62c5848ca26f1e1487251358d1a08ba899c631226544ae3c2912b1f7d44ce1ff8fcca263242448390e8a20b21c443c8909118620ac460910503b141e62af9078906b21f441a512f8c2a153c323512d91de217a895cfdb21c944a685181d8a24f21c443c8909118620ac46081d90b9e18da86fc3e121be43a2850d0a1120d43f687e882aa1e71e743cd8670906720cc8798420a24b18bc3cf840b0fc1448e0778520a23f157c88f512188d216ba88fc6190aed44762af8576a237113c2b951198a8612cc27a5117830a433288ac879215e076a889c1cf015a0502888c55f0ae5443e46188c0a21b054c1a2510b836a0732884c30b0841441e31480df03b944162c18636a16b157485a51038f121eba880c32d1f0943fe19c83caa16f189c85b50fd921222e287dc19503d542de31b88b9121220ac48390b6a173184485c50f9837e039c0f4486390fa218a87bc41f21eb2304879c8c310f143c685d889ea1df06240c68022a1db22e4875c909120d43a6313876707c21f22873c8b91f814396313876707f21f22871c407032a3f3285cc3e7217143863e490df920e242486ec871083d436e3c490d98c52061419683eb076a219c47f882d03b1435e3b390bea1ab11c425450d39fd61eba868c8ff11f9433e7fa856ea19b18a41ec81bb03b1432e48088a10add432645d8fc0a18f228c46189030f5d222644f88ff111143163d78feb1f81228647788a0a18715742d9856f21833fd47e050bf8c4e1e1484f87c9217b23f485dc8ff121542e63138785213e23f447f882d121642de0ec858f0f9142d62b788a111de208c0e650b38f5e18dc7f5cfeb11f942c639887aea15f230c41950ad9fda0732855c8ff104142a63bd90a79182230c47950a587be3f44851c41f105642864848870a13f1e143d7509d9056242440f509b83163f3225dc1c5097617ea384c62b0e1142660df81ea843f00e410f50978c32113c2ba5095813e406a358c6b10d5e16ba849c6e10e2d415e10886b120ad41de10883ab071e16bc3589076a123199c33581570695423e04f80d0a11b212c41b508b8d0e1b1206dc6db013e0b0c14f40d781ae002406d44fd8d5a1b8427e824ca1131b6c14d50878d4e09c436250858d2a1d5a841c6d505a942063538271207941fe053851920fb03d402f85aea0f7206446f883ca0f3184c2bb507780ce092283ac0a5053941ce1278326a0e310ec266844ca0df08541b187290691220e45b8882a0db1a1c81b506b8cb2199c381506981b2419e27184f10bf5419623984a8a0c7109c193506188ea008a82fc6610cb21b12225c43b0ad2112a82ec15302f51bc636786f0a0b717042d75059809615c40bd505780ce092a7fcc04b1ff1415636a8700a0a707140e18022901723e440550518cce1c5a3fac7f50009413e030829d0cbe0932826c6930e01412e37185fa88cf10f42778466909723dc42550498bea13e2472c74502d61ffe3ff88e4a08f1b3c34e88d58de2194c46a88f7118d411661586bb16f1410e21e8466a083019c2d748e391be238a81fc4bf01a540f60308248a077091412380110cbe0a8246ec697041e0db4117480190022372421c8f7108540e6107804d0d3208ca81bc6a10d8940d6329880111991b6621f80630a3a1aac23e46d78dae1b642fd502584ca083c81982310caa195c8125033800e0024124865f053940c635386c4a05f1b6c14e484f829a0cca3fdc7fb109d40b621e804d0d32118a815c7db0fe140a621e804d0d32119240dc1690fff1ffc40d50278db61c0a812c24909fb004414e44f789fa178c27b480d916e2032811c72906954086107804d0d3208c241dc8e71075407e33f803504454076052901b8dc20a72384c6130b7e191a382c7050cae1c2280cc909105503f62c8882f11de22aa07dc0fb002203f280bc0ab0bf5405605286db0541404e35686d50e3d40463b1877f201f108c806c8ed11de21d2365c6cb1699402e478888d91c22232804c62b0b8a154432346cb8d762c12364c6cb0caa1b22803c30517c94016315855f0b7e16ba726c25904a23932801c62b0a8212cc29050018dc21c6269fcd3f1a8216ba7ffc3bb069a199c1504ffd8c5e10546dd47a38f461e843384ffb9fb207c4255c1bf00451296255859709493fe621e85710d2a119a7fbc7d90fe11b7636f86dd0bf53fd645d8ff391fe227a7f8c8a111de208a7f7c605039618d47f6c8211fd723fc45d4fe98c5e16bc3e885fa9fcf18b423884b30a7e1482292c62b0a8a11c42924fe588e218ac2a285209fc7184c30b8b5e9fc31e643e1471d8dc20a8238dc71d0cbe1c6a7efc62903761e340ed8fdd8f923f6e41988c312210f260da83b4878f0f242fc83c69fb306440de81f09faf1c4407c4fd58d121b0a7e9c6f50df219c27e8c62903663f127e7c6f70df619c27e6c1c103d53f2e1ea8fc9865a0df27e3c32d06b53f161ef8fbe9f8706bc04583aa9f83188c2d985ff0c6d3efe0c281d89f7b180429d84d09f77027405085fa9f73054c1a44fb7840e087a7dac04301a5) (ReplayFast.packedGroup 6 0x1d0c86551f18c5618542a58646a3df184488551e58e8647928f6c1b32255432e2ae8611219547ae4518902a1971ebc0b190ca91132224244477da2c21df2073c0e701d6008a8f4c5c70fe5479e25284a30d121a94362482b921220ac8a451e58c2246d28f1c18b1f9918de3118636a3c306cc8a451d38b76474a8efc7650ef547763c490b2a3b718542a084f2a3b307dc87151d78c5607dc84d51d58ec61e14308873b23a745dc3d7477791d61dda8e8c6330fdd44d610791348a4b2f9429291d10fc62fd28e8d19d16d547360ad911c8a4b2f948e68524a39f160c42f51cda2d22fea8e5c6bb0efd14962928be2a3931e5c3ca8670a38f150c279488b91de222a414c87d105147160c581f3011a06ba8b4c6270f1a45a28e1c77f11d2241e4848627120e1f22426c8e710994706853877ea37f242448390bb8f1a189c1f687670f91219e3b391bf22f642ec43350b78c0a1e340da83f3216e160c2c08fdca37f1e341f69142a37b06f4255518b8c4e1e343b1877f231623a208cc06f023146e62dd878d07e642da891c63108e2151c89151a98eca1dfa8c6c309230b08e4772448f8d7601bc222848e97ef170c5fb517b8f1a189c8c251678196008a2b6c55d0ad92fa63b1878d23192f5e05a81ce8a4b2f5c3f1852517f5227e314916690bf18a4211887110ea2424477882b11da076442dc58f0efd208685588728a4b2f5c42d8be50c2e18a45b583e71042468429285830b0245ec4848871084514965b581b323420f9c31487632022108c35d887114562fac484882b120e076c3e680dd01c21c2c2928bee9043171c5b591bb104216f45f5482187ce06cc3b188210c522fac5e886bb0efe23a41ce890923722f6a408c82f11de217c8cf4119891a046444588ef102120863b1841f21c221cc43a85cd11fe23bc410889f11da07348d4877f0ef6056c35d8731223a2fa2407c895101d460e3079182a37707fc80451a98c1646a28dcc82b1f8942d630590b4a36f1eec27b51b582c642d28d9c163039946c61aa81cc97af2f5c5fa47fd800a22dc3fe4bf78ea22fda80dc213203546be3438670a2a7157c30d9152a35b071425b85fa97af216c5f28b6b11830f8c4604a25944a02d45eb4fbf8c520fe47df51ab835e063c1d551498c5245228d4c55d02c61d042b751a78b9202340a4814701360364023804309462f9e2d581ae90b7216c5f38b0e9147230c451481590fa20528d2c06301f122564848894a3471a8438a50ff8f3243fa8d0c3131455450601d80d097cf2f940e086170c561e645b581f70b8e062c871909b0c8e07a41e9852901ba0c8418391411456365c21183ab0bf621dc053850f11c203e4409801500b204645f381af04a60dac76e5141a1c60eac0c581c10f32049407381af06de0d843e183cf205f084c817511b8bb617340e650f58aba16dc0b187410c1615ba84bc55f2235413e05a852f022d2f662af9096891b1aec2de806f08d614cc2464bd5918a28a643d8424944f188c87b914691830c1c466485b90b6230458748cd8c4643d2460c799081623040e083cb042a23345ec8a27079a18bc0c5909b03e207cc052904f145115ce22a857294532dac5ea8a289183289c3cc840b03820f2c10a88cd11812f5618991409183188c8a388c1118621e45b5830708460f745ed4a278f32070420583cb042a289c466c76f119a4492513c40b0c5e426c0f9879903820f340c581f1014a0f2c10a8bd5209e289c5b5831f061208e47a25141863e0f7411c8f4697ef157c30d914097cf18c40f48ee500c2091242dcb6b10b62f9c5fb919d8c46451c46088c310f22c36183842490b72dac5f2919d10b60f943138b0d228e230446188792335216e313879903820f2c195885b21c60f940f98b6b083e21e446188c1228e28a4189831f1ee1216e1f28b6b0c621d8c313909b03e646845148bd90626108c438890910b608e41bd51a18b76451c45c88c11212230c42d887911e6108c3bf831304b20dec512519f84720e028cec3d30c4e2dac183842310f2230c460914717e943d687a9146a3370c1c211519987c644a63149128a32f157c8a051778ef623f68bb88fca22b18a418580df222a10828cac41f22e6464e8688872919b1e7c20481c1119a46228c8c3f31fbb189c7ee518fa2c21dea870c62721c146362dd86230c0a18dc45c918b9212241c8c251898c6206540e081f0a30f1cec859518587e21f228c1c0b50395460625985faa2ff05c401150a98b763f043a090a8a2fb05cc011501d8c46180c3c2901ca2f720ac48381d90bb61f228bcc1630c161d0485a517791fe23aa8bac8271186240a8b9c78922e31cec3d75139a2721dda7eecfdd03b145be2f285e7079545b62ae87390add15de2af87510aed438e31890e2a2d71f8c20951698ec60f6c8705167906607628b2d0a1084143ee2f385df21f5458e1f1841ea2c33fcc475515f810601dc011515d8e821dea85fc763217d42ce31185bb0c0642ca42ec37d076a21748adc8ff10cd4566484885aa19f15742ff8fc10e82433a8abd0eb11d1229e48488a70b21445e3b4876d0ce1428e1ef90a3222d43d687a8422a2ab176c87251538b8615da43dc87d10f54546487889991c222628a7c3dd083d452e0d98629229544ae31483f9225545360d986290b76452e302863711722424415914987ea)) (q (ReplayFast.packedGroup 6 0xa72969c1bb25a30fbc0ed52cf90c244b48579155921a455287fc1c121fd4b36349804504694b2e3b1877aa5931afc3608670a58f1a3c962c6d50ce14b0e19c92c18f3e0f2a932c0e124ca142295fc0e103ad4af64428840a5771c4c3888670a5731a4423152b7837e03c40f452b583663efa959c8950a0d4ac60d981d8a55f11f42d7477d8efa15aa73ec0b5088a39f2956c74302c63b6a955c8a911e54aa640f9019112a49a693481d6a54f037c0ed52a5a032076a951c6891faa4a86330875690db0ed44368904a53f12dc27d529da5164a6e7f68636a53323cc88786368e4f1c9c3ab52978136034294ac8b50ef54a4e3cf87e0a52316a4254528f88e2147a946c07d031a06ba906d0ab21a24832945c1b303994a2625788aea50f16642d681aea50b17dc27c52838d2a1192940c46b218549fe0768022a4fb119434884f8a4f7018412652798d7646a2926d24d0f8544e603786bb227149de87e8634a4eb0d0439752738ece4842938c17d03ad49be34c9042a4db1d94854526b913222fa934c58d0a0d499e1f581bb240d49962ec81d6a4c711c42ab52618daa1c0a92fc4430e62444292ec40d03d5496e22184d0a4b3226448787cca4af03844735255a31e15ba929c04708c549463968fb88f5747ac3d5524f8a0a45443e3524d8bea13ea925c76f081a1f82924c8931049491e44c8830a48b1e1487252438b1e1dea920c4f3008e119291fc04301a148f687a8741231d48ee7e984b509e50cee3b5833b0e5d48e680c90eb22ab45547df48cf8e62447245bc8b7119d1fe62ae84a9094a11a422187f91fe615aa91bc1c103e1489e052901aa00f20bc44b9006a1cb0fe491390e4a46b1e34919c7630f91473639891cc8a371b7428d84bca4631e4c3f8522f896e13d2916c46b0a0d48ae0208460a4531a3c3805227922242bc0ee51b7a12e113c8db5225a03222e431b52239fea15aa910c6050c6e06cc45c901903ad487e84e81d6a1db43b431b521da2a2141290dd1591f91474e2ff874123a5486628591510f95485e45d86349113181c22288890ad948560c88022a4271d8c908c7850f91483e0f481c10821483688d87aea4171a542315209a2c215aa3afc4b30a3d1d663af86590eb147f62ec8506a3a718d47fa856ea3731ab412651b58ffa22c28d0c68b08c5451e3089102a28b027c06c48178fea205a893c04d0d3208d2882d019117218ea862d02d0515430e2578504a113012c23150718966148281dc4dd0bf500f601e80410ae9065e0cb903380ba16ba80fc0490af1401e31291fc9fff180c8e941198a6604627fec60b23693fee30190c49fdf188c8934fdf8c464412726c6311ff524263118fee91ff06ec8dc448f8b6a123a47cc5ff218523de2dd914491df08547ff48ed8c623ff2473c3f31fbd238618691a0843f1a1410f48df8c46451a46bc21320751bc633a86f091a7084c84448cb8cfa41c227ec21309f9232612b8e4c918f0c2c803484f841a213a461c213206521f6103901e83b718a40ed463b8c4618ea19ac20d06690cde106833686670834199429384160a4a224c43b0891113621d844c843b081c10e4223840e088a283c6250a0d15be2ae856e8ad715742b546398c4618e23e4c6270f91077e31481de83af18a40eb41dd8c5207723e5c6270f951f1e31387c68f9f189c3e7450d8c4a1432285c6250a15141631285048a1318942844221840e088210dc207043521b643e886c90b321f442c45dd91861772454c8c31151209e46188268fef239c3fb480591ce201241cc8f9107122de47c88d691272384449481391c2204a455c8ef115522d647788ec915b23fc456489191fe224242ac8ff10a922be48488ae90cb2424432486f90de234a442c86f1109201e45b88069033237c40c48b391ee22ca3fac8f70fe9194e46486529167231c32948b19196194a2eec8b50bb922be45885dc915b22cc2ee4591915e1642455c8ab0b2122a645685908ff322a42c840058ff200123fbc7f7000946463b1878d0376464211fc209047d481e0c281d98c52076231ac6230c69425e2e08619212d48160c581ea8f9b189c3e64fc58c523f122b9c61b0ae544be315912ea38b17248e250998c624262886c2152219426e318909aa0eb084c83a503d842240f284ac213212940561099014a047085481152038d5a400238ec2130e3908d610782348467083c119445f887a117a232c43d08c91cbe2b1872e82b315940ac422f841e08ba118c20f046108b6107822c84970844125424d8422093214cc2130531191e31586468493084412442478422091a122c211048915ee2af857a8aeb157c2ba45798abe15e225ec4410979118621e846088c710f423145218c5a148223ec43f08f90a8610982a08537084c14d429f84260a7a14ec2130539148e31685228a3f18b428f45278c5a149a3f0c62f0fc10d2e10a834a869b08541a64349842a0d221a2c21506890d1e10a83469f7308547dc41ef8c6207ba0f4c63103d107ae31881ea83db18c40f651f18b8a47c28c4c4072311036e10980daa10308448405025857240927ecc6311fb148060c481ae891f14e424741f18c6207c28ffc4730b5d47f60eb85d90a0d47ee2388547095147e625984f8a3ef455c3bd51f5881a43ea2b9c55f0e9a15ca8f9c62d08e216ba87cc63121f137f62b48dfca197) (q (ReplayFast.packedGroup 6 0x2e5c5c392fb86720f3a80ec5810a6a18ea5ddc62d17762e5c29a901d173e180c3c292fb0c7140763168b970a6a17ac2ef87c30ea22e642dd85ff220a176c9934bbb8c5a17b42f585df0b2a0f3c19c836506ce1f0c88e901d17762e3c5e18535030a43962d992dd21fa077280ec785203a160c2d990e51711500e6ee82cb044a17b42f5862f0c5618c42ef859516122c0ca048af9079e0f3419c836506ce0f4c57b87c3223a500aa04c631044a18bc584878d0c562c0c3168aff0a6a29a4302863911720b6c16f9408a8170b746ee5409a1d61f2aa03d0b71511500e5808b070ece16cc80e471f8d5a1c7a6cac62d01c62ee2698c2251a620afc1628d951b320b7c6d594031b315016316862f0e35500e16e82d91aa6364ca00c6ad20794ffe018821aa7fb18b431893f8a7f718b431882db05ce379c6b993f9814a018407f437b9bde376417a8dfa86f30dec2c78378a7ef00ac7db4885910a20229fac5c703fe44ba882c0e10a6a44140ed53f388d614c428353f18e520d229ccc03b02364e629f7d3ef19a214c467053ef8a5a14dc66953ed8daa1bfa24ec49d0d16010423253eb8b7214c431a53e98b7218ea823c675208d4f9e0309388a7cb15fc2c6863521fa0762201c195080607e40f753e3921e244444c910f0a0a15fc31a53e18b86020c0ba81aea7bf181487b8636a7bb3a2c79682b71ef14f6e14d82a1013e0b5a8abc6db0d260b043814f218ec6455a727c0e102313926006801b01a1391e724825f04b2098c7234e499c92098412a8e4e9c933c8472453d98d2e0db43ad53d79ece3cdc1528f76a7ab3cdc74c82b11eed3bae7228eeb04a63b8a9e9cf3505563a5a9ded3d3277a3a1c1568e84a77b0abc9de53d39d363ce41558f68a7a3047c09b8520a79f095412c8f2ca79b078405180f4a797007400780d8a793005400b9116a78f3dc479982b31f214f1601f93c38d2608c254ac9df138214dc4e54a25944a2a5240ac81511894f060fa81eaa77f1a5c11748598e8221629dec2b71e554eee022822ca4ef49dc0eb53b99f7648fa9dbcfed039d485e855921690b343d40b188a510b20d729dac28f18294ece370829a9e43096c79053b184f608b29d7c01902f54eb67dd938101a14eae888817aa75316dc8bc53a78d2608ba9d2c04302f549ee30780b903a12f86356927a83a72f840598a48839307242e781d28d471a8c3b953a38b7618da9d0c5090b9618d29cfc6010c694e7620284aaa73703cc0788022a733026c06953978e62425a9cac09f01a54e4e35a9376a72301240268574a71f198c3348718a71b470431a538b8cc2199c38c87e0a71309343b686ad0fc14c3e0c287650b760fe498792e3a5c618da1bfc209041a0dfa2e8c831113220bc31480e108d622ac2e88506a70f1a3c3ab53858eae1a542ba53838bca179c1e652db87f24b6c95a51578ef6455c3e34727a3921c9a5ecc5c117b13bb61718eeca703010c0238574a43b1c3c23584af243a1f3a255d36b095549461e69251078d12ae0738085a6d607bc0f68193095501e6042807900454c960229324a6ff026c07c537d8d7a21bc420537b8bea13ca9bcc1c103d94dde2cd85ab094d4dd62a684a4a6e711e40768520a6e32c642968b1aa6df199c3ad53238ec64c8a9b6cefd1d920d4476f5307830a218e85d8863260d4dae0de819103d54da645e8636a57b4af422450db8376436a9b3c3eb030a4d140dd936590c242bc0ef5363832244ca9b0c77b11fa1ed29afc6fd09f50d6e87a8163065a0d6a9aec5150aad4d6e01d80d2a6b312bc284523d8b6e48f29abd3452692499a9aac1c306914d4e3968348a42b064c90a53518eca1d8c55c52aba5561dfa9a7c54916ad4d3639c918ea69722d43bf518fa31e15aa9a2c18526894d268578860a68f1cec8ee534587d63f229a1c60322ed431e863856ea6831d94984533f8f3a1f8242bc56f06b7215c1ad533d8dde1ec299dc2cd202a0b5a644c7650ec632228bbc73b22ed4ce639d873918694cce999933b26723d7a99dc2a505623a1a99cc2ab1d154cce79693331e554cde15282b31ed14cd61568f78a6670a9c742533180924cbe34b8234a65b4cac1fd83f116494cae1fa83e907ee2d02994c04b2085127e24f84930b5d1a9635286a30b5d4c4e9898f0ca64f4bec31a53258d260b2c11a44178c6218bc20b53238bfe4952990c5b70e82181c92a531f8b6e181c3a0876524a94c76222856ca6371d0451e51f78f0a47dc3e453198ec61d9463e50a78ef6429c31a53178ec61d94641531580120a72989cefd06a63b7a988c2c3205d4c3e2e785cd1fb94c3618b82d6a6170a5c338486390c6244a984c5b70e72182492a48579146215a983c3ed1f914c1639c8c0aa37f46fc47d5177a2ee45ca981c1b50c22073a736ce6d1c6e043c75353018c0a16ec94d52ff87be06147f7841ea5fb181446f8fed25154b8697084a0a17b1e141f99147217a1f22883c185220d4bee48388b89feb3fd487a50c9a156432297cc53b016a242297bc7390ef54bd6868882ca5e7037c47352f1a1a21eba977d2d9103d4bb602280d0a5d7029401152e98a2a1562415c82b1171413636d904ca5cf1ca43ad52e5813e0a72971d23911714b860209042a5bf11042fd52dd8bfe18d296dcfdb0f994b6680c9266a5af16b40f8510787ea441a96ac6e50156) (ReplayFast.packedGroup 6 0x18b43178b94976f1ab412342ff85fe10d46cc42ff8c5a18c418d8427086203ec6a982ff1b452ed603082449753348c1318e1c972f13143178631166e0fec6484b4b9696373468e82531b652d2e5a5825104ae34625a5cd1b04ba36ba511c05b0491212602d8244862b212418a42f580b61a9c124425584aa0bd46d7825f1ba90bd612c82511b8109566d98df704aa373210ec4c1043a0bd4217862d0c5e1c6c5058daa943303945db4a0b8c5a18bc5e7870f17710bd61d184c0843b13041d184c1043a17ac2f683cb06720bd22d2c10300a601c21bdc63106f618bc31885a485eb18bc31882f50e3f0dec2d2cb0907ea2e421bdc3fb07ee2bda17ac4351b450876260821d05ea18b4317863106f6359c2d28d9515fe2c24505870f0636387c6f7871f144516960728b4a86f718b431880fb014a0c6c38e8a191c3d0bd631782f507f60fbc5d042f58c5e18c458483f115f10876260862d0c5e18c410e831b01f61c6c1bd82f51aba0bfc6f342f585ea0bcc6b9437b8c6218b407d8ddf1ace0bdc70f421d843a02b4169837b172e16946ef4b978c5a18bc16d82e105d237248098de686f718b43178def1bb20bb41bd90131b992d2e316862f0c5618c45db8aff172e501c5de4a1994320ba45d44a19943237ba511c2e31ba5286e31586310409286617582e51ace4ff46e9484187de0fc45a5462184de016c35682488b4b0b7c316862f1c3e0b648098dd2898b18bc31883e507c60f5c5a0421d8c5a18bc38d821d1c2d1306317862b0fe10c566f382dd1ae50876262862105460d3c26085a514360b0c50c809f069e0b9417582e914462ed468a8d6f007619fc3678315043a04044208801207e1bca5dac62d0c6203ec9fe811b1a352866161834f0b4a0a8c316863105ca0bac1748a23143203ec0808314943300ac10d8841100218b43158d6f0cfe1b3c18a86f30202286425f8556944718bc31884191446356c6b383890829288e316863101f604749fe8d92943318b43188101022a286250dc4c510921302476c69d0d792126316863105be0b941758dc91aba018404d80fe8b4b081c15188491076087c10d821d005600d433986790d0619fc2d282c305be37846be8de909de15c499445a5976a38a2260c4c50602130416682e505d634d49fe8d28898b168c2d2862f0c56169c2ca84c51bda23b415d8d3f085a1fc2476cded098a18b43188a1b1a82377ca028e1f05ee23b46b34a1b885a18bc3188a230829131626085ed0bd60f4c50d83cd07960ce45dd8d390c5e18c426283f707ea0f7458483a3169513163178631098a2bdc59a83e507462c9a262c62d0c5e18c41fd8c7501ca35842628d98977718bc15e82bb17762f2c1fd83e317224c3462f4bcb977618bc3188af7166a4c341f28b26977718bc31883f707ea0f745e58b089437130450d8bbb057a0aec3178d0f1a2234945d083e3261a3242692c3fb1a23343c317863116822be41f2930d166d343e1f8862f07de18c458483d717974c345a54bbb943634e404f871d1bf62ea617d8dcd27fa0bfc6b04a1b8c5a18bc50d8dd905ea2e5638d8dfa943718841a78a1b172a21044008ba905ea0a8c317862b1776378c37887a70fd52eee17d82ff1b9242046ae4ba985ea34dc1648de4972b081c151821f0436087401580350cf21a0c33f8b95176a0b246a28d111a5a2ea46a74bb59a4a36347168e25175315c424e4a1b8c5a18bc38d8a1a972b38a41648d46943718b43188d4b1bce0bcc6b988ed823e03ea310c4c11a66286c6d88ba9176a23b418c8621073a2e525dacdb10c5a18bc3188bb5063603ec38d8d5705ee371a5dacdb1175336cca0282df1b8d23b66d8862d0c5e18c407d8d5705e636ec4768a239446104a5cac5ed0bd618bc31888ed082a0f345c2c62f0c624cb250dc4c11a660aec6d98a1b27fa355c38f82eb1b8d1c7e316862f0e3d286e15d862d0c62286c6ab80fb023a364250dcdaf05c636ca38fc6e10e3d239e316862f0dc2468a310c62d0c5e18ac3188b0917962ef40728d5701f603340908bb50a5a36f22bbc0a50e39130626082bf1a7913260d986050395130669e82c5098237b2262c11d01f5130669882250c5a502c5d484c10aee131431084c90ec6239c5118a1b026a033408e8b951ada14b45cb4a238bda17ac97d4a1981f635b2310c4c5261e15da262c62d0c5e2ef45118135019a04742628bb48aef18b43188aff141604d4066811d098a2bf2264c62d14322e1c09a80cd023a2e14262c52d1ad913065d4940b059634c4112822b04521884317862b0c62177c2ca8bcb1606287c09a80cd023a2ec45468d6f1a1e35b426284c1099206cc6b590430ec62eec5c583f9240e20b485588ad03961e140ad857717912eee318862b160618bc5e585ed0bd6239c97d8b9a9753502c6ee822528062eec5d4876311cd2ea60dd862d0c5e18ac5e58bbd0a6a40745c89105117240640ed83d907322ea2882c62f0c562f2c872c5bb0c754076317862b179606ec1f585bb0c5e18ac5e5862d220a2ef25e2c5b325b92eee112862d0bda17ac317862b0bbe16545dd8bcb177a2e8429a83cf079a0ce41b2836707a62e4488e818521ca2f125ddc2cb044a17b42f5862b0bbe2eec5cd83cf06720d9c5c587c3030a49145e44bbb8596089416d862d0bda17ac5dd858f0ece077480c88b9203a)))) (q (q (ReplayFast.packedGroup 6 0x320aa2bccab07f23122979c76325e5468624c91a086c3054c1b08348a8ab16dc8b6450f8a1e17eaa29c6930465514636d86fea89f1a2495086c4a89b197c37f544b8db60a826e3c7891b8d020623a8081094d51262a484bca88f038428354458eca1d8c5c854438cae199c3aa54198eca5062a20c7890f0a2e82688c697058a3442a1fc2cf0cae4f6aa1ed439284516562ca85faa8271ca4a09543b8d1e1a442bd54398cb2199c37f5437a1b62e6a9f1c4af0a5a1c3c9f187cca86b1c3c0719358a86714b49cf54318d2608d2a17c0ed028d035604f80d4a4ff03a493f542d852a0f32a15c58d0a1950a681c84a4a84f1a5c1195425a032441aa11c68f0ea945564179154a843053419b541f8c5a11c46f145879206161c2ee541d8d76181c22290d8a44716ec300874124453fae7f59102a8370fcc91a54198ec6321a931c4a724c61292a0bc4670949505602d8092a44714dc22292230c69504e34b8756a7db148c29384710ab54cfe9f6933f0dfd405e317879f202e0f32a08c7390e7630da9b7c65726dd503e14783b6a81b1ba439887c2a81700f40d7540991fa1de2a03c1bb1ca5500e20f912910e6176c8689170a7fb464c21053fb8b8a151486a53d39e0219147c653c381be0f8c41981dca6570f9c98885832021473e0dd83d9239e4caa9e0c8e106222daa9d8d2470a0d4e4e8c98424a66b0c44212533187ce44a4996c5db21c14cae0dd83d9113d4c9e97d8f08a6471dc423b9004a6231d8c1f38423113e21c42ed8906a61b3bcc3228f74a5f719147cf52dda03243ac0ed85db2465317e3b2876318bd309e613873b0e723082613cc270e82330a961c43f0ac216ba945cad90d762a3a92ec62f0abe186c3c98fbaa48b030c0648022a403170c0b89200a1b316dc86c5209a1161a1c5cb51db85021264027433d867a05628e9c5930b4206ba0acc18902b1468e0c6806897cf3dcc7be85691da5165e2cb8be6a31f11d40344d91811a37346c8513b8952128c3459042a26717240d78091075544562db915ca20b37bc3c6832d21ff242c8ad83b4927f157430388ac927b24f449f80228ca71cf439983370ff6194a3bcc7790b021e0286cd2090f01255e22193928adf16dc2b7495592aa255c01150cd831a01fc0d750cb8b7a181c2228741231d431e3b78769069142e62e285450c8d416e3068445269940fe2cb8646a03b189c87588a72027174c9194ffb8a92191c2cb859b0a4217dc0f44f498c0a4b8a797c5bb26453c9e0dd90d897af183c5eb48898b76474a2dac5b51111396e3a18ffa9ca70f8c88a4e2d854a4cd2714c40925853896302928a9c3b06cc85c43b38d2a0eca70dc18b2781385e01f93b09c17029414c48cb832a497210fc40721fd081e103821e806700cc465472b8e56199c33087190e5a1f826f2c18b1bc911962df84649bf70dc499845738b8215ca6f7c78d07b648ca6f4c5b71bbd374e0b18dd29bcf20cc0ed4de583ea44ca6f1c55f20b5378680c86290f1243340dd8589115d146e2fd80a70a3522fe29d84d9117e2f126efd1e50bb6432a6ecc1c10c621e6430e85fa9bab07040f44dd38bfe16cc94e4dd1895e4fca6e4c5270aa526066e489770e7226026e6c6630cb61b126e4c7410e76275a6e3c743218d37064e586ef12dd36f621e844123b536ee2df8613222136662208669087e198c2a48d989b6710f422086150a9e13ca6d8c43d087e198c32d85c50aa21284251808f0d8935b62a68d6c9b5f10f4336865b0b8615d488881770ead15be39c856e9b5735b44e04d998e2e147a6cac7170a4d364e13d82309acf1c3c4f848c99c8e359c4648f2704ba394a6c8c43d087e17242534d8da7a63d926c1c3f30f9235f62c781d8877f0efc2fd4d73905207426b7c62f0ac210fc6adc76f1ab522fe44988be9adb10f421f8d6b811a17242514d679c8e396c79782531e9135862ff93b71789357613e8d149ab7063c2d74d57a1562f5a6a9c32d1df91ed64e789c5088a27623d5c0e9097214822b7c6090f5615ba232c6130ae90ece2b8846487630ecc2ed83b08f5b1eb42e687b49a9f06140eb4d478c7243f40ed4315862a37646fd82f71ac134b66f68d2d1bb9331610e84351b3d119e023869108cd08766a38ded198a36dc6a3821d172a2f946628c75054a349469f8ddc998b0e9c2ca821d2042177c1b5857506da2e541ce8cc51a8b360c70d85691c153316317862b0c62331465f8b45261e315a218c4311b452e163178631170a351499583ef189d352e00480fe9a8f130421b8d9e9a8b18bc318932b170a2cd26a0c21504260f3a69fc09f262134e6097831e9a6f423419b4d358cbe0a72699c42321421f32698c30316d534b61528db69a53003406c4d259c2637b41598db69a4701149e14d1d8cae08c268dc1330409346604f82989a2b1a34688c0450461343e09380fa99231c8c19b4c759a7a36dc1588dec97971a341418bbd807e08c25ddc0731753201c41f4b978cbe1c0a5cac4190981239e353824a85ff016c125421d843a093c317863105fe0e744738247048a2e5c353805b172a2ea2473c39d05fe08743178631172a2eec6e9825905ca0b6470e8e1f11ce377a5ddc2e11ba12e5e1748bb727f52e5621484149083423411142ff85fe1302262c62f0c6213144208b9685ff18b431782ff172a10c489d4b9585fe) (ReplayFast.packedGroup 6 0x36b67ea84c30b8e33ac8f893f50c2a191c294854119ba299467b80e12332321471b855f0eb2522c6d6519981c216f43b283df030a17440ee4e3799ba18bc204876f031e4a4c2d786d90d5611f40cb83a11c6e01bc5e64fd587c6366a514ca2911e93c5e2a794489bc3038418981189b371cec20f8875116a28f4a0185cf225128f62c19242940f53f489445858c5e1dbc0c792930a2314442d744c38b0a281c2618c1903763f547298a3c8987281c3068de109862a8c2dd86371172231480c886510f653b4503934b098737843068fd5140e18a40d992a11b361e242619407147137865038aa50b0a3c5c3848529140e305ca6f81b30c1a21c44398de1215646640db534b8b0a2a6a261c5bb0c6e22e445d90ab21a2130c0e74fd588323f543f952a18b0a18345038c150b7618dc8b1c8c510f6458a261c60d115e130c3d84fd5940e2a942c28f17140e305c1ec90a503661c242a88c0929be44a4a8088750b062b262c7934a940f16147ea8a071592525457785bb0c0218dc462887b29be53e45264ac9a9a6281e7ea8585254252f4503940715914a8678b85850366183ca4a92a09fab16147ea94eb292a2bbc2dd86010c6e231443d94df159153ae7ea94d38b0a183ca4a94fb29a542162ba90852239534e85281b3195232041ec94bf083e53ac7804fd58b0a3c5c38485511faa2bc4a5ec73b297e2b1a7eac5851e2e06cc3078fd5254332b41ec94bd03713f5685285850e7652fc78692a11faa3c1ca6983a11895466626181ce8b0b53d42c294ff154906de44890d12a0606dc3d64585a9fe53c478b858503051ea61f181da8b0b42940d9860d0c521c242df852929e61cc483c8dbb02b6110c0e6881f104a20a444989052a061ea460484090ede4a4c3858585233230caa81c60d0f62175c26754f38e1214a485281b30c1a12fca818c0908121dbc949870b2a0a15140d98c3329e628eaa82c555233310243b792930a2240140be9198aa0742940d98c090e12154430684bf2a021de447590ab039a056ca31818f27c1540661586bb07422de2954c0e1095e4aa40e754f3816a03840e794f326b153fea78949587c61ceca4a841f29fb21d4a58c583296153ee1f18a26a9f30f8c88454f7899a1222a78c18315e24294a7a94f1190953d620c87eca9e720a444d41b9836616fc20f912910e621d42c790ab116a1dec0dc81cca9e33c5c38484090ede4a4c1f1870b036614a420f912910e205f42c68895200a430c2888cf6a9df06cc7294f1387c63c4a9fdc58327f553b60dd83d90f12076c21092e185ba0eda78bd2e11e2e536a51bd407146d53ae4398383215646c477e54e982b606ba970c75929d23c5c61f85b70e824b84a728ac8a9cf0f8c0ec418388321fca0bfc60f03661d8c1f3929527f6107c87087350e7e05fc0c1887110e621d43c590eb215622d43e681cd039e1dfc34e815f015e46d2a72c5b70e825392a62c44309493c5ea738c3729d6539ca628c7908321d6439d8f16a9d73404a73d4e70eb253a639c8f0c9e2f3c5c3f654e7a9ce1d0461f54e7987e16dc57894e583663ff2a71c41929c318cc3f94f1788120f8c78b54df87b2107aa6ec3130845536e651948b297d194e0a68652a99b0f9ca6654d99026045aa6bcc5b184a32cc3b290caa9ab32cca0e8ba6a9a7534c35d94bf1739534ea5f8c94a9a316dc303856aa99f0634a2d54cd8ec64c442c194b6a987530c99c8c3aa3ff1dc48ff54cb857e035296ec0df07f64b72a64c76f08124a4a22fc69108bd52b606e94aca98f039428354c1a2b25302a62c3df030a5252998c4710a8e44ea94ac3e70ec64cc420f8583252a21d2a61c34f26721d0467e54c191d24452a5fc1bb07b24b84a5ec58322514b861ec81bb083e44a4a588874a4bf11c42a285c525c2128434a925f0f851df62db877ca94f40b4a538462a9770f9c18580df08464b7443854b986061072a5bd00f0ef5464e1ec91032326107aa5ac6e5097952ce07d8ec0a7870c2c0c293c2a96322d492154af836e135aa56c301028152ae2df9078a917522ca088c3ea953171423885450945418621f9060a94f1a4416754a59b764ae43e154a38b7e4e04a3153fb8ec64cc2970c54508e2171497093faa4bf1a4434384a09017202c4014781916a222c3c0925f091106e60ad873120f106de22187311b75015e2a48708800b015c0db81b9000a20640b254a1895e24faa4fc3e707be320aa4ec307178d526e1fd9212a9331d3488e549786164f0aa4ac60d2805524e17e8f448b0b12bc44a88af0b0a430a1f9c3f319160f9c65543f387b20fcc66554918cba19bc3ab548f87c60fbc645548d808a509a950c655254121b64369102a91750443a08d00a9131ac4125544d8caa5132a43c6630cda1dcc96146c38cb6198c3614d958cc610fc33484411b29521632e86650d89520e9b787c2a9031d94a3fc5b724a951f604d947b80b203d26e3c5b71b8d49be026926ea8f312bc49f890aa8ef1d8c3c683f3238551d632b865f0d8951ce1b59471809208ca1dcc20b041a0ee2a37c049286151b604d80f4a8d7054c1a554698cba19ac38154678d4a422aa32c245048e019435854638b7e41e49058464a8c3126c01e8462a8bf1e6421483caa8bb02ac150545b88ea378a26cc20f04260b32269c4d30b961362a2cd0eb2465515ea2b83f307d6)) (q (ReplayFast.packedGroup 6 0x28d2889c3012225541e560852d157d541606e8146a26f1d9489b908c836f001466681b727ea1fcaa81c73b29ef22d48ef54d5916a1de2415c5bb10564a828b6d3e1004544de8b688e8a0b74dcc8294823896e44da3bec3fb03b506de0028cb70fe600140db88230b6e1df4a6a8c5b0eca416a3bec7390c1a1df462d4b958b2e2e54251477d811a15442db855d0b8e18a40c287650ff21dec35a877ca9ab0014659516da2b2467a0dbc005074206dc23f88230e7253520dbc7f3036e001441187ed0b6e1ce42e3818f0c1a1dbc65990090aa202342f085e50bce0e740d791f302b645b47f988a111d624043bc86b5094a012c0bd815315aa451c64690798ede1024949839724060f42411c1b7000a33020dbc005196e1fcc3848551000a06dc2de8cb2836f00143f987ed0e1215442a490790c1a2b540db8cb30c5232f462d846b23be06143b288e911d6229c86885d30f5d06de0d987090aa214a40c783a10ede40149f0846928c6056c659860d0c2616fc5d386bb292e1e0447588f1104606dc44694f703a141e62df87310e7641e40bb8c248efb1df44748443114e11a425154fda402008a8cfc18507ea467aa73c6910d1e4442a30d14918b550f639d91de902306141fa8811229149c606e92709137226c41a81d6a0e3150c83853c18e6215e292dc4af24b54d3635d8ba6a63b32542988c9ea5574aac47952f788a2445c2d752f192064aae88794d2a26f153422784f48ca744dc978890a88db181c2db855d030a1d9431486bb283a4234a3b92ab11d223ac236915921d63fcc1be9233263a1e2c32952f580b2008a93ec5b725ed49e62db88fd8c121ce48ef88fd220542362de92789043108441081ce867b070c19e44c3a4fa13d2199c30b14c9001684683330366001426191991909464e3648f068987001426183a7232546661ef8185113d464e1838bcca16b153c38450a38c1e02e40e7508d800a2bc268ec045013e0afc68e829c9f8b05f4a734e4f87b24f7a0a2c077248a0512614c609157b1ce48814a07940e107a470c7311479206e0a6881a90fb1adc8da48418cb6008a1bfc4b30a8613e2014c6790445001620c87f306fe00a4261834f108200141ce8aa70e7230a2420c37f09860e7442090a31569210643e85c70c2a191c2a0852923e2130c014837f073a21045538ac113fa466455e487d86fe21f4261837f073a23840dd83d921462ac42e3861302ee119488e869528c206bc0be912891c300a41bf8ac69083210443ec70915d121062a8950486ff00a430890a50366171c261837f0c2a4fd4323854110821ce41ce8a43189653f463948418b8e1854323854127ea184485281b3073a31e45218c4b18e605dc88f83d901c21cc497a437f89860dfc1ce87390c2242948c98c4a8e971514639437fa14a130c1998c790e1218442e3834f0c2605dc232911d0d2a1cc43a5946124020d348c9950286670e74261402989860d3c01483331082001639c86090b6e1574314876507be06148ef934d261223a421d8037203245644538fc503ba0dfc002484189860e7455a433380521ce42db85c7098606cc85290b502c205741ce887d23e218549fa86470a823c3419983a711c10cce1d682a3069e0e9c1b1836d0d923bf476f8f07066619e442048e1971a31cc6338a4311c2393a83dc8e12782288243ec4c3005206cc852887c972b110c86c487d8ace1ce42db90b502ba0e741d68f0d069e50f41b1836d1dfa3b7c7848333109620dc43e86ef18dd00a60148ae920f600a62618b950832157c384861302ee00a42a587ed08ca1e7c26d85fb211a54161d39504a11b070c384817708ca139427385c70c2644741ce83ad214a0d3c837836d1dfa3b247848e7b1dbe053419982b7211a21f283dd0a509860e7463c402989860d3c1d681770e12184c2e38465223a1a54a30839d240241bca81836d074e541424c8efd1c823b2476f8f07029a00a433c826102d241ec11055058d924a2c783464b866e192c1115503a14a3bf47208ec9109e0534014881b90362142a80c7c529e953fe05981cea9fb03841ec92f5a2064bd40ed54f380c203d2a78c39b049153b69c080d2a9d70394572404f88ae00f49c09391009d536e1838a8ea50314ac9405249895e492426854d38b764a82a2ac60928a9525e35d8778a6eb113c04693748987106426187eca92b436c5595449a01e1de26d6c609220528de66886bb176528d60668148898736b461f84c3030528ce0ad92fc8987130c6d68a33146a30bca24873918264fd451b54499b5a28cc51a9448a7fb1e249fe87aea07f18542a0903f0ebd512660b94db185318248c94a358e12130c6d68a33185e153c60b9407147528ce0c18dad289228cc51a8c2928214d2e1858a3a946b51246d684c31806429454f4a33898636b4a248a33146930b62a08646946718548f885c727ea191c51985290a825252614d1f10e12153c2a087090a525254519cc01278628ca51acc03030a525c51a934b0b6e16f46168c29297b15443845495981230cc8cc8a3aa8930f8c2048f00a807414c2fd445988b236ea9a5c3df23be403420f52a5a3be23a44799019221e3f142e786369b5b36b40c152a18c0618da921c603214f16ec8534dad9b5a3f5426185c719d64fd430a86470a8232b45328cf703760f64a6f80e1254a21c271bc7410ef1) (q (ReplayFast.packedGroup 6 0xc048624969876654341d08ab492cb21e488793e890c31f8c576485b8ec6218489688a9121a404a2c8c2e51e290ece42d81b3076606e42de81b70c52262c5558965288a2e345e78bc7030a0f7c7e886170b8e191c7ee88350a92174c2c8846b1771259655581b910b60ecc2de839d0fe24fd44b4896516f22f3c0bf8bb29557262c1d98ac9036d262e4c581b910b60ecc0db863316e62aac3f84b7390b6237c45c90191fa20ecc5c64aab8c5e237c462887b117642ac30281b308fe063c3b7839d1556157c2e193e10a2e10942d7807700c6444a555cb7929ca2f024c5c3b3036e262c5554ac98fc62f1a555cbc70fc62e748b48bce954318cc3f8498b90b606e41d985bd1c9e2e724c4c5752416447242dc3b3151d1dd645c88bd203222d442d81d887670ecc0d981b90d7616f43ba495d92ba107a1d9c1b907661aec57994db265525768948ac910e9256e3b1885f0efe173494c485f8ec6470a1d9c1b90d7616f442f83b286ff187406686fd06fd0fce3a0941c876706dc0dc86bb08fe0ecc364895b07e60eaa4adc7e30b7a2fdc1ce8fef15d90ece0dc86bb0765217e0d9877587c60c1c42f433b86763f4c3e143f388123c4a1d9d4db239e2b1a0dcc1b70766185c9fa87e3201206e41d083f312b625748528c61131626243ba8c0092bb4294634495b874e06e21f9c3b3036e185c8048ad883730ecc0db81b90c2e402456c8bad1542185c80487e3073a337c1f3876319aa0fcc63341b9836e2fdc1d993f50fc6185c8048ad919be256c18381b892b7256c4ae8bab16e61dd69fd817e83730f9ca66932b0eea28dc30781b89183429464143b387661fc21f9c5b707e50cf60b7833c87e706148aa92cf262222d41c0825923510ece6d18fc507660e848528c7e87673f140d98da30766172404681b707e61e6483c88c1272e52748cc945b031e10240d78aab02f601241f18da11705433e0a081490a8e03fa460c1b71182433c8528b8aa8b731dca728c06a72f2ddca728bbea0f306cc1ce949d233231fa7e2caed1b473f143f84b839b462e0c7214fc587663f1483c5345a02e008a7e2c8df1172406445d90ab036602347e2815b099202b41f188cd295a076a7e2c1b30b923f140d7525d830a0f7c0ee4fef87c6536c21188791fde443c0c2951aa0f30ecc1f9907924b9013e2e48175009d4976a868ab4a19f093c1d550798b9202340db8799031e0e841ce8409035e056c4608aab02f6012497e85bb20f229fc8678a8aa0f318bc1f18e431b422e0e770907704a63ba2555c76f0aca05440a991f320f123060c784090ede1b7c94985c91ade18bc3cc855f0ae6186c6f1945b27c247cc23990530dba41e41a086708767336c3f883b3011601dc04183f3036e497455588df117240647e888c117052aae2dd8aab150a06141ef8fef233549761ce925d0a2f063c3b784090dbe4a4c31787990abe186c2e18d6f0b5e414c355847d0a2e17ea1d9c7f107662b6446f88b920323f4463343b387e606dc1ce83b324bb2b64550cc2b29ca33521d9c18f08121dbc36f839d0b76170c90093e1154235bc1d081af0d920eca36fc21504220e5a1d9c4090ede4a4c2af862f0b5e1aac36c815b0c361e6492e81430a8611f4033839706823f4c3e1874d076619c436f84faa4bb10243b792930abe18bc2d786ab0db2186c3cc80ad24ba0334011822d00ce0e5c1a08fd30f861d3433883210dba051c46481b10a5224245424aa188121dbc949855f031e18bc2e185af0db206bc0ad83a11ade4f8430d87991542050c0a380ad24ba036416482bb0f860f341e381b1268a1d1c3a6821525764fba9a2c6c90b7624249458f189543170c2af84090b0a154a49ac76529824d12411c14102920374294850687e7545449a83f3011a208c55090a507b206ec2e49129083e05f44398875035e42ac45a815b221628f4305860f0e6231dc84b8c6c95430f640dd8ab3030a44a2411c3f307b206ec2e4808d031e06bc0ad8aed083e21c443990192156076c88581c901ba183c05681430a9a339a1f9c5c9011a2b14550818f104606bc1f98cab02b64bfe20f876321c24a9643990ab22352a8656290a51891208e31781b3134a172404681b7031e1dbc1ce81af182a056ca728ca10c3648049f08de320c24974550887321560734307882319312a86a47841e926b54543f8808d036e24d40dd83d9298e4bfc550950d297e537c51387310e823f7c5588601212e2ab2550c5bb2a1617fc302860115422a6454f93972549542e1ec81bb0c6e3f7c45c88bb203242ac93381db15320374a8552ff8b762fdc97f551b9f822ac297fce4f25fe0f640dd8ab10bfe2b02a63c93507b206ec2dd808d07420e747278aa5297e537c894873110e221d443c8fdf0b1e219445a910f0b9a1dfc31d83b50d6a14a419584a520724c4a49ac1b7126a5434a7d8aa695833f7c20f4abfa1fa237a49ac5bb0b9202340c781af02b6546497e8935219e2b0a49ac9350b9235bc3b7818f0c5e02342af861b24024f846f1945b23e611a4011925d1582208c55f4ac1958212fc300863711722254a8384af298d54661ce8c16aa2f0e849455515992a336c2dd8e4f15b1544e3a894aaaa231cc4a55550f87362f820b0c161236949d63a39274aa1b16ec97f550b8c0a444c21054eb87c653ac0ee5509842a084c1e34a358a9a) (ReplayFast.packedGroup 6 0x22e21f9c6710f4644fa1d9c4af01c249a20dbc8312032226445c93a081d3037c968408f836e06e41f993f5011e1fe4074806b01160ecc61181a527ea2e9435d8ad3091632fc28bc74121ea45843bc448ba7ea2e9435d89b1136618742e1911f0aea1cc43a3874d0886122c234846b1976150c3af92bb0fe10ece1d980e9034a0fcc2e1911f0e6203a4045808f0b7a06e49a68ad529aa18149b4448b8b7a1de4805848a81d30fcc9fa81b9198e03a41d9c7f9203903a60dc8ad503720fcc04785bd240206dc3ba85170766056c0ba80e90366181483c863481d314a44608ad5137626dc259846d26e602b401180e902850ece90085c30c3a165c88f873107661eac3028ad48f57218c85343b38b8615d421e8529118226dc3d583b28eeb0e8428bc7f9075606e4047934d08fe1b243fc85bd036e0fcc30e93f5031e145c294885b0c0a18d43f88da91b4e22f43b787751982262e7fa8c248eeb16f42e191211a9d145e0c781b9011e4d3423f86c90ff216f41f993f5036e2b540d986050c6e1fc478c88bb0a623fcc6128cbd21ea1dd42598cc107de4dcc9f08517191925a67358f3f04a63d6a431c76518b5208e4b4890a88db181494d84c8811f0fcc9fa81b9011e3184046854d0ff2208c4318c2318b232fc3a085b723be23ac7f990f508d9218e41187f907e631842a6808d011e4fd40dc85bb08da0eac0d986050c6e22e445d90192156218c4abc15b1c49218e2e4808d2266165c0be84a91316075a411c3f327ea06e46638c61011a17240c781af02b61fe41f9854d011e06e42dd8ad50366181431b88b9117622f480c90ab116a1324056814301ba075c2c78bfe8ff30fcc9fa8f1288db17243148a9d15522b445698741030a1d942db85ff24aa1fe40ad86b51729023e1f981b9036e170c236808d1ada153484b844f23ce26dc047446d88da0fcc9fa81b9196231442dd914b159911b61f981b908da1534659446d8b860e841f98c61011a425c22791e687e706e465b882310c606e40db83f312ae1f8c62f846d21963302236c957036e06e41f987e31046218c6608ccf18b626e44da8c2507f211b462bc3a7174d0fce411886303720e8462b8cc107e62e9a62bc39d184916d60ad85b4904706e40db88230c2e32d2629c5a1031a44f2431cda11f8a06dc0dc8c5712ae1f8c43188b5199e455462d48638fc6333c2de847f18b606148ef88630e6232346dd94ab0f32012c88a495798a6255a7e2c1b9196e36840dc8fc50fe21c242a490c511d222548898ccea22b186ca525113997a1c3c94050c583720e846d085bd218a1d8c8e58ba6a18b3f140dc8ccea02711dc2d74fc5836e06e462987e3198d36860db81b90c36208c65ad0091965315e5fb8c2498a706e46d08fc52026315c629926d1969315e8098fc51b4218cc41181b90a6e18049118c570b7618d445c901923c22b42809cfc51b4218cc411847f1e2606e460e94d718413f166d0863310463c4c0dc8fc5202632d45678ff59fea3f02809c1b90c663c4c4118da11f8a488c6604fc58b76307461085370c02111431a88bd074222d44458b710d763f142444da1837232dc2dd86010c66208c29b86350372368445c901915aa06cca304da1836e06e4319882307421fc430d85c3031e157c317876f0b5e11a49a68cb70b7614dc3008635117a353e2e1878098ab1a94362482390461fc24c2c60127c5208e41189578372331a411c1b9104602346594823904606e465b48238b763c4c0dc860120260e844118cb310b606cc31b88b911764064855895702b6132405680b917ca0c640a481410a5203746a7898492af18042dd8637117240640dc91332292255a5ffcc25222a33024c2cbff1112315a4abc8bd116a22ec7f98bff18ae1d04a6889570ef1208e0dc9013074218042dd9201196626140ad885b036618dc45c88bb2032225485584c9015a02e45f28319029205042a380dd03ae16340c28c55095e208a4c2c1b70c36013c2e1855f0c0216ec78981b9226644742ba90cd02fa1cc421e8ad5036618dc45c88bd203222d40ec877b07a61d946d0898520a64d1283cc8b920325182809d0131e2640760dc8c2515aa374c66050138b863c4c8d5815b0c0216ec0dc929d15a93fbe45d90ab1c493f162c5877e9e27216c0dc8cc70c0a16ec31b88b920320e740d981b928c1368e3b2919e9b43163c3b28c4503b131a605681c8988b0fbc6224c61837232ca600cfbb01b12ee639892ca975b11ac072850a811f18742a6808f212e113c3a384a50d7e48ec9644baba23a15ec2e0902c93170a1ca824969a2b60eda460c53119790ab61568ef090b706e456a43b38b864a342ba845b004508de015867f044106e642d8237076606e42de90a5131625a446093f518de321c6048997133605fa460d0a5011606cc5d59129083e05f42c78879221e237ca2d88c10b8653a45c14baba14a06cc1f3949f181a181446f92fd29ca22e445d88c502b631f480c90ab10f6170c21281af24e2444a5c1d0e116e74a9420f4ac982a62aae024817a931708dc85281b70fc625a4a7d8c7e92d30e841d94861882a3c0242dc3a7076508de1d981b9036e25a4430808b0b7a11fc3148aed15e6185c9fa85c70ec60f9c1d08647156a15240c28ae508d6407442d887111d20e048ef877f046e1cc435a83a7154a4454574841d1b76))))) (q (q (q (ReplayFast.packedGroup 6 0x43340ad8177073e4fec57f8455121252f450c860f0c2233a250cc1fd011a0c6c51a94bd08ae02b49009245219a056c0bb839f27f611541d48aff121206cc63f81d1103e40648ac818507ea077c6d18a18921316ec54481b312112a2654486010b764e8455b8aaf15320394257873b0c6a490c45c858b25652a7e2dd938c95132b8454f8aad0e761d94921445595fe02340fe831b2402115c92293fb0b9243340bb80c9018641840c683a927ba0e7c0ad80ad297a28d429481470952128c06e80610d6a115457785bb08da2ca43b2877f11d24564544852d1b462a1a544cda315112ca6557852d155913260d9921f09912bbe5948c8117922bbc1fa8da3030a06cc9b24b2996522e2c546818507ea06cc30881df213a0742594c55f1696315257fc08d03fa0c6c9008457248a4fec2e490cd02ee0324061906107524f741cf94bd0abe28d480a93e90a52051c25180611ff22bfc5978b1f16c62c0c11c873b1e9a3ca412e8e5495ff4dc45ac873b15fe14b457e940b16512bfe5958aff281708e47ac4b5996b214b45aa53fb8a8e50ba9f4cb6127cf2d4c5b385bb273e22f445a8b31287a2c829f1c605099242ac45d8638a02b18c407594652345115e0fe808d24020c6c51a85c9028240541d283a908ae4074052906127ba0b5c36d86ff08aa513484584a6a7bb40e4119868d094d4e86578876524861cec5524457811a172422b93e102ea15e4a279376a4ef06cc2dd860524ed4e5e39d9242a68b30e49b38ca6a67316ec9104d478366351a80ac08d03fa0c6c0a48551028217242b9861b009e2fdc06e92010abe0ea41cf823305ae0b3480a80a51bca1f94011818d00c24a4c5c68bc7160a16ec0c2933924422a4a99cc5bb1e922a3a949cb4b28ce2322943c08d0b92128c25381210d8a1a9c8d150b183f640227ffc53b016e495440ac815022d34c685894aa986b1e7c43184b30b3e13e428a9292981b0c1c6984885910a11224bec7630eca30324bbc9770fca30fa4bbcc350b321f9c1cf81f5031610140f585f30c6225dc60383e9075251949a28f5092ef25f43c48c350ec207d40c5840503d6179c3f28fff0e724a1c6d78976a50f2a9461a83a9080a18440fa818b03d606c484c936b0b761d8431b88bb117a42ac45a81cd0efe056c8229287219a02240114c35954a1f9461f9397073e1f9c9d08c07186a4ce43b2914712024eb645a927ca7434e5ca0891dca72f07d40c5840503d617e43f085f30bce42649b586310b864cec2d786d912fa4182420c20f108208ca9c2c03f26d31a341195345980e08e45bb53438aca157c0bd533b8b8605d4a05532b8e520d1a988c7db1df54b7e0dd818507d6077a90bc60d016a485c98152d186e251c2964c053004e040c03952a5a6760124a29823305a6195c94ec0a505414a6e87a8163114a20a40e45269801203e2805d2692015465e0e0879f224a489c1e64193a7124f9c0c981f0920f170c8cb46e38dc60a7a44fc78507ce06cc44f84210b1e241a881c611215643448f7928f22054a6640f88fb23de451c947c15b2a214a262e18619270a447a938c51f0a4611e407a526d86da509a934d26927ba0ac474d5269856e0acc745500b9e72402c9ee52658d624aba40bc7670701059e40b8166a4ab180429d8638a48f18943009288a09f45946f7480f895e14bc0718509101e413a91dc1f70316483c905521d8832023a889c3d727bd42be3b787e09ff703bc7fd81fb0bc6179c29085ab03d1302e0c2839f181534ce69987c9121a244445590af0baa077a699c5db0ba603f40ef450d8f9a454428647cf8e1e0f941858d328b9714d42bf88b92226172a2c6c1dd03b616342c785d90bb614348a887cea417062c0fb81ee87230e445f051fd858250c28f3c1631ced3ff60da8ffca39f1b6c83a51c38b764d0a87ed26721fa534a8c0c60511ed3cfe39c91dc9cff181431b489b81ae39fa3fcc1bb07b2076a2bfc89520321fe20dbc831036e22642bf850a8b9718e431d85cb113535f679f88b91af93fee0fd8ffa996b070c65a4ad38b662b4a866c5c921994586372945ca2ab157c9d651398b7a44e22e8c5330ba144fe295921c9fd7180c7f592a0a27b4b7445c4d83837643ac80c878d1b05448635690929eb706147ad4d7d81c214d46be863b0b9e172c2bf81db248e511a88ac0a529e5226e2c1889aa227173c31c489b81c2226c28447ab81c214d46be863907a622e43f09019112a1c2c3d550c584e20c9a83cc53d27d135f629a86391e7e22e2483c90710e11f2e80c90eb0f961f342ed8d7ca03b0b4ca2982cca0170ad47424fdd8d1e1d7275dc441087a13ea739ce73021e3aea7e2c5650ac60d227b6c0e518e523064608cb29eb71d9c7ee4f3f912a406407081dd03b616348fe4f198616290a789c73f2369300e60190a918d539aea68940d099d1aa635487729b530114a6547498e9a1f0a19dc33b0e9219c43a7833a9b4f158496f4d4f9a9e32ca6d0c6ab0e3135b67d38f6d05523df26a7c53d14a932d619f81589963150c630c4b30a45317e37e87c298a31d048ef4bff87b2366a5cac81911012b4e2ff856a959b0c445ed4a9d8a6a31ca4d8c31106262daa431c62d2301216e44a90190bb6175c934445b88b615d23d5c7ab0a6a49923fcc0e124ca1eae2c6850a81d306ec0744775896614fc947448ba84a) (ReplayFast.packedGroup 6 0x352c0bd472f811a1544804814922de1a3e064905d0f4912461d48d9109220dec06181fd011a0c6c51a872f01921e940ad868f075236441cf83a503fa10a42558c39011a17240fe87e90aa21f9c0a3913b01ba11a4604897d186e16dc9848c191646302c621862907d634ca347c1fd06f60ea46c8872f0f4a056c18d808d146a030c24880ad019224241cf84290d1e12ac49a87e90aa240240a385fd01ba259c6358c711b8e311a4b3c967193a4d0464b4967a6ce1d945a7930916a924d66368b51193224d467147a5811a172486681af03124912347c1fd074a0e7c1d48d91085212ac34787a50fca282c4b38b5a94174c843b28c7e8f4b1e9498b932118ee32849838cfe92cf31dc67e90db19411a3e04685c903fa18ac3f4855120121d640a3913b01ba16ac23a896714161cec3474a0b9fc632949b38c7a92cf1d0434749098b9202340fe83a5073e0ea448485512012051c89d85e70fce10a406e85971c36056c5d98b7912ce282c5cc496792ce282c9b38b88941751149904909977e2ec45468b771736181c0b190f5036a1f066b988a48f2f0d148868155035d1cbe1d283a90f2e02340fe831b029215440a0839f09221cba3d2cb2f16a22d6c5b2876726411cbe06e872f16c11e5e18d81fd011a050495291c48e5f4d1463f469ba8960b5a347ce191cce3df413182571f463d64352824a8c4705440e34573a89a422a248c3a90b7607f4046831b146a030c1bd8d91092206340c492450ade0524294814101ba063c0c5817d0c6a22e445d91591fe615cc311927721ea0e94590462394f62a3c6d18ab48ae72d7499c8ae88adf17fc300860515b912460fe808d063617240d784910192012416b808d0b9207f40d78491000e012418d80c900120b3436d84c983fa02348678de50541124e052901c892312440fe808d0b92030c0d7815b073e0e9418d8a35154a2ad456f931f15d1124604681fd018617240d783a50ae6195c249817b09920c6c51a80190caa0e7c009824b02b61f0424888c920721f9425285290f2e2422248c08d03fa0c6c51a80c30ae6124c2e493310cae0e940d7817b003212f426487c10c5e05442b2815b073e18cc24890390fca129430f85290bf61cbc3c180ad0282037458286050c4606cc31c88b9117640640eb85890b1e06144568c03095e2e1a248c08d03fa0c6c51a80c30ae6124c2e493310cae0e940d7817b003212f41bd8d9109921f04317856f002605442b286590c661f9430f87590bf61a6c3cf87a509223fa22b7c655073e0e942e481af02f6004c12581510aca19647dc815b0c661ba437d94530d1e4a4c30f85fb0f064c4c5bd856f16e913260a8831b26c607a426492a50242505a3e0c5730caa07f41cf83a5011a17240d780c302f6004c125801909260c6c51a815b0b761f043cb846c8f83259c4649039094a14a43e04967a88a2c0457e932115e91f065ae8889164113260a8801906364d8c0f492a505420484a1482ce892707f41d2839f011a17240d785730cb2195c18d8a3501864cc40ad8d910c660dec35a86870d1205ec00980190aca054425e87c112ce124c0a3814901ba02b450587a50fca10a49b584c91512181454f897d153e222498c4a8994f62a9457985bb111251dc56144c995121324594950725be20d448990bb15e52a269b88b6916ba2d4c50cc76326411326236858309911e960a384bd0c66187c2fd87a5273a03fa505cde501fd259e2e481af02a215941cf85af0d461f942b286330c3e3fa23e0c62f0fd617ac2ef87c28ae707f41cf83a5011a17240d780c3063628d499482330ae611cc25384a30d6a1a9c29489670d4a18bc5a587c10bfe18045d749678aca05ea3e0d445153d1e5e05690ce8e5f0e941cf87c08ae707f41cf83a5011a17240d780c302f6004c125815302a2159400c8233063628d4994933102b636441bd8573015a1e5c167896723923f3c3629293094a129c29481210b52168c0f4872e92cf07f41d2823306361e5c167808d0b9206bc0618a35265218cc04685c90852422c25385a9267e1faa3cbc1fd074a023418d8a350b9206bc061932902f600642b2815102a615cc1cf8013049608cc99882c3015a07f4046831b146a17240d780c32652056c1cf83a51b220dec36288c9094a129c29481210b52168c0f487970f831f04484d3e327cd1f069d08a808f2f0e7c1d291c90e5e19c43ad82970f2e17f43f287c114d22a0453f8a8b126a2a0a3e0c39f074a16eca22846d214e2bd43a08b008e5f0e7c333872f097a1cc42fd85fd0f8216ec853876508da2bda3e0ca8129022a2a2b9c23303fa023418d8a350b92030c9988d9106f60b5c80e86c50db6129c25e86710dfe16a42d187950e5e1f042fd4457811a1b149bb44558eca2042061c0c306f7083c10886650cba023418d83a90d8a23244b340c381860ea46c843159752081a061c1fd011a48042af831b146a172422b80c90186491483090cd02ee0ea41cf93dd08aa15cc30d92871ff21e5c161837b00c20c521bdc1fd031a0e7c1d490cd02ee0234900855f0b92463c94981210952422c83686610d4a0d242f68a0b06f6517c20b8e1e8f2f0b3c3e18fe10f2e0a8218ad465176e0c5222ac08d03fa0c6c9008457248a4fec1cf90cd02ee056c05694bd146a2bfc22a890915da07f418d808d146a480422b80ad248a)) (q (ReplayFast.packedGroup 6 0x2d478c88208c7b18f46ab890510f6470a6abcab50c22451c8b987310e72355c6044587a7ea31bc28887a518e612bc312818b03ee2ad47e68c4b036a1f8c64287890c223db463c94bd27c2319ca3185bd02ee30248bb858722e53db63c4855d0e7217744818dac98e32ad447d9299228e1ce463c45118a222cc46388f6d18b547d60d980b50a5e4aa27f7c3b3103d3db655a94ef148514465988c7118b6144463f81ff1dab1f8c0024c718a221f9c63f45a981d242749814511966216a463883a5181214447b687930f3e3b527b6c7e108021f9476acc4b268e3212288cc0923ea2ad430285bb1cfe22ec85581b3039e02b48688ff518f2170c2af870b0c5e1cec9a391870f5a312c2eb87830dd210047b68ed503fa290c06f80b5244231bc0be86190966144427c4ed58c0a16ec73f88bb215606cc0e6815b117a22d445c90191daa28f499c81d905f23b9a7b6cab51cfe22e444a8c731eda50ac9104d57920e31e2638cc5b156a53ec598472f874e2e322d4c63316622ad42cc87610b7616a463c8c711aae316c10288df0e5e22f445a877b0e62447430d80049aaf31c452187691fde0e9455a81b31aae47d63f28c849aaf2ad430287a729a64a2445d8d5718dd3fbe7f78ab498e32ad48fa8c5b18e23fbe0ad87e5190a3fbca694c718b3216b43b091f518b607f455a81af075202345c68c670d7631c28fad4fb15691cbe5198ab48b531d842d48c8529a64eb445e45a98c662cc48fa85a902021f9410245a9a3ea16ec3b085a90b322ad430281b3148607f462d88df29ca22f460488b5245e0e9c3bf8b8d0d6a1aec63384a923f614a42a68c7318de12bc397522f811a022c633921ba3962e32727c5bb1c9d47d62dd8ab51cfe22e480c91f514862ad40d987e518b6483e1f192a6a3eb1f9404751eb87ca26128e1cf19084944ee2ab913aa38310b47af51b38b52128a229c5f70bce153422980cb09e9469630e86fd2499466628a871a98ab1a3462a50ff8d2e4b42792ca8315260fec1fb8a6921c62a024b4c1c10f3e102c1e64217842e3c9412d8968842f085c1308968a1db1d8c3e650cf8c32113c27950cd8c221e240da83d510a621c4439886521560edc15781cea15b3f142fd507787ae52e2836c1b32331417604e80d2a087005400d80f8a06712dc07c4b1d842a084c1e84b17962e111458e5015850a06ba434c5630695077e2e881de90bb1e2439d832d0eca21742e7917122ee23ec2c1921a90bb1d941da885d296221a27fdc005161d3fe60028b049fd30014509430fa0f62f945d3830f14a93f8e05380f89f171cec3a08b5e9eb339e40818e3e9e9b51944644f3187c60f741eb8b249ab718bc6ad4f2b831a40ca794c7d90b5d3bb6a2192289ccf399c52f4495892a017423e4ed58c5e4e2494694649b4316bc36e8da098a706246294e678e724c6a506c005141938b63878bee8a1f079c2874e1f9c3e4cdc7168f5e9c3f3cb479c82a91e55371e07784029ae71ce48a391eb28a9352e84e8ce89a6f035c30e8fba9a6709f489a4d0f80fe022467fc02320a650b267ec077011a067c9574ce98c1646ca671c1f323c5326630e86fd1fc1325e0f28d0e833b06ac0ce85ae96472c8ca324c77831607dc6ea4c2d8c2a30b2638c5bb0c0a470431b4c6d82b642b2635c78d07da0cb487f90ba988f06d4a07495b8f12503a386c7890791053e38683e10ece16ec3bd895b029e2332621c3e5144d1fe697087f8983315046304c0b8a361f82289c1f70b8e0654315876f081a232c8fa920b213217cc32385af0a264692601c39b16952ec63b383e117052ebe033824897331d948e1486d8f1221b25cac789065a21b25c4c5bb21da37ba5c3d2d70fc12dd6387924e96b7443c46f4b59807a26225aac613007a518a5a8c0c7019e008a5a7c52d273e491c45c4b4ba15e1dbca0083968c9319243268d3704452caea1d857b223a13bc2e0925296531f6c38d4ae18d4e40f2381c2a30e0521362cd838d15c120ee78083af1de1192e422883b109a192a591c38d20ed2c06151832095ff04dc1934afd831e17248ff4aef8d1a40c2570d057049601942d74ac3a41e105255bcab71df63bb47564ab7956e0bac17e8ee4956f3a9c1728ea2955f034404e81e8951300440048092946b3b7c77982511dcd0d4e1a98ecf1e7a0d547984353946a3b541a98eda946b0d5c1a88f8a866b00dc2264169829a05a218ac723066900b6016831500e5282e7d786451e2907760c281dc92fb1724830802300fe128a4b3c05926fd04960928935837a07a2484c3d708410ece44a901903660eca3ffc60f295636ec0ad8443249207223d2c5491ff51cbe07283e303b64f949d84695831a07cc07581e88d1f02342e48619089e2f642a6804f094605c483080c5245d13260a685690e4605a43ff8744889b05a45ca844c892705340b244918d2a494a1b4c3691f71115e009801901f10dee00484928187115c24883a91b220e941bd80c303fa0c6c214872f078e0a5414b854709920324829945f07961e7c3f54547800e004c0bd90cc88af0ea46c8839f074a0dec06181fd011a0c6c51a85c90d1e151c86681af03120d2432c86610cce115c81c9043059a00242644547811a07f418d80c306f60e941d48d910d1e05242a38141092237941cf8a350b92054c7dc86590cc21b1499484a708ea) (q (ReplayFast.packedGroup 6 0x1c1263ccef31cf60a9c7784c7385461c12638c56914be02cc05b8adc98df0a8c06b48e58ad200dc0a6872306aa2392634c4190821319e0ff808e989740348ef4c47a2e6310e8ba91ee98330c2ca5b4c0b82ee52aa3e5c3e70f952dd630281b501664edc31c4b3180c203e2586c15b18d11cae395834a956b232c2fc924a948708140c59236933748542d741df830a1d9c1fc81de8a1711ac299850a93331c3c90c496592ca108a4cbc5b7127f1ce43b191f69127184499e483587ba0c2c4664825860610920f6cfcd08161e7c2d68c0b03d91eb64128829112624143d887ad0bae52ba418c1c10bf51d2e3a387991f720f2a397c6150a8213d21f9c533245905fe2fc81e8822f186c2fd40f18e5e20c43a58ab5022e290c0788c0907e6321c6ab8c7f0c56171c30b817f0c8e2cc4a0c916918961e648eb8c7707a61f3c5c18c7302c6143c2af8c7890631d2c55a83f3190e20c40fb8c4318fd20c63a5811708322cc4102817f8e960fcc64383e721ba2ad40d9874b07e6321c1f38117148603c4604899b132e40643e581d903b61c2c2c180dd01c231cc60c817f18dd204e40f90ab21d622ec3e485810c6d045e0788c090e960fcc6438999133a50644098c7f0b8e185c9fa81ff022e46ec6378647243a1e346338b311896432c0c590f9024a31dc63c920101d645b2409c74b07e6321c55a8a2722d20f4c1f38c4b166207040c581f303d5045e1f99419190e171c30b93f503fe46ec637864718ce14a42a48c73095e11ac5ba40f18e960fcc6438627156a311c6ab8c7f01e2312c0da878d022e4fd42a48c6f18e612bc3978bf718f224fc4858dee8e5f0fcca7a874a822f1d2c0788c4b07e6321c1ed8d5718fe045c642921321d631c208bc74b156a290c0788c4b07e6321c3c683db036a2fdc63c860b1bde413c48583012156456c0e783b7051a2c32078c0f10e960c1c39740f1867a355c63f85c7188e26644ce80f103fe045c598818b18ee43e409280eb22fa06ba08bc1ff1ed903c66ab8c7f188e1d2c1f98c87148603c459883e701be2ad40d9852903b620c441a88991026244c08b80b518de152c2a08c6718e611aca2385d7246503c63a5833d1aae31fc623841907e6321c0fb8c77233203c48e18c7281e3355c63f81f703161d2c55a8a430b8e311c20c8999133a150407880f318de008c05a8173074e06bc19393991cf1470e38791139df63f5e1d383269edb48743a54f19831607cc6ea4d5787e61d2c3198d46988f1d2c62383f31a8f10643f84c478e9610641f985c7188e290c0ff8b8c988f311c0fb8b310e960fcc64383e725ba1d2c43894dd0e5d316e0d983e7039e207c80c90eb2562163c9084c478e96171c20c83f3171b191c54ec6170fd91d2e3a58c670b7a2a7462d474b87e6321c62d858718fe1fa46428785156a18441008d470c4e47c463783a518121cec8ea909f0afa16dc47d8c79115e1c24257874a953b161c63f8ab50fd232141f98c87074a475460445878b0e316c54e8d5721563fcc62385bb156a18149d188bd116a2f6c1f994191a8e2ad41d283a90efe30245c686b521ea472c63c90a318ce4dd46374a9d87e62ad43028c5b188e4e8c45e88b5283216ec0618a9d18cd1df606f877c9aaf355c59888bb105a2ad430283f3190e18dc2c183fb2561355e48583f3190e062c0fa8de503de312c1e992348b0f316c2c38c4794862ad430283f3190e16eca0c8637117243ac96e917b188d351e55a81b3036a311e5988de518952f561e383cd03864fc2586cab5015a02cc05a8bdb18de255e37e82d28b0f037455a860507e6321c2c385bb283218d445c90eb12ae2cc41fd8d46953b0ea490d495787e6321c6f2917b1895161e06e8ab50c0a0fcc643858718ce16e42988c7301de2cc40d983fb244a076a2c3c08d0b9207f406e83f3190e2ad42dd941901862f6c2c38c4b1bca2cc499c8e7f02fa22ec0d790ab12ad161e55a85118f1a45ec1f8890b22b6311a1f9c51103160fcc62d81f51bca10143f287e703d6312c6428c7f0bce4bc46ab445197aa237a1f9cab50b0e31fc302851107e614a431c88bb215611445218ce31896442c0ad91c518ce16e48894125831607cc87c812522bd141e2dd911288a3040478c8ab50b0e31fc30283f30a522f5431c43f3956a161c63f86050a0e312c1f985110316102c91b80dd19c6290c5868f1910290fce2888ce31486062c2059237038226644ce853d153a319c07880f307e614ec63743f388e2172431784b30eea3f5c3eb871323e617842b283f30046114404484a2902b205431c4b0d8a22062c2838c4b081648dc671858708321fcc5218ab5016a31bc0598bdb015a1e7c20581c10dfa18747f083cb186a115c8374507956a161c63f81b51eda321446f88bb118a42ac43d85070b8631e46748c09074e2c345c64507956a161c63f860511be22ec855910b02b606d40e780ad118a21ec45c88950b7614440c5862f133226748e18c6f0c3a48bc52180b317b61bf427c84f70bde12b42fb84b5096631cc54e924327e6141c633846925ed490e06e810503e20f4c210522f831607cc0d7808327be0f4c25551c3956a18140e780b5148607cc8e28c670a6e3c127b6c587083218f63d387f28b0f14440c58ab50b8e07dc3f18fcd190a312c30881b50b0e290c31e86470bce18540f58c6f07a6) (ReplayFast.packedGroup 6 0xe9c6c84929874236422e0c9d50c0a06d446f88bb215607340ad843d0b8215d42bc861b0e6247744f6491f8d8623f46d889de91fb1b0c4dd89d111fa27344a281b5188624942e289290c4a24ac8fa878d1bde51e448f49299ade1f8c48d92791251310e4ef894522d227c49268953036a003c00e87e303ee27b48f887891a5e272a4e6c94513aa27343f9843d08ca36ec0ad873113da310c8a349cd8d8626ec47e85c1087a186c2ba91110ea21cc40ad916913e2158421f87e31ab627344ca88551ac321cc42949cd8ac210fc3f18d5b12f63f1c4ca48fd8d8626ec21e88fd128a237c30288bb2156442c0ad89cd152a17049194a95952a297a4e6c60511be22ec855910b02b6231443d90d1139a242452f49cd836a10f42e08bd90af21cc48a3892917ae273247ec9bb0d8625142ff8561087e237c5c488c510f6214c54a892b11fa246a54ac8df118a25be43d890891fb17246ad46c391fa4924361861b13be10f42e189450aea06d446f860518d91b0e47e896f152a154c361843d1382277c4ea89cb088a488c7d9897f0d760e9c4b5496f93aa27044a29249137623f44ef81b50c3a274429888df1ac22314056887b1d761bf483b896ea4931fcc47ed2490ac210fc4e085bd0b8e1f8c6ad910113da03c447e89d4a49b25142b0843f0b8e356c4d85249937645a44f852479f3a191478352438c3236ba91ac561087e170c6ad52338c3615d2917c2eb0835489639c89ae83f707ec85a52198f1a1d8c38787c6a3ef11946fd8dba8eef1ebc8688776a3eb10f40078441003a18542a587ed09ea13cc37e80d0a3cb03e40f84d2f8202189425f84af0c1e2f5c05a80d3103e34bc45751c38f32369a894c3e5246536b693e873911d643446d651238b8615d26d3c6310382369a882d38f299144063098dae959b170c56650e785064e126abcd571dbd41ee2f885eb0b5d3fb65338b6901c233e27bfc61b22213b563b787f0889719dc242844a9c630794a3d4e2d84fe49b25fdc4e701a52fbe0828e3097db05ec003926897c7392c12b8f2297b71874431498587ee2612505c1e90bee448a44fcbf91daa282c3a2889f0fd22f943f18bfb17c61e3486f489f83f6227c3d287e30eca1fa45f283dd17b644bc5fd8e2d21da2fbc5f68bf1921e22649404bdb83f61f8c0e08799113e1e9430b862b0b26166c2fd8dd5095a03745fd8e2d17de1436235850c8e8b3b545fc87e903ee2f6c3f187990c2e18ac5f285c723ae31dc323832507a614a4515830b0e8a365c8e1850f1c5a2fc25edc7e917c62f948b492349417282c5ed4ed597f22c3c3f48be50fc62a5c5fd8525074e3b5278dc38b0b5d3b561f38bd129ca4bfc94a928f17e5282e5058bf89d03149454b4a0b952e1fa41d085248e8b1d140fd81e5064a282c8cc8f7e8e8b03743a283250f4a04ac38d8f1a98b70c947b84beb8bee13ca484c30b12112f7e8809254971b02d492a8fed03912b360bb85788f971f2c8734a258b76061406f9220902f06149678816941b06cc894489f97d6227c54b91a7145647c48d380d7244a47c45f6489f97d62f9476a8acd152e2e3444f8525074226c685280f0913f06cc0ea91f117f2227c308912b18b628941d089b114192e368fa8acd952e47dc5158b8d23ee47c40d88be517be41ec58783a1074e07045668bd117c60f848824bdf81ae2f9458781c117be02d48f24bdfa09e2f7a5c6d1f123ee035c5c6854514563a0405a8bec9d032c3c0c581eb165238b47404b8d8f8a171c5c651f78f8a2a7654e91ba9dab2fac9178a971daa04045f28b0f243247da91ac7e317f548be5f58a2b23e22fb406b8a97244b02d473d521b864a3bca76acbe51daa2fea90cd2110c2e46ec5155211a3c61fb28d3d1f10aa210cc8d351f7a376185ca5e8ffb17c62fcc5fc91c502b635ca827c3db209d47d60dc8be4a3cb0c9473c51c389fe38b45fd41df81c2077a2eac5d11156175495f4fef83663fbc8c151a1a7224cba8cfc5bd030a17428bed04124c9226e080889aa2db06cc712909d03b144067f68bd686d31ca41b4435b8e820d6a86ec769068d075e0eb88b90b0618d2866c54d09f140367a28eb705de3d7a77bc389176d3a9e02584609a73467c9a49106902306ec4084c85834e066c2d74ba3848e2ed41228663000e0212471c1b323c922ce30791f4901f0f5488041e786161c3c40740a383ce028c93880fa8993139c8d042ad8d16494a0b5c16b1de20aa415682a31dbe3c0c7798279204111362b4867d029a1324377844c9103170c88847459d4e3bec77a8ef7262246620b5cef105520ab476f8ef304f21ba41568edf190a011477882a91de619f4368820b054608b468a8d11069e3c1c786900d1d920d7c77e816b08fe112c43f884b051e32420b5c723029a00dc2b4867d08760a8c2198d39089621fc440884b116620644718c91062a1ae40b58745219a2e8a69cc4851a723902806c2a3008a4032225c0370895432e024900d86d608b27b6c01101a1364e09b8324992305346484c85990a39ea6abc2ad1e112346468880700e9321e01f8d9298e331c463fcef105563b7a3aec6670eb92b767b68adc98e3321463f926f1aae3c0c63f8c871d9231c47864f6d816e297a63fcc7f190a355e3dd8c7298ff31fc643c2a3190a0daca374c7f854631fc642cf09055e3bc263fcbab0c36)))) (q (q (ReplayFast.packedGroup 6 0x27164dd830b124d22de61c8219178d21362a68a2a8de3026c090851516611af633a869d0de222dc35e45ad8b5a21324e1c40b232d27060fc939c86f7026c1bd42078a76485a01cc039040d169601385a4937f029471848e58d0223924dec5bf16a926a6160904c933b0d5464847a1823651f23b5c7a10ed500163d38004932b36540a749919b32053a4c6c03f1c59261e1628d5c930b0b2c6914983815652d24c0cdbd029d25fe81e865f20e9181e3038e6a8f0316f43c0433b8c3a0cea4bdc61724bd1616204858485130a248ed48bf8c0222fa4bac5bd239525ce0e29016927f16dc628476b8ed649d2495c61329451f1e3e391510a1524960d4828a923f42745eb4065882e0934032904084ef09dc5114917816a183485590d117ae07242ed815b1a6124560d994fe91fb062c9f084aa915700ec94b47cd850249b2103c685257a081a3dac1ab16451ea63ed919888b7186422d475d8cae1d723c5c52d14b91d5e2e48089035d1c5653f823915311b0e7738ef305ca3c2a0dcc311084106de9b583451dfd053e0db81b929c2053a30fc0e50f5113461868450829f053c0db8945037210f426889b313c242944ca878b13ca0f9c70e8d9b0e62187c566897a89a3053c0db8945037226ec4f690a52202171c078891f1ade38744f841b9836e13440dc87ea89a30e944a286c311be22f445a85bb09a210040db866d00421ed41a480f123be26048b78dae8d8706e44ef461f9b2227821efc8c90c3d06e633681b70cb606e43ab843d0eaa0dbc23241b9836e27b44e8814f07be06e439c801703aa00746d880f704023abc070892687bf10f46dd814f128a06cc0db839f07be275c4c8912b0fce27621efc94513a2053c0db839f0c4a15742db83df08d61b0c4cf8765030a22ac41792b50fce27ca361c73904021f9c4e886690cc61c546b38f1e87bf06cc4e1898d0fce44ac4e241e78cd2196c69741b9887a36ec4ea41b789a21e640a789d1036e079c3e687e513be26ec4a281b90c0a249c36187ab1afa1dbc1ef80f08f9b06dc33486630e2a053c0ea89d1003a005c07f8d671d49079e0db87e303ce1fa44dd41e78cd2198c38a814f03aa274400e8017243a03dc49380e111f906de0db81e70fc6277a3c5c39d246a25eca7289d283cf06dc0a781d513a219a400e8663002e1c544ef8645122227040ff80f703ce249c0708e06836f06dc0a786330f161fc23dad10509a11e2e4dd89452a1a26741ce923512fe53944ea41b78fd2277c3f2814f13a207f40db892b1ace172a0dbc6c3036d1706232836f1b75079e2998926829f254c318818b09a217040a785c723b2521a0a7c5c112a613446f2818b029e18c44e884410ac226cc4f2876303ce438c84d948707a616c42e185c908721c3c4e989bf121e24fc44c89e125023a8a0f3c14f0b8227944a984d11bca26cc4e884410ac207cc4a0892503ce053c4a981f309a237944d985c113ca007400b878521be310c4ca45c192a62e1c268414f92a617040a78de513510dc688883710ae9187e8058b6a829f254c0a784d18b8226a20a7c6331396053c3f784cf8c36470a0a7c14f238636ca0a7c9cb0c66053c3f744398e1e0f943e6414f939616ec4e884410ac237640a789ad127226bc4de94330ec622ec7f990f512e6087c4c28986829f11042b08dd90c3e17f44e585bb0b82274421c84cf0ec6134449d8915138e237c45c88bb117a45648758ff3116a43d44ba821f131e477c87483e10e661e2c0a787cc89a31d8c8f589d0899f11042b08dd90f4e16ec21c891713b2273c4a484af0a5a50cc45c88bb117a22544488ff3116a43d44c1821f13421d948ef877f0e6617243da89c509a2133c94080b9208d187e4e585bb0c6618c44e88dcd1ba227644e7943311763fcc30f894921ea3ab44c14dd19b9a272c4e887630c6618c40078021003a005c30f8ec7127a374410f90a912613b1e76387631f6647ac4e34fb391be22ec7f9863121ea3ecc75689749f671d8c8f54ec78b7618c44d68939135e50cc45d8ff321ea25cc756c21f1ba3062ca434dcd888215846ec8db393964742521ca4326f1272e4e594e0970f102c0e0801d002e062c67191e4939711042b08dd913961e7c20581c10cd2198c6d98719170d36ce4e885bb286622e444a852d088215846ec863301ba37449ac870b224a16642d68fcd138210f421f8db30252048c2514db38aae2442697cdb31a5e3732752c0e51d59076e0d981da83cf27846ec81e713913a8e6ec89c88b171f9c4d645818a5a18042c0858b0c6a49ac8614e079ace3b1a2c6c3dd084506de072870f07f606dc2c64dcd887a11042a7861509e936ae3dd900a83af18140d9853501c206dc2bf81d6988703e48c445c18b822512488c5c9087a10fc25084a3012237322e0ce070c0a27442e085bb18863a8c488910f0c6a4fac2948dab0d853a8e3f2921913e1310e4e88e0713da310c4e58ea313d9310e2dd843d2866310c45d4ea3a4863cfc4ea4e0793be17044a287e913da440448f914711f60e7c87580f121761f9c4f84d918e72274a697c0cd0e01310e86890ab0c0a06d43c49303169e1ec42668e06939b3a8c75282f11d5925c62028e1a92531ce478e491f93aa1ce44f648fd9ace3ab2361c535124d170636189bb11fa247c4a285bb036a237c462887b10a617048bc892912e2) (ReplayFast.packedGroup 6 0x3afc94e8f6280e33d447b8825104b2095c7998f8f21ce3972028c56510d100ce2a084b3248247e2014c3370782389a001c0030526376c019802900a2158c2af8c9706e500a6701802905d23852028c5630aca0eec1c1834c806700cc0288301000602b416b83a716d5014615880030526376c62182a3005237148e7821a8007014401482931bb616742cf8003017a0a8c038822a817b000c01982931bb62dac1608e110526376c019800316d60b042f0805100520d3c2f8835f06da1f0c6c08e191c2a37fc7078723041a1b3c33d802f0abe1a7405e873912be40d440e8168817b25b48234003817a0894113803300520a4c6ed82130ac2159412680a50046016411580ad0bde157c2f080031a3e49bc814810f109a13e2126c02904ce09346eb82e31ae1093617282eb1ab108ae15a8e10817b014401482931bb616742cf822304ce1aca038c693044608c446186b280a301440198029015a17842f7822b09f638447048003099a0a0c5d940039c22347c70a8e09056a043c013867d099a093446c88db100a203405e800300e101461498ddb04461a9c0148dcf05ca3852019c2931bb6093c028825700660b6c160827285b701441288db4806701441288db500a209641048029015a36047088e151c1e0d7c1b686cf0d3e08ac6ff8e191c121c8c33d8569087622c4441803284e74f1468f405180a2373a126c6cf099a1bca10dc2eb1aa90146028821b0d4e36d412f8e0e8437014412780291446091c12683890435093612682e91b89093612e82e91a4d086e6dc825d1a41014610d864f1a3e0db41498ddb0436088c028824f04c600bc0568e111c32383c1af8ae1045637fc6b28e09041a053404a8053087615a43fa887f006508ae2f7855f0bc249bc814849909f1088e10985630ac21b6c349867084371a9c10d82631c1d086e68f82931bb600fc2b085650426016c01180a51aca00a41758e1480a300a41498ddb04260d3c2b085651b1e014411186a71b12098c68b803f00b6008c052821a84470d3c1498ddb00a200a46c7824f0c9e345c1318d8915c2086e1758d5080a3093c10985630ac2157c1d78d790562097c12e8d891a2e2b84353849d1aa2361c04a81050d0a088c41f880d017a0b6c36d91ae80530a4c6ed80510052086c6a880ad0be60b8c6bd86ad045609344e88e29074e2eda10dc0291aee10d401486491af60b8402880290526376c1809227015a15dc16b8d8507760dcc3ed87bb0fd900a602883af0526376c1098301015a0d3c014922705460b5c69786491b9e36d4139821b106e212c6e78d9d086a0d3c1c882e11c050e462bb83ad077607946ff884f06ea36ca139c2510c9500a61c8846100a20ebc1498ddb060202b4014424d8d5a1c74008824d049100a615186e104260d3c2b185611b6a373c16b86ad1a5e19c43288e0f00521a441b98e19107e38241c288830896091c1398d1e88c30a4c6ed83911b9e08ae356901b09fa0044a7840518526376c370821308c20d7c1b6822b099637fc70c8d811c1e373c12c8391005e084c37084611c1e15842af8565014a489c2bb8229075a008c4ce805100b2214468f8883100e043c22580731afa3822265c2671ded08ae1af82931bb617cc2f883cb0aee08ac2658d6484571b8410985630ac21ab4338822b2765132e1718dce88c3158c2b086a10d1a19c21c8c2e31ac90b6e6c584cd1b0d00a601482230d0638aa149c2db052636c416c82dd1c06373c1c88d64875f00c40178d78866f131c26542939bfe360416f833705260ebc701814d0c9a00c4153834f1c2a1fdc9ff82dd107e201c40682a7012e082c2af83891dee192413991b91a26001c028810f0ffa01cc05e843b08fe12fc2308d688fef093c77b46518ac61584963464f84d2288a326c3370c9a0b7c16e82671c2a50046b2464d866e0a4c1d78db907120b7c16e8dc517c23552325c2591b7d0a4e149833785b2373a149c337054e025c1a78d81005e053414982dd1aaa192416f8dc48c931ab4a87903c852719243258292866f36041538097041600bc0a6833710a21fec42382930c9e0b6c3fe80510c9a0e24701464d84ce091219bc14d005e0a9c04b820b069e0cdc42786510c9a0a4c42287f704ce0dd402882449b671f6c20a4db185be38526ccc28126d136562af859d0b26129c25484e724dd36462af8565155535f623f90289acf04ac9744d5d84ea40c2697c6a11a5d273e1d6899c8737158c2af89ce849b0e6c1264d2f8ac6158434392c48dab1b5438c4d2382560c9a17ac6450fe509be13782f4958710b43ed8ac2992f1eeca114c918fb61fb2628c03b0ac2159404d92f48b2b164c2ca42af9ef23a2c1578f5e98870ac415a8dc297530a8c1924b87a05a43fc8884b558b7a52da215c69d00560984243937d1f6d028e0f281270856028c20a8b3187420c9a051c42b024e079410286450c7e171c64b87d9014618b42f7907e8783133471040a3824e1f6c0518c970faa14643ed812703ca191428f85ef07812b3632a86570e2d132e2658e2293e7026ca7949d9802e007407a49d7a27a3f024eac5c90122435228cc62d0b3a14642fd44b98026006407a43c1878212e407a43c180be018c32183c093a719142ad49d18e2e424c84149cf8d121d6a1e0c62d1e5101d65d48074877f0f041df49cb861629824e3c1c12581)) (q (ReplayFast.packedGroup 6 0x12a227ec67904c23eda27cc655172d132e30e84f8893b186443144998c2e42e2230c61923f10eee30e84f487230fa41f78b10862b20ec77e4293a52e001c9bf41eb8ba24afa0d3d409228d02f60d381eb062a02f43c18293230e0a4c2f287e7036a1e6c3c9839107761262149c7e7187206d43c984610b860a4ca694499a75233ea230d48b23b90fae07890db16c10a4e14988ba872318440ad8c46869b06941298e62817b07ac0d38315017a30943ea86110f361e4c2fc85e5069a0e4439d91731bd2240c41391ef02b60eec3ac8b4507de3e521a6c1b50c221e0c2f283eb0776056c1a681cc87d7309c1f591dd18450fae1f585b71ff90fae8c38cbe869b20a44829172862b02f43cf8c8d034e1e7c1a687e7062a329a1a6c79f182d0d1e8a48bfc862b1e0c8c341eb8f3e07ac563421b8b761cec95591de83d717e40f58971068e2a9410d81a7069a2e6418a434da92a29e21a3c39f03d50c569a38ab28457068c1a9421b8fce07ae05e8ad4834f086c2fc831512e20c540c581a7017a1e6c3c9879f0bf217943ea81eb03ee33243028c8f036a08ac63688de862b1e4c1a680bd034e0fac1a38cc90b8e1e7c3cd85f10bca18bc3e887d5062a063c115946b05b70b6c1cb43478f261e7c3c187e7073e0d1a1f5c79316921f9c5b1434d87d60d32225c68b0d1244421f5c1a707d60e7c980879b0f261e7c3c185e503663894674815b077632947938c7a87d71e4c05e81a70f3617946e98cc314660eea1e4c3e922850d1e6548b631e4e3202115c3bb1986058c1154315991e0d1c62e832d07d63e12115c759184e3b6a106c00b0125069e3c98c3e817b069c3c98c3f062a1e7c0d38419079208342078f010f3e069c20c83150792112c106840f0f3a1f4c05e8f711f2617d4102841f027e049c4388f8d0a463afc80c8503182230149338b1a841b1e7c1e487d30f3a17e40c587d51f2607c41068f5104562ed2225c3150f3e069c2258a9b08c207fc0fb89f9280e29aa230c1a70bf21f54002920514d5112e308879f07921e4c3c1841f10e643443d7948b2206305a1e4c3d707ba2ff218ac3c90bf20c54465840d0f3e069c3c9879b0f0617940f981f703460eec3ac844b182a530c1eb8f94889742cc46f87391cce23144b78c128793069c5524315834e10641e4844b062a29ac0dd841f10e221e480c910f29a62a8c633920f13f10c56225861107920dd40d3878308c242ac8ad90d10e1a2af43d7910b260600be0a6802f10360c52230c3c910e6107a225c79f034e10643cd87930f06179454d8b13089606cc6338e53145d0f263cf81a70791112e54d8b13182a4bf4859815b0e720eec60943c987c60f5c58940658d62019219bcb8b065a2e6a115cf93041a02f47a8826d1ee1069e1158337034e1e4c3cd87830bca366c39d841f10e643448b886090c22068c0d5908508950f0616f841a84570cdc11543af8f261fca19bc337034e1e4c3cf879b0f0617941d781a307c61cec1dd87591db60e841e0844b07920f5c59c43c98c2207dc0f98a5f230e32841e48bbe889729dc0fb90b315cd0f063cf87830c12396c0b183c114f607dc0f98ac514060f268b9831327250f0653481f715190ebe1f18337075e17e4465879f16790ebe2fc833711961e4c3cf879b0bca0f641d7946b07761d647c58f0c8777170c84243af87b217e419b88cb031e1dbc1e98793083217c42f2862f072e0e841d78f0d0eb2170c59143af8e623e2c98985c32072444219bc3d7066d0e460c581f703d50cde1ee879f07a60f8c59281a70f3e17e43c1818b03d607dc8c38c48852718443c185e5215643440e691cd0f5d08ae3ea8f00834f1f543cf8793045617943cd821b066e069c59f94e51e020a4c65241a78f3e1e4c11585e50f36086c19b81a7068e203c59994e51e020a4c63d41a78742069a1a6c79316cd0cde1f183d7167d02f67c982df05d602f20d3c21b066e06cc0d383010f3e1e4c20c834d07c6289c6f38ca901be319c526434d88320eac0c7876f04360cdc0d981a706021e0c2f8862f07b2379c20d887110ca0f241db832b069a1f741c482ef05ee3d5a1a6c3970f6a3c0219bc22b04361e7c3c984190f3a17c43178b3f07ae289c5b185c70fa61f545918f93041a3d42149c1ab049b068c84241a78456086c3c985f10c5e09340d381ab03460cdc1498b0707ae1f540384293866e06d43cd87930bca0f6414994e5210a2f0a149c0710fba0c1c6f382931e890cde3c9879f173e2cfc1f18307036601c46f38f450fba0a4e17e8f7a834f18bc2f88793043608ac1268793034e1e6c3cf85e51de63b9c14981a51c82095c5cf8b0707b21b0c3ee8f0085273b240b19085060e2f0a0d3c1ad0b86069c7798e411d923b9c0b182571785093620c8b230f6a170c0d383ab0eb20e1477e8ec906aa3c32115c22b0f26538a115c24d04561e7c3c983d703ee32a2126c24d0456086c20681950ede10643c985f10c5e07dc0f98a6306160a4c1cb81ab05b70e8459142938f261e7c654878306560f248ad828390e61082126c7d50456086c12681f70f261e7c3cd8347101e141c640424d8f3e08ac10d8793189a07dc0f98ca9106a2932115c5f9240a17e4465879d0f3e1f74785822b031607a2115d29d1de20bc416f8ee71de609b45da422790ca21c210dc79315e1083617e82f1017b) (q (ReplayFast.packedGroup 6 0x10de25f852519f510be21784368cfb10b4779452588a62ba2268c7311831114e41a8ce510d6266433e86330fe633045508453074213442924453875a2a54168c6fd0f26492c206818b0ede1b7c30e80cd03e643e475d88cb03de1c7425585f7099613ec229812b05a119f641a886b01e219f4660446f8ba61e448da818708de229a368c0b3062220820b4c3b7076a1b443798168933320d44358999157e0dd46608b2d16be237c1eb802e965b20d44358abf133233041ba83d91a022c2e01788de933320d443581b50c0a2c2c6608bf313312c2e672883510d62c2c7278b5c96172d1446f88b9203203a49698a5f01ca0dfc65c4abf906a21ac078867d157e2d124cccb0b11be231443d907692b721cc484486b906a311c435818b03ea10140f787e51a024d1c1d2897690d720d4623839f0fca2d6c481886b11be22e445d9019215631144ad89991659311e623883498bb19ac0114c4d90ce03c2623cbe91a052afe55f926685a340a416848238ece208a622cc7b24ce2d7a621c1b529fd304e46f83ef005f22e445d8865215643440174c118f1a1e246824c05886a3c024add26716b910de21b8f70844f256c1139076906b20d45744bff99c61fc25dfc1f321c520d66518bbf17fe301441a469d9a021a746814c0599822d7487181f308a3297c1858450906b330455080f1106a297c6718b5c980720d40784bff977e2ffa268c4d117812ffea7d8cc097e70f8c7ef842106062fca5f6c527029d2efe1cf8bbe97c302cc40a4bc38fca340a5dfcba5229a2ece20c8586975707f459c4ba59bca2d7219cc3390f3e300a5cfc8bb1cfd2e5e31987ea972b40649074b93818a459a5c7c4351de52dc605981c896730fd4200499987de00ba44bc8e923bd1f4614783b08e1b02343e8402f836a1c34308914723de4c0c8d8802e8f8f1c3c3e346c3979a1bbc51b45dd85ae0b34a739450877f1c6c55b439593060efa1c9c393072a45f21b8d02d06e115f610194bd0d860e9438487e713221fa459f8b390afa15242948c41186630fc5908c2b08d61e144cc457d84061f9c309857d0d8652f43f4834f0c9a16fc3158433069e157c1d4839f16222dc47a68bce8afb225c10194bd0d8615f466885bd23aa2b7a2bec203297a1c242a488970afa334c2de91d515c915f644b860d040652f436187e713221fa41a78b3f095e2e3c56c873b0f0a189c8ea909f0afa240c2ee8b3903662d325c7c8970e761e142de870f1e41193630985bf2546112c3264b8188d626661fd80e513312dee4c185fa96e34e445c394271755225e10194bd0fd21b0c3f387090a92343466e8ceb19ee1c3c3b19281112e22d44ba83a917992cfe32e94910c992ce621488fc966f171c0fb818b035d20c630a88628a33018c2ce85fb0a323f8a396c615207e40cc2fd43458c620d241a28fc50e5a20c2599c34906a52c9e99982cd16d52c6e10a820f06a52c4e9b984b315812c462e181a516b12ace5598f34960f1c943b94afb835a33f2562cbb510920502125c24b1583001c00880d8957b1e641e74ab39eca0a947ba4aaf9dbe2a8e77882a51de5147e21f84410a3e053a517c09f145d29e604f829e94d34c541184a639e820a947a2401b803634a2526c625294128ce6f68ddd054e34f2157c2af146629341538e9a949b3da4519c2b505523a1a517c03b01b1288e1718f40822f157c08b401f801a007c0bd4a0382c643d47f8927a93a3004c003817a8f83058c30587c121e9271e2e1899c916322c431148ab807622ac55742998532382c05481e890471e3414783f1104645ea4cec61b224e46847bf496f8c3615ea4b6c8df1891257e8d0911082af055c0e3491f87e20fdc5fe48db8016055c83446c78d4a1b1a46cc01900160342461cd83103d22c600493ae90ff00fc116486d84322c0a434c0b32535213e1808115021239ca426c39f01e1211e4c283a3264910062008f00908b1a34362448b8916534a07cc05901f603e40df8e1a90771ac4511482b83820f32413c18524ed2076330905090370f1c9a983cc901f187462f480d8b76477a403c659046520160da886c900320041f883e9172120065bf83f717411fee07189988fef247c95a47f587d22e52329c65316091f761ea9143044e107a329c0f10ca62e6c54181b31055194e07887a703aa1f745468653214a0e945d247dda1fa03c2379c6f310022072329c6530fea1f72329c65314fe2dec5b68af516de06ec3fb912b16f91fde5b68af5214a1f9c5b846538ff61fdc5bf8af9150642945c986110e761f9ca20865317411fde3fb8a8115ee18448b988fb21d6506c5c887e717fe2e023fbd0db14d2436c39d832d036a1844433886d16120f543f38afa8fbb1f745bb47f58fea1fdc3fdcb9f160e4d5c5c747f78b761cec9508feb117a540c5bf47f595ea2dec5b790fd16d91f765c58bc9286e2c0a3eac619253d1f462e491fa8f6b115c5f640418bee179c065854301de13d402081428f3b12cc8e3479b888646923c1c5690bb2072a367c8bb24a91b0e10190b48d3b0f948b29212866f0cdc5bb429b853a4b5414d81c50bf51a16798868507d20fd459b4685988a2c9a33ec3d5144d19ee30d94988ca306ec1ec8ac08c9f1844906464d9b764224a55464b8816271a324c0a501f1158621a87088a071a4c1638c8709ca0b1c814902104fa) (ReplayFast.packedGroup 6 0x68c522cbd916a60c2c1ee914f016a318a50ac24d01e242940fb8b210e760a0e8ef88f510f6453a126c419049a07fc0fb828329de1fe64ad8b3c8507292c50981b50f120a0c94c4753942a4294522451b9f7613d2126c6130b7e18ac2af839d08121dbc66b834104990f664848cac85074064432828307b21fe222cd12723ed115e20581c10f3e184c2af845910c6115a25ac1c10f3e462428d94c888b7056ca3144598c56184c2af81c10f3e17ec25a84b708162c746d385bf08b64854011923700c640149e4875308b110e63878bf1087107b60e081ec902f205c83682e5162d116e0bc845a961b152c5864cb58c26157c315844f009e152c8db8fbb12f92c365ec8b0d236d32860b88cb485070f64881828298c7208443985db0c2242ac8688c631a612dce05a8b7303912d662df83a1237607fc5ac91aa96e742ac5b94c8f8c5a1dc48094bed895e328238cc43f08822fb228ec55f0b86356c6b7876f031e18bc54e840d0d561b7c1ce87f30c36335c64787190a3a11e47ec8e4d204605d488e4cd7831e0b6a66ac18b03e63f0a661c74d1fc132e60788a3b14ce219c5254ca990ce32b2652c6130abe18ac8dd805722f92016308880480af07fc02b4ca381f6037c7544ca18a5648b264bc17508b52f0e1e3935507992e7e712916d2156160c5cf4b7390e62f0a4add10312b5115e22b8fd888ef11dc8014b5f96be32a23eec3d516e61f725c6d255171a2f7c2ec88bb02b6176c22190d127821eba2ecc0b524aa2f7c45d85d911223ef2608c3d71821323e84886dc98fb43dc92a4c7b80c614743244c5d831607cc87c863103821e645d786950bf6317425e4bfda24e407a5f9c41908222fcc7804b6f97fa08e45b744e589ca0b5a636c6d70e012e96080889f06222e92631c15b0391317e0fb921a988f171c30b81f7213631dc32387a92225311619e8f19038203ac6a08c3783fe062c87c87a5029e30da61dc6fd156930de8af802302e62cda60cc297059d304605a882097e70f741eb8c4e94b302e452c4be9856e39ea5e1c3e522112ece26f80d6975f03bc78c4b35921242848bd4a49947229044338a4896330f8c1ee8b34962f1d9c96d4957815a255a3bec61d22311d7e58b8b188e8b352c3be40338c2a00ca368c6d10e8915062a0875e975716bc3588bae974b0f843a284210da221c42ed9130972b21ec1ee910896bf219c61d4b5d949a242a07ec7670c4e4ad40c280fc86f34564432837889af15a426b4b5b83ee478a5a7c3dd23352cb614c8ef08673103419c4b0b8c2a2ad62a091f88673065419c9188953b1dbc20683af875e1f821e8c40b03820f42457cee51df2096c71f489380762a24069487789be13ac2fd4791802606249574737859e523416946d9a1a64a8234ec69d17ad161e33085868d3b2e5440f437986f20b641d841e98be607a22c4d31d194d161e333871888a303bc658441d81de41c2148cb671bbe2c82113d2b701e6008a0b4c1eb0163330422885c70b0e07dc0588d0307ca05a452f830b0d3a413c30b8ca30c8e476463b852905220374616842319ca21dc05a94d882d33304681876327ea1e946728cf1112610e4487889925022a7466a40b183ee062c6608fcd0fc6328c68081b507ae18443c4841d14be0c2c4848227232a20849fe887110e602d4058873710ca42ac86891ef02d21ec220ec1f703163f3465187e31a021e241eb93f50f4a33946788625095e1a0c078876510ba30dc1d38bc104720c1c20e887122b222bc2c483808d0707dc2e3840d21f6232c55a920b237617cc36c8d5a8b0f33045ae8c6729de297a228c1eb198233ec2c38b5d0fe21a0c228478f873a03c2341cce30a0e328a2c3ccc129f633ea148c5c7031607ac91d81f70e36224c77d8327202a0e9c3da423d8c2a161c323415f87ba1d9419687dd1f961a0c1bc83b10f1e1e440c08187147a057c11e82911e251a0e0da83dd065a3f2c8a183591f8e0de41d88181030e17343c787910d0608f414881d1006246d255fc0eb00d12a560da81ce9487102c5214a258a3216ba41ac1eb1981161e20681950ede18bc2a5864511962ad40f785f30db219042d741eb95d207ac6f28b5d106a28943f2839f0832161c9878d02944b07ac6f28b5d106a2a5452f839f144a2eca54ac1eb1bca2d741cf81eb106a2a545cb470d8d6a1c3254acbab176520d641a87e919f520d61cf8a951a0207ac6f2883516b926669ca82ce83d707ac3f28d030fd233ec5f48ca283d7328c0f5839f01e21f9c6818867074a30da0f5ccfb0fd6328c6808789036a26640fa818b03d6339420c840503de16ec1038a5f073e03bc2c38cf107d238045a7499993322afc3f48ca316ba42dc67d4abf93322d746518d010ec642f41d2948a93332f0c6518d0316ba266454ac7e719f5266668083ef21fa2c2a453c0c3234d224e681870f19e121ae01f82cc8e3b0fc489f45f58bea17dc1e54525a1a242ac85185db112510de25684ca83d714945d284370fd210dc38e91f10c2a1f9c9fa85c70c8e15045748a5f073e21ac0d981eb0ff634020f5c5bd263231f4679818503d521ae66c8cd723da318a41acd030ff747b4078471d840210da292c52519451bce3be8fdb2935149629284370c2a4fd42e387e90402297c3238c1123e2340c294854119aa33c4235839f01e20fb43fd45258fce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fe661687878fc61d4e0fb8b688823104426d80050fc6005467c81198616038c08c872c8823001426d8bf701e210641ee84110e971f8c5b4441181e207dc3f18caf08220cb40db464da4b6119226dc4db000a184c32691bb0fc60934a7780050c9a1f8c30991bb0ea6136c5098b5317722da2326c4db000a10643a5864d01e21f8c3c38c6704991e1e26d8a1303fe0e8436486cb1e0d1d2e3c380050ea6193407887e309b62da467681b317ae42ac439842506261cb61d08bce8c9b136c2df86130c9a1cb450683e10e9647345d84753800a1e643a98bd9212e152c0b889110f7632d486785f71a811d4e26d80050fc61d4c3cb47ad87421b2436592468f2f4fd412647538ea61e1e2df84db0c2628343b18b4d06160f942de8b83239a52da3a9c0050fc64fd426d8a6729de2da23a5cb4d083e16f4625472da14a2da226dc1f70c26157c31580050f3207042fd8c77014e475c384823d0b7e133c0c591d916b64cec24a84db09791436387850c892b157c32f866b0cce1dcc2d78063092a53f226dd1d9000a184c5ad94190abe475c3cc81f70e1231dc3d483d30c5607042fd8bf70b7e10649fa91f10e5a136c1d5928d1efe056c39892ff14ce337c1858b548ddb4c2c1e646eb8fc63102326c7e3000909365098a0d14cd02166209169182d005666f91691929001620c824d002a00143f68085011e0d363418b66810b00140428a64800b09340028015010a16fc3098419073a063c37587ed0ede3fa4804912f07422d64652864d0d962e1c7a98f37069a2c12375c0150832144c3f6464f83e623f2306c52f1fdd174e0238bfa8b5b10bc78045138d06144a2c2c4330fe504ae095935c8a1f16842d643b38a5e0eca1e8c79f07a113f601584fc86cf0d9ca094505824626fa264c1eb15a112be2e18c968913011c2644457aa12343a1ecc4bf11350dde3a8874a86e318343d64035806a23421aec5a718a508f6316850e842f08445d1406b80d6085a0bec611122902be10188a6802b093420c801502fa023c5b380f1002a02bc0bec015010a09347f4401582fa093430985bf0c56157c20c910103164cec00a90b5297a43e44c487ed02ee05c48868b3f004623f407583d30fb21f6c03285af08d208f46568333187e0cb407843339e9e3af417e8f88847b03c43848549297a42d42948b1d1936325464f8c170b7a12bca1e88e911ea225443d922d245e141200ac08514ca093488084190fda00540be808501e2292c1ea885d147507261ea885c82fb0724126817d073a063c87187090c2616fc2af8419216a52f42a483a1011e2d645c3864d0d961fb43b794c91ab6329435584951e6e398c7a9825316090726126817d21c602147f4417d883205f40e4823d18ce2d9a11ec0850ea505f611e80f0815f1d9402b824d297a02143088333000a1c2429486130b7e2d4c5ab8b4d0c4a11ac2de80af074e241c0bb86cb0e6226f40d791df0eee05f447985d3115102be0028b4d0b7a25344a887650c22106422b8b2111d623c4479873b21562154868888d26c21ebc37686eb0bb6174c3c388a902fa06040c38fc302b60d740e88031099a02bc43e8488847b093411e94bd010a072419980050c2616fc1bb83a702ee0dc47fc86c90d96518c4de8eeb000e09121bbc24d297a00145a6805716ae02141998b5308320eac22b8b21011623a4475873b112a14943278bed1ff6056c06e83191256050211ec24d010a072411e4333800a4fd4509423d800a284a0e4c24d08324842042c0850b0a0f62042c1c9049a10641d087ed010a16fc8f88c2d047a256c3fc41c999b2279c2c29101083209343f68085020216fc00a818b01e20eac19984251de621c4439826d050a405443290ab1dce1e5c0ad81c922363bf405a8377193a450c61849e78b7e093461691f10b0a440420c87ed010a04044f589e701e232b45f78853002a21c44398875187e25ce8ac88652156215445a815e8b0b106412687ed02021c2430985bf0abe2914678818f194216143b78d5b08124cec36f855512e64182678c419049a1fb48f18cd993621fe25f7c0f116ce337467b8765233e3f42522c5bf049a30b48f884190fda478c04287f9214a03c41d0895b99ba33dc6f08bcc87b302146758cad0c1e02d454a90ab10e60f623fcc08516cd07b67368f5902122fba042c101049a106400281ed22021fb43fc839d002a2cf4881887310a603c200ac17708ca1c2430985bf0c56157c0c58b372676126c1d38093002a3cac02c87d901091fe612681ed0ff207b4126818b0b7e256c080841906163bcc193901502b6184421288732156434488d9171182d1fe600287f883db0934080841919b20e743f681ed148a03c266cc24d020210643f691e3061633645988ef299b30014185842510e6245c66c91f116a53366185842510ea22d4078845796422d342de943c83db184c315855f08ae07b266bd0610951318e0ad83e525fd205e7dd94ec87cf0f9c40b4ba587c21d8c5d285cd21c12fc685594fe9773183c05a8a158ec60c2c1f2932d1041093620c824d0fd928361f392ff083e28340ad88750b0652ac45a8bb8849b07dc1268b6703fe53bc532424d83ee07fc12680f1214a284c5228a14963b440c6b04a458c26241c3988177214a184414185bd148a2d3250ac24d01e242940fb8a150b7a2d340ff8a130c22) (ReplayFast.packedGroup 6 0x5a40428c9519a633440da878d16ba37ba00ac395010a06e414181f70ec61f1430b9169002a42e42084395837245a45254085872a06e43e2824d073a02121cac1b9000a05a42db87c5049a03c41f09169010a0e9c1ca8b9c83730a0c30b8763049a06e485887a527ea107c6158c33087230ba268c4450c0d06e60fb8c7723b2093420c80f1037228ec1d3832714422ed41839184872b1aec18390108373476414191d707a607dc63b8617000a05a430585b70b8e191c0c5824d0832049426881b9217247c426a83a7064e2ed418591d703ee185c3158419188e365c772839505e23bba26ac7b5226506e63cc83d3083230ac0dc83a706161352268c79923ae0f4c0fb8c770c2e16dc2e3864708fe06e4616823d082636942228c2f074e0c2c51b901083731d8c2aa84d11931049614187a7113e1b440dc85db28b221c208cc28302321d2c9fa82830fc633b40028169049a049220fc7991889104e9158ea7166d04960ff87e31322185c2e386470a9214a48dd86eb13de337c67c83a7024a11ac5e78b370d7616d208cc2830fc6107c14187a70832136c08c8325113e104c5278a17031607dc14782991ebd104e08c82830f4e00140b4860b083e32bc0da83d70da1046653384db000a05a4305841f09ae1a8c0da8119182233b208cc283083e135c35186fd023206d426d800502d2182c20f84190a9647c40fb841307ae3dc47c68821064e04440488e5c8233107c26d81b5000a0a0c0b4860b0c2e0f5c41080ad156a0a0c3a58cdf19f207dc08c8bf28d472d040fb839d17e5107e141841f06161f7226dc30b14cd134e82f86a2883f0a0c20f87e323b22da220fc28309a6107c141841918be316c3f18414883f0a0c20f84d387a6475c3f18b18883f0a0c3ee82830fc6107c26980f089ab0c9c6cb823c89a70a0c30585b70f32185c3b294b708461cc44398fe1101e42ac44886e919da02d426d84d50f06134a26dc5c70a521d4c32344d7850609343754145828a051a1a6c0b507c2182c2db8763296e4044211873310e221cc87590ab112243a487685db0bae411c26b918285070d3420c8c6705050d3626d828329ea0d3426d828316ce136c126872d237647142f38695187e27a40b78c368e5b136c12680f1187e33741ee83a7179a0c1c807908c85070a0c53284db89b6107c1f181b30e72281a26dc41f0e720a0c30585b7049a0014a7a84db0e5a171c289818f0f024fd40ff8b3d185235cc481815b11460e740d7856b011a1d7a3c0c41f050653d426d872d0a26284a396c72d0f0203c43b28dad16791e0630580f10b8e1ce42db84190eca51fc6d6815b19aa0e9c1ee869d060e2e72396c0f10eca36b452544dba9ea107c12684db16b60e7459044db849a2d6c07884db16420e9c1838b0489b71ce42db84da8d3b403c8ef428386160a0c0d9855187c620cc9074291896e130a141c41f29ea0a0c1488b670616144c65681b503ee182c12683d71212208443a80b5116a30fc0788ceb074e47c45e6908d19b90a465ad8b668507107c2a885b705060e7414842838e7216dc14180f08aa31ce400281f70d3a0e742a8469d8eb23c322a8c5b70e720c2c07884db8eca116e514877a849b001412683c1a9ca05a2126c24d000a0f02126c45b0e96116c30b85c7049a00140fb87e30c8e05a43ee8551247a1d049fa8cdf283233b4a0e872c88b7001426d834f0eb2116c0fb8f0c89b70d3ca45445b800a05a430590f5275222842ed890122e22d9a126c0050782093220fc00502d10936126800502d2182c87a93a9253622842ed80b5120233b48b887e319d50936002824d07831d8c91e8168849b04041a7800502d216dc30581630e8243d49d488571ffa229445081b10bb60cac43d890122e20f04126879907960f4c20f43c18eb22d9c65685c703ee31dc61687b51d9909363f18cae800b0014126869d08b6136c5fb8613182e06d43c68def07b6242c487891322b6226443d83b70f0228ec61791bb00ae30ac61983c125011e069fa8a3a8d3b116c3b1824d09b600145fb8b35182d116e126800517ee1baa126c24d141a116c30991bb0d3a093426d8a4b036a31ac6f783db01e2244c1d0887b2336288222dc7810d3a093426d800517ee184c20c91691496116c6318b588f031a7412684db27ea295c52585bd036a31ac3c683db01e2217c35d83a114411a7612684db000a45a434e81010b7e184c2af862b167a07dc38491f1217214a464d87ff193d1a763c0818f0d3a09348b484db0c262cf464d81f72676518c0ad8b728f031a7422dc24d22d2136c3098b3d01e2062c0fb8bb12676116a34ec24d22d21d8c26d85bf167a07dc61684118f9e327a126c0050fc610642088c6703aa09343c08ced082206cc34e478188220754a7787968823001430984110f0246ec3ee4781800a1d2c20880050b7e184c0fb87e30e121f744f889ef19be14a402b864f19f20f4c23587f907422f3c35d919b0f0221d23fcc4db18d11f763f18a668f0f0f543ee8fc902b6233c51e4411800a10443fc878709311fe600284110ff21d2c08085bf0c26157c31581f70fc61c246768cf90a521ffe05a87ff0f6e217640b8e7a8ff31e1c8f84411800a16fc20887f90e96001426d85bf0c26157c315818b03ee1f8c95b933b13e227bc657946302b605c43ee8023044e03c423c8f1b2415)) (q (ReplayFast.packedGroup 6 0x1134626824117a511362268bdc8a0f00145f28de5161d136e5ec809289af26944c989e310ce25e226ad0531035112e3b1923c8657184484f4317a47a07aa146c28d073e1fb2146c28d062e0cac26a8c81180e112c62444d586562d7c1208c388657342c6558c3d19060cb418fc3e90e76201218bc317051a379458f8b6316ca09045974317851a00146648c59199600141208c22851b0c7c3f6845f01e2135448f8c3f0c221e1419592730e621ce448581eb2156456c86894ab1b761ec40ad86e9182e06d41db81d1051a02b4169831720720b5226ac867048232b222fc0f118823434226c73b0c2232bc0da87f488970fc420dc73b06550e560028c25067300146268c8c8657184485f431f8fda379410080f108523c041fb8b688483184439d83f721ad060e120828a802b1cc439c890702d1001618f8183002a00148ce83a116090c7ea7d80048307060c00241258c4617ea002c005024a0cac18f8339074200141ca816929ca0e7461c4395800a52740d983e3083621c443a9019116a07642c7861f19ea2f1c0c7876f283e25d466d4339800a3422195c9b1063f001400a8b608233053c0778994802b046400a41b98e62203a042ce5902063ada00ac0150372021201bc037089906c61d3832082bf4f84a7e4085802a0a8c0c58005010a057c0f98ce3063e10343b7839d11961b7c0f781b101de2cb40a793b50c9e4ea40b4431f8316338c0f9831f074e07cc1518419181a0c84779431f85460a640b58419165a3c241d581d31de609b413c8ee718fe39ec177811f1d51074e15182a5054e3b7c9668e7a82bf021400a815f03a60e9c1ce800514c202cc00282a308320c7c1818e8b1a323d7c147832b1891074e0af8005002a0c0c04282a30832102c19c832503a602cc19289691bd63a2c96a80d71bb21fca0e9cf7107ba29020afc085002a18c405e844b072a0014181841905460c9477981a303563b4c22f8e8b03a602cc4908923147229041eb815f0835117e20c82a3064a00141818d1908223d7c0b481632769112e20c82a3064a00141818a430fe60a8c32589691bd6270c86392d511b23764745842581662962208c0d70c3245521f3d2b905ad057e438887312e621d200ac15f002a0214283818311be22ec7f98005083214740b490f52a3100560af8015010a53241ce9189177e438c46f88c510f622ec7f981ab12d231ec6ad855f02d243d49a58424849b062c318855f0b86186451240158382057c0428ce323c6102c3cf8193002a300c0788a2b11be22f445a87650b761dfc35a88c510f62d3c1ee8a21119a0c041264015802a106467180051486237c45e88b511763fcc2dd8c0307ce05a487a934b145a0f7446643e78f3e338c0e0818b0c62157c2e1861b0a3216bc32587610ed21dec7dc88ce87b71864483424d844a24920afc0050832057c12680850a3a05a41ed81f3073a232c0d893a918710f6e1ce8395800a106428e8169000a272c21288731fe643d461c434d88961b12148c0090521093604294c9177e46248718969074231ec3b78005139618c420c83271bd606720afc0f1069a07cc12680050eca057c5f980150f4e2fdc3c98ca707aa214c4398875215622d41f381690b6e182c78091df0efe442c3ed87310e66056c2b48f0b101e4714781845f13ba276c8238f0882bf453c438887310ea456443290ab10aa22d41ca800513ba276c0af8c38869b09341a6808486f30de4474434d81e20d3400a83db07cf00145fa43db8eca2fdc0b485b7000a272c1ee842310ea22d43bf887321561a74398860b0f2618c420c880f072a442c2b483a7064e37ac7798f73065606ac0d4926f143e51947234395800a329a1a6c005139600540028c39084a21d445a887122b2001449f81690b86186c3c38ca686570f741858f710fb61f640c586311bd63bcc7bd81ab03ca0194a498eb6850718448b9424d800a10645ff80f1000a272c2128875116a21c48ac824d010a0f7400291e303560e9c0d18c390eca001420c923d02d21fcc30d911d0c961cc41958a3d06f909360028419064e272c1ee8d0908163dc20dcc8df118a21ec412418391be231443d914f01e104963e28d4682331f14042c0051a8d00560c18005883200146338005002a02141f3878e810b02141268a3a810b0014a5d80148067182c3078ce4802b0a0c3ee800503660a0c3f184db0aa1001608c80150506185c00285c7006605a459e81b50f1a37bc485808527ea07fc5a98647149a4d3a042c119002a00cc59e81b50f1a0f6c6f7890b22b60edc14690ab000a05a43058283142604945eb904f152a2d4c18089568067171c08c80150ec60a0c30b803323764fd40ff8b4d16a6191c2a4843916ad00ce1418119002a00140b485b70f32284c0198b4d010a1d8c18583e50f9e40445ab86b512f5021608c801500662d34509824d16420cf4141800502d2182c4a789530f32185c3d3854b010a16dc40786fd0e624b2c4758ff30ad6110c27984f7096e033c4be40338232005450982830f4e11fc0198b530a7206e45d287ad01e106e61518119002a284c0198b53000a05a44a8894d049a2c8414187a706160d343c74033800a05a43058119002a093459082830f4e00cc042c89f01662852019c47f0f321d8c40786fd0e9e00cc3e78b56802b00549fa82830f4a185c85881b9000a) (q (ReplayFast.packedGroup 6 0x292202bc17f00660dc405383c1014e0dc4019817f07b20fe4059861d0546015c597876310ce48f459d81eb0f32170c12083a9160608646db84111d09015e1ec861d02fe00cc1b880a70546062c6f287630826219c91e81eb0752170c25782411736015c20dc2191d09104e3b18de50a2231221fcc1f5165e0fdc39643d980661faa192c325180d0f0658f8c071bca0c963b38511182909062e1822ba24e257a0efc5430966416c431417f80661fc202bc63108224a5c0bf403386e2029c02b87e9045609040ef832503d600cc1e080af0ebe30fa1e0cc3f04020a8c3828c2f14761bbc1ec432584020a8c2be80d7064a28ea0efc2010b8e30b48f893f5048206cc6158a3b186616f40ef884c84830904a7281ea8483090410082a30afa035c192857d14ca106c1fc884c864b02cc73d4241a7ea090453283951099090610085c70c2a191c2948c2d23e24fd43c2832514ae2e0452e422b8fd208aa0e7c0b9039d08ae1158b210ec637942888c16845708ac5b38de5073e16d2115c39f048203c20e7c6ef1d35015e1b880a700ae073c633800514aa06cc00285d0839f08ac0d981690c1600141e0875301661d3c0e7422ba7ea001461287ed000a29542df862b054602cc11587091cf6139c22f841084570e5415184590b7e18ac078822b08261eec0d194aa88270a8c80583a106510e560d992390aa2207c2e694fe864b1cec38e817c80af00145a380a706e2113402b85c7072a141c30b8647000a0c942a486eb0e363c2a192c1690546035c1fe8005064a1264375850c864b0a8c06b83fd000a104c74a851d23ce1d0474f83251bf636aa28ecc1d088a306a1fec00507f911361ca80570a0e05a4151800527ea2d1c0c5844d11b222ac9d28b368a1b1c6c74e444da7ea001452a80b31a761d8c002844d0a39141e00281f703fe2c54507886916890e5602b8005184e1d641ca8f0c87fb02cc05c8a50872b00140fb8b15169237a45a240578b8e0a8c002855f0c260ff422c87ed072a4fd44c88057297a2d1c0c590f926761bac38d80d9131205c462e82991e763a741558f6a872b0e5415180d70b8e11643098325092b402c99994e7204d0e561fe87ed000a2d1c2af80050ec60e54226c5c7185a47c484d8dd918ee0f4c25680dd0a190ff60fb84948457267446c84110f2a1e643db834b04550dc605383fd1a12113462087e906e21d640f582010366058c3a085071406299c9fa8cec8a0f0a8c08080b31d9a3a0c46c93a486e331042be82010fd2171c2838a671a1a05f41b88ced02fa20a4482881f0c221c24294857d185a075467c8fed0e76216c3d745078afa02cc53343718dde0dc222fc7b71b750ff6684850707fa0e7c3f4845e8a0f0ff46f28b6887fb141c3f6433987f21cb2053c3fd014e0ce468483fb0e5b10a460243fd8fe20ce605383fd0fd20ce22a8c3f91eb50ce63d3889f067211342a887450e591d4e6338a308e8b185c0d980050e8a0f046078c210ec6360c3059257103e073c60f8bd7015a30ec60e47458e8a06cc0028c8d0f0232da3a2c005191a46446c18583103e51dc5868cb307424d322a8c005184a1544396c0050f0515460d985510e8a05a22a8c7a7113e1544396474b8abe205a396c55f02021e642e386170c5600143a5872d196d1d2e08085c703aa30b465e80e101f63aa22a8c1b3000a15442e8c753196d154600289b713761dac0808799031e185c37e8c990aa219143a685d1197a2ad499183a1291a19c41938c188ba304040ea84ff01c214cca594339800a30941e0844d06721ddc22680050ba21dec3a5478398ce29523bdc3f903aa21822e8c7990b8e06cc00289bb01e21dec2a88763030a3efc61685bd0ba232f23bbc44d0f061ddc1e0478383fe1b423bbc77706711e064618bd68eef1ddc3bdc1b3000a03c43fb8cb68eef1e6400286fd1302326439887770aa326dc2a88cb28eef16f40789239112d1cb605a885c8aa332d40b88bd887fb1fb42a880a707fa0e7c3968c3f0897112c0f5475f8f0a1d8c2db87390eee0ea4822472d83d608043ac81b30e5a47b49828f0c87fb029c2be875f14ca1dec1fe92f319590ff610083fd07f63c023bdc2010e1214a407883f908524f4a3afc0a7073e1fea2a8cc410fda15443af839f03d6506491e475f8afa299a2a8c0a703661544053839f0ebe34340d980f119da452448b882c8ebf08042e38c2d020208040ea8ca28ea72f5c3a7d2dd103d069e35d81a68e97319c51f472d8e8633a438ed17506551c3e2198b8e8ddb32346598cb7197a1e3438e46eb8e1e32f2368c00514a91a8e25990ce8c3f001464646078f461bb22dacca901e10a363b28316814f0a3405385b516c20e7c61c8d09189a379465345b5851a029c3f84551a75207aa053c7e9000a029c5a34495800a2d1a053c7e9014e141c24a81690a3b00146468c250ec645ec87890f4892b029c283839583ee185c2e386470a521fa40028395191a1d8c8bd890d121e22d444c849519661264a5e91f1197a2954a1a8cb6892b1d8c4ba824d87422e9a053c7e9000a141c05381690ec6001491e8c24814f475c2e3861703ee191c63b80dd07a647640e087991b4e062c3f4862b0abe4cec08b823d095a029c24a84bd1e2e152c12687610a1b32cc2868cbc8a0f1fa4226c005199d0a36146850717a200145f2839f17f2) (ReplayFast.packedGroup 6 0x1b242e487b5035d24961d4839f125610cc3198de5074a0e7c078894d02322e5c49280c30d9210a449ac1f50316386c9b581ef042e179c2fb80eb01de24d4464492583ea0e7c1d28de501e225345cb84291c364dac49185e70be62492491c1f51c36085c49188c8929b2de45e78867173924d61079039248a05249af8552925710a42554925831618c436491c50b921b2482f86a5069a1dcc9d2849f0291248e2fc85e7277e4e9c3e1492191921a94845943f0d8907a63188bb503d251923dad36b121e07bc318821711921b2482f86a5069a1dcc8f987b4921f43fc81c8049275512ae041811903ea062c3188e1b03de12ac2f980ef0cca19bc3b98afa899f133c30d8fcf198619c240dc295103512762af849c91ef16ec46f873129ee22f246dcff503d5226e0b186052192442a3c8c00513750f9e81683e68db32f3c47b8b9c84770ea444d40bb820602ea01bc355006d061e0c3823a8bab00142ea46758cea23b2341cb1310f911763a6845c8cfb07ac48745a797ee271a287c5a70a1d1136277844c88df189423746038032236a032c41700c916b62b287908b471a0c3f944b58c6212d228cc5a30a31140e5318f228987140c937442f8b5a10bc33e44b3819e180a020c4b30a864dcc43181bf037a0104011445d88ba25ba0a1c1f30a52230407784b30286020c26144398ec610e2367c941000a26ca1e8c00514f5085610a821307a2268a301c21325d639321c0c6030db108ee3b2823b0701149629286ce923f42cc1edc7310e720f6c0f549178c22534c5f888ba8b574b64078441d81de10742d581ee922b534c29288ba8c531d9491e446b81ca11aa2eac311140911ae23585bd0c5206143b285d5200d23c64788ccc9223441c078490f968a001453b4907948e00144fe4905941e00144fa49039c7e3be41308edc92034bbc62148fd9faa2a9247ac7312956522a478c00515e1236608681131c5d23460888e6e916f121c5dd84fc8087002c0218b328feb1fd445b44d7800a2b621c6c38d09ad233e24a8a60919b1b6c160869314d1232e75a82ab1d6122ae4558e348237046c4b3452ba7de336c673852b19e9230e0b48ae8916f3e7473084851f2d22ae72b82ab1c9522a61538e968323064449a48a78db6229c46942b19b6a37ac1588d3a914f1e6414d45b5914e22a47ba85b51cc122a608881131cb1229e74585b51c691dde3bb8dea914b39dc74a85691d3d228e79b8e9905563d9a3cbcc7f1cf509463cb82511e8922861358aee9133047444c489b80b6067c1cf81ad2911226603081e528d91d163a28f2d1cb209847bb479583ca4452060c0c10f2a396244bc03f00b62bf4049488d89ce3e6a43ec0071ed90416151829c810b04140424875813e0afc97647958f2a3dd205fc0bf1de521b60938f0890d304fc784486182663c2242ec6d11409216e0d6819f0d490b6616c900c90af0a8c068483382b2457a414c5e717d51e5e12887971e5901ce02a80728ff34b5438d9093244e1fe2117c22f045a195c98a48258bca4122410cadf196e289c67348178bce4a120f8c18b03e120165d38005151d1ffe663800515d91fee10282408ff31aac29047818f0241f23fbc2ef1ed11fd63fa8f99090e397a3fac4810906398a3eec6550eb51ec612382450caa001c11847af8b3246ca3d6c245048e004469a42b79f3e3cd415b8e968f2f094c72c4085810a3a2a3cac10b1d6d1e2ea6d8ad48f0f1a848494461a05a118481447838f060c1c1848a548f0728841858ba68f0318c44cd47538b924f7216cc7531d6a0b64759475385ba288a2dac115021e3a5a060c5b51cc2043471d40bf8ea63aa2000c0bf00020302039c02700e51dee39c81ea8eef000c69d41058eee38d40828e3a8eef04240878e708d7b121435e475f9c3238242b48d808ea70424720474f85663e823a2c7451c96098c79b474584be0974731472d86122812128cbe304ba094472845058a0a3c2238ec1a91e111746705907529e6070482542ad88fe120c1568f9a8b6b04540848ec08897112c502455185721b84534451d850e10cc193450d8dc20aec97242778d4209da283c2bf212902ee01380952592202c05d44d7871e16ba24ac78b14b5117e34982c7190d116615c9226889b1a44929444b86162b52212c5152001106ea4e8cc688270a8c19443f987f22aec1f48aa887f30f5c1ee8aa687b30f6406f80e514a50f6650780e316850f064cb8a90872b037c0728a0086e329cc538844514ed0ce6571844515b50cae32c86670e010c968df832a848305ac784417f82661c22053c2b11dbd015e7848be91dbd00ce0198c3902fe0e7c120805702fe00cc1b880a70546135c3b183a9247a0c940f582190b860f0421483391e66515c1ca43c1a77e2ff41164395965e219c59d43398b8618c40c594870c9d0c965cd8867171509060bf803306e2029c1ec82a30482271c225431785461252120cde507522d8421483fb116e3cca02bc17f073e015c0bf803306e2029c120839501e1090619c8a4080af05fc1cf8033014e015c21282a301ae0f640bf8371062e2c7c3b1923d03d6186c12083a910da3a1218bc033014e05fc1b88de5064a0dc4019817f0ec6029c21282a301ae0c5c019817f1bca0f641b880a70546186c120841310ce0ea420d8b9a80af05fc1cf817f00660dc402b8a111bca)))) (q (q (ReplayFast.packedGroup 6 0x31c26d90ef035d136e10a83a90b8e185432391f1018e174c232875909da137c067862b0126004c26784db078e0b3c403834889b70afc1a983c5078642b2267c7590d92411447a8f1c86130c2453044b3848e09143308013069112c61fb8996842b08543f54399803a12c21c0c5c307320e02258c011001200640db448f895e123c46494270701123e25785c30abe069479584da88df240c12f825d1c89111e5728a7b0b962812222d0a9153229ac69c89f8884f2ddc5c58629151908566f2839f042a03c41d28b6116ce086c59044019e660d447c243b1a9da17721ccd03921fe509c2ba800b27e245ba1c0c5c3207222042bc916f02ea201c7dc424da706170c440911d2072012c92882cd049a0b3a1acc9d913290d1ea6988b9203247843c7424d89de417210ac43508020fd407841b7aa1233fa0a1c14301122d9c1cf824d195a050e1d28143036e02249a38b208287050c0dbc215036e06fc2b38089068e534c9a390fd072200ba1a3c1bf0ace0dd460941b791be0e640db42d181e2219c5b4424d91be16ac45c42278d76325210ac5bb1cfe22f445a83a5073e0854a1e80f0842b16ec73f88b9203206cc1a3420d856a3dd2103c5b907010746009820c837f07ac7fa83a5073e07ac0df8fc1117240640d99149181106fe1d288db01122c820dbc8b9203206060d9914901e1050e0448b3c81f3111c2b640898112170c2af81d101f2089c31981cd19c6290c0c5879f0382050c0028215036e186c0798be50b76237c45d88bd215622d45b8815b22a61cc48ef80f10a32356a079c79f038218c408b861b0abe14644b485af0dca1db43b484ce811303e400281691316001407c8227039a0e7407887650c960cf44dd81690b661e7c3198ce31486102c0e08143042a181431b88bd116a081c9cd819301e602241d38ba7064e0d7c723877e81e7089c10380050c6603e40e68ce3148605a40c587f312d20cf40e880dd1a9e32cc0c080f3037e32da103c0050c6603e411381cd19c6290c0b486050b6618dc3f988b9112a074406e8cbd0a6a09346598207030109369f9850b17da12b43858cb71bb2167c89242078b92192c4b4879f067a338c205814f0c92115c00384750fe60d8c64c913a81e703cc20581c10c3a1bf48e184b31869074611381cd01f2338c42e41cd828603e430f41cb893a11e48de41bf888a17620dcc6630cd21c5c28f41818c0a00145f288c717c105863028b8c82bb05740b04173811a47142e4818b03e643e41d3817302de0e742474143836a03e430280050b7606e4612814314aa2f7c46f889b196e22ec45e8169215622d42e181cd02b6447c5ec87311966477ca4b824d01e1050e07c8005137626dc0dc8c25031618c40f990f9028603c44338629199e05a42af85c30c9e33541e9815b034a057c07586950bee06fc0c087d9299d06fe23c85af0fbe149a0c0c00519661d9419689b9136a16ec0da8605118232f431a90a7153e22e445d873f0e6a1adc8ac8865215621547e49143076207441ac8181012e00c42374143831607cc87c81b901f2001461289bb136e0eb43188633028617248e2808d037e0e840ad87f3197a2e9c0e5855f27c205c45918426839703e400281690e82222442c8f2f0a5a086466781cb196d050e07c81b9000a30944dd89b70b7606d431987f30286193c1d0840d0ec2462c667414381f20014659816924461f040b18cb7015a222430e814283970b445f241b98b7606d407c8605000a06e452a88df117642ac7f98c4317ca081c6668bf702d2072c1ce80f12302333c3c98c57000a33345f288df117a22d445d8891137226d42dd91a923be19dc35c87310e6615a44078cb7016a3ef445f84b111a9072e302800525f223e40e5856d196e1cc4056879a840f03e40dc800514aa16ec79f8feb040e00540b48619196d06e60dc85c901f2062c00281f321f2471404681bf074e05cc0b7839d029e26dc247c1e9084d06e61d380f90f6a089c31987f317ee1e4c0b486050b7600146a78635117a222c45a8a5519662e9c5ba848f22722f940dc8cb68f6b03e400281f3074e1d848c9441da05610723b0d34d19651b6629a8cbc8b13266416b44278046418455f422781f22a820dfc0ef141506dea7080f9884e06dc1cf8de50f6a1b6440081eb134e07d40c589710bce4cec3f28daf0b8610140f781bf037a17cc6f286310c66089c01183a901f2018c2d787610eda0d342c493971959162629484a90b11200631480f08db3109c36c47b5884e07d40c581b7080a07bc6f280ef029e213436c862903d6269c32746d99bca0e9460b45918c9e07aa213c1b712e20e7c0fa818b080a07bc1d289770bee06f42f383451aa621320dbc3a912460e7c6f281f50c0a16440db84270db106de21987b5074a16440fa936b031642640f78059125606941cf8de5100206dc7658ee106a22de23dac3a50b2207d49b5818b213207bc02c892b0c62386c2f9823b146916462148433124625340fa818b03de0e7c6f287b51002390c77a8ee9022a3c448cc85908f6b248c4a6839f0c66386c2f9810103ea062c31887b512420c2445749218d92172462a47b59c3617cc1d28de5031618c446487eb0d921ed42e48920929b07d41cf82168db32124426918d0db124ae01f884092470e7c6f283a5124a32e23dace1b0be6179c0fa818b1246) (ReplayFast.packedGroup 6 0x2c0ac81b78fca00ca0accb9d039a2de48c093570fca2c2207fc3a9151d02fe0058063074a02fc0a183a9073e2e6c5e48b77066e0c7c5c540bf873e0ea45418a9114fe2a345cc8a8080c70e9421980ff02b2018c00587e9073e02fc0448032817f02fc0db8033230203c20dbcb6901e2066e9ab8c40817f32bc59e80bf194d06360c687630efe16ec019418d91d223cc91c910f12d904860058ac681ff10d40ac800b073e10a4396812101fe3bd20acc7e500c706340ac81af00c506363f3806282b310cc031800b08521f9c3968ac71ee20fc457940ff81fe0fc455c4121849e2a9c07f8120828b4d1c552412184723d1c46b8bb7176a3d847c082f71d7103fe1f483f71595018e031800b02861cb438740f5886a085a031c3090e1d017629d8ade8033240c2378e3d04c63b8a005c063003201741d480c301fe04841cf926d001641bc1d2948d20721fa421487bd0f760e042fa84fb01e9048621480ff003201741d480c30d9207f43f4839f074a3794031831b0f321f943d382a32a122f5438f82970f7a1eec16b80c9019a124407a855f0b861d1c3a68b11240215d40cd83770bda0744a4381b70ce211ec03485af24fe0484354852b1f563ebc7348fa90d7a3eb207fc42900ba07f400c87e9073e0e946f280630e620c6c3cc87e507520e640a28381291a49b401f81eb000e05040a4818d01fe14a42a1935115da15bc853414580c6006402e81fd06361eec3de839f2a121fa406183a51bca1cc43f283a905ae03340ac8247176e09145da90570966198c00981ed02890566364839f074a232458881eb031a2bb494587790ade23a486c915906e2368c07840638852018a07ac0f503d5018e21a839f074a006402e831b0fd21e6440787e50752030c0ac8063176e21245da90570966051c0f6c5f51b9105663cc880f0c3622048a98fe1089a012e02583e681eb03d40df842681eb29fc5468a8724462a12031c1eb0d920634552928b0e823ec47ae82e11f0501761d2805c80bf1bf439b8c9880bb0e7c21983a900ba0dec02f80190fca379438f947b176a10a421a8ef51dd2390c1728f1523323c4408a8a2080bb080c00c805f07521e643f284290e3e01741238bb720ae12cc35783cb0be617b40ce8eab1dea0bac78a405d886a017202fcde5075205641bd8bb5003203d407d947b00c6017c31687e508521fa40f6855f0b860e042d784d3119105660ac820387fe10d49bc4159885205620e8c4b309ca51920acc0190f321f941d487e902b20f1c5e18729049a07b20acc01907521fa43f289950f320564a028bb70e36207456686a9212640dc35581d122de17d41e585210386080c3ad85c30702123c10a874b05ad080e3cc880f1fc20b042ad8457119107467e283490016062411985af035a23220acc3a900321e640e883cb040610d40ac42158b861e6437d86fd0f76454c7bf819b034a05d4844918f036d05662f985ed0b8605620e8c3a9096600643cc8399086a080c1c081d10f76454c1b081a520be23220e8c61b0b860b5c3e194ed06d241bc5ec81d12401080e00c87e90fca07b60f5818d26a21114576418d837e4c5c91e8c38817f4c3c07840199bca08541d483ad00321f9c0c6857d03d6080c05f81af8c66067e1d28032817f3c9405f418d873e085400c87e7031a15f40f5819f074a322491e8c3e833f085400c87e7031a15f40f583a5042a0c6c101857d0c560ea43ac80c30b8e1b240cf90451251067e3a192ad1c323df47d181a528ca09641318e54831b0e7c2be81eb074a030c9fa8aa515e2063453e84b114d906363a186090b6e06344758ff30ad60ce41fd899680330e7c21a8018831b4d4493e4019885200620acd465156d02fe1e08a9280330e9400c405d8e3e3ba477a82e31d5500662198019042a0ea43f3863307860afc02e80bf13a203d47da81ed0066281205fc05d075208543f385c70c6605640d784df031a03d405f405d875208541e182bf0fce171c0d2819f00b90afe00c85c70702184c1d84019838a00620acc3c3042a0ea42e3862b02b2474ca3282bf0702184c2b084650bba122446442bf875208542e38159035e063407a83c30fce0afc0f684dc857f171c0d78189031a18ac8e9946506b254241df86c911920afc02284d481eb0dec07a43bf8b8e06bc0c6862b23a651942cb946d077e01143a943bf919215cc2c4804729520efa0acc3c3042a05642b089bd093611920acc3a9033e0f0c10a87e70b8e0176315875902b22a2444984cf03a2136c01f82331082195432c805d0ee60d24795907b09cb17cc1e544db85ae0d4ca1c834882b30ea40cf8849078608543f383592a12151c3ab905300324d6c011901d0aca05641e284db28f6178c7f283be89bb1d6426e44db8c5642e45bd40198032206a1e1c21507521f9c2e38633185a03ec26d84df0786069405f44df806627da26dc215075247c436486150b8e30b43f3862b0786066c0d284db1192091c12290570d5e40144e844db921e51cc32a86590ee616b21e1c2150752171c30a864709b60f0c1c084e508c90f0e26d82150b8e30b407d8759078607b426ece671e190f0e3ac82150752171c30a864723e218ac26783c310d640721e1c3c30bea0d4c81c82c109f50f0e1e283c31f8a17ec26e82d7007e024c11980130cb20d2226dc2150b8e1f9c1ac9509019e)) (q (ReplayFast.packedGroup 6 0x2014006879900960564829818f0abe170c2f683090b5e11e4168876b007a3f3c2fb861b0f861d3433886e717ee0e840c682d5038a0d34650839f04060a34002819700d6335c0bf8ae486130e2c1c383c685a3019c1c64197873e170c2af819703521c2476a417f89fe05fc066832682ff1d2c0bf852a851b17b41d0839f031e170c2af828d09fe0b443848ed50b5e533c0cb8067064e01ac066852a85a30e841cf8133064d0afe2998cb2851b17b41d0839f051a0afc384428d831e170c2af8ed50fe216bca6781970e22019c03588c11975080e3b5803d02b23f3c30d8bf70742063416a839f15fd056630d83a117ee06341cf800d0cba5424204906302b204dc10182d482b30e7c1d095090812418c32e861b17ee0634006820302b108a64ac8005125d080e30d87f123760c220acc2d502fe1fc2054c2132615012e1e68383157900f61cf855f0b86063c054839f074200f4193804a807b0e841cf8bf70c36063433286630096170c2af800d007a454c4c482290f760a3423d81590406132c0118ca10642458416a428da7ea356c3f84229826604bc8d5403d82e22fdc30d818d0ee21954006818f0b86157c1688309007a4fd406684c10b5e0a3435585710faa08a201ec00d0caa0c245fb861b031a1dc43328663031e170c2af846311021edc260803d0b5e0b5423d92448613186c3dd86fd08c62202168c32100950a3691887c2846700140478a7a8407031425b84ca82b304f409f85968097063c2e1855f073e012c3588389070a17ac2f683cb098a3812025c39f09820e841cf804b0b4e080c0ac900b1d010566006804b0742157c2e1818f23fe1a943b885af08f605643db8203001a012c1cf83a10abe170c0c787710b5e11ec2d386650cc6197c30d8fbb0046328414f8e1f1d01080e006804b0742157c2e1818f23fe1a943b885af08f61eec0acc5a70caa186c2af9153110205c40d2908911922dac0ac84ef114e2c9a0acc6650cc6402c5c982028097002c260800d0abe170c0c787710b5e11ec02586650cc6197c0ac82d7059e027c0118ca127b505665fb861b07420632025c6fd001600340c785c30c36157c02582c30f76220405494a680971eec37e800b031e170c30d855f22a6220402580a9898247fa01ec5c30abe063c64789830ee2199433191ff0b5e17ec4c4847b015245fa006c5c30c3605d48a9803d001a1eec0ac400d873e0e84193800d031e157c2e182330ee216bc355861b27024e440ba839f22a600f499d800903fe1eec114c65f05aa0a84a6487f0801b0a342af85c3031e0024006800f095e186c9c0939102ea11748a98747007a08a4119933b000e19c48e48fcf0bf6056416a86e105a2148c09393cc85a300340ba91530e8e003c01e861b0b863f3c0ac818f07420e7c99d804f000e157c23e8d5b0fe20afe0ff8326851b00f40ba91530e8e186c0c7933b009e12bc007800d0b860afc7e7828d02b10afe2af85c3031e186c99d804f095e323c2a981ff0aa90a3609f89d280d701ac7304229845219c47e786e505a909362dd845a807b05d422e861b009e157c0c785c3074208cc3639153073e4cec9c89381007a12bc12687bb0abe3b545d5832107bd09362e1861b0f4e227c0ff8329062d08ce1cf84c08453197c64784bc824b186c2af93331c3e34b406287bb0f72138c0928b2a844f06fc552421784323b7a10ac55f0c32032ca014203a016423c70f41f9a7aa34649eb41ed8c3222020e8c5bb1e91069e06f80e314e9066e4a481bf13c906362e190392722509c4404159a7224e0416b41458a7e1a8a090caf3261e2bb207ac53919cd032687a92dd1139030e3d1905300460f2c1a1860680e3111c57640638f3e414c1e6400b87520e94031800b0afa07ac06187e90eb201c405fc6330fce00ca038c6c9154a4a2c3a08fa28017002c05f819f0191002e03180bf019201c449280f500160e7c1d286050b7604840a28af51612219c57b41458c0a23fc0f6935716f904860e88ba125c62be207ac063019202fc492800b074a0e7c06180f501e204841688b2082434c3c0cd40f58b76089c07a8caf1e922cf207acc4f031a2c92064c39f074a2bb405f8063001603245418a93150229fc3c6876707da0cb43e4890d225a030c1be858301e9032605f80c91572002c553878d00c6030c1f885bb01eb4a2c42f40c9801602fc06480bf00c60464038842901861b2418d84ab126903265638af314f61d9c40840bf8fca01c61d2800b017e01c40a1803280e3002c05f814300c60c6c03889611792258c07a89c10012032409082290289048620281f926d62e6c05e81590806371c0ca812082b32ddc4b1896117160d6c2c840f58ca60dd40ac4071874a002c05f81431a0e0e7c00580bf0286018c1018405018603d40d380630636002c202807107d207e40c581ef01de053c4d28c150c9e0a32101c00b017e050c03182030186069e6248c0718ca1cec0d34203801602fc0a180630186080c1f58c388407324c89b8b3a817f0e9405f41458d362c9a090c72b169502fe5768af1028a0482031c063017e18cc0cf87e7017d018e1d48062839b0e7c5b641598752080a07fc7e515e5018e0318a8e817f0e941d4800b00c602fc07f8159039a080e1cf8b8a839b07440e6839f03db2bdc85b87e5172107461cf8b7e82b3018c07f80bf00c6) (q (ReplayFast.packedGroup 6 0x2ce4620414f81a60e7c0788125824a30fc0688c250fca3794620930f164104960698de509162c8208cc5e526f503fe007821325d5035e06b800b015207f41cf80ff02321e64219814f07520184092815903374e9c116804503a5056600783a9073e002c0548e1f0a0610a438a9509079a2f0c0df9053095e41aa092c39f001602a4003822d1c3e4ccc28187bf0f7604945604061848a2b143d880611582387c2768146829f0234045887f208a1b249eb412589de1c5444081be823303fc06b839f03fa053c2af85c3024a0c7408c9465082e2e142184119801602a41cf815915322a6c38a83e9051e04620acc30101123b9c5b78391085d04960a785c301fe035c1d4861b001602a44ce9333270234b470f855f073e5194281871501121ee40928c00829f089c06b4119885a3d0a07fc4330016035c1d4822f015207f407f81192016473c0a0411980160e7c3d6822f1a32027c3f28de5053a195c32f86c5119229fc5be81cd03a22bd207fc00f001602a410983a9045e4b5404680770d9241149ea81f9013e34fc5178799053a349430e82152905035e61c87e901a73094068c0051549008625f80b70dde1c1406b8e9a803b0e7c6f283a5158e03c45528b99002e03fc5784017a176242c8ad83ed001602a419687d0801f2514069800f0c36005c3f2843d003a16ec1cf85c3110215d4398815b01a239fc01088bd29ee2682068c01d0112254a010c017003a0e7c2dd800b0152003c0a7843d08da3d2405680b30172246c3be898e803b034c0078bf7001e06dc00b400f801e005e08c89ba801f003c00b800b015219a432d8707279600744f08941039e272200ec0d3087a47dc0eb400f8016034c0a7843d001e19a400e865b0c32066c0dc80d0802f16ec0078021003a005c1cf8159128e267c044914b12a905660ac89448337034c334865b0335056600580d3029e10f40078669003a196c0ac93cb01a218640dcc7010f39056600580d30cd2196c0ac819b8c3207620acc089001602a400786690cb61c1c0ac8235068e073c4a541598016075a069c0d3023300144a240d381a627b408c877b244a04660cd81b9023205644d641198232053c334843f0cc61c5c2a041b9823219b432d80d30eaa19a410181e71302072c38081b905923df2101c19b0b1604620cdc4bf1376056632d80d30cd21bfc3368755001637047d3411981a61fcc0ac894481a7034c00289bb01a604640acc1bf13bd034e08c80d30452003c010801d002e252449e892d128205641cf930f126505664eb89191272023c3e5870b0a3e04a438c4119845226441ac80d38452034c0f5815903360464101808913bd080e005800f003a03443348941073e24cc48c8203178a22e487590bb126e1e641084203887a1104294853b077624ea0acc7e901a725140ac86cf000a26bc002814f0f4a080c21e800f003a171c0fb8c2d0932034c4d68e7d13550566114800f0042007400b8089129224f42ff80890b7624e40a78fc1171222f44628937116a21ec0ac8931043e24cc1f08423175e0c2c1014229928a1f943c84211853a0ffc41542039232001448e41d98e023aea0ebc669003a0a740c641d3855e0b4c05441cb829e10f4220872e837715bc31c41b9938a002c0548305124d065e161914482d705ac7848ef103a63bca0c6c2d5277a02a20bfc32d0e8224fc1bc869c80d716ec1ea8853065a21c443c8865221e01ac31b41598ec64572054c15901522a5c0198159152e00145f287e717e9056654b8089161e2a5c0028be5073e03c48a68a9681532a5c00283a517c901ae2e785cd076900f603587e30079012e3b7862f031e170c2af82da807b48d400680050fca02a45a38cc702fe1c2c1d088050ede063c2e18159267200f48a9867b0e8e4aec0728cbc807b237c45d90ab0c0a170c30d803d07420d345fb818d000a056c0d281a3221600640478c8d00960ca20acc005198e2d1c46f88bd116a16ec2c78a3d0efe1cc43b09153283e068c047815882ff06cc3c9876f0fc20f4c46f8b9f117222f40ad9019116a454c47081d881531f9404480a8801b1f940bf800d15a905fe3f280a98fc61ffa006cbf70c360e840c680a9001a012c2048a97151e2a9410c8f32801b250c05483a10fca00342af85c31ab648d40bf840d0c662b1c53d85bb03761944729895d0c022174945868f104105fe3198793151e2b1c2dd817f14f606ec3288a0712ba1804398928b212e20820bfc6330c9e217463e94dd104221e40e5910f15ca14d487240a98c660e843f2803d17ee48d40c785c30152454c0d1817f07ae2b1a0bfcbf7154a0e84547861b031a012c8718a9714f60c3410c808f06523b72054c76f07a61b7c3c990af0fca18bc2af874d0e8e19c495d8b23200202a41cb83e3212225a453d41598ffe21745a381d7197902a630d855f0c5e1dbc36e83ae80d70e7c02fc9b7000a250a025cbf70c360e840c6839f007a00340c785c30f321dac03580a9203a0b3c02f804b06121bec37b834d0bda4b0c3a58671042208a4464808d162102a63b58799007a186c109815901523f3c3a4415980d62fdc30d83a1031a00f42e1843d0aea069400b8249069a23244b5406b8ed61e641d0839f007a186c0358213057a0a5c3e183270e9a19c40a79235037215243f8406b8f32063c2e1804b0bda0c2496183a1073e) (ReplayFast.packedGroup 6 0x3c43088765074a050c1a2832d06b645dc7498cfb0b621042007c017001a003c03580990fce2d6c646409983ee062c2e3862b035e333c3f68c8d0ec6185c0e091d923ae37543cc864701e20f4c06e87a90a52026406986291982157c08b823d095a32f437592590a1102668eb81f70b8e185c3238799031637548ec841f01e2062c1d39063100a07a43c182391b963d2c11e86ea80d718cc00b800d168e1f9c0cf400f802e00340078b47001602a400c87e90fce284c05f8b6716d200845a9839f07b60c94078400f8b8e062c0fb806b0fce1f8c4788099029e144c0788765074e36b40078cc10e1205dc2e0849b166d003e078880503d21b243b0800e81331e2414188fb10ca144c1e480f080d718cc019806b074a333a035c39d0f1a189c0fb81b501e20fb485d890b121a456c7f988b5225a0ee41db83b506620cbc03587ed17ee05a42ae860b115a026436980ef01e70e9c40240ef8c1616dc4dc8187211a477c8d48cb30e7a1ae48f891b502ba03e465b406b81e2002c41180a8802f003456a8a7b1bca00745638aed0fce0e7c57980f1002e0e940a7400d883200141228af314f600348f488f100d603bc3f981f716b62b1c289844b07ae03c43b28dad15d2184c605870902ee15d43988b37074e512424d928a81df00340a1841911e200143f98b5b158e072428980f080d7106447880050b46338c0788ac700d607240a1406b81e207cc0c5894302e60e9c40286c9251607a4007c2391ea500360c5800508321f8c576800d01a2003c078806b140a07cc6718ac701de03cc0548299051e06c47af40f3800a250c3f18aed001a034400780f100d628140b98ad90eca2fdc57485ff074e4a2c54f85310a6e2b941bf8ade81df001420c83a70f1501ae0028bf715d22bb420c81011f82231443d844b0b19003e00287e315da00341ce80d0801b00143f18aed0f26062c20c834f001e00349258ae90e82019442e8fc1117622f44628ff3116a21ec569877908861ad40358fcd148625a463d81ab03520e84253928a80d700144848ac680cb492c206818b03e62efc9b581ef01de161c1a583a11695003e1a780050fc62bb42dd818b12861064078806b140a07cc67183dd158e05fc1968ae90abe170c10a93e119aa1f6c3ec910d02e20194007833280d71d940028aed0f26062c3178943083204048548ae90b8601ac0e08a43022e037407984ad015217547ff9335049a2b7c4388731093a225484b8ae507e62b62035c00500d62b1a122c2450f8a001420c8a7b0fe200141258a050f4a2b949fa8adf2a02185c858843915b1092e3e284190fda1f1420c87f10c2e171c32385290ec60404002841922d22b1c3cc8c7723ae0f4c22584230f9e21c44398ae521d622447f98c2d217208f48948adf15b2157c2eb84d115d109163e28005083229ec0fb87f08477376c6f582a51b6908be50f808913ed08b65f388a5056a3b647cd85691f4d08a67cf8f3505663dd2113cf091dbe0acc77940e78dc2018a007c00f01cd030e00780c2843f003c5a84173801e05ca020c00f00810866007878083bf003c0ef415f801e057a10bc00f17250856007864e80f3003c03c4211801e0d720fec00f12f907e6007833a83cf003c92241ad801e414a0d2c00f0e4d066e00792ba8293003c8e440d7801e457a057c00f222d020e00790f280ef003c7e94063801e19c2011c00f004500661d48019151e01dc031839f0032022430287e50b762c1407892e3179d01de00c83a500c60e7c5e680f10436053a031c3a500ee018c2be875903d6002c9fa8705015e0064054814f0d921d047d386c31f4501de1d280190fd2035c54687e503cd018e5e3801988660062030c00f00c5006612781fd00160064364808d00c20854904854d029101860058061074a093c00c91350152402c04f94750539006603083a5049e002c117800f00c20e9400f824f001602a4041809f00ee349400c808d22be159411d8141208a08649e78f2282833cdc3a78f76803307f400c408380c20e9412781fd001602a49ea8083119225fc0a04083849e023410b904480ef003c03083a5003e0e7c0fe800b01b6027c0cd80770106457c829856503f20f141a181a504aa180a0d2c08d089a06b40d2839f074a093c10882ff0bbe19542ba875b1a8a07aa0cdc24f001623244bf814709da13e41254061849e002c054819b073e07f40304211801e0e9400f839f049e002c03b823b05fe15945c984f88337002c054824f074a066c99981590422085684592090d9211cc27784ed1ad5084612783a50016066c0548503279e4f5a101c7db15990186424806083f3003c0d2883283cf0d3c01941d99182331a0ebcdf11bfa35fa0e8c619270e15ea0e7c2c5204107360e688cf0a5e14d467341cd99ea125429d8ce0803f007c02f41cb8f760d4a0dcc213041e136499980a882b30b3c70f80a8803f10cc109820f001602a49998e1f0cba19ac0ac870709de053c3379387003d0566219800b0152084c1078e1f28d2084c00580a9041e4ccc70f84ef029e1eec00fcb1b03da007a0a7c0d31549050e0688c39154a00143f38c24824b326405440d3800a309406880bf1871034606980d11476002c0548aa5073e022430280f1164204944808c1681a3035c552808902862c840688c25029e28ec06b81fd187e2a941cf80f123da))))) (q (q (q (ReplayFast.packedGroup 6 0x16742c98131130e067c0fd84a6826301142ce859302623664253413184fe16742c990e7094204c40db8da91bb6083c6288deb264a52342f885e10f86088c2af948a84470b746ba41b7836e0da42a685ef0b3a17842c9837709f61a4c11184a701220b4a111c22304fa0572111c693054e376c11186db0d7e0b021bbc1b706d215342768377042a09f443a833686ef0da42768045036e153410785650b3a164c2538379066e027c1bb802286f309ec0ae4377810234721b8cddb054f34ec1538dea836f0da42a585ef0bc206dc27d80c906e10d566c08e1906aa37fa1b8c00b0fe506de00583690a96083c2f885650b3a17842c98045036e087c03f84a70f9a1f0c3f943698bde16742f0859309e613d425184a1043606da155ced105563b3a1aecf6511523dd2162c00b035e0e8c0b94021846200820bbc17722450b0e16186d7058a1c0c3dc9066847b0e9411e814e85871efc2788c72847b10cc005834f086a05aa0dfc23d058606fa034c5a10b3a1594034435b919639c21accc6f10ae13c404e8fbb0f720b121a6c4ed18dd0b0e161800923f900be79f802e80cb1e4c03243478a6611aa021c04500850d0e00c8c66834b007c0d240e78426039a07cd33301f10b4605282d080870d3c02142438486225a19dc00b0fe10a762b2829c81fb402c07e43398d4a419219bcddb1bd60aa4708406980d2008a196cfbb053d0c8e6da8e11056637aa0beca6f0cfa145c58a410782fa398419681071c7105f60be83228667399472c82b31c95029e77980a71cf50cc60d683ce865b0cb44278e60865f37d46fb85fa865b213c46c40e78d42039a195c27f05790ca662c808915510c966728a5f0a7614bc6774107821a041c719417d821605f2191ce73022a2342190c00508a632fa18fc4e920750c7636c8a54861f05c401141bf850613ea0bec84f1ce6040c7474073901601ca0b0c3dd07d2322a090c693061d02c655e83cd080e4fc2031c2dd1ed100ce359806280430a0c279401da1822b4a00bc0330042005c1cf80f10c6600740908a7a803b008400b801d0067003c0198021002e06fc1cf80f1001602c418e8d0d0032170c533817d02c242ac67688bb17b241e466f431d83661814005923923da207ca7f801914c902c60198021002e06fc1cf80f111ee454a019c021002e056c97e800e80432a84006c00d00662a84007800d0162034c56a802103662fdc3798ccc801b003455080d28637001422542a38546237218cc2a314f10c5e1518d92861f0a8c82a422b85464eea061c2a3045502a606180a8843f087c054430d873202a2005c00b01510c26151914085ff0a8c3fc42db8546392216bc2a310f90b5615188a685a70a8c5de42d185461742167c2a317650b36151832a85970a8c2d342c9854648fa163c2a308210b161518c6c85870a8c81742c1854629a215ec2a310fd006e151801a85770a8c34142b9854613e2157c2a31a6d0a9615193b8853f0a8c976429b85460a6a14ec2a30c0509ce151827285270a8c149429985460c3a14bc2a321950a561519134851f0a8c8e7428d85464982141c2a3224d09561518d32849b0a8c776424b8546270a122c2a30dc508f615192d484730a8c9974235854648a2118c2a32861089615188d281ab0a8c06a41e783ce02a210dc2a3179508561518d14840f0a8c913420185464a5a0fdc2a31c2d07de15193a683eb0a8c70541ef854637ea0f4c2a3212907261519020836f0b2c05441b1858e02a20d7c2a30469067e16280a8819f033c054418b858202a20c3c2b9015105fe15d80a8818f031c0544179844a02a20b9c2a304610576151832281b30a8c06c414385460a7a07ec2d7015103e616680a881e70c6405440ef852a02a2070c80f0151032637e80a88163005c07080b101a20084064839d01e22b542ae800f0b6e2c5c07e870b08d2150437540c9802e2b5405880d30042053c064800e81c3005c01080e1073a003c07892cf1b4603ca070c0d3002e003456a8cb7016200840a781631431003601094bb001902c60588ae881a7005c42e80d301a207fc0688617002e402404780e1001a2d1c6678ad501de1e943b1841f191a1bb428880cd819a02a2077c08f0c2e40245a38ccf15aa1e943b180ef11861574305841f0c4e323437681b50f1a45ec288854f121602a445686fd086d03be3d28617201207ec3a895131b7605e495c8fe10dd9038600b808f001a00ce0198ad481a7005c3f64021999e0014579401781a2067c01081d5002d008657987e9003229ec5788a05001602a40108adf0f0a171c10091f1185a2b64572876301c21f1a068c0d101e20e7c3ff40d195da1ffc00580a9003201ac5308b61060a0fd421740bf817e0e943ff40bf8ffe06dc57640998fb63afa007c00d002e003c0358b61168e0e7c00580a9003203c450980990fca2d9c48a891704362d4c2ed891f01a1026600b800f00d62da400b800d001e01ac5a3800b015200645098b61073e03c40df85c30c0a02645b387850a4a2d4c05f815b16e20fdc40940bf8c3244745ec8731040e2d3204cc00b015206fc30d88df117622f485588b516e24734406406b831602243ff800b015200640fa8de514c2329c0358d0905320fc4182828f23823d8a035c0890ffe002c0548de5194e006453080b30c6225c43f285e70bee17e40de839f1a0e) (ReplayFast.packedGroup 6 0x1c4c3f841f790da04740e981f71ef1064e4368f09023a074c07e8f7908c2064c7d281f79652480c0fb8f90832721b4784811d03a603f48168817104a11847bc870b05ca3d549fc81e50326005a0ffc1ff1e1104a60948f08846340b493782311bc50a6e17b8f6884c70bf47d2425785d63e92126c1391e11092e12b82631eaa2b847d0424185ca3d520fbc2e11ea905d61748f90825f0c1436840eb804a2ea4075830510b903ae74580b310b9029e0758fa68087171c0ba8613210900965d4862f0f3e092c05385c7058e31bc30a8169004a010c0978d3f064504be317879f0496029c021809f10ae011c16485c7058e31bc30a8169004a001469f812f03b6510c14d412f984e0e9c14c8ed30ad23dca021c5c7058e31bc30a8169004a0b6c16b815904760b3415284ef20ce09340d6812f07420e9c021814e825f0a645f3402585b60b5c0128875053e01141988fbb03ee0d9c097875e814f029c157820505660ad443a82408567029c63782af040a36743cf862f09e23eec15f40a7855e081412580a7175231e2053c2b313522ea405342b3975207ea157c24b16b61fca125c7e30f3e18bc159824b040a367415782bf853e0ad65d482a71a7e089a125cc6f0c3a1e7c0e08a430496218c14942b383161f8c1028005056604c473d42b38fc60814317861d1b3a2ea463c82d503f5092e20585a10b3e092c91b423d9a5a08ec152421d813e0274696823b20cd045e11e82a68187186c08b8595043a030c69642a7840a2aba113c205044d006621a8018845708ac74f4289897203ec0e3886284e714b42c090a683db07b40bd426b81a2022456a410580120412122c61d037d08d601588b68463166494840d589ce011c06a422b9d0a0d5c73b41058eba0412006c6330fc60032111cba901f106de0b481b70cfa2b9ca8684c8842b09fc16940eb9efa0ad474f40238136080407580228417011434983588033082c10a8d3f04160854219800b044e002c04f8019053d085610584330016090455188471dbd082e219800b18f2002c2198d9d1b3e07ec05389a900161efc16a41fb9e123bcc15a8e7a83ef0d9456441eb8c5e005a0f3c0f901fa1b6c3dd823483b73e9c79e82b31ef9075e01f8230806716742b1803283ab0c74068418380f2060a0b1c16302d10096012832c8323004c9bf8190839f0e841b0417582ea0c3a0ddc7e1215e43720dbc169156106c62198287075501c6068885d00e2001465e85cb168d023e04786ca832742bc0c940b58a5e02d20d2cb070e4a1f7203ac02b00ea4fda0cfc20f042605620ccc0d101e205e6a86800e82e3076424184d682b70afc65e404f8c26013c2df855f003e18ac8f8854b17b2113c84b81710342066425281fd06721a2425b81a50a3502d630780b50c1a0ecc0ad888f0c9904c61fe813082cf1e64122413193fe02dc56740ef90ea1fea05cc20500ad025e1ec8005072901fe03e802280f70994193406d82662ea2012c02504f226147088025033e09e4115835f052e34442af8003205238646ff8d81006e3822012c0250abe159403d8aab00d901ee2b1855f01dd01b613c802500f607dc0d8402584f2157c0019029069e0dac1af836d00f606c44668ddb004a3864704875f1a7637fc6c086810172053419a40258d2605cc012855f000640a41058e090ebe34ec6ff8d8104e610ec56b8a8b012e0534036816680f717842af8003205217bc27d81308007000c13c807a8007000c0db807f02f2072413f82811b2a1dda0bcc00300fe05e40268699058a157c93781bb019a1e0c6f541bb80fe06dc3bb407f8006013434c82c500fe157c937859d0b2640e46cc827f0952152c31e41b7800601342af856506d605ea03dc0030392002c2af926f0bde16742f085930986073c03d41af840a062e0ea800e80ff01fc2af856327b101fe001807f05060e9c0e4417d88662ea2097c55f1bb60cdc23382a680ff157c001926f0be2038400588f080f74334193400380fe0dac001402984d60852001c07f06da00a400181b70b3a164c4c3819f094e04bc63740299bd6000c3af802900f604d46ce407b841e15942ce85930946128410d807a8053157c52f830500fe157c0058179005101ee03d81e680532f041898cc0800701fc3bb875f0abe07ac2c9859d0006128c253827d06a9000e03f802908be062c0d781d702fa000c6a641af8abe2ba20c5c07f0052117c70c817d0abe05a20bec1d7000605f2098ce110abe062c3af8ce4805301fc0db813102f2002c2af875f19ca062c6a480030052088c6fc418b9a76133470441318be217843e181310ebe157c6728aeb0dde3842098c55f0ebe04c4672417d9a5615a46a14131817234ea03fc17d0656158c2af807f01df1a5c3ad407f82fa00fc03f827f28a501fe09881fb1b2205f401f820f0aca074c03f802301de0b020becd9123a6062c005817c8317164c2ce84a70d1a128c6c88131035e0a2414a417d8b2616742518529094e1ad40fd81b7041e157c2cf828105ea062c6978ddb0c8a0eac3f883af153a0f4c6f5841b037622e480c878b000a05f416e81da85eb164c2ce84a70736128c2f885e10f860bd2160c5650ac60d2c16041fb8b3a164c0fd84a70946095413e800b06ab367409f832685830d540a74223827a0c9a0fdc27b03f616742c990e7094204f400583268263)) (q (ReplayFast.packedGroup 6 0xe841368287010200c42ac862d08f232148d180631fee0f1a018c1191052127401840638c3a1edc1444031957a00c202dc0971399016691880e08093002c02f4011802200e6005800c802305440a98abd0aca03240c680cd02b2002c30e833b0c5e1e4c5ed88770bf613840c5820500220c9c28e84a5074200c6342840f1c863c440b88f0e8023002c02c400987f2001404481610651001e19e807e8003000400c8030800300247d28001000e006401380111f2200e43f687d71c22384c0028f090c7e190c2258f7907ae0f8c1ee8907120a27ec0e08969032a462425a850d186a368201cc7e314aa00141f28a088023000400c8007004e00241e980390fc629540028a0921da244c43d84210002001c00c8010807300640048c911f4900c6003804880230c6c52a40079e12001c008402d808a033c1038158800f019c01380071ef23e7c0898e9b021a3b0c08a8e651e124e6400b87a100123e9470881e10fa620c408d40279e12004600c8001035d001e219805b004e00247d280631d8600b40188e9b002200047088e1302223e7c784851501464664821807308b2029463d86491e7219143eb80071ace04ac10c847f097e125c01c8f9a80e73e447aa82ed1ed1018e0188e9b0206016e732800100b30a1419340319e1200247d2850d1ed200447aa82ed1f22028c1778ec2804f0004839401180123e9400086211cca10cc031801100f6009c76181031d363c240048fa50c423994000807b004e3b0c0298f39218a3e8433c8327049e00c403a847f090a22342ad40318a524bea013c6ad0de210940c6401180123e943108e6500023e7c088810b1d363b0c0c589f28013009c7bc8241006239940138f79001204247618f09000200440ba404980022952008c8990f2a074a004c0271ef2002400882670481004600880010032287400289f68063009c7bc803105be3da2018c04900623d52024c009007e009c7bc80011c22384c134805b282a17241758ec301fe062441d4031804e3de417082fd1f22141476140278012009c0318186804f00247b4802704ca02a2008c0310012012400881871ed10126127800102b9004600882f71d8500c600880311d85004612780111cca048c1258f7880230024008870b0002026c1278059007e024c08d877526b50046127800900023844709804900120044000824f007e016404985c91c22384c7bc81d301fe062441d8f5504b23e8442d8844809340f41218bb48023093c00084330826061c0394009801201247bc400980c6002c008800901e609b469140678a524c9a008c0670021048e12780278866009a054c2f11ea9019e0048f3900923de4033812321023d54054800882473e7c7d08679085503ce7aa80a99e12028c17d8f9080e73d541788f6880cf01247bc8063886600b2026c0470401012618080fd001209041748f9111323c22004cec3001200c61758f78801300247618001086600c420982fd009100c60bf829a805b00045d440099d8603f4004843300024314031402780020c9a004cfa10012004638e8e6480133ce407e80010012200c41c82fd09fa3d54136815c80133a6c79c82610b4900060008ec3005a01cc74d80091e7200447d08679004e01347328f09027e3e7c24392c9101221bc01888ed1f4900c60268e651e120064016802700223e840048f3900023b0c0298101027e3e7c11a8b01006201261368f548063009c0088fa100123ce40008ec3009a39940298101005a3c2409f8f9f046a01cc0c680f305fd009e0088fa100123ce40168261004d00460398009031a00b47088e130092195432b868900623d5413882470492004403382a107120e341c2916f0d923f842e28584806300b40008ec300e63a6c0048f3900620124339868b1f36048c73282530152120c26388852591048e0008ec3005a09bc7aa826300023b0c016826f1eaa012417c82031f2101260398009031a00b40008ec3210e3d540248fa50f0e03ce3ed82f91f21012600082fd1d850026004802d00920994076c019100901267aa802d01da03cc02440ed805a0256219827916010136126802c8093006401680011d862c040c387f6801300b40048027849a3992004c24f00023b0c0398e9b012a00b40298027009a3e8434680ed1ed2061c8128551039209540b98f551f4a3e6c004804904121a7c21d8ed905460d7c7d38f870d02053439191b50ffa1b3442889cf028503b60268fa100023b0c1278aef05de3d52026c24f00023b0c016825b1eaa40940268f68815321a47cf407390c200b2031c2fd1ea9013617b82ef05e63e947aa8ef71f2100b60008ec31ef2095c016804d1eaa3de40008ec300c6074c89087db05ce3e42031c0011d86141c031402d9ef23ce40ac80fd03d200b47d0825f1e1200047618101025a04d47328f9f00a608d2016c04d1eaa056407e81e9019a3ce47bc80011d86040413b8e6500a6097478481351f3e0ab40168f9b0d163572026c0011d860b8c7bc400182523c2408e8e9b009a048c27b801910da03f47bc8f9f1f36131c73284830202334465b84a5000a0c0c18388a1000201cc7aa404d9e12048c08e886d03a603f47bc8e13032601347d282e51eaa22841748f9103ca4fe43ba847123f6166c118404d90da3c2408e80fd0d3201340ff81d3014a067c1038577001607dc076902b0152) (q (ReplayFast.packedGroup 6 0x5c3cf80d1097e017c020803d03f2032c7fa814e805f0dd406881b3097e017c00b83ef005e028c3c9803d03f2032c9d4814e81a7062c03e80e101a5016e0c5870b00b601f4069870b01c303740728cb10101035e8f0807e80b71c2c02d80d100da16e40c5800514f618ec45c901901ae03740728cb115c9016e068806d0b72005c0c5852900b6318406e80d3000a29ec06b901911723f0495088c30146543401e80f081af001400b925d25a603c4a648ac681a7034403685b9002e062c03f807d1cfe488445c8185203203c496994c900e5020e56f80050105006600c812e804b006401240cf803203aa066c019044d030e00c80c28197006419040c7803203ba062c01902b502ee00c81308173006405c404b8032012a02fc01900bd02d600c81d48163006414c40af80320c5a054c01903b1028e00c88f08133006442e40978032112a049c01907f9023e00c902a811700641024083803232da040c019197901fe00c8ad480fb00645a3407b91920a2c0764079851e03e2030c1490106018203bc60d016a058a03ac0991d8901ce00c8c8c80db135c03640718dd22c2a036c019196500be01788de80d300643f640679eea39642418f7280cb0064135406381fa0c640ac406180321fba006c00d0001016e00c81d9000a2b64572853101a101660028ae480a300643f8404986160f8c4b240318062079a020c0190fe500e600c820518f100c61b681ef050600c401c8619037d00e60f782830062091408282388063074c3dd82cd03a23f72004c019041e084c004402783920a5c151822c8047083c090871b103a11dc03b40118aae0042009c0011da20aa47694011839a009c006c20d1d2d002e00c800980260024006802309da13bc005808d0949002e005801100261be43dd87b9004600c4020800909da003430e804900723c1402f8217057608cc0ec4031998a159401882c28073031427784ed198a3c140288039083a1142028c565037a0b0a01cc1d9000a3c1c01c928a8093031406584ed198a04cc08e823b15660b0c01881f3038e0e7402481df18c240aca84404983320762020c009020218cc3f180d2807314a402f8ad900f21fd2011c00b01f22c041d38010801b002c0068b01050e003600987b90012004400580f90046087400683a70d9100363dd80cb001a1ee42778038806333140a88030807333140fe816f00630a741b9400d874e5212004c00b0446003400987b90022002c5d487f1198a08ec83382a712d22abc0f183a7073a0a640048f70802705640c6800b00da004a008c011002d008e07c84ed02b1004e6ab800a80231f943c9801f0016187400880f902b2087411d86f50df202bc009802300621eec0a780cb09de18bc833801f0072071c0f681df06a60ef49c5834880730a740a883528063004c00880308047004c00880230063002c3f182a68047007c00880f9001605643c9821d0196004c37a86f9015e13bc11d862f20ce13b4011840929920f1c03081c3068201dc35586a127ae060c0fe819d011d008e0ac862302ae008a009c01101f20564005823b0c5e1e4c83384ed043a187400987e30f7601940a780f9047a0c241a9838504a205ac0f080c1074208ba009c00b002208ec0ac862f0f2603e483381bd09c618741a28013047a008e0e5814e8027002c008823b02b218bc3c980f920ce06f400f84ed043a032c01181f3003e035c0a340118026002c6ab800b00222c0413682870116004c3f187930c5e007c30e8797018a032c09b811f09c613bc72082111e0a01a4252906700620aec0ef93d10082057c4588596806305c478140138026002c0f98ba88027002c5d4800b00261f8c25f8133027e36340c6812702720eac14381a3049e228c3dd9153036e053c455835b090e00c405d822a8063058c15591e68027002c1d08b0080232ea4005c00b019206340ac80cd0022004c02480170fc61e4c07080311a3600e4598800b029e4cac00480588073002c7eb40318026012400b879301c200c40058363062a187c5634031802e1e4c07080490026004401c936b0062053a01cc0170f261f8c0248013002203240c680c7019a002c30e814f26da01440ab81bb10c600e202cc4011dad0126064818d019a002c0248fd702b101260098011019205640c6800b031601248b58d1a8093002c8b5800b0fe21e4c070814f26da0e0c9954031a0464db2009c013024a03240c680cd02b20d8c1e383a720c5004e3cc80c902b2063406780cd0c3a007c01880130aca070c19883cd10c60cfc0aa8049032251b4561818d02b203340c8800b075609b402d800e809300c43cc801f01920634067801306620cfc09287290c3a15940e18863079a004406681590016286c43b85fb09c2448c0d581b103521d6c25286550b5a1f640d2403181920634066815900162cc40248125006203240c6801f043e1e64008815900164fc45ea8abd00b217240334059824a033c06680c900164a0c414832700c6190410280588093049401880c9031a007c10f879900220564005804917aa170c033c3ab00c7002c94684150fc6346a02cd36d029d0126064818d019a05640058b3080731c2c03840318f32070405840118316002c01c8059019206340088049043e002c0668039019e05641b7817b20b20c9c3a385c3019e4d0c00580cd040a031c06481cf00fa) (ReplayFast.packedGroup 6 0xcc00180190ab2035c02840198d260a342ce8099200631dc0118019019e069c6af400780421a4c000803f02e6075c01280090372001a013c00100421a4c01f8173004e024403640278072002404c8025017e14f41ae847f00421a4c000803f02e6075c0128009037200348ab82cb0522001a010c025001201e2005c025001200040068026801334fc000803b003a0264012800d005a002400584ed09de138c010820b043616740018c510a4201b40148311018a3832014c5f30be237c46f98481065d009e10d80a8802300343e18793002d003600e87bf0c361874008926f001a14a430b85e5013231bc014806d0062074c2e480270436041c3d781fb0946022c0158050804f0264014806d18de14a493780310b921294250809108e2009c192403182ba09ec13e84a4805314f407a40118f7e185c30e801d18de062c05c400d802202b400687bf006200a407e4031801a00c4000813d06f100c630d861d24de00443df800d00021ef4018813b015a07ea018c0ad01262b7411681a103f500363df8011015a003404a82b68023004430e802c8023009400e80990022185c30d861d0f7e1ef407e800d014e49bc2ad8035006e3a34022804d00620af2026c0371d1a17249318031052901162e480910502498a01bc0b10122000201ac61b0c3a1efc07e926f0f7a029c30b8e911d4202dc03f800f017e16cc2b4846c80630d7c1b58e89006e39d2008c61d003a31bc30b802501320c443df85fd0bce178c00880d1102a39e406e808b27da023c0f8402d803a31ba003c087000d00ae0f28c7b0fc100a60be813f00ad00060008025803a05f200dc73902d100060188001004a011c277869108ce006c06c8197013a028463982b90292030a012c01d0062026401480c10136032c14f80010d0e00ac016831100fe005c032802501b6045a016cded1bd63bcc16181e1011500ae018802901960b5c00086870132030404d862b0032019c6f58ef300da52a416181e101ed006604c8311003201fa014c001069a00c2000c035008a00c4000802b0052034c036802d003a01342a5818b018d013600e8c6f00610116016801d0062139c6374035860a0262015c0310002011400e887504020b62000c099060a0564018802b03d23dec016801d01aa3cb404f83331a4a0c8c0008c6f059e0b2427582d11da63adc029804d01a605043a280350ce9013600e803105ae00ac1998d25064600b404c86a7009a093c037850f11ce01b41c7849e809b00ac13a80ec805700c4016801d02b20354796809f066600041288f45009a01b40698c6f059203b42758ed30056448c0308055046e199c3908729106e0c647b7884b075a508202ac689074e1d6a015ced31e5a076c2bd8be706ae05a476980551e5a00ac0ac8001046e20dc41e8843103205b4249816517ce3dbc0a586890e52039c7bd869f047e0bec1ba88ef278d01863448f2d069e0d449738f6e809b11fc12880011e5a19fc199802b006200b400e815901aa3dcc04f8323033e31bc16782c900f603b425f8bd90a961b0435f8449019a010403088831bb220fc0318221069e4dba016c01d013200c4060804d18de08040168775052500862f48cc500410136018801d0132030404d806d009a0a7c114404d803a013404c80310182026c08a829f0665013604c80c100620134033406180c2010430e87c28063007401840798f7e02a201cc7e3002d00c604c85b500f200c405780e1010a025c1478a3318f202cc3dc8039063d02de18888348167026405785b50082025e2948645261a043c73d4031813216d40fd8645010a074c05280790062010430e81670f8501e604c85b500f2025c0fd86450081025e04c808500f2074c10385b50a5207d400b80fd01321f8ca6480cf01a2025c16585bb0ade3a2c31a80b7017623145ca8aac80f302640428079013202bc07080b318e503866f5810f1a7502ce04c85b50d2602bc294808522ae28cc38187bf0dae02cc7458c71261a00e60f08038816702640878e7b03c2191401c40af9cb238d418880b300fd01ee057807a81a739640698f7681af066c29340d3890a3dca065c4a50fea01b2054c0f918ea0ac416a40998132007600780cb01a2023400b80d70b76034c00e80830c021e4ca86863701e222f4857803d073a22d438588c3029e02a43a082730ef21c3402c40d781a6032c068801701ae102c204805b2a1a03c206bc0d3000a2b1c00e8083019603443008651001d034e06580d100fe005c04688df11763fcc45c901900ca016c0d980d3240e03c401e88c321ea0e740a740d3802e023406580d100fe019402d83f501e20e7401e814f1fea230a065c0170fc6023600783430081016e1e8807c803b4fd400e405980b20202017c7e30145007625f80d1003a01fc032807d00b6032c7e088b91ba640640a7839d01ae03c200ec00f005e017c00e868f11850076068802f0a9a3f0445c88bd203222d406980f1011a0e740a78e370e821ad4a62801c81a700140c2925d01ba3f9ca75405b805e017c347402f802e016c078802f118600f4020402f80b603c401780a981a200147e088bd116a0e740a795171c6d016e0688179005f034403685b9031601fc03e8e7f117240640c080d300fe034403685b9031601f473f88b9112a016c017808101522eb2017c07f002e1c44389802f00e6)))) (q (q (ReplayFast.packedGroup 4 0x3c0d9910708aa20bc07688b50016020c30a87e3014649f441a844f000d002e04c8077074e053a004c18b000200240368005010203c404c805b0366441c22a882f01da22d42a289d5002e1ad43f180a301e21d94002927d106a000c3bc4009802e00240c5809901e2016c2de80df03660fd40ee8455105e03b445a83a7029e1f8ca1e80a2801316f406880f10c0a062c0028637117240648f0807c800f05dc02740038c26005439d814e8003034400b800f0002000c0a7804100fe237c7fa88b902d2406401e8180800700040208bf7106a03447e088b920320264007839d1221000602080d1000a003c04c800100ba001c872400181a216ec04c80010192000c03691630c763f0429a88c3028a0162003c8c510f653e2001c0990a7a0122000c0250006001c07e8001042a000c012800701fa1a5c0018010800f001c04f8001003a0c22003c003004a0cdc000801d001a07ac0048793000d0026001802502b2000400e87a700a209fc4c6832b06be072405882971ada52ac7b980130ad205a44728f6e800f3eec1844003800e000c1124007804a002407c8693042a0002001c00b004a0024000801d001a1e6401081d70d263314013800700060dc48d684bb0e05000e0e281d7198a1a4c01f817304d206e436d80a5015617ec2cf859d0ac6) (ReplayFast.packedGroup 3 0x22430287ab00f9002e0208009807201a4003851300120264459805a8013005c0c5805b0366020c3f1808d09fe03ec04c80e3014618443158625000e00142e380090e165324039878907de03a46b18d651d7e20b48ad88ad076e14041788ec11d66152c1c94009800e026402d80e3010613fc002800900da03142bf8887091a0e8407640098b8e001c0c787e3011a03ec02d805f0ede185431580050a963b146b280751ab647fc6d083ef08ea1b544148073035a011c40b4007801213fc0028099003a03c4071800701a2019405a882700b5001e07880990012001c036818b068e016a003c0f1002e1d940048099000a)) (q (ReplayFast.packedGroup 2 0x20a001c0030035001e01c801d000a01cc003818f001e007c00480990146004406f814f002e00343b78409017a033c0b4830d200a012c23c834100850046005805a801f0e74003400d8366238c6748583243d002600480050101002e03580070a26005a004c00900a20024068800b0f26001c3b780050132) (q (ReplayFast.packedGroup 1 0xe7447e4003800601fa000c0170fc60002001c001002e00bc00380050016002403e809901d220b486890ab036a18443c480030b522f5c3d980ad00e2) (ReplayFast.packedGroup 0 0x3160004078805b00064f0c04c400180060004051805b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33225 : (runProg 6 (evenMask 217) (s33225,get4 s33225 0) p33225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h60 h64 h76 h78 h87 h92 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33225 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z822 76),(R Z4761 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1602,Z5589,Z1602,Z1602⟩,⟨(R u45 Z2331 45),(R (R Z6569 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z177,Z3637,Z177,Z177⟩,⟨(R u92 Z1030 92),(R Z5076 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1849,Z5700,Z1849,Z1849⟩,⟨(R u49 Z2530 49),(R Z6929 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z353,Z3876,Z353,Z353⟩,⟨Z1201,Z5202,Z1201,Z1201⟩,⟨Z1999,(R (R Z5858 u56 56) u120 120),Z1999,Z1999⟩,⟨(R Z2782 u120 120),(R (R (R Z7362 u16 16) u30 30) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u43 Z528 43),Z4464,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1385 u28 28),Z5353,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2213 43),(R (R Z6198 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7664,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,(R (R Z4795 u56 56) u120 120),Z907,Z907⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5611,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2382,Z6630,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z227 65),Z3710,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1094 u87 87),(R Z5121 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1884,Z5738,Z1884,Z1884⟩,⟨(R u113 Z2602 113),Z7018,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z383,Z4029,Z383,Z383⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z5243 u56 56) u120 120),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2044,Z5998,Z2044,Z2044⟩,⟨Z2893,Z7399,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z602 76),Z4512,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u92 (R u76 Z1447 76) 92),Z5372,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u107 Z2234 107),(R Z6262 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3150 109),(R (R Z7787 u30 30) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z970,Z4844,Z970,Z970⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5649 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u128 Z2478 128),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z273,Z3762,Z273,Z273⟩,⟨Z1128,(R Z5141 u78 78),Z1128,Z1128⟩,⟨Z1946,(R (R Z5775 u56 56) u120 120),Z1946,Z1946⟩,⟨Z2670,(R (R Z7139 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z400,(R Z4172 u78 78),Z400,Z400⟩,⟨Z1293,Z5267,Z1293,Z1293⟩,⟨Z2077,Z6072,Z2077,Z2077⟩,⟨(R u60 Z2962 60),(R (R Z7492 u30 30) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4608 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1507,(R (R Z5404 u56 56) u120 120),Z1507,Z1507⟩,⟨(R u107 Z2270 107),Z6332,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R (R Z4894 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1779,Z5672,Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R (R Z6850 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z309,Z3830,Z309,Z309⟩,⟨(R u23 Z1153 23),(R Z5170 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1976,(R (R Z5819 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u113 Z2720 113),(R Z7299 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z477,Z4294,Z477,Z477⟩,⟨(R u92 Z1336 92),(R (R Z5303 u56 56) u120 120),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6124,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2999,Z7570,Z2999,Z2999⟩⟩,⟨⟨Z752,Z4704,Z752,Z752⟩,⟨Z1579,Z5459,Z1579,Z1579⟩,⟨(R u109 Z2314 109),Z6424,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4767 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1611,(R (R Z5594 u56 56) u120 120),Z1611,Z1611⟩,⟨(R u45 Z2335 45),(R (R Z6574 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u76 Z182 76),Z3653,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u92 Z1035 92),(R Z5081 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1858,Z5707,Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z6971,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z359,Z3881,Z359,Z359⟩,⟨(R u23 Z1207 23),Z5207,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2020,(R (R Z5865 u56 56) u120 120),Z2020,Z2020⟩,⟨(R Z2786 u120 120),(R (R (R Z7366 u16 16) u30 30) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4477,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u92 Z1391 92),Z5357,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2218 43),Z6214,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u45 Z3115 45),(R (R Z7702 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,Z4808,Z926,Z926⟩,⟨(R u128 (R u92 Z1658 92) 128),Z5617,(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6676,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3718,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1099,(R Z5128 u78 78),Z1099,Z1099⟩,⟨Z1888,Z5745,Z1888,Z1888⟩,⟨(R u113 Z2612 113),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z388,Z4044,Z388,Z388⟩,⟨(R Z1253 u120 120),Z5250,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2049,Z6032,Z2049,Z2049⟩,⟨(R u113 Z2928 113),Z7409,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R Z4540 u56 56) u120 120),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5381,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u107 Z2238 107),(R Z6276 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3163,Z7797,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3547,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z985 u87 87),Z4854,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1754,Z5658,Z1754,Z1754⟩,⟨(R u49 Z2491 49),Z6781,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z285,Z3771,Z285,Z285⟩,⟨Z1137,(R Z5146 u78 78),Z1137,Z1137⟩,⟨Z1957,Z5781,Z1957,Z1957⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R (R Z7179 u16 16) u30 30) u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z405,(R Z4188 u78 78),Z405,Z405⟩,⟨Z1304,Z5275,Z1304,Z1304⟩,⟨Z2084,Z6086,Z2084,Z2084⟩,⟨Z2979,Z7507,Z2979,Z2979⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4632,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1514 u94 94),Z5410,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6352,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z139,Z3593,Z139,Z139⟩,⟨Z1018,(R Z5057 u78 78),Z1018,Z1018⟩,⟨Z1784,Z5679,Z1784,Z1784⟩,⟨(R u113 Z2516 113),Z6857,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z330,Z3858,Z330,Z330⟩,⟨(R u23 Z1157 23),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1983,Z5830,Z1983,Z1983⟩,⟨Z2734,(R Z7312 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4299 u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1343,(R (R Z5309 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2175,Z6142,Z2175,Z2175⟩,⟨(R u107 Z3037 107),(R (R Z7601 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z772,(R (R Z4714 u56 56) u120 120),Z772,Z772⟩,⟨(R u23 Z1583 23),Z5475,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2319 109),Z6444,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3394,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4779,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1620 u87 87),Z5601,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2339 45),(R (R Z6586 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u76 Z187 76),Z3672,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u23 Z1056 23),(R Z5086 u78 78),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1864,Z5716,Z1864,Z1864⟩,⟨(R u113 Z2554 113),Z6978,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z366,Z3885,Z366,Z366⟩,⟨Z1215,Z5235,Z1215,Z1215⟩,⟨Z2028,Z5956,Z2028,Z2028⟩,⟨Z2827,(R Z7371 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z551 107),Z4492,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1397,Z5362,Z1397,Z1397⟩,⟨(R u43 Z2225 43),(R Z6236 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3125 45),(R (R Z7772 u30 30) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z4828,Z932,Z932⟩,⟨(R u92 Z1668 92),Z5630,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6715 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z258,Z3733,Z258,Z258⟩,⟨Z1107,(R Z5132 u78 78),Z1107,Z1107⟩,⟨(R u45 Z1898 45),Z5756,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2617 113),(R (R Z7073 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z392,(R Z4140 u78 78),Z392,Z392⟩,⟨Z1267,(R (R Z5254 u56 56) u120 120),Z1267,Z1267⟩,⟨Z2054,(R Z6040 u16 16),Z2054,Z2054⟩,⟨Z2946,(R (R Z7435 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z618,Z4570,Z618,Z618⟩,⟨(R Z1487 u30 30),Z5392,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨Z2242,Z6300,Z2242,Z2242⟩,⟨(R (R Z3182 u30 30) u64 64),Z7810,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3560,Z88,Z88⟩,⟨Z990,Z4860,Z990,Z990⟩,⟨Z1769,Z5663,Z1769,Z1769⟩,⟨(R u49 Z2502 49),(R (R Z6797 u30 30) u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3799,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1144,(R Z5151 u78 78),Z1144,Z1144⟩,⟨Z1965,(R (R Z5792 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u49 Z2688 49),(R (R Z7218 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4239 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1315,Z5287,Z1315,Z1315⟩,⟨Z2093,Z6102,Z2093,Z2093⟩,⟨Z2991,(R (R Z7531 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4660 u56 56) u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1518,(R (R Z5439 u56 56) u120 120),Z1518,Z1518⟩,⟨(R u45 Z2306 45),(R (R Z6368 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 Z3238 128)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3614,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1022,(R Z5064 u78 78),Z1022,Z1022⟩,⟨(R u107 Z1815 107),Z5685,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),(R (R Z6892 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z341,Z3862,Z341,Z341⟩,⟨(R u23 Z1161 23),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1989,(R (R Z5839 u56 56) u120 120),Z1989,Z1989⟩,⟨(R Z2756 u56 56),(R (R (R Z7323 u16 16) u30 30) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u76 Z489 76),Z4424,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1353,Z5342,Z1353,Z1353⟩,⟨Z2201,Z6158,Z2201,Z2201⟩,⟨(R u107 Z3045 107),(R (R Z7652 u30 30) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z776,(R (R Z4720 u56 56) u120 120),Z776,Z776⟩,⟨(R u23 Z1587 23),Z5493,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2323 109),Z6466,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z894,Z4787,Z894,Z894⟩,⟨Z1625,Z5606,Z1625,Z1625⟩,⟨(R u109 Z2360 109),(R (R Z6594 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3684,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1089 u87 87),(R Z5115 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1875,Z5727,Z1875,Z1875⟩,⟨(R u113 Z2558 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z3980 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1239,Z5239,Z1239,Z1239⟩,⟨Z2035,Z5972,Z2035,Z2035⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7383 u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4498 u56 56) u120 120),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u92 Z1440 92),Z5367,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2229 107),(R Z6248 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3141 109),(R (R Z7777 u30 30) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z941 23),Z4833,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1678,(R (R Z5643 u56 56) u120 120),Z1678,Z1678⟩,⟨(R (R Z2459 u16 16) u64 64),Z6736,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z267,Z3758,Z267,Z267⟩,⟨Z1122,(R Z5137 u78 78),Z1122,Z1122⟩,⟨(R u109 Z1931 109),Z5768,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 Z2637 60),Z7110,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z396,(R Z4152 u78 78),Z396,Z396⟩,⟨Z1281,Z5262,Z1281,Z1281⟩,⟨Z2062,Z6056,Z2062,Z2062⟩,⟨(R u60 Z2958 60),(R (R Z7457 u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4575 u56 56) u120 120),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1492,(R (R Z5399 u56 56) u120 120),Z1492,Z1492⟩,⟨(R u43 Z2247 43),Z6318,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3570,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z996,Z4878,Z996,Z996⟩,⟨Z1774,Z5667,Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R (R Z6820 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3813,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1149 23),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1969,Z5806,Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R (R Z7261 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z4274,Z455,Z455⟩,⟨(R (R Z1328 u28 28) u30 30),Z5296,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R Z2100 u120 120),Z6114,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2995 u124 124),(R (R Z7537 u30 30) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4692,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1575,Z5449,Z1575,Z1575⟩,⟨(R u45 Z2310 45),Z6404,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨Z173,Z3618,Z173,Z173⟩,⟨(R u92 Z1026 92),(R Z5068 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u107 Z1828 107),(R (R Z5694 u56 56) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2526 49),(R Z6920 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3868,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1165 23),Z5197,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1993,(R (R Z5849 u56 56) u120 120),Z1993,Z1993⟩,⟨Z2777,(R Z7338 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z505,Z4450,Z505,Z505⟩,⟨(R Z1381 u28 28),(R (R Z5348 u56 56) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2205,Z6174,Z2205,Z2205⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7656 u30 30) u94 94),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z811,(R Z4755 u78 78),Z811,Z811⟩,⟨Z1591,(R (R Z5504 u56 56) u120 120),Z1591,Z1591⟩,⟨(R u109 Z2327 109),Z6478,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z823,(R Z4763 u78 78),Z823,Z823⟩,⟨Z1604,Z5590,Z1604,Z1604⟩,⟨(R u45 Z2332 45),(R (R Z6570 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u76 Z178 76),Z3639,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1031,(R Z5077 u78 78),Z1031,Z1031⟩,⟨Z1850,Z5701,Z1850,Z1850⟩,⟨(R u49 Z2531 49),(R Z6930 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z354,Z3878,Z354,Z354⟩,⟨(R u23 Z1203 23),Z5203,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2006,(R (R Z5859 u56 56) u120 120),Z2006,Z2006⟩,⟨(R Z2783 u120 120),(R (R (R Z7363 u16 16) u30 30) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u43 Z530 43),Z4468,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u92 Z1387 92),Z5354,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2214 43),(R (R Z6200 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3105,Z7680,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,Z4798,Z908,Z908⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5612,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6638,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3713,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1095,(R Z5122 u78 78),Z1095,Z1095⟩,⟨Z1885,(R (R Z5739 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u113 Z2603 113),(R Z7054 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z384,Z4031,Z384,Z384⟩,⟨(R (R Z1250 u87 87) u120 120),Z5245,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2046,Z6000,Z2046,Z2046⟩,⟨(R u49 Z2902 49),(R (R Z7402 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4514,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R u92 Z1450 92),Z5373,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u107 Z2235 107),(R Z6264 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3151 109),(R (R Z7789 u30 30) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R (R Z4845 u56 56) u120 120),Z971,Z971⟩,⟨Z1731,Z5652,Z1731,Z1731⟩,⟨(R u128 Z2480 128),(R Z6771 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z276,Z3763,Z276,Z276⟩,⟨Z1131,(R Z5142 u78 78),Z1131,Z1131⟩,⟨Z1953,Z5777,Z1953,Z1953⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7141 u30 30) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z401,(R (R (R Z4174 u56 56) u78 78) u120 120),Z401,Z401⟩,⟨Z1299,Z5270,Z1299,Z1299⟩,⟨Z2079,Z6074,Z2079,Z2079⟩,⟨Z2965,Z7493,Z2965,Z2965⟩⟩,⟨⟨(R u109 Z663 109),Z4616,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1509,Z5406,Z1509,Z1509⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6334,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1008,Z4896,Z1008,Z1008⟩,⟨Z1780,Z5674,Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R (R Z6851 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3847,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1154 23),(R Z5171 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1979,Z5823,Z1979,Z1979⟩,⟨(R u113 Z2725 113),(R Z7302 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z478,Z4296,Z478,Z478⟩,⟨(R u92 Z1337 92),Z5305,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6133 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7597 u30 30) u94 94),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z753,Z4706,Z753,Z753⟩,⟨(R u23 Z1580 23),(R (R Z5460 u56 56) u120 120),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2315 109),Z6432,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4768,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1614,Z5596,Z1614,Z1614⟩,⟨(R u45 Z2336 45),(R (R Z6576 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u76 Z184 76),Z3654,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1038,(R Z5082 u78 78),Z1038,Z1038⟩,⟨Z1861,Z5712,Z1861,Z1861⟩,⟨(R u113 Z2551 113),(R (R Z6973 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z360,Z3882,Z360,Z360⟩,⟨(R u23 Z1209 23),Z5216,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2021,Z5868,Z2021,Z2021⟩,⟨Z2787,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4479,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u92 Z1393 92),Z5358,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2222 43),Z6218,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3119 45),(R (R Z7703 u30 30) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,(R (R Z4809 u56 56) u120 120),Z927,Z927⟩,⟨Z1659,(R (R Z5621 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6682,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1101,(R Z5129 u78 78),Z1101,Z1101⟩,⟨Z1889,Z5746,Z1889,Z1889⟩,⟨(R u113 Z2613 113),(R Z7060 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z389,Z4048,Z389,Z389⟩,⟨Z1254,Z5251,Z1254,Z1254⟩,⟨Z2050,Z6034,Z2050,Z2050⟩,⟨(R u113 Z2934 113),(R (R Z7414 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4556,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R (R u92 Z1461 92) u124 124),Z5382,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u107 Z2239 107),(R Z6284 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3179 u64 64),Z7803,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z986,(R (R Z4855 u56 56) u120 120),Z986,Z986⟩,⟨Z1755,(R (R Z5659 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2492 49),(R (R Z6784 u30 30) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z286,Z3773,Z286,Z286⟩,⟨Z1140,(R Z5147 u78 78),Z1140,Z1140⟩,⟨Z1959,Z5782,Z1959,Z1959⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7180 u16 16),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z406,Z4224,Z406,Z406⟩,⟨Z1305,Z5276,Z1305,Z1305⟩,⟨Z2086,Z6092,Z2086,Z2086⟩,⟨Z2982,Z7509,Z2982,Z2982⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4636 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1515 u94 94),Z5411,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2299 45),Z6354,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z141,Z3595,Z141,Z141⟩,⟨Z1019,(R Z5060 u78 78),Z1019,Z1019⟩,⟨(R u43 Z1789 43),Z5681,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),Z6869,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z331,Z3859,Z331,Z331⟩,⟨(R u23 Z1158 23),(R Z5181 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1984,(R (R Z5833 u56 56) u120 120),Z1984,Z1984⟩,⟨Z2742,(R Z7315 u16 16),Z2742,Z2742⟩⟩,⟨⟨Z484,(R (R Z4300 u56 56) u120 120),Z484,Z484⟩,⟨(R u92 Z1347 92),(R (R Z5323 u56 56) u120 120),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2176,Z6144,Z2176,Z2176⟩,⟨(R u107 Z3041 107),(R (R Z7602 u30 30) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z773,(R (R Z4715 u56 56) u120 120),Z773,Z773⟩,⟨Z1584,(R (R Z5477 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u109 Z2320 109),(R (R Z6458 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4780 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1622 u87 87),Z5602,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2356 109),(R (R Z6588 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z190,Z3675,Z190,Z190⟩,⟨Z1067,(R Z5087 u78 78),Z1067,Z1067⟩,⟨Z1869,Z5720,Z1869,Z1869⟩,⟨(R u113 Z2555 113),(R (R Z6983 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z369,Z3886,Z369,Z369⟩,⟨Z1218,Z5236,Z1218,Z1218⟩,⟨Z2029,Z5958,Z2029,Z2029⟩,⟨Z2830,(R Z7372 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z556 107),Z4494,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1403,Z5363,Z1403,Z1403⟩,⟨(R u107 Z2226 107),(R Z6240 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3134 109),(R (R Z7773 u30 30) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z933,Z4829,Z933,Z933⟩,⟨(R u128 (R u92 Z1669 92) 128),(R (R Z5634 u56 56) u120 120),(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,⟨Z2435,Z6719,Z2435,Z2435⟩⟩,⟨⟨Z261,Z3735,Z261,Z261⟩,⟨Z1108,(R Z5133 u78 78),Z1108,Z1108⟩,⟨(R u109 Z1918 109),(R (R Z5757 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2626,(R (R Z7086 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z393,(R Z4144 u78 78),Z393,Z393⟩,⟨Z1275,Z5256,Z1275,Z1275⟩,⟨Z2056,Z6044,Z2056,Z2056⟩,⟨(R u60 Z2949 60),(R (R Z7453 u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u45 Z622 45),Z4572,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1488 u30 30),(R (R Z5393 u56 56) u120 120),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u43 Z2243 43),Z6304,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3183 u30 30),Z7818,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3561,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,Z4861,Z992,Z992⟩,⟨Z1770,Z5664,Z1770,Z1770⟩,⟨(R u49 Z2505 49),Z6801,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3800,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1145 u94 94),(R Z5152 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1966,(R (R Z5798 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u49 Z2700 49),(R (R Z7229 u30 30) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4240 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,(R (R Z5288 u56 56) u120 120),Z1316,Z1316⟩,⟨(R Z2096 u120 120),(R Z6108 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2992,(R (R Z7534 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4676,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1572,Z5443,Z1572,Z1572⟩,⟨(R u45 Z2307 45),Z6372,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨Z164,Z3615,Z164,Z164⟩,⟨(R u92 Z1023 92),(R Z5065 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u107 Z1818 107),(R (R Z5689 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,Z6895,Z2522,Z2522⟩⟩,⟨⟨Z344,Z3863,Z344,Z344⟩,⟨(R u23 Z1162 23),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1990,Z5842,Z1990,Z1990⟩,⟨(R Z2757 u56 56),(R (R (R Z7334 u16 16) u30 30) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u76 Z499 76),Z4432,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1358 u94 94),Z5343,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2202,Z6160,Z2202,Z2202⟩,⟨(R Z3047 u124 124),(R (R Z7653 u30 30) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u76 Z808 76),Z4732,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1588,(R (R Z5495 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u109 Z2324 109),Z6470,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3418,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z904,Z4788,Z904,Z904⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5608,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u109 Z2361 109),(R (R Z6596 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3688,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1090 u87 87),(R Z5116 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1876,(R (R Z5728 u56 56) u120 120),Z1876,Z1876⟩,⟨Z2574,(R (R Z7005 u30 30) u94 94),Z2574,Z2574⟩⟩,⟨⟨Z380,Z4004,Z380,Z380⟩,⟨Z1241,Z5240,Z1241,Z1241⟩,⟨Z2038,Z5976,Z2038,Z2038⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7385 u16 16),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (R Z4499 u56 56) u120 120),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u92 Z1441 92),Z5368,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2230 107),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3143 109),(R (R Z7778 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z944,(R (R Z4834 u56 56) u120 120),Z944,Z944⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5645,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6739 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z269,Z3759,Z269,Z269⟩,⟨Z1124,(R Z5138 u78 78),Z1124,Z1124⟩,⟨(R u109 Z1936 109),Z5769,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u60 Z2648 60),Z7112,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z397,(R Z4160 u78 78),Z397,Z397⟩,⟨Z1284,Z5263,Z1284,Z1284⟩,⟨Z2064,(R (R Z6066 u30 30) u94 94),Z2064,Z2064⟩,⟨(R u60 Z2959 60),(R (R Z7458 u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4576 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1503,Z5401,Z1503,Z1503⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6320,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,(R (R Z4879 u56 56) u120 120),Z999,Z999⟩,⟨Z1775,(R (R Z5668 u56 56) u120 120),Z1775,Z1775⟩,⟨(R u113 Z2509 113),Z6824,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3816,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1150 23),(R Z5164 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1970,(R (R Z5807 u56 56) u120 120),Z1970,Z1970⟩,⟨(R u113 Z2714 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z4277,Z459,Z459⟩,⟨(R (R Z1330 u28 28) u30 30),Z5298,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R Z2101 u120 120),Z6116,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2996 u124 124),Z7552,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4693 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1576,(R (R Z5450 u56 56) u120 120),Z1576,Z1576⟩,⟨(R u45 Z2311 45),(R (R Z6414 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z174,Z3619,Z174,Z174⟩,⟨Z1027,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1027,Z1027⟩,⟨(R u107 Z1830 107),Z5696,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2527 49),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3873,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1166 23),Z5198,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1994,(R (R Z5853 u56 56) u120 120),Z1994,Z1994⟩,⟨Z2778,(R Z7340 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R Z510 u78 78),Z4452,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1382 u28 28),Z5350,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2206,Z6178,Z2206,Z2206⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z7657 u30 30) u94 94),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨Z812,(R Z4756 u78 78),Z812,Z812⟩,⟨(R u23 Z1592 23),(R (R Z5505 u56 56) u120 120),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2328 109),Z6484,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z827 u78 78),(R (R (R Z4764 u56 56) u78 78) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1608,Z5591,Z1608,Z1608⟩,⟨(R u45 Z2333 45),(R (R Z6572 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z179,Z3641,Z179,Z179⟩,⟨(R u92 Z1032 92),(R Z5079 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1853,(R (R Z5703 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R (R Z6937 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z356,Z3879,Z356,Z356⟩,⟨(R u23 Z1204 23),(R (R Z5204 u56 56) u120 120),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2017,Z5862,Z2017,Z2017⟩,⟨(R Z2784 u120 120),(R (R (R Z7364 u16 16) u30 30) u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u43 Z531 43),Z4474,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1388 92),Z5355,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2216 43),Z6202,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3108 45),(R (R Z7697 u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z35,Z3455,Z35,Z35⟩,⟨Z920,Z4801,Z920,Z920⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5613 u56 56) u120 120),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6640,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3715,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1096,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1096,Z1096⟩,⟨Z1886,Z5741,Z1886,Z1886⟩,⟨(R u113 Z2604 113),(R Z7055 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z386,Z4032,Z386,Z386⟩,⟨(R (R Z1251 u87 87) u120 120),Z5247,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2047,Z6016,Z2047,Z2047⟩,⟨(R u113 Z2921 113),Z7405,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4534,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u92 (R u76 Z1451 76) 92),Z5377,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u107 Z2236 107),(R Z6266 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3153,(R (R Z7791 u30 30) u94 94),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z983 u87 87),Z4847,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1742,Z5653,Z1742,Z1742⟩,⟨(R u128 Z2481 128),(R Z6774 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z277,Z3764,Z277,Z277⟩,⟨Z1133,(R Z5143 u78 78),Z1133,Z1133⟩,⟨Z1955,Z5778,Z1955,Z1955⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7142 u30 30) u94 94),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z403,(R (R (R Z4176 u56 56) u78 78) u120 120),Z403,Z403⟩,⟨Z1301,Z5271,Z1301,Z1301⟩,⟨Z2080,Z6076,Z2080,Z2080⟩,⟨Z2971,(R (R Z7503 u30 30) u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u109 Z664 109),Z4620,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1510,Z5407,Z1510,Z1510⟩,⟨(R u107 Z2273 107),Z6338,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1016,(R (R Z4899 u56 56) u120 120),Z1016,Z1016⟩,⟨Z1781,Z5675,Z1781,Z1781⟩,⟨(R u113 Z2514 113),(R (R Z6852 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3848,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1155 23),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1981,(R (R Z5824 u56 56) u120 120),Z1981,Z1981⟩,⟨(R u113 Z2726 113),(R Z7308 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4297 u56 56) u120 120),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1341,Z5306,Z1341,Z1341⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6134 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R Z7599 u30 30) u94 94),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z758,Z4708,Z758,Z758⟩,⟨(R u23 Z1581 23),(R (R Z5469 u56 56) u120 120),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2316 109),Z6436,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4769,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1617,Z5597,Z1617,Z1617⟩,⟨(R u45 Z2337 45),(R (R Z6578 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u76 Z185 76),Z3656,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1042,(R Z5083 u78 78),Z1042,Z1042⟩,⟨Z1862,(R (R Z5713 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u113 Z2552 113),Z6975,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z363,Z3883,Z363,Z363⟩,⟨Z1212,Z5217,Z1212,Z1212⟩,⟨Z2022,(R (R Z5871 u56 56) u120 120),Z2022,Z2022⟩,⟨(R u23 Z2805 23),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4480,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u92 Z1394 92),(R (R Z5359 u56 56) u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2223 43),Z6220,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3121 45),(R (R Z7770 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,Z4826,Z930,Z930⟩,⟨(R u128 Z1660 128),Z5626,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6696,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z247,Z3722,Z247,Z247⟩,⟨Z1102,(R Z5130 u78 78),Z1102,Z1102⟩,⟨Z1890,(R (R Z5748 u56 56) u120 120),Z1890,Z1890⟩,⟨(R u113 Z2614 113),(R Z7065 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z390,(R Z4124 u78 78),Z390,Z390⟩,⟨Z1255,Z5252,Z1255,Z1255⟩,⟨Z2051,Z6036,Z2051,Z2051⟩,⟨(R u113 Z2937 113),(R (R Z7425 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4560,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1466,(R (R Z5386 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2240 107),(R Z6286 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7804,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3557,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z988 u87 87),Z4857,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1756,Z5661,Z1756,Z1756⟩,⟨(R u49 Z2499 49),Z6788,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z289,Z3774,Z289,Z289⟩,⟨(R Z1142 u94 94),(R Z5148 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1962,(R (R Z5784 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2681,(R Z7186 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4237 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,(R (R Z5281 u56 56) u120 120),Z1306,Z1306⟩,⟨Z2088,Z6094,Z2088,Z2088⟩,⟨Z2989,Z7510,Z2989,Z2989⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4644,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1516 u94 94),(R (R Z5413 u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2300 45),Z6356,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z151,Z3596,Z151,Z151⟩,⟨(R u92 Z1020 92),(R Z5061 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u43 Z1792 43),Z5682,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2518 113),(R Z6885 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z333,Z3860,Z333,Z333⟩,⟨(R u23 Z1159 23),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1985,(R (R Z5834 u56 56) u120 120),Z1985,Z1985⟩,⟨Z2751,(R Z7317 u16 16),Z2751,Z2751⟩⟩,⟨⟨(R Z485 u12 12),Z4307,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u92 Z1348 92),Z5340,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2177,Z6148,Z2177,Z2177⟩,⟨(R u107 Z3042 107),(R (R Z7603 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z774,(R (R Z4716 u56 56) u120 120),Z774,Z774⟩,⟨Z1585,(R (R Z5484 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u109 Z2321 109),(R (R Z6460 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4782,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1623 u87 87),Z5603,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2357 109),(R (R Z6590 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3680,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1076,(R Z5090 u78 78),Z1076,Z1076⟩,⟨Z1870,(R (R Z5721 u56 56) u120 120),Z1870,Z1870⟩,⟨(R u113 Z2556 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z372,Z3942,Z372,Z372⟩,⟨(R Z1227 u56 56),Z5237,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2032,Z5960,Z2032,Z2032⟩,⟨(R Z2834 u120 120),(R Z7374 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4496,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1404,Z5365,Z1404,Z1404⟩,⟨(R u107 Z2227 107),(R Z6244 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3137 109),(R (R Z7774 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,Z4830,Z934,Z934⟩,⟨(R u128 (R u92 Z1670 92) 128),Z5638,(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨(R Z2457 u16 16),(R (R Z6722 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z262,Z3739,Z262,Z262⟩,⟨Z1111,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1111,Z1111⟩,⟨(R u109 Z1924 109),Z5762,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2628,(R (R Z7098 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z394,(R Z4146 u78 78),Z394,Z394⟩,⟨Z1278,Z5257,Z1278,Z1278⟩,⟨Z2058,Z6048,Z2058,Z2058⟩,⟨(R u60 Z2950 60),(R (R Z7455 u30 30) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4573 u56 56) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1489 u30 30),Z5396,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2244 43),(R (R Z6314 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z993,(R (R Z4864 u56 56) u120 120),Z993,Z993⟩,⟨Z1771,Z5665,Z1771,Z1771⟩,⟨(R u113 Z2506 113),Z6804,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z296,Z3810,Z296,Z296⟩,⟨(R Z1146 u94 94),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1967,(R (R Z5803 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R (R Z7239 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4246,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1317,Z5290,Z1317,Z1317⟩,⟨(R Z2098 u120 120),Z6110,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2993 u124 124),(R (R Z7535 u30 30) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z724,(R (R Z4680 u56 56) u120 120),Z724,Z724⟩,⟨Z1573,Z5444,Z1573,Z1573⟩,⟨(R u45 Z2308 45),Z6384,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3616,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u92 Z1024 92),(R Z5066 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u107 Z1819 107),Z5692,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),Z6905,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3864,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1163 23),Z5195,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1991,(R (R Z5843 u56 56) u120 120),Z1991,Z1991⟩,⟨Z2768,(R Z7335 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u76 Z500 76),Z4440,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1360,Z5346,Z1360,Z1360⟩,⟨Z2203,Z6162,Z2203,Z2203⟩,⟨(R u60 Z3066 60),(R (R Z7654 u30 30) u94 94),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z809 76),(R Z4751 u78 78),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u23 Z1589 23),(R (R Z5499 u56 56) u120 120),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2325 109),Z6474,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3420,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z905,Z4789,Z905,Z905⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5609,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),Z6612,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3707,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1091 u87 87),(R Z5117 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1879,Z5730,Z1879,Z1879⟩,⟨(R u49 Z2576 49),(R (R Z7006 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z381,Z4012,Z381,Z381⟩,⟨Z1244,Z5241,Z1244,Z1244⟩,⟨Z2041,Z5984,Z2041,Z2041⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7390 u16 16),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R (R Z4500 u56 56) u120 120),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R (R Z5369 u56 56) u120 120),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u107 Z2232 107),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3145 109),(R (R Z7782 u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z954 23),Z4836,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5646,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u128 Z2475 128),(R Z6764 u16 16),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z270,Z3760,Z270,Z270⟩,⟨Z1125,(R Z5139 u78 78),Z1125,Z1125⟩,⟨Z1939,(R (R Z5770 u56 56) u120 120),Z1939,Z1939⟩,⟨(R Z2651 u56 56),(R (R Z7119 u30 30) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z398,(R Z4166 u78 78),Z398,Z398⟩,⟨Z1286,(R (R Z5264 u56 56) u120 120),Z1286,Z1286⟩,⟨Z2067,(R (R Z6068 u30 30) u94 94),Z2067,Z2067⟩,⟨(R u60 Z2960 60),(R (R Z7459 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u109 Z657 109),Z4588,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1504,Z5402,Z1504,Z1504⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6328,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1001,(R (R Z4885 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1777,Z5670,Z1777,Z1777⟩,⟨(R u113 Z2510 113),(R (R Z6848 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z3817,Z300,Z300⟩,⟨(R u23 Z1151 23),(R Z5166 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1972,(R (R Z5812 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u113 Z2718 113),(R Z7295 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z466,Z4279,Z466,Z466⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R Z5299 u56 56) u120 120),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6120,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2997,Z7559,Z2997,Z2997⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4695 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1577 23),Z5453,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2312 45),(R (R Z6416 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3252⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3620,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1028,(R Z5072 u78 78),Z1028,Z1028⟩,⟨Z1833,Z5697,Z1833,Z1833⟩,⟨(R u49 Z2528 49),(R Z6925 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3874,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1167 23),Z5200,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1995,Z5855,Z1995,Z1995⟩,⟨Z2780,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2780,Z2780⟩⟩,⟨⟨Z512,(R (R Z4454 u56 56) u120 120),Z512,Z512⟩,⟨(R Z1383 u28 28),Z5351,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2210 43),Z6184,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R (R Z7658 u30 30) u94 94),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R u76 Z820 76),(R Z4757 u78 78),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1599,Z5587,Z1599,Z1599⟩,⟨Z2329,Z6486,Z2329,Z2329⟩,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3357,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4766 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1610,Z5593,Z1610,Z1610⟩,⟨(R u45 Z2334 45),(R (R Z6573 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u76 Z181 76),Z3652,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u92 Z1033 92),(R Z5080 u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1856,(R (R Z5704 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R (R Z6962 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z357,Z3880,Z357,Z357⟩,⟨(R u23 Z1206 23),Z5206,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2018,(R (R Z5864 u56 56) u120 120),Z2018,Z2018⟩,⟨Z2785,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u43 Z532 43),Z4476,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1390 92),Z5356,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2217 43),Z6206,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u45 Z3111 45),(R (R Z7701 u30 30) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z923,Z4803,Z923,Z923⟩,⟨(R u92 Z1656 92),Z5615,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6658,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1098,(R Z5127 u78 78),Z1098,Z1098⟩,⟨Z1887,(R (R Z5743 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u113 Z2605 113),(R Z7056 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z387,(R (R Z4036 u56 56) u120 120),Z387,Z387⟩,⟨(R (R Z1252 u87 87) u120 120),Z5248,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2048,Z6018,Z2048,Z2048⟩,⟨(R u113 Z2924 113),Z7406,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R Z4538 u56 56) u120 120),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R (R Z5378 u56 56) u120 120),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u107 Z2237 107),(R Z6274 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3158,(R (R Z7792 u30 30) u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3522,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z984 u87 87),Z4849,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1749,Z5655,Z1749,Z1749⟩,⟨Z2483,Z6779,Z2483,Z2483⟩⟩,⟨⟨Z283,Z3765,Z283,Z283⟩,⟨Z1134,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1134,Z1134⟩,⟨Z1956,(R (R Z5779 u56 56) u120 120),Z1956,Z1956⟩,⟨(R Z2678 u124 124),Z7160,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z404,(R Z4184 u78 78),Z404,Z404⟩,⟨Z1302,(R (R Z5273 u56 56) u120 120),Z1302,Z1302⟩,⟨Z2082,Z6084,Z2082,Z2082⟩,⟨Z2978,Z7504,Z2978,Z2978⟩⟩,⟨⟨(R Z665 u78 78),Z4628,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1513 u94 94),(R (R Z5408 u56 56) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6340,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1017 92),(R (R Z4900 u56 56) u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1782,(R (R Z5676 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R (R Z6854 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z328,Z3854,Z328,Z328⟩,⟨(R u23 Z1156 23),(R Z5178 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1982,(R (R Z5828 u56 56) u120 120),Z1982,Z1982⟩,⟨Z2731,(R (R (R Z7311 u16 16) u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4298 u56 56) u120 120),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1342,(R (R Z5308 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2155,Z6140,Z2155,Z2155⟩,⟨(R u43 Z3018 43),(R (R Z7600 u30 30) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z764,(R (R Z4713 u56 56) u120 120),Z764,Z764⟩,⟨Z1582,Z5472,Z1582,Z1582⟩,⟨(R u109 Z2317 109),Z6440,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4774,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1619 u87 87),Z5598,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2338 45),(R (R Z6582 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z186,Z3671,Z186,Z186⟩,⟨(R u23 Z1044 23),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1863,Z5715,Z1863,Z1863⟩,⟨(R u113 Z2553 113),Z6976,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z365,Z3884,Z365,Z365⟩,⟨Z1213,(R (R Z5218 u56 56) u120 120),Z1213,Z1213⟩,⟨Z2026,Z5882,Z2026,Z2026⟩,⟨(R u23 Z2807 23),(R Z7370 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4484,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u92 Z1395 92),Z5361,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2224 43),Z6222,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3124 45),(R (R Z7771 u30 30) u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z931,Z4827,Z931,Z931⟩,⟨(R u128 Z1661 128),(R (R Z5628 u56 56) u120 120),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6713,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z256,Z3724,Z256,Z256⟩,⟨Z1105,(R Z5131 u78 78),Z1105,Z1105⟩,⟨(R u45 Z1892 45),(R (R Z5749 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2616 113),(R Z7066 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z391,(R Z4126 u78 78),Z391,Z391⟩,⟨Z1266,Z5253,Z1266,Z1266⟩,⟨Z2053,(R Z6037 u16 16),Z2053,Z2053⟩,⟨Z2942,Z7429,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z613 76),Z4568,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1477,Z5391,Z1477,Z1477⟩,⟨(R u107 Z2241 107),Z6296,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7805,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3559,Z87,Z87⟩,⟨Z989,Z4858,Z989,Z989⟩,⟨Z1768,Z5662,Z1768,Z1768⟩,⟨(R u49 Z2500 49),Z6794,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z292,Z3794,Z292,Z292⟩,⟨(R Z1143 u94 94),(R Z5149 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1964,(R (R Z5785 u56 56) u120 120),Z1964,Z1964⟩,⟨(R u49 Z2682 49),(R (R Z7193 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4238 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1307,Z5286,Z1307,Z1307⟩,⟨Z2090,Z6096,Z2090,Z2090⟩,⟨Z2990,(R (R Z7513 u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4648,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1517 u94 94),(R (R Z5414 u56 56) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2301 45),(R (R Z6366 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3237⟩⟩,⟨⟨⟨Z160,Z3613,Z160,Z160⟩,⟨Z1021,(R Z5063 u78 78),Z1021,Z1021⟩,⟨(R u43 Z1802 43),(R (R Z5683 u56 56) u120 120),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2519 113),Z6889,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z335,Z3861,Z335,Z335⟩,⟨(R u23 Z1160 23),(R Z5185 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1988,Z5838,Z1988,Z1988⟩,⟨Z2754,(R Z7320 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4356 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u92 Z1349 92),Z5341,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2178,Z6156,Z2178,Z2178⟩,⟨(R u107 Z3044 107),(R (R Z7634 u30 30) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z775,(R (R Z4718 u56 56) u120 120),Z775,Z775⟩,⟨(R u23 Z1586 23),(R (R Z5490 u56 56) u120 120),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2322 109),Z6464,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z4783,Z883,Z883⟩,⟨(R Z1624 u87 87),(R (R Z5604 u56 56) u120 120),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2358 109),(R (R Z6592 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3683,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1077,(R (R (R Z5098 u56 56) u78 78) u120 120),Z1077,Z1077⟩,⟨Z1874,Z5726,Z1874,Z1874⟩,⟨(R u113 Z2557 113),(R (R Z7003 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3970,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1238,Z5238,Z1238,Z1238⟩,⟨Z2034,Z5962,Z2034,Z2034⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7375 u16 16),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4497 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1412,Z5366,Z1412,Z1412⟩,⟨(R u107 Z2228 107),(R Z6246 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3139 109),(R (R Z7776 u30 30) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z4832,Z936,Z936⟩,⟨(R u128 Z1671 128),(R (R Z5639 u56 56) u120 120),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6732 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z263,Z3756,Z263,Z263⟩,⟨Z1114,(R Z5136 u78 78),Z1114,Z1114⟩,⟨(R u109 Z1925 109),(R (R Z5764 u56 56) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 Z2636 60),(R (R Z7109 u30 30) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z395,(R Z4148 u78 78),Z395,Z395⟩,⟨Z1279,Z5258,Z1279,Z1279⟩,⟨Z2060,Z6052,Z2060,Z2060⟩,⟨(R u60 Z2957 60),(R (R Z7456 u30 30) u94 94),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4574 u56 56) u120 120),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1490 u30 30),Z5398,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6316 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3569,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z995,(R (R Z4872 u56 56) u120 120),Z995,Z995⟩,⟨Z1772,Z5666,Z1772,Z1772⟩,⟨(R u113 Z2507 113),(R (R Z6809 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3811,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1147 u94 94),(R Z5159 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1968,Z5805,Z1968,Z1968⟩,⟨(R u113 Z2712 113),(R (R Z7257 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4248,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1327,(R (R Z5294 u56 56) u120 120),Z1327,Z1327⟩,⟨(R Z2099 u120 120),Z6112,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2994 u124 124),(R (R Z7536 u30 30) u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4688,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1574 23),Z5446,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2309 45),Z6390,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3617,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1025,(R Z5067 u78 78),Z1025,Z1025⟩,⟨(R u107 Z1827 107),Z5693,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),(R (R Z6908 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z348,Z3866,Z348,Z348⟩,⟨(R u23 Z1164 23),Z5196,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1992,(R (R Z5848 u56 56) u120 120),Z1992,Z1992⟩,⟨Z2769,(R Z7337 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z501 76),Z4448,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1371,Z5347,Z1371,Z1371⟩,⟨Z2204,(R Z6170 u16 16),Z2204,Z2204⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7655 u30 30) u94 94),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u76 Z810 76),(R Z4752 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u23 Z1590 23),Z5502,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2326 109),Z6476,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3451,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,Z4794,Z906,Z906⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5610,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2381 u78 78),Z6620,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z226 65),Z3708,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1093,(R Z5119 u78 78),Z1093,Z1093⟩,⟨Z1880,(R (R Z5734 u56 56) u120 120),Z1880,Z1880⟩,⟨(R u49 Z2588 49),(R (R Z7007 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z382,Z4020,Z382,Z382⟩,⟨(R Z1248 u87 87),Z5242,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2043,(R (R Z5994 u30 30) u94 94),Z2043,Z2043⟩,⟨(R Z2839 u87 87),(R Z7395 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4508,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u92 (R u76 Z1445 76) 92),Z5371,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u107 Z2233 107),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3147 109),(R (R Z7783 u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z960,Z4839,Z960,Z960⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5648 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u128 Z2477 128),(R Z6767 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z271,Z3761,Z271,Z271⟩,⟨Z1127,(R Z5140 u78 78),Z1127,Z1127⟩,⟨Z1943,Z5774,Z1943,Z1943⟩,⟨Z2664,(R (R Z7137 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z399,(R Z4168 u78 78),Z399,Z399⟩,⟨Z1292,Z5266,Z1292,Z1292⟩,⟨Z2076,Z6070,Z2076,Z2076⟩,⟨(R u60 Z2961 60),Z7474,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u109 Z659 109),Z4604,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1506,Z5403,Z1506,Z1506⟩,⟨(R u107 Z2269 107),Z6330,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1002,(R (R Z4890 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1778,Z5671,Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R (R Z6849 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3823,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1152 23),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1973,(R (R Z5813 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u113 Z2719 113),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z476,Z4291,Z476,Z476⟩,⟨(R u92 Z1335 92),Z5301,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6122,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2998 u124 124),(R (R Z7569 u30 30) u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z750,(R (R Z4696 u56 56) u120 120),Z750,Z750⟩,⟨Z1578,Z5456,Z1578,Z1578⟩,⟨(R u109 Z2313 109),Z6420,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3255⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3632,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u92 Z1029 92),(R Z5075 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1837,(R (R Z5698 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u49 Z2529 49),(R Z6928 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3875,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1168 23),Z5201,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1996,Z5856,Z1996,Z1996⟩,⟨(R Z2781 u120 120),(R Z7345 u16 16),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4456 u56 56) u120 120),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1384 u28 28),Z5352,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2212 43),Z6186,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7661,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u76 Z821 76),(R Z4758 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1601,Z5588,Z1601,Z1601⟩,⟨(R u45 Z2330 45),(R (R Z6498 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3326⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33225 ok33225)
