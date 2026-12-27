import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s30872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228021) (lf 57349) (lf 57349)) (node (lf 1008911880453079192) (lf 12080021532) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1613893) (lf 1004392886252634124) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 9002776796880513089548) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760605869320014209030) (lf 11544059948) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1053936882281627786) (lf 139646432821288) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629901) (lf 122608164274236) (lf 130306960629901) (lf 130306960629901)) (node (lf 1933544) (lf 8707664924895688933396) (lf 1933544) (lf 1933544))) (node (node (lf 113810124955783) (lf 79167924535312) (lf 113810124955783) (lf 113810124955783)) (node (lf 11289650596080848748562) (lf 954862082686615598) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 2023635) (lf 1044957721042681906) (lf 2023635) (lf 2023635)) (node (lf 140204310388927) (lf 8560136017098110894116) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12282175639) (lf 10200875032) (lf 12282175639) (lf 12282175639)) (node (lf 3557105689) (lf 1117004870659801164) (lf 3557105689) (lf 3557105689)) (node (lf 778319) (lf 6272640657369000624136) (lf 778319) (lf 778319)) (lf 3326257))) (node (node (node (lf 1335435) (lf 107212047712272) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 17046683676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302198343) (lf 1099000914021089292) (lf 5302198343) (lf 5302198343)) (node (lf 13282196222757367775272) (lf 6936642382528994508814) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 2885804043) (lf 107215270101046) (lf 2885804043) (lf 2885804043)) (node (lf 7315365933) (lf 123158187999272) (lf 7315365933) (lf 7315365933)) (node (lf 131405532684431) (lf 122606553006116) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641320629) (lf 765703206855852070) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10035389073414974177288) (lf 105562780319760) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 33538661834789) (lf 1117009263874179118) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510288921) (lf 1098994320172548156) (lf 6510288921) (lf 6510288921)) (node (lf 3227913) (lf 8707709970787567370278) (lf 3227913) (lf 3227913))) (node (node (lf 119307817394313) (lf 9150395792063801491480) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819259563) (lf 116561655005256) (lf 12819259563) (lf 12819259563)) (node (lf 876645) (lf 855758701360300040) (lf 876645) (lf 876645)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 107215269855256) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298439) (lf 864790095105261598) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135164195684672269221896) (lf 1044957718626762766) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846282987) (lf 7231970431693979353102) (lf 16846282987) (lf 16846282987))) (node (node (lf 81000834017446539126980612) (lf 1144024269602144328) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062952877763674276) (lf 1008919572671741992) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396576851988690042896) (lf 950367284655325222) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130791) (lf 1062952876890751036) (lf 16712130791) (lf 16712130791))) (node (node (lf 46730922074131) (lf 12886081552) (lf 46730922074131) (lf 46730922074131)) (node (lf 103915996995749) (lf 109963242962996) (lf 103915996995749) (lf 103915996995749)) (node (lf 679963) (lf 1099005866588143720) (lf 679963) (lf 679963)) (node (lf 3424537) (lf 9002857882564526833714) (lf 3424537) (lf 3424537))) (node (node (lf 10478164980977407000588) (lf 109961363914776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559221) (lf 136354475212896) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 8707529812508821061644) (lf 1892547) (lf 1892547)) (lf 3539279))) (node (node (node (lf 10134560903) (lf 819744752982736926) (lf 10134560903) (lf 10134560903)) (node (lf 2751766537) (lf 9150512888952648220702) (lf 2751766537) (lf 2751766537)) (node (lf 15772278987) (lf 950367283447365652) (lf 15772278987) (lf 15772278987)) (node (lf 15906480301) (lf 7010501419716539875348) (lf 15906480301) (lf 15906480301))) (node (node (lf 1171471) (lf 83572547584016) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 7822239236948668891180) (lf 61026049810471) (lf 61026049810471)) (node (lf 8117540287063797563540) (lf 1004410480452206634) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1121531563521933528) (lf 7010528450110397169700) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 117110136316053) (lf 954846689523630104) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309043) (lf 7822320307239519846454) (lf 4228309043) (lf 4228309043)) (node (lf 2056395) (lf 720657313366704136) (lf 2056395) (lf 2056395)) (lf 3162407)) (node (node (lf 8191075032088930599054) (lf 100059182333980) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819292319) (lf 950363984107126792) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 7231862344203410636812) (lf 7852564549) (lf 7852564549)) (lf 3195235)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 319523) (lf 116561118134300) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 950362884863918092) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 846753701128798220) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370119) (lf 107214597963822) (lf 110511187370119) (lf 110511187370119)) (node (lf 3020251149) (lf 105565330522152) (lf 3020251149) (lf 3020251149)) (node (lf 1062970472097464460) (lf 950350791846445092) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16846332147) (lf 9002857866071852417044) (lf 16846332147) (lf 16846332147))) (node (node (lf 927828394321764490) (lf 918813493921382416) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12282405043) (lf 954863182198259758) (lf 12282405043) (lf 12282405043)) (node (lf 1826967) (lf 1071979318806954034) (lf 1826967) (lf 1826967)) (node (lf 1148553160883421374) (lf 8707718976887310499876) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12282224791) (lf 94568200896536) (lf 12282224791) (lf 12282224791)) (node (lf 1405189058061565992) (lf 1117005970171428942) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1827023) (lf 8560036922513145774088) (lf 1827023) (lf 1827023)) (lf 3309875))) (node (node (node (lf 7158066364012550996100) (lf 918841536031588368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 918821190502776862) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503843527) (lf 950349690858405902) (lf 15503843527) (lf 15503843527)) (node (lf 16712016101) (lf 87970460336142) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624254603) (lf 1144021519950659638) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723149) (lf 927851479636181032) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071978770998018190) (lf 1062972118612672548) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641074869) (lf 801734202898137130) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 88520417976457) (lf 1143993478645399568) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412517) (lf 17046683694) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101272277) (lf 1044951125180874820) (lf 15101272277) (lf 15101272277)) (node (lf 3195149) (lf 8707664936990316838954) (lf 3195149) (lf 3195149))) (node (node (lf 972861642219094152) (lf 7527091320773662916632) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16845889707) (lf 113263388508236) (lf 16845889707) (lf 16845889707)) (node (lf 942183) (lf 1071931485487497224) (lf 942183) (lf 942183)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 107212987154460) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 864791194616905758) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 1099000914155307022) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 855761999895183374) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743115) (lf 13826023502) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154468903) (lf 1117009263874179112) (lf 3154468903) (lf 3154468903)) (node (lf 1990867) (lf 1062965521677123622) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 1071961175657136190) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801155093) (lf 9150503874056812068880) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573477) (lf 9150539922645040398388) (lf 134702322573477) (lf 134702322573477)) (node (lf 104576584825608356753915930) (lf 1099008066416705644) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522845) (lf 8560172059089269456956) (lf 3522845) (lf 3522845))) (node (node (lf 10478164998020038557708) (lf 112160387203096) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 105565801316524) (lf 1004380791356112904) (lf 105565801316524) (lf 105565801316524)) (node (lf 1925283) (lf 801728703997820940) (lf 1925283) (lf 1925283)) (lf 3424597))) (node (node (node (lf 11208351879) (lf 954870333990141982) (lf 11208351879) (lf 11208351879)) (node (lf 335881) (lf 136350046027806) (lf 335881) (lf 335881)) (node (lf 59928820162629) (lf 1062972117538930708) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718443) (lf 8781388850795878055956) (lf 17114718443) (lf 17114718443))) (node (node (lf 43432789811215) (lf 105562780172304) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049777679) (lf 7822338316140471222316) (lf 61026049777679) (lf 61026049777679)) (node (lf 729159) (lf 1044957720505810986) (lf 729159) (lf 729159)) (node (lf 136905708339416) (lf 8707628904894762926116) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 954862087250813074) (lf 864778000074522648) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 855784546461073558) (lf 116560447045686) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810525) (lf 7010429355525432049672) (lf 1810525) (lf 1810525)) (lf 3326247)) (node (node (lf 88521357598865) (lf 136347495235612) (lf 88521357598865) (lf 88521357598865)) (node (lf 1144019871287656606) (lf 1044951121154342920) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16443580645) (lf 8781388846397831544844) (lf 16443580645) (lf 16443580645)) (lf 3228009)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 1117004865827602460) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 116007872626700) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 9002857861673805905932) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379382255801213173892) (lf 123158389325870) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 954863182198259752) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028331806735) (lf 950357388916310052) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224480056519836713138) (lf 747687708834709540) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9346855575561) (lf 1116971880478474256) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 136352327729198) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002143725928598) (lf 950367286131720252) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3219847) (lf 9003074047650059616292) (lf 3219847) (lf 3219847))) (node (node (lf 1677893641) (lf 954846689523777560) (lf 1677893641) (lf 1677893641)) (node (lf 12819341483) (lf 14228652116) (lf 12819341483) (lf 12819341483)) (node (lf 12986944728738600517712) (lf 8707628889501600137224) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178813))) (node (node (node (lf 2483101701) (lf 1144021517400522768) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682161262724) (lf 1144001175226744862) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 950352989393338382) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 6567779558648170446862) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 123158390112352) (lf 13624500363) (lf 13624500363)) (node (lf 103915460059277) (lf 13422362664) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523155985) (lf 1099000915631702052) (lf 44535523155985) (lf 44535523155985)) (node (lf 1117027414004367540) (lf 93469226434602) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 87970662154376) (lf 864791193677381648) (lf 87970662154376) (lf 87970662154376)) (node (lf 7852236853) (lf 100067638165556) (lf 7852236853) (lf 7852236853)) (node (lf 15101272265) (lf 129756532932688) (lf 15101272265) (lf 15101272265)) (node (lf 3326221) (lf 846770193803214890) (lf 3326221) (lf 3326221))) (node (node (lf 2080612379) (lf 918839887301017624) (lf 2080612379) (lf 2080612379)) (node (lf 1126004373065121946) (lf 139651667968076) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 106994141370981130044981282) (lf 639588118269378572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457353))) (node (node (node (lf 13221666949) (lf 109964249595932) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 927847086958428190) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 950350790772703252) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429720636300764741676) (lf 765699907515662356) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112709673787525) (lf 1144037463741677664) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243495) (lf 16643981352) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632900) (lf 1098994318696153126) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 6936723459416915230756) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840614172431630340) (lf 113259361976336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 139650057355316) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056413) (lf 6051162634893771505672) (lf 2056413) (lf 2056413)) (node (lf 3473695) (lf 8781695117560772362300) (lf 3473695) (lf 3473695))) (node (node (lf 10551960982613777399822) (lf 9150539907251877609496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216672799) (lf 1004392885984198664) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 87970326118412) (lf 1876069) (lf 1876069)) (lf 3424599))) (node (node (node (lf 1122313) (lf 107214463729704) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 11543085096) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 122606553661476) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718415) (lf 6936741465019331723284) (lf 17114718415) (lf 17114718415))) (node (node (lf 43433863667727) (lf 1143993478645252112) (lf 43433863667727) (lf 43433863667727)) (node (lf 3020234769) (lf 8265096202707324796972) (lf 3020234769) (lf 3020234769)) (node (lf 974871) (lf 1071979318270083114) (lf 974871) (lf 974871)) (node (lf 2089211) (lf 7231925407792333471780) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 9371657641756916432920) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 918844288031883336) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241820749) (lf 765699906710355976) (lf 6241820749) (lf 6241820749)) (lf 3260715)) (node (node (lf 123705863954577) (lf 1116987273641295900) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115624304800) (lf 1071972718918615048) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906676933) (lf 6567806579146423091212) (lf 15906676933) (lf 15906676933)) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3277185) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 1117009263874179100) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 1062972117002059788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500509225) (lf 8707745985290935238668) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 900803498022609028) (lf 900827139937992756) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 4094009381) (lf 109964048269352) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644900102929432590) (lf 950363985986175012) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434528969722038816768052) (lf 855774099891798052) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140957193) (lf 6715389541134645952528) (lf 1140957193) (lf 1140957193)) (node (lf 4094074931) (lf 13690830894) (lf 4094074931) (lf 4094074931)) (node (lf 8120901717) (lf 1062965523153518652) (lf 8120901717) (lf 8120901717)) (node (lf 3293443) (lf 7010609516003201613862) (lf 3293443) (lf 3293443))) (node (node (lf 88520954929289) (lf 7379508360984463310872) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685041819) (lf 17047224446) (lf 12685041819) (lf 12685041819)) (node (lf 1013431976714764448) (lf 846751502105542664) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309885))) (node (node (node (lf 4630618117) (lf 107212584583192) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 105563719843870) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 1004406080526581774) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 7010510423617259749390) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143965709) (lf 918844288233209928) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884133) (lf 1008918473160097832) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395977) (lf 950362886608748582) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147447) (lf 1098971778305130538) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 900825488254631952) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 927847088434823220) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564270233) (lf 1062977069569114216) (lf 14564270233) (lf 14564270233)) (node (lf 3178773) (lf 9002857878166480322602) (lf 3178773) (lf 3178773))) (node (node (lf 1269907) (lf 12886147096) (lf 1269907) (lf 1269907)) (node (lf 33538661785629) (lf 139651802185806) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876163) (lf 6272559594774731063308) (lf 1876163) (lf 1876163)) (lf 3359055))) (node (node (node (lf 1006706695) (lf 1597468) (lf 1006706695) (lf 1006706695)) (node (lf 2751782921) (lf 9150485867354883948574) (lf 2751782921) (lf 2751782921)) (node (lf 5302231115) (lf 950357387842568212) (lf 5302231115) (lf 5302231115)) (node (lf 15906726061) (lf 6125057704176870785044) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046280383705464964) (lf 684626310882066448) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 7527082324569524437036) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 950362886877184042) (lf 121510330671253) (lf 121510330671253)) (node (lf 991337) (lf 8781397866791225835556) (lf 991337) (lf 991337))) (node (node (lf 117108257235091) (lf 136349106503696) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098981675319574676) (lf 954868686333313078) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1826971) (lf 630578719991365640) (lf 1826971) (lf 1826971)) (lf 3227941)) (node (node (lf 105014166282395) (lf 136349643374616) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114341567) (lf 1004396184519131144) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 6272631652368769122316) (lf 7047258149) (lf 7047258149)) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 1335336) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736873683535806474) (lf 113254932529192) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130305886871693) (lf 122606956314666) (lf 130305886871693) (lf 130305886871693)) (node (lf 15973843176) (lf 6936777493816350752788) (lf 15973843176) (lf 15973843176))) (node (node (lf 87420906365063) (lf 864777999537651728) (lf 87420906365063) (lf 87420906365063)) (node (lf 167128854790160) (lf 136350985551916) (lf 167128854790160) (lf 167128854790160)) (node (lf 1777863) (lf 950363986925699122) (lf 1777863) (lf 1777863)) (node (lf 8523833455) (lf 8781451909986754379812) (lf 8523833455) (lf 8523833455))) (node (node (lf 3691241495) (lf 900803493189976088) (lf 3691241495) (lf 3691241495)) (node (lf 8120623157) (lf 13423345736) (lf 8120623157) (lf 8120623157)) (node (lf 15101305037) (lf 6567779555349635563528) (lf 15101305037) (lf 15101305037)) (lf 3211569)) (node (node (lf 123708011454617) (lf 376860) (lf 123708011454617) (lf 123708011454617)) (node (lf 565315) (lf 950340894631034892) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 765688907835981836) (lf 15369543845) (lf 15369543845)) (lf 3342701))))) (node (node (node (node (node (lf 90117) (lf 3277173) (lf 90117) (lf 90117)) (node (lf 1008911880453079184) (lf 105565330522140) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734412161093) (lf 1004393985764278284) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 8707664920497642422284) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605869320014209028) (lf 13087637548) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1417261) (lf 954862082686615592) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 127558315409512) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1990771) (lf 9002812830075578630164) (lf 1990771) (lf 1990771))) (node (node (lf 711647915559436422) (lf 819734300642836496) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11289920813158069854242) (lf 1116991671687872558) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1728663) (lf 1062965522482430002) (lf 1728663) (lf 1728663)) (node (lf 1148555360443678942) (lf 8707709969688055742500) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10671546515) (lf 7527046284777389129752) (lf 10671546515) (lf 10671546515)) (node (lf 8120606761) (lf 13691781196) (lf 8120606761) (lf 8120606761)) (node (lf 1040479) (lf 6936723444023752441864) (lf 1040479) (lf 1040479)) (lf 3162419))) (node (node (node (lf 1597579) (lf 107212047761424) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 86864505929758) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893181639) (lf 950340894765252622) (lf 13893181639) (lf 13893181639)) (node (lf 13282196222757233557544) (lf 9002677718788222386190) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 9597722763) (lf 1008913531129298998) (lf 9597722763) (lf 9597722763)) (node (lf 7315234829) (lf 136352327729192) (lf 7315234829) (lf 7315234829)) (node (lf 1071978770998051014) (lf 1044951123033391140) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 134706483601589) (lf 801732003874881574) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 79724190736521) (lf 1008885487811018768) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538661834773) (lf 14227767342) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120901705) (lf 950367286265937982) (lf 8120901705) (lf 8120901705)) (node (lf 3293449) (lf 8781496947082539794470) (lf 3293449) (lf 3293449))) (node (node (lf 720660063086346376) (lf 98966247473176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819259547) (lf 136352864600136) (lf 12819259547) (lf 12819259547)) (node (lf 942181) (lf 882780299124572168) (lf 942181) (lf 942181)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 1008913529116033048) (lf 10000343173) (lf 10000343173)) (node (lf 100066766635142) (lf 9150395795362336374814) (lf 100066766635142) (lf 100066766635142)) (node (lf 99135754527527676485877768) (lf 1062972117136277518) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943819) (lf 846754800640425998) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017453136398098442) (lf 927853686511222860) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062944631225090188) (lf 1117005965339246632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 696403) (lf 116009617457190) (lf 696403) (lf 696403)) (node (lf 16712130743) (lf 1071960076145508412) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190509587) (lf 1144019868133081104) (lf 46731190509587) (lf 46731190509587)) (node (lf 103915996995733) (lf 9371846808334429126708) (lf 103915996995733) (lf 103915996995733)) (node (lf 1007691) (lf 1071986467847127148) (lf 1007691) (lf 1007691)) (node (lf 3375389) (lf 9003074055346641010738) (lf 3375389) (lf 3375389))) (node (node (lf 10478164998020038606868) (lf 9371846792941266337816) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559213) (lf 139654620758136) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 9002677717688710758412) (lf 1892515) (lf 1892515)) (lf 3211601))) (node (node (node (lf 11208302727) (lf 878301993499017246) (lf 11208302727) (lf 11208302727)) (node (lf 7046766629) (lf 113260301500446) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 116008409497620) (lf 13893197963) (lf 13893197963)) (node (lf 1067481769849749676) (lf 7231862348601457147924) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 17043571204107) (lf 79167521783824) (lf 17043571204107) (lf 17043571204107)) (node (lf 61027123585067) (lf 100067101294636) (lf 61027123585067) (lf 61027123585067)) (node (lf 9003002018649834406036) (lf 116009885892650) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437736) (lf 7231889378995314442276) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 117110136283269) (lf 10200776728) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691405351) (lf 109963377180726) (lf 3691405351) (lf 3691405351)) (node (lf 1663131) (lf 6051198663690790535176) (lf 1663131) (lf 1663131)) (lf 3211559)) (node (node (lf 8191210140627843104918) (lf 12885229596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325175) (lf 950367282642059272) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 738667310071709708) (lf 7852564517) (lf 7852564517)) (lf 3342691)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 1572892) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 1004406080392364044) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 8560136003903971360780) (lf 16577847527) (lf 16577847527))) (node (node (lf 84122371432581) (lf 13087801390) (lf 84122371432581) (lf 84122371432581)) (node (lf 7315234859) (lf 900819985864507432) (lf 7315234859) (lf 7315234859)) (node (lf 8707854107422429315212) (lf 1004393987374891044) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 882786896194338836) (lf 16443662515) (lf 16443662515))) (node (node (lf 927828394321764486) (lf 927820693310341136) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12148170899) (lf 1116992771199516718) (lf 12148170899) (lf 12148170899)) (node (lf 2023623) (lf 1098994319501459506) (lf 2023623) (lf 2023623)) (node (lf 8523817057) (lf 1098968476817162276) (lf 8523817057) (lf 8523817057))) (node (node (lf 12282159239) (lf 810731499300438040) (lf 12282159239) (lf 12282159239)) (node (lf 11511308763640348606488) (lf 13825998926) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 2089183) (lf 6936741458422261956616) (lf 2089183) (lf 2089183)) (lf 3326259))) (node (node (node (lf 1089541) (lf 1008913528579162128) (lf 1089541) (lf 1089541)) (node (lf 810742502000967812) (lf 927828389891735582) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893165191) (lf 1004392886386851854) (lf 13893165191) (lf 13893165191)) (node (lf 15638241481) (lf 1071944681774759950) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403045515) (lf 109964250579016) (lf 10403045515) (lf 10403045515)) (node (lf 103915460059301) (lf 954873077803057192) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092016033906830) (lf 1071972720797663268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 134705544077493) (lf 846770199171924010) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 79724123619464) (lf 864790094165737488) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987412501) (lf 864791196093300788) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368585) (lf 1062965523690389572) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 9002812842170206535722) (lf 3244301) (lf 3244301))) (node (node (lf 972865490711134344) (lf 7822239225953552613400) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 855787295240175770) (lf 116561923440716) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 942187) (lf 1098953083654373384) (lf 942187) (lf 942187)) (lf 3375433))) (node (node (node (lf 11074117765) (lf 13086605340) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 100066161770526) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906121) (lf 116009215361044) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 9002866869972572291086) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787531) (lf 14228414548) (lf 112709673787531) (lf 112709673787531)) (node (lf 4228243499) (lf 14227767336) (lf 4228243499) (lf 4228243499)) (node (lf 1728659) (lf 1062972118746890278) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 1099005863165591656) (lf 17114783927) (lf 17114783927))) (node (node (lf 46731190509573) (lf 112159850332176) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322573461) (lf 116560312827956) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827037) (lf 1099009165123027054) (lf 1827037) (lf 1827037)) (node (lf 3359007) (lf 8707746011679214305340) (lf 3359007) (lf 3359007))) (node (node (lf 1302559) (lf 8265069170114444247064) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 950340894362599432) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 846764700271607820) (lf 1990851) (lf 1990851)) (lf 3473749))) (node (node (node (lf 13355835527) (lf 10940039198) (lf 13355835527) (lf 13355835527)) (node (lf 860201) (lf 139648580960286) (lf 860201) (lf 860201)) (node (lf 44535388872717) (lf 1071972719723921428) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943823) (lf 9002749779680795328532) (lf 16040943823) (lf 16040943823))) (node (node (lf 43433863553039) (lf 1008885487810871312) (lf 43433863553039) (lf 43433863553039)) (node (lf 3154485289) (lf 112161729380396) (lf 3154485289) (lf 3154485289)) (node (lf 729111) (lf 1062965521945559082) (lf 729111) (lf 729111)) (node (lf 136905574121688) (lf 9002776810074652622884) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 7822230218758660702340) (lf 7379409281792660979736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161190) (lf 123157516910646) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321749) (lf 7231790284410349322248) (lf 6510321749) (lf 6510321749)) (lf 3162411)) (node (node (lf 106113677910169) (lf 327708) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421857) (lf 1044957718224109576) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638241477) (lf 9002749775282748817420) (lf 15638241477) (lf 15638241477)) (lf 3309929)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 13690830876) (lf 1400995) (lf 1400995)) (node (lf 125908377182341) (lf 122604942393356) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 855760900383555596) (lf 15503777959) (lf 15503777959))) (node (node (lf 900799099506311300) (lf 1335342) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538124898317) (lf 1008906378532012072) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465414) (lf 1004400584444756004) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007157) (lf 765702107344224292) (lf 2007157) (lf 2007157))) (node (node (lf 1140973581) (lf 9664004112) (lf 1140973581) (lf 1140973581)) (node (lf 16308920467) (lf 1572910) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 116011093852220) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 9003083054849314373668) (lf 3227907) (lf 3227907))) (node (node (lf 10330573011789929414664) (lf 10200924184) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819341467) (lf 15033958496) (lf 12819341467) (lf 12819341467)) (node (lf 123709890961569) (lf 801715505831755784) (lf 123709890961569) (lf 123709890961569)) (lf 3195197))) (node (node (node (lf 4630585349) (lf 107212584484888) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 6715389548831227346974) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 1004396184921784334) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 6936714440123032567822) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 1573027) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884139) (lf 1144024264971190312) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750412361) (lf 950352991003951142) (lf 53331750412361) (lf 53331750412361)) (node (lf 9150688575524852891828) (lf 1044928582776586282) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1204243) (lf 8264961079325340647440) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 9371765743541136310324) (lf 3557072917) (lf 3557072917)) (node (lf 16711950553) (lf 130856044576848) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 8560136020396645777450) (lf 3293455) (lf 3293455))) (node (node (lf 10671579283) (lf 927847086555775000) (lf 10671579283) (lf 10671579283)) (node (lf 1126003272882405530) (lf 116562057658446) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1892581) (lf 8707502790911056789516) (lf 1892581) (lf 1892581)) (lf 3375437))) (node (node (node (lf 13221798021) (lf 116559171977244) (lf 13221798021) (lf 13221798021)) (node (lf 335911) (lf 954868684722700318) (lf 335911) (lf 335911)) (node (lf 8560262138234951729288) (lf 1004393986301149204) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639370194860736556) (lf 801728704534691860) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 112711552868493) (lf 16644595832) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154436111) (lf 17046683688) (lf 3154436111) (lf 3154436111)) (node (lf 102762089264516544363790356) (lf 1099000915765919782) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131113) (lf 7231871364596804927524) (lf 8121131113) (lf 8121131113))) (node (node (lf 83418980840616371454885892) (lf 116557896908816) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322458773) (lf 900825490804768822) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 6272523563778688778248) (lf 1810587) (lf 1810587)) (node (lf 3522847) (lf 9003074060844199149628) (lf 3522847) (lf 3522847))) (node (node (lf 10551960982613777367054) (lf 116558433779736) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216607263) (lf 950350789967396872) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315726437) (lf 1062937482385784844) (lf 7315726437) (lf 7315726437)) (lf 3391835))) (node (node (node (lf 22541666230281) (lf 109964249595944) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994466657705893576714) (lf 100059182383144) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344237589254090412032012) (lf 116009618112550) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144045712696983758) (lf 7010528441314304147476) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 81605370723237347941498886) (lf 711647908646338576) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1369119578441187344) (lf 9150539918246993887276) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 103367511432038938879508502) (lf 1098994318964588586) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056435) (lf 801730898994544676) (lf 2056435) (lf 2056435))) (node (node (lf 2080579607) (lf 810731499300388888) (lf 2080579607) (lf 2080579607)) (node (lf 9076653868811560468630) (lf 927851487286640712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 87970057682952) (lf 6241820701) (lf 6241820701)) (lf 3309867)) (node (node (lf 123708011454623) (lf 11543085084) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115624304800) (lf 1071979315988381704) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906676901) (lf 6936741460621285212172) (lf 15906676901) (lf 15906676901)) (lf 3244397)))) (node (node (node (node (lf 1335431) (lf 878285499884830736) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 14227767324) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670170696942895236) (lf 1071972719187050508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757368004648) (lf 1071933684510752780) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1138699) (lf 918841538447507508) (lf 1138699) (lf 1138699)) (node (lf 3020201997) (lf 112163071557672) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644899552838074382) (lf 950367284521107492) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724904574675183108148) (lf 1044925284241702948) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44531361882121) (lf 7600833256674315042832) (lf 44531361882121) (lf 44531361882121)) (node (lf 3557187621) (lf 954876376337989678) (lf 3557187621) (lf 3557187621)) (node (lf 5973385241) (lf 1062972120223285308) (lf 5973385241) (lf 5973385241)) (node (lf 3318163) (lf 7231970444888118886438) (lf 3318163) (lf 3318163))) (node (node (lf 88520954912905) (lf 7527082313574408159256) (lf 88520954912905) (lf 88520954912905)) (node (lf 16845873331) (lf 112163608428616) (lf 16845873331) (lf 16845873331)) (node (lf 123709958095008) (lf 8560136001704948105224) (lf 123709958095008) (lf 123709958095008)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 107212584632344) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952419553314) (lf 954849988058660894) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259970569) (lf 950363984509779982) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 8781397854696597929998) (lf 16846266603) (lf 16846266603))) (node (node (lf 42334217707533) (lf 927851487487967304) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739076749) (lf 1117004865827602472) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388905489) (lf 1004406082137194534) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523800631) (lf 1098976176351641650) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 918839886764146704) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299813) (lf 954868686199095348) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711884953) (lf 1062977070374420584) (lf 16711884953) (lf 16711884953)) (node (lf 3227925) (lf 8707718980185845383210) (lf 3227925) (lf 3227925))) (node (node (lf 1269899) (lf 7822320290746845429784) (lf 1269899) (lf 1269899)) (node (lf 1423171020843745308) (lf 123159530176596) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 1876131) (lf 6567707499954620760076) (lf 1876131) (lf 1876131)) (lf 3408207))) (node (node (node (lf 2617319431) (lf 139651063988252) (lf 2617319431) (lf 2617319431)) (node (lf 7046766631) (lf 109961766567966) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 950362885400789012) (lf 13893214411) (lf 13893214411)) (node (lf 130307900154029) (lf 6272631656766815633428) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891648401546) (lf 864774701002719248) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449468943) (lf 98967589650476) (lf 7449468943) (lf 7449468943)) (node (lf 134705007206549) (lf 1004406082405629994) (lf 134705007206549) (lf 134705007206549)) (node (lf 991321) (lf 9002758795676143108132) (lf 991321) (lf 991321))) (node (node (lf 117110136283283) (lf 139647641436176) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 1008911881861857334) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728715) (lf 720654014831771656) (lf 1728715) (lf 1728715)) (lf 3260709)) (node (node (lf 88521357582479) (lf 139648178307096) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691372703) (lf 950357387037261832) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852630117) (lf 6567779557548658819084) (lf 7852630117) (lf 7852630117)) (lf 3440993))) (node (node (node (lf 79790579942186610048679940) (lf 1597480) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11611234443) (lf 116553870065704) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629957) (lf 116010423418930) (lf 130306960629957) (lf 130306960629957)) (node (lf 15973843176) (lf 7010564470111323176980) (lf 15973843176) (lf 15973843176))) (node (node (lf 113809185431687) (lf 9150296708473952649232) (lf 113809185431687) (lf 113809185431687)) (node (lf 167128854757392) (lf 139649520484396) (lf 167128854757392) (lf 167128854757392)) (node (lf 2023641) (lf 950367285460631602) (lf 2023641) (lf 2023641)) (node (lf 8523800639) (lf 9002812838871671652388) (lf 8523800639) (lf 8523800639))) (node (node (lf 10268893331) (lf 918817891967893528) (lf 10268893331) (lf 10268893331)) (node (lf 3691323417) (lf 927853686309896268) (lf 3691323417) (lf 3691323417)) (node (lf 14832804045) (lf 6936714436824497684488) (lf 14832804045) (lf 14832804045)) (lf 3244337)) (node (node (lf 123708011454609) (lf 819754091852234780) (lf 123708011454609) (lf 123708011454609)) (node (lf 1614019) (lf 1004384090159480844) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 8560054939110678544396) (lf 1892455) (lf 1892455)) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 1008911880453030032) (lf 954863182198259740) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926681079912863791333380) (lf 950352989259120652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 9002812825677532119052) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122371432583) (lf 107214463729710) (lf 84122371432583) (lf 84122371432583)) (node (lf 3020251173) (lf 1116991671687872552) (lf 3020251173) (lf 3020251173)) (node (lf 990904631520952460) (lf 129757338665068) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679219) (lf 8707709960891962720276) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600770206283894702214) (lf 105562780270608) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92487031301390908245950482) (lf 12080021550) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827015) (lf 1062972119552196658) (lf 1827015) (lf 1827015)) (node (lf 1148555360443547838) (lf 8781496945983028166692) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12282159251) (lf 7822194189957278826520) (lf 12282159251) (lf 12282159251)) (node (lf 8120606745) (lf 954876383585796174) (lf 8120606745) (lf 8120606745)) (node (lf 778271) (lf 7010510420318724866056) (lf 778271) (lf 778271)) (lf 3227955))) (node (node (node (lf 1335443) (lf 107215269789712) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 819741997224230942) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 1004384090293698574) (lf 15503794375) (lf 15503794375)) (node (lf 16712016103) (lf 747685508603494414) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403029131) (lf 12215148598) (lf 10403029131) (lf 10403029131)) (node (lf 33538124849165) (lf 1572904) (lf 33538124849165) (lf 33538124849165)) (node (lf 999912930287337614) (lf 1044957720103157796) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641205973) (lf 846768000148668454) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88520417992845) (lf 1116971880478523408) (lf 88520417992845) (lf 88520417992845)) (node (lf 64325524299827) (lf 15033172014) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973286937) (lf 1098994320306765886) (lf 5973286937) (lf 5973286937)) (node (lf 3326217) (lf 9002857875967457067046) (lf 3326217) (lf 3326217))) (node (node (lf 7969714099905612644488) (lf 864791194214252568) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16845889715) (lf 139651399532616) (lf 16845889715) (lf 16845889715)) (node (lf 827427) (lf 1044909887320621064) (lf 827427) (lf 827427)) (lf 3260741))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 11074084997) (lf 11074084997)) (node (lf 126456052375714) (lf 98966650126366) (lf 126456052375714) (lf 126456052375714)) (node (lf 99135754527527676485861384) (lf 1071972719321268238) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943787) (lf 8560136005003482988558) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000834017453136196747268) (lf 13691805772) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062952877763674252) (lf 13825065000) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1745107) (lf 1044951123167608870) (lf 1745107) (lf 1745107)) (node (lf 17114783987) (lf 104464342712382) (lf 17114783987) (lf 17114783987))) (node (node (lf 29139004497941) (lf 7822320286348798918672) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460787) (lf 112162266251316) (lf 134702859460787) (lf 134702859460787)) (node (lf 614427) (lf 1071986468652433516) (lf 614427) (lf 614427)) (node (lf 3391773) (lf 8781505966376422457404) (lf 3391773) (lf 3391773))) (node (node (lf 10478164998020038606860) (lf 8265060162915189489688) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 1004379691844468744) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 738678309214519308) (lf 1990891) (lf 1990891)) (lf 3375445))) (node (node (node (lf 13355786375) (lf 105564056305694) (lf 13355786375) (lf 13355786375)) (node (lf 2751766537) (lf 116558836432926) (lf 2751766537) (lf 2751766537)) (node (lf 8634004080183119200394) (lf 1044951121959649300) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 738671708118220820) (lf 1957999) (lf 1957999))) (node (node (lf 43431850270731) (lf 79167924437008) (lf 43431850270731) (lf 43431850270731)) (node (lf 61026049810447) (lf 12886310956) (lf 61026049810447) (lf 61026049810447)) (node (lf 9002984002601856041108) (lf 122606955659306) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905708437720) (lf 765702101975515172) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 810731505810817156) (lf 6346391613663047041048) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228309031) (lf 112162400469046) (lf 4228309031) (lf 4228309031)) (node (lf 2056347) (lf 6272559592575707807752) (lf 2056347) (lf 2056347)) (lf 3227943)) (node (node (lf 8191210140627843072142) (lf 112155286634524) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 116007604191240) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 8560027917512914272268) (lf 6778560549) (lf 6778560549)) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 1117002666804314140) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 950367282910494732) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 8707709956493916209164) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187435657) (lf 109964249595950) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538124898341) (lf 918834384642424872) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062970472097415308) (lf 950352990869733412) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577880243) (lf 9002893894868871446548) (lf 16577880243) (lf 16577880243))) (node (node (lf 927828394254614662) (lf 954842291477217296) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16308936883) (lf 12214255662) (lf 16308936883) (lf 16308936883)) (node (lf 1630359) (lf 1099000916571226162) (lf 1630359) (lf 1630359)) (node (lf 25770786912) (lf 8781695104366632828964) (lf 25770786912) (lf 25770786912))) (node (node (lf 6715326495144419672198) (lf 819738698689396760) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1405189057927249944) (lf 1008922877649223764) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 1826975) (lf 7010528434717234380808) (lf 1826975) (lf 1826975)) (lf 3227961))) (node (node (node (lf 872488965) (lf 10939924496) (lf 872488965) (lf 872488965)) (node (lf 1026919682631049378) (lf 1008893184392364062) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486430125394151096454) (lf 950350790370050062) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016073) (lf 6125057700878335901710) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476787339) (lf 112163273834572) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 1008916274136809512) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 1071979317867429924) (lf 44535523156041) (lf 44535523156041)) (node (lf 1117027414004498644) (lf 855777398426681386) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 87970662170764) (lf 8264952072126085890064) (lf 87970662170764) (lf 87970662170764)) (node (lf 4094074917) (lf 7527091336166825705524) (lf 4094074917) (lf 4094074917)) (node (lf 16711885013) (lf 1062972120760156228) (lf 16711885013) (lf 16711885013)) (node (lf 3260685) (lf 7010609518202224869418) (lf 3260685) (lf 3260685))) (node (node (lf 972865490711117960) (lf 100065759117336) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1126004373065187498) (lf 123158993305676) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 876611) (lf 720654015100207116) (lf 876611) (lf 876611)) (lf 3408201))) (node (node (node (lf 13221601413) (lf 107214463729692) (lf 13221601413) (lf 13221601413)) (node (lf 2751782949) (lf 900825489194156062) (lf 2751782949) (lf 2751782949)) (node (lf 1044953874296258756) (lf 950349691261059092) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941613) (lf 1071934784022380558) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 14228676692) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154468879) (lf 15033172008) (lf 3154468879) (lf 3154468879)) (node (lf 1744981) (lf 1071972720931880998) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 6272640672762163413028) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 8265069165716397735952) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 123157382692916) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810643) (lf 5239505895649074839560) (lf 1810643) (lf 1810643)) (node (lf 3408159) (lf 1044938474622943292) (lf 3408159) (lf 3408159))) (node (node (lf 10551960965571011592206) (lf 9150512885654113337368) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638307647519) (lf 116009215262728) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990819) (lf 855771899526365196) (lf 1990819) (lf 1990819)) (lf 3539285))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 11208417415) (lf 11208417415)) (node (lf 7046766601) (lf 954857684640038952) (lf 7046766601) (lf 7046766601)) (node (lf 59928820162573) (lf 1098994317488193556) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718439) (lf 6936723450620822208532) (lf 17114718439) (lf 17114718439))) (node (node (lf 43432789794827) (lf 1116971880478375952) (lf 43432789794827) (lf 43432789794827)) (node (lf 3154485265) (lf 9371864818334892130348) (lf 3154485265) (lf 3154485265)) (node (lf 680007) (lf 1062972119015325738) (lf 680007) (lf 680007)) (node (lf 17114816755) (lf 6936777502612443775012) (lf 17114816755) (lf 17114816755))) (node (node (lf 954862087049461892) (lf 9150296712871999160344) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974220161174) (lf 136351656640566) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321741) (lf 666607517010395144) (lf 6510321741) (lf 6510321741)) (lf 3195179)) (node (node (lf 123705863954585) (lf 819749693805658140) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115624304800) (lf 1062965519663857672) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638241445) (lf 6272640659568023879692) (lf 15638241445) (lf 15638241445)) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3211649) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 1117005965339246620) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 1044957718492545036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266164902) (lf 8707718963693170966540) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900803497552822404) (lf 1597486) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59927477723179) (lf 12214255656) (lf 59927477723179) (lf 59927477723179)) (node (lf 100948774286038799349235726) (lf 950362886474530852) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528305913909) (lf 801730904363253796) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140973577) (lf 1143993478645350416) (lf 1140973577) (lf 1140973577)) (node (lf 8929043885775664726162) (lf 13422362670) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288981) (lf 1044951124644003900) (lf 6510288981) (lf 6510288981)) (node (lf 3252619) (lf 6936741474914936373286) (lf 3252619) (lf 3252619))) (node (node (lf 88520954929301) (lf 6715425574329711493144) (lf 88520954929301) (lf 88520954929301)) (node (lf 16845889725) (lf 16644571256) (lf 16845889725) (lf 16845889725)) (node (lf 123709958095064) (lf 9002812823478508863496) (lf 123709958095064) (lf 123709958095064)) (lf 3244349))) (node (node (node (lf 1409392645) (lf 734173610880778264) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 9150359766565317345310) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 950357387439915022) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742763) (lf 8781388847497343172622) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 1597632) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 927853678659469352) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523123217) (lf 1004396186532397094) (lf 44535523123217) (lf 44535523123217)) (node (lf 1103514964915290292) (lf 1062942981286101034) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3422724115) (lf 100065222246416) (lf 3422724115) (lf 3422724115)) (node (lf 7852171301) (lf 900825490670551092) (lf 7852171301) (lf 7852171301)) (node (lf 15101272217) (lf 130856849883216) (lf 15101272217) (lf 15101272217)) (node (lf 3375377) (lf 8707709972986590625834) (lf 3375377) (lf 3375377))) (node (node (lf 10671579275) (lf 954868684320047128) (lf 10671579275) (lf 10671579275)) (node (lf 1126004372394033306) (lf 123159127523406) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1925349) (lf 720657313635139596) (lf 1925349) (lf 1925349)) (lf 3391821))) (node (node (node (lf 7231862348606289805445) (lf 116561319460892) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751782921) (lf 1116998271308333086) (lf 2751782921) (lf 2751782921)) (node (lf 1044953874296258696) (lf 950352989795991572) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1639370194458083372) (lf 882793497827508244) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 774698310208405636) (lf 17046986878) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468967) (lf 927836086473179180) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632852) (lf 950357389318963242) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 991349) (lf 747687703466000420) (lf 991349) (lf 991349))) (node (node (lf 83418980840616371656237060) (lf 123154966773776) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 846776247694688404) (lf 918839889314283574) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827019) (lf 6936606350433440595976) (lf 1827019) (lf 1827019)) (lf 3178789)) (node (node (lf 86441664369572064459407374) (lf 123155503644696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 1004393985495842824) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 1071944681640542220) (lf 7852597349) (lf 7852597349)) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 112163272884264) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994736874783114616866) (lf 12885278760) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 130305886871749) (lf 122606687879206) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960233) (lf 8707628896098669903892) (lf 16040960233) (lf 16040960233))) (node (node (lf 87420906365067) (lf 711647909048991760) (lf 87420906365067) (lf 87420906365067)) (node (lf 167128854790184) (lf 116559775957036) (lf 167128854790184) (lf 167128854790184)) (node (lf 1777875) (lf 1099000916034355242) (lf 1777875) (lf 1777875)) (node (lf 2056427) (lf 8560090981101837107236) (lf 2056427) (lf 2056427))) (node (node (lf 3691192343) (lf 819738698689347608) (lf 3691192343) (lf 3691192343)) (node (lf 3691421737) (lf 1008916280579457096) (lf 3691421737) (lf 3691421737)) (node (lf 6241755165) (lf 6125057697579801018376) (lf 6241755165) (lf 6241755165)) (lf 3326251)) (node (node (lf 106113677861009) (lf 12885278748) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953567392) (lf 1098994316682887176) (lf 12953567392) (lf 12953567392)) (node (lf 16443547845) (lf 7010528436916257636364) (lf 16443547845) (lf 16443547845)) (lf 3260781)))) (node (node (node (node (lf 1597575) (lf 79167521841168) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 15033171996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 1071979316256817164) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282128667113555558440) (lf 9003056020057410568204) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1006739467) (lf 954870335466537012) (lf 1006739467) (lf 1006739467)) (node (lf 7315234853) (lf 113262583201832) (lf 7315234853) (lf 7315234853)) (node (lf 113813078204559) (lf 1004410480049553444) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724918087123332661300) (lf 1062939682751217700) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 5435957261) (lf 94567664025616) (lf 5435957261) (lf 5435957261)) (node (lf 3557187605) (lf 1117005965339246638) (lf 3557187605) (lf 3557187605)) (node (lf 6510288969) (lf 1071972722408276028) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 846767994779959334) (lf 3350935) (lf 3350935))) (node (node (lf 119307817394325) (lf 7600869289869380583448) (lf 119307817394325) (lf 119307817394325)) (node (lf 12684976283) (lf 9150512912042392404040) (lf 12684976283) (lf 12684976283)) (node (lf 123709958062240) (lf 8707709954294892953608) (lf 123709958062240) (lf 123709958062240)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 878300893584719896) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 1116979577059917854) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 950367283044712462) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 6936741461720796839950) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217805837) (lf 1008916280780783688) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884109) (lf 13690830888) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750395921) (lf 950363986120392742) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712130803) (lf 855787294031331388) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 927847086018904080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299797) (lf 1116998272784728116) (lf 64325524299797) (lf 64325524299797)) (node (lf 761931) (lf 1071984268823871592) (lf 761931) (lf 761931)) (node (lf 3277077) (lf 8707908131370195288106) (lf 3277077) (lf 3277077))) (node (node (lf 33537050976269) (lf 8265042148516679974936) (lf 33537050976269) (lf 33537050976269)) (node (lf 173726931255340) (lf 136353669906516) (lf 173726931255340) (lf 173726931255340)) (node (lf 1925351) (lf 6936642381429482881036) (lf 1925351) (lf 1925351)) (lf 3440975))) (node (node (node (lf 2617368583) (lf 107212987236382) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 9150503881753393463326) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 1004406080929234964) (lf 15772262603) (lf 15772262603)) (node (lf 15906676941) (lf 6567779561946705330196) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891447050372) (lf 7822104113566684741648) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637770743847) (lf 7379517379178834346028) (lf 34637770743847) (lf 34637770743847)) (node (lf 134704470204565) (lf 950363986388828202) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554793) (lf 6567806592340562624548) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99516071190661) (lf 83565568294936) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319459988) (lf 1116998272918945846) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056403) (lf 6936615357632695353352) (lf 2056403) (lf 2056403)) (lf 3309861)) (node (node (lf 105014166282383) (lf 3087335452) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200686117047) (lf 950362884595482632) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315693637) (lf 6936714439023520940044) (lf 7315693637) (lf 7315693637)) (lf 3473761))) (node (node (node (lf 79791760605864921497911300) (lf 139651063988264) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15772000427) (lf 123151745138728) (lf 15772000427) (lf 15772000427)) (node (lf 121509793800333) (lf 122607493185586) (lf 121509793800333) (lf 121509793800333)) (node (lf 1949932) (lf 7231925398996240449556) (lf 1949932) (lf 1949932))) (node (node (lf 113810124972175) (lf 86871082516496) (lf 113810124972175) (lf 113810124972175)) (node (lf 167128720539664) (lf 819754091852234798) (lf 167128720539664) (lf 167128720539664)) (node (lf 1777815) (lf 116010422763570) (lf 1777815) (lf 1777815)) (node (lf 8523735103) (lf 7231970443788607258660) (lf 8523735103) (lf 8523735103))) (node (node (lf 10671562903) (lf 954846689523728408) (lf 10671562903) (lf 10671562903)) (node (lf 8120623145) (lf 954875284074168396) (lf 8120623145) (lf 8120623145)) (node (lf 123160135106764) (lf 738665111048454152) (lf 123160135106764) (lf 123160135106764)) (lf 3260721)) (node (node (lf 864779649745617040) (lf 105565196288028) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630403) (lf 122606285062156) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 8707628891700623392780) (lf 7449944167) (lf 7449944167)) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 303139) (lf 12214255644) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 1004396184787566604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 7231970430594467725324) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499207) (lf 100060054863918) (lf 110510650499207) (lf 110510650499207)) (node (lf 4094009387) (lf 12080021544) (lf 4094009387) (lf 4094009387)) (node (lf 1062962225558880396) (lf 130856850292846) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577896691) (lf 8781496937186935144468) (lf 16577896691) (lf 16577896691))) (node (node (lf 927820697673220230) (lf 900799095143464976) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11289920812058490978322) (lf 1144013269854748718) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023647) (lf 1071972721737187378) (lf 2023647) (lf 2023647)) (node (lf 1148555359906676926) (lf 9002857874867945439268) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10671546503) (lf 8264916047727113371672) (lf 10671546503) (lf 10671546503)) (node (lf 8120508441) (lf 1008919579114340430) (lf 8120508441) (lf 8120508441)) (node (lf 1843423) (lf 747672310303211528) (lf 1843423) (lf 1843423)) (lf 3277107))) (node (node (node (lf 1597587) (lf 900827137522073616) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 105563719794718) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 122606285078542) (lf 13490512007) (lf 13490512007)) (node (lf 15638257865) (lf 855771899660582926) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476770955) (lf 13087719478) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 918844280247222312) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770998050958) (lf 1062965521542905892) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641205941) (lf 1071947981517602854) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88520417992841) (lf 9664053264) (lf 88520417992841) (lf 88520417992841)) (node (lf 29140480991253) (lf 16643981358) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901657) (lf 116011630723140) (lf 8120901657) (lf 8120901657)) (node (lf 3178765) (lf 1071947978161913894) (lf 3178765) (lf 3178765))) (node (node (lf 972865490711134356) (lf 7379517368183718068248) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12819194011) (lf 9150512914241415659596) (lf 12819194011) (lf 12819194011)) (node (lf 876647) (lf 1062924286098538504) (lf 876647) (lf 876647)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 1144021517937393688) (lf 13221568645) (lf 13221568645)) (node (lf 126455045701766) (lf 9371756724247253647390) (lf 126455045701766) (lf 126455045701766)) (node (lf 128106595147913) (lf 1071979316391034894) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 8781496933888400261134) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000834017453136398098436) (lf 1144026468625399884) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1062952877763625100) (lf 1144027563506122792) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728707) (lf 1044957720237375526) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 1062953976402378814) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190542357) (lf 109960827043856) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 113261777895476) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007643) (lf 1099008065611399276) (lf 1007643) (lf 1007643)) (node (lf 3440925) (lf 882808886426894396) (lf 3440925) (lf 3440925))) (node (node (lf 85837127663780156267462668) (lf 9150503878454858579992) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115557138605) (lf 950337595827666952) (lf 106115557138605) (lf 106115557138605)) (node (lf 1925315) (lf 765699906978791436) (lf 1925315) (lf 1925315)) (lf 3391829))) (node (node (node (lf 10134610055) (lf 900827138461597726) (lf 10134610055) (lf 10134610055)) (node (lf 7046766629) (lf 123155906297886) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 1062965520469164052) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 8707601874500905631764) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 25840603766799) (lf 819734300642738192) (lf 25840603766799) (lf 25840603766799)) (node (lf 61027123585063) (lf 109962706092076) (lf 61027123585063) (lf 61027123585063)) (node (lf 9003002017000365523092) (lf 1044951123436044330) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521933528) (lf 8560054952304818077732) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 954846693886673028) (lf 6641539518842936737816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841255) (lf 113261912113206) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956932425629850) (lf 6936642379230459625480) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309863)) (node (node (lf 8191210140077751713934) (lf 116553870016540) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551833759) (lf 122604673957896) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906709733) (lf 8707601870102859120652) (lf 15906709733) (lf 15906709733)) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 13422362652) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 1004410478438940684) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 8781496932788888633356) (lf 16040911015) (lf 16040911015))) (node (node (lf 684626317392527492) (lf 112163272884270) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 24741897609229) (lf 927841584031383592) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1004396186398179364) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 9003074038853966594068) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 1008885487810969616) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 113262583201838) (lf 12282388627) (lf 12282388627)) (node (lf 2023575) (lf 950363987596787772) (lf 2023575) (lf 2023575)) (node (lf 3187075) (lf 9003056033251550101540) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 105563317190680) (lf 1253401) (lf 1253401)) (node (lf 12819341491) (lf 1117009268706312276) (lf 12819341491) (lf 12819341491)) (node (lf 1843297) (lf 765686708812726280) (lf 1843297) (lf 1843297)) (lf 3277113))) (node (node (node (lf 1409359877) (lf 13087408144) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 10603528222) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 1004393985898496014) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 6272631653468280750094) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624270987) (lf 116561320345684) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 1117002666804314152) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 1098994318561935396) (lf 53331750412365) (lf 53331750412365)) (node (lf 1117027414004498612) (lf 882798996190953514) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 87970662170760) (lf 98965710602256) (lf 87970662170760) (lf 87970662170760)) (node (lf 4094074901) (lf 7822239241346715402292) (lf 4094074901) (lf 4094074901)) (node (lf 14564368537) (lf 127557509644368) (lf 14564368537) (lf 14564368537)) (node (lf 3293453) (lf 7231970447087142141994) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 900825488791502872) (lf 1269787) (lf 1269787)) (node (lf 1126004373065187482) (lf 136353133035596) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 942147) (lf 6936615359831718608908) (lf 942147) (lf 942147)) (lf 3424585))) (node (node (node (lf 11074183301) (lf 13087801372) (lf 11074183301) (lf 11074183301)) (node (lf 2751782949) (lf 918839887703670814) (lf 2751782949) (lf 2751782949)) (node (lf 972888033719779464) (lf 1004392886789505044) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1639370194860933164) (lf 738678309751390228) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468971) (lf 1144037459110920232) (lf 7449468971) (lf 7449468971)) (node (lf 64327135043605) (lf 1071979318001647654) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372063017957968363702) (lf 6567788577942053109796) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 83417800140907063963435012) (lf 9150512881256066826256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859460773) (lf 136351522422836) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810635) (lf 720652915320127496) (lf 1810635) (lf 1810635)) (node (lf 3440927) (lf 1062952873400860732) (lf 3440927) (lf 3440927))) (node (node (lf 10551960982613777399830) (lf 113259898847256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216672815) (lf 950349690455752712) (lf 69823216672815) (lf 69823216672815)) (node (lf 8929278100447367282850) (lf 882793497290637324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063))) (node (node (node (lf 13356032135) (lf 1144021518340046878) (lf 13356032135) (lf 13356032135)) (node (lf 7046766601) (lf 1116987273641295912) (lf 7046766601) (lf 7046766601)) (node (lf 59928551661581) (lf 1099000914557960212) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 7231871355800711905300) (lf 16040911055) (lf 16040911055))) (node (node (lf 43432789794823) (lf 9663905808) (lf 43432789794823) (lf 43432789794823)) (node (lf 3154452497) (lf 113261241024556) (lf 3154452497) (lf 3154452497)) (node (lf 581655) (lf 1071972721200316458) (lf 581655) (lf 581655)) (node (lf 17114816747) (lf 7010564478907416199204) (lf 17114816747) (lf 17114816747))) (node (node (lf 954862087250813060) (lf 86871619387416) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1107986125593821334) (lf 139650191573046) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321693) (lf 8707529810309797806088) (lf 6510321693) (lf 6510321693)) (lf 3244331)) (node (node (lf 106113677910161) (lf 918828887084204060) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953567420) (lf 1062972116733624328) (lf 12953567420) (lf 12953567420)) (node (lf 16443613413) (lf 6936723446222775697420) (lf 16443613413) (lf 16443613413)) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3244417) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 13825064988) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1062965519932293132) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 882782498147827724) (lf 1908841) (lf 1908841))) (node (node (lf 900803498022609030) (lf 139651063988270) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926403964941) (lf 1144014369366392872) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 1004406082002976804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724918087124272316468) (lf 846766900637040676) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5435957263) (lf 774698303832293392) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 1117004865827602478) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 1044957721713770556) (lf 5973385289) (lf 5973385289)) (node (lf 3285391) (lf 6936777503711955402790) (lf 3285391) (lf 3285391))) (node (node (lf 84122774184073) (lf 864790094702608408) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685041835) (lf 1144050657679884408) (lf 12685041835) (lf 12685041835)) (node (lf 1013431976714764448) (lf 7231970428395444469768) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277117))) (node (node (node (lf 2483134469) (lf 878288798956634136) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 94568603549726) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 950362884998135822) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960491) (lf 6936723447322287325198) (lf 7449960491) (lf 7449960491))) (node (node (lf 24740957921293) (lf 139651064529022) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460010125) (lf 954875276826345512) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412305) (lf 950357389050527782) (lf 53331750412305) (lf 53331750412305)) (node (lf 1117027413064843444) (lf 1071950180540858410) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10134659219) (lf 9371765723749927010320) (lf 10134659219) (lf 10134659219)) (node (lf 7852171285) (lf 918839889180065844) (lf 7852171285) (lf 7852171285)) (node (lf 16711885001) (lf 134154579509328) (lf 16711885001) (lf 16711885001)) (node (lf 3522833) (lf 8781496949281563050026) (lf 3522833) (lf 3522833))) (node (node (lf 1302683) (lf 1116998270905679896) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 136353267253326) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 6051198665889813790732) (lf 1990885) (lf 1990885)) (lf 3457357))) (node (node (node (lf 1105927) (lf 123158389325852) (lf 1105927) (lf 1105927)) (node (lf 7046766631) (lf 12886196254) (lf 7046766631) (lf 7046766631)) (node (lf 1044953874296242312) (lf 1004396185324437524) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906726093) (lf 1098966279941685268) (lf 15906726093) (lf 15906726093))) (node (node (lf 918813498284261508) (lf 17047249022) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228243471) (lf 11543101484) (lf 4228243471) (lf 4228243471)) (node (lf 134704738771093) (lf 1004400584847409194) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131113) (lf 8560036937906308562980) (lf 8121131113) (lf 8121131113))) (node (node (lf 99516071190675) (lf 9371954874934276915216) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098981675319574692) (lf 927847088569040950) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056415) (lf 7231754255613330292744) (lf 2056415) (lf 2056415)) (lf 3195173)) (node (node (lf 88521357615247) (lf 9371954879332323426328) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575583) (lf 950352988990685192) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 1098966279404814348) (lf 7047258181) (lf 7047258181)) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 123158389325864) (lf 40134926016521) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 109955994992680) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 116009886548010) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973843176) (lf 9002776801278559600660) (lf 15973843176) (lf 15973843176))) (node (node (lf 113809185431691) (lf 6715326490739862650896) (lf 113809185431691) (lf 113809185431691)) (node (lf 1369119578441187344) (lf 123156845821996) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1827033) (lf 950362887414054962) (lf 1827033) (lf 1827033)) (node (lf 2089087) (lf 8707664933691781955620) (lf 2089087) (lf 2089087))) (node (node (lf 2080563207) (lf 105563317141528) (lf 2080563207) (lf 2080563207)) (node (lf 3691421721) (lf 1117002671636545608) (lf 3691421721) (lf 3691421721)) (node (lf 15101305045) (lf 6272631650169745866760) (lf 15101305045) (lf 15101305045)) (lf 3178801)) (node (node (lf 123705863905425) (lf 116553870065692) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953551008) (lf 1004380791624548364) (lf 12953551008) (lf 12953551008)) (node (lf 16443547813) (lf 7231889365801174908940) (lf 16443547813) (lf 16443547813)) (lf 3309933)))) (node (node (node (node (lf 1204363) (lf 79169333821456) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 16643981340) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 1098994316951322636) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 9003074034455920082956) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2885787659) (lf 13087703092) (lf 2885787659) (lf 2885787659)) (node (lf 4094009357) (lf 116561118134312) (lf 4094009357) (lf 4094009357)) (node (lf 131405532717199) (lf 116009483239460) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641320661) (lf 1098968479770247204) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5435957257) (lf 819734300642885648) (lf 5435957257) (lf 5435957257)) (node (lf 7852171315) (lf 13825065006) (lf 7852171315) (lf 7852171315)) (node (lf 8120967257) (lf 1071979319478042684) (lf 8120967257) (lf 8120967257)) (node (lf 3178761) (lf 8560136018197622521894) (lf 3178761) (lf 3178761))) (node (node (lf 119307280490633) (lf 7822230218754297856024) (lf 119307280490633) (lf 119307280490633)) (node (lf 16845873323) (lf 113263120072776) (lf 16845873323) (lf 16845873323)) (node (lf 843877) (lf 8781496930589865377800) (lf 843877) (lf 843877)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 105564056256536) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 10603577374) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877828) (lf 122605076611086) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726059) (lf 9002812826777043746830) (lf 15906726059) (lf 15906726059))) (node (node (lf 80999653353768227677749252) (lf 13423370312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846771849111306380) (lf 1144026463994478632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750363153) (lf 1004407181648838694) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114800375) (lf 1044938478381236284) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220629) (lf 1116998270368808976) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 12886376500) (lf 64324987297813) (lf 64324987297813)) (node (lf 761883) (lf 1071984269629177960) (lf 761883) (lf 761883)) (node (lf 3408153) (lf 9003074050948594499626) (lf 3408153) (lf 3408153))) (node (node (lf 10478020865789331144716) (lf 9150485864056349065240) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1423171020843745308) (lf 139652204838996) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 1990887) (lf 7231790286609372577804) (lf 1990887) (lf 1990887)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 107212987285534) (lf 9597689991) (lf 9597689991)) (node (lf 335909) (lf 112160789856286) (lf 335909) (lf 335909)) (node (lf 13758980235) (lf 950363984912433172) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 6936714443421567451156) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401540) (lf 9150269686876188377104) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 25841409253391) (lf 7600878308063751618604) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002018649834406084) (lf 950367284923760682) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641238745) (lf 6936741473815424745508) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 117108257235077) (lf 105563317043224) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 12886392886) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 639585919246123016) (lf 1728667) (lf 1728667)) (lf 3326245)) (node (node (lf 105014031999119) (lf 98959536488476) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200686117023) (lf 1004406080123928584) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315693605) (lf 7010501415318493364236) (lf 7315693605) (lf 7315693605)) (lf 3539297))) (node (node (node (lf 79791760605869319544422404) (lf 1008913530458210348) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15771984011) (lf 376872) (lf 15771984011) (lf 15771984011)) (node (lf 130305886822541) (lf 116011094507580) (lf 130305886822541) (lf 130305886822541)) (node (lf 1949928) (lf 801722102901522452) (lf 1949928) (lf 1949928))) (node (node (lf 113810124955787) (lf 9371657637358869921808) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466419) (lf 900818886352863278) (lf 1466419) (lf 1466419)) (node (lf 1728711) (lf 1044951123972915250) (lf 1728711) (lf 1728711)) (node (lf 115457101795695841518534718) (lf 846766895268331556) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10268893319) (lf 1008889885857480728) (lf 10268893319) (lf 10268893319)) (node (lf 8120623129) (lf 1008918479602712652) (lf 8120623129) (lf 8120623129)) (node (lf 794719) (lf 8560027915313891016712) (lf 794719) (lf 794719)) (lf 3309873)) (node (node (lf 1008894837821472912) (lf 918833285130780700) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663171) (lf 950349690724188172) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 8781415867995595816972) (lf 7047274535) (lf 7047274535)) (lf 3178869))))))
set_option maxRecDepth 524288 in
private def p30872 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82c537cfcf1f820ef2536c5ed0d011ffe107822f0e2317b42f9868082a709246d5820f17ca1c441a68d6d02a6012c15b822f1f5217b46d18da5099e09ac36b8a6d1f7629ba0a9c7110682364c1a68d6d049236ac38d8d59006a2b647d48da307f21784267873d0812119c0a9846f1b4e17cc39cc63f0cc5054e6ac8ad91f52368c1248dab0bc21c441a68d6d006a0fe4267871b0682364c39e8409026a1a141078d8f0ff23e8c2f9822f001a3f9c38787390eee1ffc0a881530d3202e41c382f29fcf027c388834d1ada0d046c98135049236ac342820d0e36083c3b5878304ee0c1431b83631b52361c30782468e7b04d4342820d0f3e1e9438787170f061cf44018fe706093e8e6d18d591f46369a56cc711069a35b401a83411b2604d41248dab0d0a083438d82ab0572089c1148d8f0ff2369c31a809f0bb609dc3b5876f0e1e1c5439c87ef0ffe1e141828ad908ce11bc6d183fb083a13347f3c69906fe054256cc6511b4d1c461248dab0e363f946d185e10e2217cc6d38fe11ab2121c2378ad90556363c3fc8fa29fc3083c02582b704553e8e31a820b013e11bc7d14711849236ac7f28da30bc20fe4107822d04620aac15b82b90056013c6c787f91ab2369c6b6820b013e18d423784cf04ee10243b588090f3d092610785f704921c446cc834f055608b27e9c069048d3d8e39489ff90161de2388c2491ec60ab46ac85f7055e1c6c10789ff04620d4c1a48d6d1b2606f401a820d026a0eec3c887930f2a1c3c38887150f061f9c39d8fc5060e053c1af83630b4616a41bd837f1b0e186c12286091b4927fe6ac8da70e36014c113804f1b46121c6b6846f037a27fa7b1c2490bee1c6c107822d045e0d4c1a4804b1ada364c6ac81bd041a0eec3c8870f1f8e1e0c6c383631f8909262fb871b041e363c10587f9049208b41178353069e012c6b68d991f863562124c7f91b1e082c2fb871b041e3d8c6d386351fa60b140258fcf04621dac3b7835306921c3c38a8d6d1b261ddc3f78785026a0be47e2830705ea043c1af83630b4609ac6c386511b4a119c30480d7002e09227e9cd8f1ec6369c31a87f904160d3c15b8fe51ab2368c04f846f0bba3e8e7cf82769ec70aec6ac82b91b321fe46c7820b0e363d8c1a98fc31ad91fe66c78f8f059a1fe40348d5e9ec70aec6ac82b91b32363c10585f70e36083c118800d009e35b47e187f99b1e083c7c782cf048e183c6d4471b8e363d8a38ec71d0ff11cbe40487608e37082c6c78317041e1cbc38d85f3055e08b2397c20d1b26082c6c7820f05063e94115471b8e363f843978daa9ec70c5c1078f63050608b411585f30096369c1518d589ec70c5c1078f630be608b411882b9009e36641978d6c9ec70c5c7f28da307f2083c6d3871b1b56176c7e98fe10e5e363c7b182310056012c0278d591ada027c2378fa31f7209e27b1c71b1b563f843978d8f1fa6369c2ed83171fca368c10785b71fce356415b8d99064a0cf46c98d6d1ec63d643f78fd90e1e1dac7e74fe7813e11bc7cf82789fcb083c02985f904613f8638d8dab062e083c115804f066e35b27e9c71b1b56369c18b820f0c6218d46c7872f0456003c140472f85563f8238dcda7062e083c2fb822d046200ac0258053009e35646d18d6d0e3618d47e9471b9b4e177423783f90ca21fcc3fb87150e361e8c3978409029a031404f8fd39fa6363a3b2c7150ec91f8e2d8871d0fc53f8e1fe806b094218342164fe1866236627efc63504e93f763b5870f0eee0bd27edc63b0c7a159a7e7c2831f9d3f666c78f8f05960d9c6d04fd785ea3f563b088090eed3f4e155832f1b313e960258d59053e3e927e8c68b0d5d3f3e7e682751ab218d415d8da69f9b027c14482729f971d8c7e4c80b0ed93f1e006800f048e16f41404fc5826a0c023c3c7170f0d3f0e0de809f05260eec1398fc19f721e427dfc3fb00a617e420c4fbd87f6014c2fc841a9f7714b42724fb990121daa7dbc5ff0c353ed63b0870f0fca186a246c0170501121e246854f090d3ece22f84889f631fdc7d7c7d50e5d3eb63958fab900a1e8a7d4c20f00a617e41174fa7900a1d627d2c3971b313e8e393879f018a05342044fa18c8a0a027cfc6510ed620243f74f9d8aee14a42cb4f9b8416017416f823c9f3320443a5410b89e61d3c40387d08213042400b810a9b1b0df41c389a49b0b016c2ff823c9b0336146c082d11b19361616482cb1b093e5e34585e90d593e563078f938c7219ca7c8c5870e06158425147b18ffa1ec27c7cd870592363a7c6c5870a62165a7c5c5870a6616627b6c5871ed93dae2c48f6a9f13191c1404f8787663e1637a86f30b9d115e7b081e7036a00a2228c45709f211427c1c3fb09ba17d420e46418c8619042b34f818a7206a27bfc53903553df63ec8623901a1f1a310c6230b3e18827bdc57309a63de60e08f778f92201c3a34f758ade07042c88f738e8a20343ec4f7188b211ca7b7c5310b0e3da42a785949edb116c2524f6b884612a27b4c4230b0e12927b3c6f10e0d3d962c385790b291f0e22d84828f4314ec0d541ad8c92159a0d1c1ad09fa068a1d6c7a110161f0a1d5c3ad0aca0eaa7b1c6350c9d3d860c181b303cd3d7e0db81e29ebb26dc5ae837716793d6e0bc81ce8153029405485669eb304ec18a4f57840e08827aac04901ad) (ReplayFast.packedGroup 6 0x1240b2801f01b9412e26486ed0d213eee2628fba89c713142bd84e2a093131427144df8816137a823c4c509bd1cfe3a2873e884f06c40b98fa1039d02660c384270a21025e04b800d01313f9e3148fe6a08b1a8435385cea087051c808c4c32021410618483aea07f19a433685cea07b14ec0d3503b90221f5a81cc58d07b640de0c481e29fb314ec7ec5035836a03d40f050338d8640c629b862d0dd1203e408880ea05f18b4340502d8d860624815c30906d940a61eb83f0a04f0f840c48f5ea04b18b433f502387c6363a810c42308a9407e22287c78f8e1eb640687aca00f14ec80347c9900e1f2280ec34506d9406e3e3880d0e7d406637886bf202f162c1ec8704a02b1f1c406874ca0231354807c7c9100e1d1c0e1500783d605f40d34fef8c061c0a7f3c6bf0b1618942e786ef0cd21c0a7ecc181034d1d1640687449f9b0604365836c9f43070c7cec74b10221d0a7c7c5871f393e0e3548f698a5a1b926d5c1b503c5088601f82209b4f15ec20584e09b4b118c7b44da1814e3e82309c6130c2214426c7c6f11afb1b2c3824d6d8baa2f9e369861a95b3012406e49ff814e0352404c2bd07911d6629b86e4883b27fc3ab40df82a635f406f8d8f072e36641968299083a3f9c3ac476b86ca180480340df81be36840a98d7d04be0a14165876b1b323fcc20e476b81be368416581531afa0a1412f820717ca2f9c1cd83991ada2b643aa87571012202c3b587791f9a3f7c1798d591b4e043c7ff82bd01b535b60a98d7d050a097c1038be517ce0c5c19983351ada36ac7f78da504421d54404876b1f9a3f7c13a8d591b4e18c47ff82bd1b5317bc3314da582a635f45f28be71f052b6620e8d9902a635f412f900f202110760a98d7d04be0cb420e40df82a635f412f820707420e3c6c78d99050a0cb420e875510121dac06f8da9059e18dc13a40df82a635f46cc832d1b1e0a1412f841d0eae202c3f3875510121dac56c85a10b4e18d46d381531afa097c33a80df1b492b660a98d7d1b1e0a1410a820704f209d40508f8f1fb22b6206fc6d90c35036e06d800f01bd404e29d81a89f0717942ef8da31b4e014423a8f82a023054c6be8207043e08742f18fef1b5512363078645091a092a807c1531afa081c1a283431b5635b42f1803b04451db623786508ec318dc17280a104ed10760a98d7d040e107216fc05d05be081c3b0823d0b3e169c10f900320151d8610387610ec6202440587550eda087c2d0900a883b087c7f6821d0bbe36ac20e8da6a01b040c03385109f2313e427d8f908f2f1fec3cb500b81420b7c13b50098aee138a803c207049e0b9c11d440987f211bc20450058ace02a423b80dca0073ee43aa5001801a040a3d3c7d50f4d3ffe23c84810acd3ff609d8ffb809205927fcc6050b9d3fde21380289feb0fe426784069f870b340508fc29fe71d5c4ff82f49fe306f47f44fef82a635f4015803f0076368c6b684dd027605b220ec5ef02a635f4015803f007600dc6d18d6d1ab20fec26e841c9fdb081c2f1833b043d3fae319864e9fd3027408980be9f87081c14282729f4b014426e816c8dd719642e746e38dc613ec37547e9900a1fa26afc1bb037200a256ccd5f0c1e01a41254a6f84163f0a394c80b0e51200e3b787651f351ffe16c82f48ff3191433d479183720eba3c1c20906c60c0a396c76110121ddc17941df83be040a38dc63f05011c5e40287f28e2b3f5417d470f87f6107623f841c8d370fe42f084cf08111696107804f069a08ca23dc6d70c4111d623d84750acd092614183f90491054e38d820f02a60a0c7d48da307f21694117822d0056012c0278d591ada0a24151829f1b1e369c6cc8fa50c7e0d3c6c98dab0493198c2f084cf049116960a982831f52368c1fc871b0ba217cc2fb8da71b560a8c14582a11ab2363c6cc804b1fc2029c1a683411ada364c06e84cf007a0926233873d08110556404878282a7054c1248dab15b235640aa869b0b4216942f08da31f523f941578d8f0ff2027c13b876b0e1e1e4438a8d6d068e200a38acd591b321c6c1dfc1bd077d1a6e0aa85f315b235640a98d99049236ac38d820f100629bc3ff8231055e0d1c6c787f91ada082c04f81bd006a0efc3c887950f2e1c3c38a87170ed620043968277018a16ac233869b099a133c6d18fa387f61072537cad91ab2054c6cc82491b561c6c029804f1b4635b40de84cf077e1e5438a88010daa1a72401c1550be6054c124820f1b26200c3ff822d009e0d62401c20d02aa054c6cc871b055e363c3fc8a6e82ab2b646ac81531b3209246d5871b1b4e176c536880307f6014c7f28fa308ce10742668155068e364c342869b10023f9e38a879507793f3e037851082ab13346d585db1ada06f401a83bf13d61e5438a873b100205541c3869c9f47200c7f281531b3209246d58da70bb62b646ac871b1f9e364c1a38d6d037a0efc7d187969f9f09246d58da70bb61c6c3428fcf0fe61c5440086969f9f09246d58da70bb61952401c2491b56369c2ed8ad91ab2368c23788031f471c5c3fa86549007368c56c8d591b4e09246d585db02a63664536871b1f4635b4107804f04620d1c6c9868510061a5e36a86968f4b1e947e0c7fb10053e8e237803907f2176c0de84cf077e10247d5879495b3054c6cc871b00961ffc1568d8f0ff2)) (q (ReplayFast.packedGroup 6 0x17c048511582e603a46c2511387ca443a888c01902c9443e3788704a21b1c1438183cb0cca074c24b910b8f7e1d42845c6932115442602480d4a20f173c882c4610cd6128a881c1b703cd440600f8164a1ff16fc35647c78f8e134287ec74f0f7a361287dd0690e05127e320849f08c943e621184a4a1ef117c24250f5884212522d8c61b0b621f9a879c047082d43c62f786e6a1df11742b350ed8a1a12920c5c0a301b906160c58184a1d714cc2ca50e982e606c40e644718806134c23887b70f9542a62b884032152134a0c1c183005141662fa84188d6f188c3ce874109aa064c34984ef20b11ac635b85b70d61439e299859ca1cb3d5c20ec41d05f9438e2a28494a1c3060c09e50df8f8e110286ec60f0495436e7d38f56a1b3037c0a98356a1af1b2c382501ba036064a86ac0a701b9434e2bb85290b29434602985f90465124e22c8492a19f15bc86350cd86120da2860c50b0dd142ee0288418a1631aa43715059a182110a821c50b0dcd40463268678a01717ac20a4fdf8d861b9a7e3c42308993f1603285109ef7103c8234f75809e13920c2c1850051092618f82489b0b160485d48198a5e42c2406c53b2155202e2b99010884f161421348078ae6410a39ec31f0e79115e2c68456900b130c7bd47fd8afe3dd230cc5170c311fee1658a6e8fe315fc82c42218bca088204cc58d01311fb6104900a88131774204448d842612323f0c20d1f89097612e8d848fab082c7ef47d384263f1a0e8c58503a108e61048238860b08341824303841a0c0a183c20d060d0c061068300847b082411e423b841208ea13bc20b04ed09ce105827284f3082c13c4275841609d2202c3f90809101e1fc8406843f081c10f4225840e089224ac5810929135626184d489a3130c26841d58b0a07520e6c5850399074e2c281d28dff160c37f449b8b02126a24cc5810931124e2c08492892f160424b4223840e088a10ec2070439002e402800a8e77201439d4721900a1c823c6c8050f1916c640585b08f27202c3c9475790161d5a3e8c80b0fe11ede3fe87b689e7201c2794549901a15223dac80d0f691e6e3cd87ec8f531e6c3d447338faa1cca391c7d50e451e3e3fd88188e271fec3c745b18fc216c22a4c7d30a9113ce3e884f280171c4c00550cb8bfe08fe104823ea19305e40e7c585039d431e29085918afe164226fc52b0af6137a7f7c58b1fdd427e29d909e9b5716346d550c583f641ba34dc03d0d351d8610587609fa708447e94da1842636827c4c2131f113d9e2c58f668467083c1194231841e08c220ac3fb0829106e1fd841a8d231324348413d899604f2116c20f045908be107822e8457083c115424b8422092a2cbc5870b2d091e1088246848b084412242438422090a273c4c509cd138626284e089cb1314272446587fe119220bc3fb082d10661fd8418894b1624252459d8b0e1672216c3fd08590a061098280894f162425344a38b12128a254c589095112ae2c484aa8e07162c38147078b161c1a6c9c0df1b250c5610a83149eb308547ac47a183021e820f2c58d03c907862c681e083c716340f147058b161c12384c58b0e1141ee1f0907aa0971b1482550c38a623d927b0c58d1ec1186625d8618a183185c37141e78b1a079a85fc3cb214142f62128510a17707342a28494a173116c2444fef8d923fba85bc57720cd42d62c484230a2142ce35f86e50dd21a7c7f350b1834e06ac0ac906ca06b163481a50af888e14423d1c6bf0dd11c5e38b87a28f5b10847b884410f5a1ed2856c181035142ae35f86e50dd21a847f350a98f8e10fa853c17d1ebd429622d85790905428e0f69026a14316140b981cea0b712cc84b47af841e416a3cec8070f5d1d263ce87488f0b20143c2509f8d861ba284ec0b91ba1166e2c381f10b35186630c8077080611126bec58d07ce35f284dc0d10051134e26184d2a13302e40e245958b0e165284bc421088541e62ba9078a12b14ec37250938dd2181c2885011829a4042848c6bf0dc9423e0a681c28e33002c3ea87189f9b0f8c7e6508d8bce173a7adc58507a23d6a811c58b2045422e261813f09a942262c283cd1eb541462119050902314e40468131025e028c06e804d0092113c28681a48e6f1e7439b47b990221ee238dc2130e3516662c381ed0b31421e370904b1fcd42162618519029a1a542b984d489bf131426f4da7898a369a841c4fd0a1e1b92840c6c10c4a1b8283fc5110dc218b42164fcd86123f3283ec17d0b1a07a40f081ab034e03d40ab906c82c7051c0e1415b82c6056c014507b8b1a06240db81e6a0f302e40e0507788b6159a6c7c14d0ae61a54808436b87aa161c6c7436986d2143c1b550758aa2154c1d750278b1a409a839c5870b3140de2a9854b206d41c60468f7ea0df161c2cd506d81160214014506b8986100c26845998a6a16623e7c8110f9e13ca834c6c50d92173a833c5870a621652409c8130f7f1ff43df505787be163437890570e093d7e2c683e51ebd41961848358a0c713242b350618d861b9282fc4ef0325417603a8192a0b717b411650558b1a415282cc51d097e164282bc5070a1e41561eb8f5ea013131480447538f3a1d4a3a0c8070e81414e36086bd0b9d20064028800a0a319c4251503b8b160f7c0f185650e091d2e81d874aa09f1bbc37685cea09b) (ReplayFast.packedGroup 6 0x87293ec5890b1a49f293fc5890b1a0b2c16b8cf1188e49f60568069021949ee29d86e8a4f30cbc1998f06a4ef097c1358ca4a4eb14dc29d8094a4e702b4140527180de01a4252526f813e49aa936c0371ead49ae31b82cf24d30bdc7e48276a4cb0174932526785ee3d8c06052658bfe0b4c7eac2f71faa08f2931c7a90e49498621084b30929497e29a81f9034d484634583149cff010409192109ccb399473f83331de5399618d831d1cc94976199831d1ded496e03081972485496633784290945103e2bd845b0cba103c2415257889217ac023841aa2db12c48b650f18bce43c2055c139015600a23c1c6850f05495602385eb08921062929c2ad00960372928c2af2435493e9278ed704b235fa927c24f04ca3622926c01300420352925c26304ae09b46ba5249814e400680080d6a48f491c79982851e01491e14382991dcd49169228f010536382a922c29f05323792921c04301294906369923f899e2b2291ec00f003e059a91dc00d0032059a91cc023002a037291bc19b011d48d602292338be608ba893c515224d48c60f581e2a45f17dc116522d809608aa1b5c36b0e99485e31c85f3242e08ca915c0a922113dce2c88f7303893c46775828b1e2148a66f582a31e214896912828b050a3bda913c01f02d94896794829d1db9488e05491f501a94886910837f06f2262a910c98d070a2bf290fd21f1df60cdc72e521f866a0ccc741521d85120a146ed4d8f8a32363a6f8cdf105363b7290dc5f304594866024816ca42f004c00a9068a27315d405e81c68393183c89c41bf837e14fc0e45215892e14f629e859081ff040407f8028a4270134908c0a301ad483e05380d6a41b013c02984e0a23f447c3a6520b8e9a02e42ba911ea4131a2c903c5ef0d5d48160db81fea40715442a983b0a403118c01451ff8ac6079a8fec52b1b4d47ee2958454a3f30a04322863f0cf947de1698ea6a3eb012402684e0a387012c8e14e4b879a392a8f9c0a3020d47c6338867ea02f1bc480b51ef8c3a47b63cd875ea05307bc81451eb89fa143422940fb885603ec25251e9853a3b828f3c5e90d0147961e583f2a3c745a420250e1836643828f0c5150ade1d347cc87450c461f5c0e084d308d616423f5c7230fd5436e17e85df21b61dea8efc04101ad061e22c84968307061c0c151dd8cce38aa82fd05f0b2e13ec27e903aa0bf154c2a883df20be476e1ef8704a3b315e483751d7836242828c9d19303a943f621090fc9c770b5c16c82d11c75474e8e9828505360a646f951d3a3a6376414f8edea3ab0a1414e82991e69474e14482871bb94746142829b1c01473e02791cd8bee08ca8e5c0511f4543f603a90fca393181c3028510a38f15ac26a51c58a2a146c28b89bca38717cc15d8232a38303f40f051bf97860f4453451bd8806134a8ddc695125d46e64ad870b12a946de0078280a35b02841668272a3570ad438d51a584fa173a8cec69513a53f267e4877882df05bc57a518b8c5a40c4371850b0d4e115457dd18f089905be0b789888d6f0f541e0830920e90dae3a281c482df2b9435b81f303f627cc572816f146e05cc0d8851b028e15cc48e836b21421d343a787450e8207040c980b900ea46721b5c3d315ad05be0b7836b15f505be8d591a515f105a60b7801102d128ce25e80b90ff9261e1bf8a328d6f27cc57291ad1312261c57b91b515c6462c57b81470ae61b0c8188ae70d6e24740f78a37237206c40b983cb039e46dc3a746b780ea1fc425f86b6a373051c2b98a37036205cc1f783b703861d1c8dbca710e8201e40c951b586f629c28d9c5370c5a11328d8c3d5234d46be1eb83eea35b26248d6902315f546b68d48af923570dfc57151a9a34a2b928d3c3c107dd469680c8afaa17f42fc1f751a386220c2435a51a1801e02428cfc53320c111c628b8470a02b073c80a84d4a33b2bac8618ae6a33702b4014519987aa0fba8cbc645050146561db83eea327442c24c51918a9e165235bc7d90d6e1f6a8c7c0471f45463657b8afb23171c2c57c518981e207328c3c6bf206146162b58590a30719c425151819f321f5c3f8517f8a1e079a8bec6030bd2173a8bdc3cd01ce074a8bcd04f0e0545de27e84fb07aa40aa8bac04b046545ce2f791718c72173a8b7c6f1075d448e0749123092d45b60748120a2d703a40e64af187ba413c3824987930e26142908af0930f146c28a8986a2d31ea43af51678be210628b2c403029a20128b1c5351ec9456e38187050cca0f2c8ad8498a2c306c47ad515f8362073a8aec42d0a21456e3e0875303a145663a18f990f72449689281cca2af16fc35751558bea10528a9c6890d5d45460bf8092a29f028c06a514d830206aa8a5c423094545260d881c2a28f1af43485145809a105a8a1c50f034d45062b18488a27f17d420d44938842124a89ec0fb005144ee20d85f1091144e6034824aa26f049425251358e961642899c6bf0e0544c61888690a25f17e47d1512d8a1e06aa895c17d0355449e89384d4a253134c893c6230fb21642892c4ef0929448e2a281cca24314c42ce511f8e8a07027c5c5791f1544762008472a03f100c2b8901f09a5446e0268418a1fb05cc07481930e8243f282fc50f03c5110e21080e9088643f280dd01b09a9110e3ce8442888b111422184cf20bd446638c877ea22f))) (q (q (ReplayFast.packedGroup 6 0x2b0c0a18c02958716242c685ff047a015c02e8bf7015a0432485c5890b1616347ca8c0305a62fdc0568ac290eb174428280cd05060c5c16380a710ea1d6c3ab87970ef2242c6098c43862e0ef2610c5890b1a2b0a609c5890b1a347c5ef814319760b4c61c8ac380be043243ac21f10ea177c68d4a8f8252321a485c28305e921d61038221043a087c7f6803b0bb2177c48545d18506141443a83170ba22a3c15a8ac305ea0c5c16a82db1826310c2ef8633043e1d7c38e864e982716242c6810924fa048c5ea4ac3856a0c5c2e882830b12163460982db1586042408782fc958700c410e875f0e3a2b0c6214c13862e0a0c2e882f4951f0c5c2828a8f10e9303e31b8276951f0a0c2e88a8f05e92fee2ec85fd23de087a547c5890b1a0b3c16a82db196a30cc03480a30219174610382830ef61ddc7d38fb90442087410f8003006200ec2e885a10bb2178c2ef890b056a2a3c1678276951f338462b8cf508fe13748e5490b951e34ea43ac50505060c5c609890b043a1d5c3bc88749217178c61085d9182a1794607803100762f144858bfa90eb16242c6887498270c5c2c4858d043e1d5c3bc887585ea0bf416d810f10e92fbe02e82e914552b0e2ef8fea81df162c2c680ef07d12b060918108957f018c0144a8f97de31a46a48d2d1217137492b4505819a30044858a8f0a092aa63b2823c953b3f5c11d4a8f878a323c14185890b1a0b0433a8cad0c6e0b3c54e8109185602845479268953b0b3c31b82830b12163408780c924d20bcc00280a10ef630ac3b2810d00d2322c515c601047914160668ca51216323c6008283062e16242c68a9d031e1414554810918560b345154aa98a1213dc06981f520e206ac0d3812302c230ac6509145059a327421b8a768a0b329464785050b0e163427b8c71040604a40928bd11942115461582cd087a29da515c6d914560e3254ecca50b1214142c3858d09ee31c40ff80d30252328422a8bd1087a2ab455484af154d28ae17a87130ef9242e0668c01014e0a0c2c4858d145609d4656890b19160b543008a9d18560424086810f00ae3f5254ec05d1fae08f2485c275195a162493e8c2b05b6242c53c4a2b856a28ac0a1867a951f045c65041438b12162c0a14a2b850616242c6814b185604240928c708297322c65282d3029649920a1c6450285242e2488ca084eb16242c586450c0619ca066c0cd055a09d42c485050b16161c2c684f712162b3c5608a2d04fa29f433380f1183a2fdc33981090c06049c60a8bc508aa304c21e8aac9217033415682af04fa16242aa858b0a96242c5638c13091212bc55f490b841e1c2c43d8ce515a121d60848bf6903f06c42b781c0819b033443a881f180e09d414185890b16161c2c6890b03fe043c09382c517ee0284166926905e6169c31b877b183a1d947cd8f951805242e13a80cd103e21d448581f5182616241628a290cc228ac25b84bd156928ae2c48587158212c455c4a298cc23212485c5890b0e16341008203011a304c5508a9d09662a6243ac81f019a09d41148227041e15642aa85870a1216342a584f7078e0ae41a0834f069a08041018c19027a41240468085024e106c0598c130912303c014846910e9207e13a85870a12163427b881f078e0d34481481f819a15642ab80e3178a142427b881f17f5240e0d48200903f06a40c8898081cb1f5c3a540cd856e09d406680e519ae207c48180ef8ab2155c077481f903e28a42c4850509ee05e41e8870b03a61d447cc87bf0fae3514547890b15862ad40948125187e12e45158aa89a8b034c4894a8f951e2424642856d08b216442748494951f141427b8129024a30fc25984af154e2aec515c62d08a9207e2c4858b158e24540698125103e2afa514c5890b1a28ac47980d3024a207c51449038b12240c54780d3024a2a3440fc4af187d039606680e5103d339628384f71997332c3744cd78b0e2b32665c6e50c4a411263cc58b15a51d2e28a918481cb161c56682b70ab2155c07283cb076103be18483b281cb16242ac85570a9613dc1d98309068e0d248248ac5152a2b2c25b81790a2a46143a581d2819b033413a80ef0252039440ec81d103f1634517481d8b1203a4562414b8b12163451180e914f103be06680a1059a0aec14185890b1603bc087926905e618c42d386350c6e1dec6a287651f36332c0a1c60f0ce503be06680a1059a0aec14180e5022a2fbc31a8fdd04ed0396166890081c70d1c1d940cd84ea16242c3858d18f203345ec80e318660454072820301a63394076caa1153a12bc54d40e583ea244a071c5890a0e14242c684f7024a028c0828069196a06a41a38cd706de0d8c54a40cd98f2063c11383170b121634094819b250e033407192851865038e2c4858d01de038c47980ed1215038e2c4858d01c6039451540ef850603bc0498063196a0b4c94482830b16161c48a890f05e61dec3c6870b071903be62b85890b1a13dc6d3928911e6207c48588e3103a243407880ef0286052c88c82f2a513045c6725287825239fc6198ce5022e3212942c05f020932162c48587121e242c257890898f316242c3858d03fe034c6728acd158a12bc55e427585062ff415682bb056e31e46428275190e4a141fb8a7484eb18d416782f50eee3ee413a5285859a0b246138c752507183c7e95281806e) (ReplayFast.packedGroup 6 0xe42044fdd8a2a15ac8944d4982fa352256ac52915a93f560f9905e9f370d4c8e74f7f8302497a720c4a9094e10ac9004da783f23e3a6a4c1eb20a91b2636486c5209e40fc3834d458ace127e057849e9a7f07a40be81ab206a41b269dc45924c134d626383fd0a761afc2884d2d8a5215dc8234d1f878e0fda68dc1970a21345e90f831b1cd53426925924e9a0347ac7bf4cf5874e159a670c57319c1230e72082cd1e5d22ee46184af097222ea461c8c3096622e2678c3ff07fa460a676c3fb07fa46ca674c52d09c1339629d84c707fa1b0c0c0851099c305340d8901499af394c1948e4e99a714ec84848af915a100c4574ccf9f0a0eba64bc0f708c61292642c6650c2e19e256ac57709c1246e26e841a900f146c4034917922e2b54073891a922f03c40748916990302b48cb4c69819a2fdc5388c25120632945fecbfd19b60a646474bfd850e3212481cc6905320a84654470f809a17c4387441d819a2b9420e8c251206325c14382a1191e32946544903819a2b9420e8c2505320a146348ca519b510760668ae5083a08bc025804f008a240c640829f17f9107628384f70bee1072663c00d001e0432449c893112a173a65fcb970cce2e2265ac0eb14c52b1e5638ad2994b029c8d54ca1842a084c1d94c9d8d22173a645c64b0b9d0976104825c990f0c241f44c85850a325a63cc01301b931a668d829d192d30660259232852317b4025822e851f0a3c603829118310a3e14782a719d9314e6008c8f052e32a2627d0032501310e304824498731a141834c25984a302c14c8c00984b0a6c14f8c96983b17b45f94c0383360802481c5870a12163427b890297e701141174bdf97be1d725f5c46d13dd2f7e391807a97b30a249374bd597be098464b4bd197a22fac1308ca497a3098c6434bc9806a3fc2514c26904be2f42510c8d70e16233a40ec60904951a0e129825f191510763728c8482671824031824a81df18d413b40cd878a2f5407780cd0266207416c82d1059610746678cb504d609d4663441d85b231d493f4133819a2f5420e813317911076077858d0b160fa4066841d17aa307451083f705de141c27b8c390dca313c34181f50daa0dec4ec4a2187ee0334177820f0ab2155c1a9834914520ecc13e8bd919ca313c34181f514420dec4b14bd9905e21640fa8a2097ab307410785590aae2f541a483b304fa31a444a8ce481df4664077413385b60b3409981430c1e091c134806317b104ce099826917e52f5628384f70dca31a2510c5870b1a06f46218bd503fd287650f8a210e1628725eac25304d2300c0948bd49453094c62946838b16161c120d1b912b104ce1358d3e81df32741af8c1d0452089c10780cd05060c5c20e8c2501de0e8413d827d02860ef43ca8785026609045148683060631e46844133848e1704304802902660c041358d00993b141c284837106de0e840774c8784da2f42642c58b0b0e320e5cc8b930e162e5263cc5890b162c4c5cc8667171531d6307824498d3162c2c38c5d96522c9462bc70b164d313e2c5858718932db45b5870b16dd2fce1dd8bf2988f1e5c1de4c4384a631d2620c069048530fe18686909873094c6694c33824e0fda5e4cc3304d63104304824700c609a45e44c338b1216340848fd30c1230cc093826b190530ce134826b17d530be58780e9124130ae3198650903b094c134826b103a32fa612c5590aae4102610cc97049a32ea60ecbf7019930563048a2897ef097c93b825304d2322c1dd8bd0978b018c123481d848a090c304806317d51e360318242883b10741298cba883b09a41358bdf1a2e0eee031814b8c12091a066c0cd078a052c20e83bb0b12163453f8ac501e228ba20ecaa5078a0fdc06683c50296107448981270f1a20743cb877d019a0f140a5841d05060bf23c6c0cd078a052c20e828317be0bf43bd8bc50f1a0c5c28384f70da21b941c68353032231725e2c58718f22b1e568870b159920761418c42883b16242c6810f103a04241ddcc3907760d4c5618c248777141c27b8c490dca2f120a5cbf7078a033405a82830b12163415f814b021202b40868c21021e0e8417e8057021e0c5c3bd87791f4e1c843c99281192e2f441dd802d00f601f40de818f189e48ec1ab8ca109ba10e464e414b878a033405a82bf05060c5c60a8ac7183a09d40a1841d02953076656841da502044c20e4ac7850630545638a7f0b12199c5624ac78b12162c2c68a31158e03c45404c1598564a043ab877905fa047461f4c1382260bf254bcc1314620f3454b4c1387a60f3c5124bf7951e2a925e2c6d515a12b0e0de89ea95830d8c4f04a8f878a0fba514c247003a173a485c05b145521d603185058c1e091a16fc365047503361e28505019a0c5c1418031043a1d6c3cb85890b1a0b7c087811502120ef461c45d180b608fa16fc283019a0c5c2828031083a0872066c5d10a0a033418b85890b1a21d416082bf05be28a4051890b021a2f6403482c917a928a62c4858b14523e545478c33059230ba547c2cd05a632d2514ccf1059a311a16fc28305be2fcc547890b188e34d408b8a28921716242c68ac085bf16242c68675121633a45f582df1582310216fc6750b12162c16f8f95198d242e2ec8ff3043d21d62e8850505060c5c43a82b5183a2f1433a8c150bb2087c3aa872f1216)) (q (ReplayFast.packedGroup 6 0x1149a7c5ed04614d3626584c502d94d2e3858b50a5370d4c94d533380b200b4088807c9e4f42140a687cd0e9206fa16cc2d105b23c9a98fd333263d45fe6a2917ea69307c489042df84a60b7a9a3d3471df60cb47a0534786320c6c783534587b60fc29a1c63f0c760ec29a0c4a3094e10ac081533f802e091a99ec6b519d21aba99dc035037a02fa99cc26324d94cde04e80c0a66b0174169823ca6670a7414c829b1c194c7e99982a1263d4cce6f3829f1e05204e309915c8b2f05142134547827205922a0c4c509921ad2278c0fd0b2e07c42a78553094a14340f0449b8a8207520e9c1d303a213bc27885450a8e126c40986fea66312dc87184e90a7f1f5c29f532f8de21c0a996c011001a0c542df824aa60b0d9c0e45291855e4982918c14d077236f283ed07d036634fa324c649050148561b485bf0d8e4a42891c147084d21560b8850d24611efe0c086c310a914fe0e981d109d614fa3a8c7b91f32448a274c751242a1efc27484989ef71a942968f7a8b2f07c42cb449f8ac6127a8e3c515238d488e28a9304a2631b1c89851278a2e449a3e3c1230f8d41fe840907e888b14942224249807209228c5c4c52445459629b918a95e3145c8b246cb8d962bc280dc51b20351eb625687ac8a7b147425f80e90a794cae1a493298d161ad2860c4f921812c7607480e71639039625b90e301c94b5e07492d7092d4c9e37891328a7b108429e53258c521b9a871c4b721c54c8e1bb8b5e9b0b12dc074851d0fe210843eb853d0f723612990c2c525160afa98fc2a31bb92436486807515554c760278232a6370e3c1b853198bde1ad26d8c1191b614c5e26584c906294c5629684e2966718b42284afd96660f4c57e5313803a008c1fe810309494c4631486e2a1c71ee47cc80e903a6074427790e296572cac4cb837913494c36315930ca4bf012c92f530f8f020bda986c6270b9d4c2e64b8028a61312cc57753078cc212228f7c21523dd4c162b584d0a0ef162483b441188221382831c58908b649643e1865d0cae418a981c0f112a14c0638589daa24703a489184ef09314bfe22d914a8a7b1d447cc87bf0fae14f424a52fd8b124964831c5cf1f0a418a29fc53f0b211c2636583dd0e11449622c80e922494bee03a8120a42b1d447cc87bf0fae485297cc4290a214bde1e681b121914bd61db8ff2a097412c81f512d89f644b2979c14709a94bc605480dca5df4124273852b1f7d1b263648704a5db116c07d4fa38be23e8a975c13b25d3013c0b6491b80a2246a973c4f9094946ae027822a82af055c8d552e5842a08441b952e385322fea970c25512151f7610a821307551ec63d887dca5bf198416352dd8b12116c20792591f0a159c07d8d5ea5b717c42f79046a5b301240b352d78f821d4c0e6511d88b244725bdc67116f54b562088484a5a7102c24252d180be00a2967c17302f226b2966c0b908062012965ca1b141e100c50952c992a6251c201894aa35706e48d5513ba2761212963c575017a0712962cb1f01d2249a7d8c0c11f621942961c5d904494b060348102a57f47d406b4f919f2219c42a785510946142c3814493895a124a95ecd5f0acd4abe20092aea2b303a422c915903894ae695c8b4ca17b1b3485e525f855a497a95dc5f108294ae634a8bba88cb19242324f7189623dc295bcf4708de382295ac07125614ace2808702a01314a480452b18a62108c2274ff787fa3fda595c38506fe2caa957c13f15a9416629491f520b12bee211853115f6473a956c5f10bce11327c8c6711f221652955c6cb0e05321e1d98c8707614aa638c8766a54f16ec2e686aea54b012c8f851578b66455a951c00d01b14a86051929f80be040a46ec97d00ee2372897c053225d4a761c2837f16614a6e0278230a533013c93052978146040a94acfbf1a591b3e34686cea527090c122806d0c254166294900920b22b52948c24700da0db2947c20f04260afa946c4fb09fa0dba4d5c9ab070e0dfc548528b8be608c24d5c97d06fa26aa944c4fb09fa0db2943c5b50b8a1aba942c05f011d435e1ee90d6a4ff16d42e286aca4fb4974733927986363a0293bc6cb0e1149be27b8566a4cb17bc2f884e6830f199c0758186a4c317cc119525f814e036289ec0f7227947c62fb8230a1f73e6480a42218ce20882808c6172021088611091f10ac2118431590faa4a70f647b3524fa33a268a925c3dd07dd48ee1ec83f0a46f0f641f75231839a038425551cb8be2472a900c5f70d5d47be1078354a3d700340078102a39f14c481051bd88b203a40e6910b092946e659f8695172146ce36b8f3e819f0ff42638510819303240678028a3570c2c8c24f119e220a741428f3ea30b05ec09e517b89ea140c0d3514389f6450a431cdc1053a36da42ac21504220dba429c455089e17ac7d147c780be0104049443f90a6215401440838f8e10fa040c0810002020a430c86110c600a28a4c86b10da00a2894c6cb0d8a0c522cbc59709f213f4252856303c1449e2b891bc982b084460a4bfb84c62fea88cc25724c942662ba9098893f153c24f501f8a2e407a854c5172151417e02192368f070c7c3c150518ad6449a820c33724f140560bc917a9fe715bc8a44d358b1634d248dc5f512353fc60be92309fdb029c9294feb8a664242110c58b20a1081e10382208813) (ReplayFast.packedGroup 6 0x220c85993c513e62bdc57c8ae50a3e07d448e92530ce22b5c57784b727754f160e58af713e615bc4c48201246e2b5c1db83c1079a165c56d53bb8ade06c489a9088a4ef19a432546cb87ba49dc33686caa77313849dbc6a902c94d0600e8027031a033a275c52d0dd107360e687d709d61642932c6bf24ca49ea3d6c4030f5907de0fb90e6a3274484833857702dd407e03c8147203d45662f486ad200b16fc3174eb98ae6448a759c1b123253ac62ba91588adb15b42c847eb80b210ec03e87eb0c413abe1c983951ffd3aa69a08108852f0a2c14b4e93809a4012728c6d90c4135c62f5911a9a0314bc8234979a28649ea14bd3b71d5e17744bc842f053a3a4c3268283052e3ae47588ea9045608b402780450bda39446b88d011d660cdc137819112e50a5e14182970bee3aa4117804b05293fd601e8ff49d533aa41a6803d1ca14ede14e8e9324670a0c7d445d1826a1742758c2a11d553aa61a6834f1ca23ae47fa834f1d72133c1a0873d1d5125e67588d71053a3a4c326828327724edc150804b1d564d7c7d4822b1d663abc1a6843b04da39440d1819112f13ac614e8e930506307475985d305423aac1418045239a3ae460e8eb31f5208ac757831706820d347548e510d0a00f436b8699086e3ac2765c01701a9371e05480d4987304d461c4297850617dc8ba93b9276d0a5614b8dcb1b8e0a546e94ec1899e00e439e84089baf1b8436186bd062937562e286b49b6b4a1c33148ed91da02dc05d8a10852f0a5c75a82931d810a5e15482971d55353e36a86d91d9525369df93c7246601144a682891ae204644778949817a252a476c949017a23b24a6d3bf278e4f14141894d1bae262e1a7922e929b4efc9e393c5246601146a780531b9e0a0c9dd85f30b4a36d434984cf129a262c4a9811f1ba1262e34980451a9e17cc2d28db51b8e014c272852f0cc618e46ea82cf066e06444c553c7a78e371c1428dc4a78f0a6c1448e92a78b4f1414f82891d554f166e582871b8d48ce1419233277525366eb83411b9217cc14185a51b6a373c01e84cf0bc21cf434d8ff50cc6375c6e78db5099e18e431e93c515aa139427c84a31ba212ec25684b912994f164a984bb1ba14f0e14185f30cc54f062e28662a77f0a0c06d53bd8fd21dba9ddc2832772036c9db51cd869e47329dcc2a305123ad29dbcdd30516371a9dacfa909c94e460b09008a29714c48c8914aa2d307e49c844078bca101c8b48206a7534ea489353b3898a14b428883710dd2181c7e953b180ea12d409053af830614429d6c421096a1262843c6bf210d4eae0a384d2a7531f143dc8492a5e71afc887516d8ae64bca39ac0b9224a1cd48b653158d524c529d3c04101224e9600b80d6a74715e424241c18ae6051c0e053a18a664e7e0f9859c8dff199c37f4f718aea02e47b8539d8d7e444a9cdc53b20f94e660fb87a4a72f039c9cac3d303a145660d880b9096245629c9d1250e854e461e0923aa71f17ac370538d82f640f285fc1b1217d4e2e29b8454a53717dc94d4369842a08441b45365836e1bc41f283b09f6b180431b82e126c908f67da823ca71312e43a553878d8614ec84f86e50bd24ca2347d3171eb21a3c2b343ed87aa0fb2088c1110325029605280d6a70b0c6c7a1401b803600840835383a7062912057c0af020d4e0e534869514c94e060bf8fc4a37725648dd8952a37346e45ca537f8ce244ca816c3e120594df63618f829e074754781828b1dbd4dee28d81730b2e4de61988ce0a6ef3e748475375863e0cd47765193884212d40749192a11f15cc84750cd83d2429a815c1ed0f49333e361836c87e30f548158181219a1b0c1849177078241841f886e90d4e48143048cce8f7b3f643d0804302d91d4e36183d503020db429d9061213e17a48d141e58b66182435a86e681570f7c0f5817d1fe202ac0f2458582da06a224dc5850f7a1f042798753093543be87785cea6e70b141a682c2a0571b0c815537180de091a932cfe70dda44ca8fbc5330d7e1b82645c65d0b9d2fbe2f386e290070bd43bd876517dd1fb640187ec8a574994273904908fe14ac88d49bb8c123f4a4a2c4c70992156c2ae8c8a91bb2374486c90d00f201cc4a248dd91ba26ea20dc5eb08353d067dc87d48f4b14d42ce4699899e3fd43d28698864f0c9c1958e9e9d0718d413c433d8cc2121a19dc4490a710ce619c91f71c550ce616d82d51c490ca600b800f01250c961578c1c86470934752432186460ce4194833b06423a0a191c32506463c1c1958eec86470c8c19e8efa864b397472f83251cd50ca619c8e7906523a2219cc33f06720c9c7a05301a60227629b7c017001e023a9b6cefd049a3c6a9b5c5e3067e00ec11153698bb2088a2e8c3630ba14d9e12782228ed31da43ba9365847a001413b5213a42639fc2274ff78aca079a29cc5eb0c5d022629c8ff70052022422753638ada12f4863536180be47ca8a8c1f920e544963dc8f99036244920d3c1a722a2068a9afc2b70521053e09a814e81b3008c00a80d8a6bb0d2c7ac535b8bd21b7435753598032007c083535783ea0fd29aac1f526a54a4e2ba8bac97a34a4c122860917a14d4e1e183f6a4c70f940db910f1ece143c64081e68ba31cbc0aa85d10b520c1281dc5d7087602049318404815740ec27d81ab034e017c02180aaa6a3)))) (q (q (q (ReplayFast.packedGroup 6 0x45ac6c281b110a12126433884910d201d40a38d609d8b0f2c8af4e4d81e24e5243ec57b19d10b6616c83fb0b8e17047628673067a02ac726889705d621f2762c3fb002a17042dc801d2046092c19e901b045e3b5443d4e4d8046007408688c90b8e172c2e085b910da224c07886672036393216cc8c90b8e170400e930b204e092c9ce8673116a0f5c45385cb0b72171c2e08ec9231e225c16c8ec49d93224c1e786671d914c2e0f788b4a6130f041f9518982e606c48c4475187ae469a0e6c56f036212dc07484e90ea2073296bc1fb1f1d4a8e0fd91d882c715bc0b148439056210c00a801d012222f403a8d58a43f0fec1ff857b090939560a38e54a4173cc414c8ee4a3e703ac42f507183d205f48384839a32620e219ec0d30679478656a8f9b1a593fde1fd801507fe008c2bc8f65218614a489d84830cc203521f3c3e71afa06247fb51a9908a464e03a88bea31f12cc8c6cced118144d61ef93c49a2f345c18f921ea22b1f5c2b64ee18c5a024a57acaf51dc20a246ef51078a0e1b92871d34706624dd286fd13522bd41ce00a8027004600748a4505d919e15bc42c491981d2246282dc1fb21cd20a645681fb1051406e46484b319da22fa808c3fb002a009c296857b2772411a2b6c4af0ad93dfe2998f649e1f0fec00a802715aa4edc6964e1d8d86033a70bd02322264d0224ac6a909290f760fc8015004e3dfc1ee816c892b14bc24a4d17a43e0c7468b40cf8b0e14cc0674df5836247848b04dad8d8616340c480ce98af06c4905915e95f3147482d4af585360a146fa4af38c7e49ca577c3c701552bb636a86d91e1e0a6c70e46eb8cbe1baa575c04f069a08aa56bc5f7265528de1f783f7024e27ce0ee929e9313028c95191f2930f1edc2394985828e20123f1cc571651082610486010fc52476330867c8e6b35ec12a8ed08df31b1c188836c892b0584272444382c24c521f6c4b10e690f761e083ec81572b941ee898701550f7605583dd0886063c4c2444387ba02ac70b898887bb406c22186f9015627cc57283dd15de15e47c78495123a13c41fa83f707960edc51b8eb915e9125608780db09291be657580aa892b12ec84e4443a0de02aa220c0750a4605cc36c844287bb108437c852307ba02ac57c901b15e612d403a84410f563e643dc911515ca36b48ec8ad701d6126424a866708b22bb26d6cdad01552bce80d80ab15ca27cc48e81fb1f1e2bcc57a84ad0aea11642108147275242a423886652021406e4c480ab0db62b9257cc0ab21a62be26d6c1f3146d2be657c8dad08062bd26d6c0ab1b5a385e0fc8ae49b5b02ac8398aeb8af22baa57ccaf5080605bc579c0ab23b22baa573c5730a4a437c9d54ae39ab22b868798e1693e307c487346f993e22be22a4c1b1101513b62ba81b10b06116425891bd22d64b5c276874d0df2152256fc1b1272641e256ec53320ce18b481885770dc6142c57149f195ca02ac4f881f921cd27c605590d302de439a4f6c52520b90f761ee8ae4930f261c8c98ae6930f1b6c05543dd87ba494a4c2d0d302dd25962bc9150923302e46d643dd81560f7436dc1f90f490f760558fd513e21bdc8d486db099a05bc1fa83f707960f741db89ed12c91b6e05586db21a6261236dc0ab0dee46a436d90d315e51b6e05591931faa19c437b91a90db21b6c1bf891921ae15444c3491992ca2b7456f891902e601d425a844293e302ac7ea86f7235207ec7c783f507ee0f2c1ee83b70b3a14d44b289ed15e626141bf8ae093db262475c89f106fe27b24c3c0ab21a605bc8374965946a261c4b24fcf8ae6058a57bc1dd02112b8e226938b0bea463a56dc50b0d7a441a409cfcf1025020e28b8403095a108404148818362201a0e7c1b11fe63e740e7481f836202e48b0874d0e8a207c19790988f431af484a41ad835a0ed2231c463094d02ae0558af68ad71a2c9ae453f83022f140d540ab81562b942b5918d26161e8229ec0e90a7a438c29f47a18a76220c5738a7127a224740fa888107ee4c243d0898b1da9220e36086250dd11e860fa8245178a1e82440ca7115ce07d498483f507ee220444184b315de406c1a88adb06ea0f54571530987ee2204441853b212a1b8c83090810a161af48a1912d0c52173c2d28133220a4c2476ac25f04a63b529e8ca7105de2b5a9a2cc1d02a54c2e4408883015646348dad0310c5a1b0435e901d0dc542ce36086bd203b1a048b9867ea03707d481e81a30a1a05ec0bf808b261515ae0558af7131246349e8856b15b5245e1eb93c48ad715ac8da8ae28ad72b9436190331f062b9c57a856b203a42cc51b8917203542ce03c8a70a03b1b0c7c1816f15ca0f6c0c49345203a42ca80dc17320361a4c8bb90608e7f1cfc0c953d193120e0453853cf87aa0fd2859cae50d860f6c7b490b2a79b0f041fb53cb87b60fba9e2c1ef07e9448e0518f548a3f07d41fb40ab95ee147c0558ae4922f051c4f940ab899a02ac0b7891720ae28da48bd123123a408c48b8ae2a2471334055816f131215ac9e283f707960f7c1db8a37224627ca055d02315c6220444180ab146e245c48e93c987b24d5a48bc10f24a619943388ad7122e2bbc1e69330a78b0fd49ab816ea16705bc1fa451fa0462b94440888315c6147c51b80ab236a262228fc51f15ca0f641fa451f95ea2b8c9e2852f1102) (ReplayFast.packedGroup 6 0x23061d48cf4917f046c03e48bd8d8e3fe245dc13b02cd22e60db916e915f4b140739302915b10548aa938e915715cc9bd48a9806640ea103c03f040d228e05689f2810715c404148298a4a20a2377c6ef24ed101e01f84069143146c9d5489d85364ce2074c0e92661028614580a091370cac61c489982464a8244bc51b22d922462f08ff4911f1a1c9ad488d8ade4a4a437c3ff10dd127e2ad849e91170aec60c446581621192324c0b10c9122262bd8f7a910b33c4067487f85da2b9243bcfd30b7a49ca439c0cf20fd11c62b8847090e3034c96f486fa626033a434c57b25a5219e2bb905890c30d34027816490bf3e7484c485d8d82182493d44eb89d61ad242bc56f21bd21463799130909b4c7c425c2c7015521260c8807e840f17948f18206907b0134387847f23f6459a077c5df1ead028616680a101dd20e614e82a31b8910462bd84109063094c13582691b1120ae129825f04d63b5a411c63f1b5116062da8dd489e736dc73382a301550f766e1831f1b750b66748831b1d4505c60b88ea7059e3a820b8c2d505923ada082c53b03d644aa067c8b5019e041451083d92046170416c81cb1192008c00e817111460434125889101e20f3471c823710ed05c606781051442494c33283d9204605c442c82d9039623242e385cb004617042dc801d039a229c449882f021a03c41e681f51c4d05c608280cf07ba05c442243dda04628820b8c37f114d04162e585b9019e1b4408290d30d59041608283fb1a5a23341fd8d2d10b2232406782d902e20f742c084c30a3222fc21088a70d7205e43e784f30f8a1d3c8429161113e45a446b4171917e208c0b888c490470fec6968467002a009c0b383fb119a100c411884503f63952414c4b521f9209e6de82991b6d206e29a81fc85b3206c16c88ce904721144178859119a231445f91a9096210842018ae6903721b4411881b09fa1672412c50f2225208e436881b20aa22d240dc1f311690b6616c886c8adb411c1a984e089d30d1c1a484e6864301c409042d9916a033c38588d707ae06dc011801d20ae444c0f7850f020e079a0b8c579218a3fda082c53107f600541fe801d2242113c0fd81f9011d033e16c907311a613a429985871192041419088b70d7e4bcc99780cf1c2e0f2c3328ced02e207dc42788ab1d662092190c10509d2234c464901910b606c41908f7f19da231c41488c1084246f482d8830864305c40bc8e1d1151041627488d3105622d408285770b9616e48cf86b70d690416469882b116a15b44338849002a007427481f9012215dc0138167004615e406b82d9020a232441486f70a66161c2e385c12682208c339824b0cfe1b7419090d91042209c40d80e91b61209e8c98079104d208641c8820864300542e580270b720c5411883211daa21c2411c015004e059c2e385cb0b720f0c1e0866304661ad418a86811a2e185c41e884d1136226444e901f10e115b6274882b002a008c2bc884901ae007416c810511a61bdc46488510cce15b441189191095214646488511c5603a4078882290a3171c2e08672909313a44698843a0b622d241dc1fb224120a629983fb002a0ff400e90e703f607e4414808f089d20a641d8829096a22e241dc4b1095a209a415c8d321d613a22b6cf7f111d07460d881d085b315b446982d907f60054011801d1efe33b406b93a1104a22b4455884f017220ac0f688411e1e024403a88af1aad20ae41288ad01720fec7c788af1b9d0b6616c88b107ae10fc16c885707ae35242b6882b002a008c43f80d5016e20ec881850f05b220ac46988c9206222f425a8842907715b4011801d020d15b646989f109d3233c16cc4e905b214f648b88b485b341cc46488d305b213a467688bb116a406467688490a3a21442b687d70fb23e643dc87451a7603c429e8897109620ec8b0935707aa222229ec173109614f48af88850796469a428c8c703a6223a424c8c103a6223229ec14525ea42fa249c51d09261ee488a44e991a6232441784e90a7a1994464886f20e514f625b85c70b9617042dc886d264e235c0e9889289d322d46a4884507ae13a445391a706ee227a274c023003a214221fc3c307dd074e078866707a613a40e942d991a60b6441788c911a60b642c7843f1092217442f886120ba21a425b85c1003a33b4460853d1b0a0f2c0b8817911521b0c123837090d321844648ced10d221be0e6885890d312dc37e853d117d2186424907290bf4064101485d803a0b640118849020a232400a80270b8221a46138ce504963894439850f10be21bc430823710b921be464885f10d2007416c8023020a17041258e250b8e21bc445867323ba22a2445d019114121be25b901509d21994997886e90bf217c44489ed112e406444549ed896e0f4429e8ced111921ce464884910d2007416c8023020a17042e38d350ce621cc715486f896e199c173886f0a7a4632439c8d70cce2252434c0e923e521266a488b4887f2114469886705b200744248023087e2146083907a887f23248088849114e148425b858f20ba16443ed87410fae160400a8027004600740ba8869087e21442618421273a1f3c35d885a90d321a40a388cc90d305d41bd89ed10e5219e67688d290930b642c788c920ba40446768521096e16443eb8f99002a009c0b3858f03fe0074048884902e6)) (q (ReplayFast.packedGroup 6 0xafc21d870f19bd00ee63b825f047200ac65984c500a204cc0318343008204a462a803b040e0a0c14e80db19d6119c3878cdf0bca088c3ae87a704761012103c34318aa00ec12f8239098a08743af879b07120e2c673925714e2337c15e820719d611a4671438b84be39421c4c02b1966018c0208129047710bc049413380a2097c11c8bd7047604cc6738251058710f46714251806208e412f821d0eba1c8c0158cb317f605046779283186108ee01884c505060a74675870f19be338c2f2843904461d743d38723080a05042338c31024a036a099cbd70062097c11c802b1966084426384cb043a1d743918133028230c403480a30052012462a81910711050602c811500f904ce5eb84c5085e050462a8049083604ca0a0cbd7006208e412f821d0eba1c8c0c8859f026708ec66f405184be00ac65980510c12301414d8211042e13242638a710dd60b0a028cc05006e08e412f829b043a1d6c3898ce7071a339c12f8133098a132c27f850109ea063c0a08bd7032231541a8816719e61b9c02886d719be114c21d8aae828330140158cb30422157c2ad84c7098a132c03181410716337c02380290166049c12889528717301412f829b080e0c0621b8ce282830d0c62a85d9006e08e412f829b043a1d7c3cd875d1f5e1d540aa8133005632cc0a381411fd230c4093838b008e337c2678cf3068a33542d48cef0bfa186c1bf83008b53140428181c906da07748f5438b806e08e412f829b043a1d747d7802b1966018c10884c7099600a404d80bf04a30474671413384a23154099825f04721314541814713bd04ce2d48bd704a2315401d8239005632cc26484c504be178c92b81331506337c1af85e5099e088c679875b0bd21c4c1c586b28bc7094412f8c55007608e467393690eb61c4c673838d8db20e322d4c25118aa08e428184f500e209940c881a912e5167e262804d083610bc1c4cce3023e0202182c2c30155094611c84c502d2063c265816d00862f5c132805119be17941528c05006e088c3ae8723023208ec0404239862e0ccc19a831b18aa33cc66a823919ce099c1528c0509963e947158cdf04a22f5a152c0492699094669a8ceb0472339c21d82a7119108e62f485408057167c015832d063633641c78cd48057093c262802b0eba1c8c11c85e50bbe178c2ec8cdf19d633cc673870f24ae30145eb803700b6046403e807b085e064448d8c548473093c015875d0e46187466f803f04a2301411c836319aa08541828e2717ae016c1524305849e00ac618859f04720d8c66a838f19b21d5c3bc829905a60bd211cc251180a00ac30e8cdf007e1d74391875502aa1cbc2cf824f04722f5c02d8bd719be0a961528bd719be13fc27a8ce3089e10e408f8906854b043c03e823b8872338a11cc2a5047608e42d4800700ba0c146188cd5042a389a152c2d3186222640ee8c7684a300ac3ad8713049e0a94679825106be1b541c4425198ee09442cf802b0eaa055442483b7042e0a9426584c91c2e335418a835d0086131470e42a58b3e00ac3aa815504a21d6c42482a51c2e33543cb8e2b077e3152715c4c50996010c1a5816c9c2f0edc2af855d05fe0eca66ec167117f066c63b484999b2212463b438b8da20e2a424c34318aa0e3c66a83630fc11d8e34d846b19c50d0e26284cb00863872128c02b0c3a337c01f875d0e461d6c7e0824f098a2f5c02d811904a201ec62a818f0ec605a41a8834319e6335434286968ec702d410b8cd9054a0afc538461d8ec6301401b824f19c61874023805117ae315402d811b04a118766718c050ebe1e6c3ae87230ab613142a6884919ce17fc30e842f2276105a424c4c524ae106c5eb842f00b622fa3b1c75f0f361d74391824f098a01343b18ce724ae106c5eb842f0062016c03f8849031e385c62a4763898a01342ff861d0c3610bc36b913f19e500ae015824f098a38e22cfc24f046a1314280850306e238ac2cf87630eae337471cc5e50bbe337c675870f180a0a6c9404cdd8b3e1d8c3ab85010a0608d41b88e2b00574d9c015803100762f5c62a876b9c4a31da2cfc5010a0608d41b88e2b19ba0d9412784c50ed605543aa8e39219608fc673859f26ce00fc0188cdf24ae2f5a71cc24f098a000402d936726d22f5c2f28ce724ae337a715c31706364c5c66a476b99ba0d94127876b05a208ea3b5ce2b19b233741b2824f0b521dac66a8305000e39523b5c5ff19ce33743b58cef06ca1404281823506e2093c26484cb042a0c541a1834518aa33cc33a936b19d61d743d38e391cab0b4411c4e39898a017402d8c3117ae495c7138cdf180a11bc34d4e2b8abe15741db83b09c4f010426384cb01464b42712c4c5099638760cd81669c2f131426592d897c3317c0c88be097bf316c0c88bdc898313d4937425184a200c4199819117be4d9a1d6c405075a13026ecc46b121137561438e0c9b9f373c14d82a305123ba26e7cdcf1bce0a146fe4dcf85160a746ec4d8985360a8c6534d859f7e4a6c8234d61866a4e1269dc46f1a4d34d62f7854099eb11b46954cf192160e3c68b4c398a2e41aa613c50b0e02128a60cc54f094512762c484ff093a159a4f9c0ad0205242e48590411cbe0cd474449ed96f2100c5c849198032007c081490ba0820cb41988e6a919311bc10348c78c6e0b844858fcb04ed) (ReplayFast.packedGroup 6 0x8246614277841e01446994251841e0c040288c1d050601142f0802b04a209da2cfc2cf181d09de01c809f18d60b3c31b82770ede1dcc7d58faf080a03042178389821e044c049805f18450946161825086030b0c60e80b505890b0e60e8401016a156c262854d069a0d0415c83c709160eec1618d0318b232dc23784cf04a62ada161c5010a060eec1b780b50a9a10042ad848b0586133c633846f18a2094c1b18a8c858702d42a684010ab6122c2628b7d098a1404281846f07760dbc664825304730d8c548421f898a2df2015c4c50056323410f8239058630749a89257056e0ae41a7834d0682337c6028ceb19e6315466a85e11d810b0e0158c8d043e0e2467982c319be0c04602803919ce175c2e8859f069a0d0462a8cd5099e1cf43b145d18056323410f838919e6339c36b826b09ea14043738301180a0b0c66f855b0a9a17cc675848b08de2aea2cfc02b191a08e4118c04504610e2626484c50a0213d42fb834f0dd21aca180c3010056323411c8045043e0adc8e68cf30586337c67384c50a0213d41528c550dce133c19b86d716910c060158c8d0472011410f82b7239a33cc67382c319be175c18b834d0682315466a86d7007a1a141808698858700ac6468239008a087c2fc82c3056e08ba161c4c50056323411c85f9225e011410f855b0a9a122415c822e847711bc454423997ae087c0158c8d0a0613d42cf8c550352064411d8ce70ba20e24602804b056e08e416191cd13320cdc6794389847600ac64684f5098a13fc1c48bd70232174411d8ce70056323410f859f18aa064427a8503035209a427f8cdf08a622a421d846f133233ac19b8d3519e5174611d8ce717ae00ac646821f0b3e31540c884f50a0606a426284ff0a020d3c67986e70dae27442678cdf071311547de423b97ae00ac646821f0b3e31540c884f50a0606a4134820f0ab6132426384c50a9a17b411d8c05071218244be85cf0ba20d3c67984cf19be44bc7d4865b09111746602821f005632342ad854d0f5e3f9415c8cdf091633ac237897a8b3f1314265804f069a05b21c4ccb300b600b408c8269043e064403d871f0712167c66a831d0ba1167e26484cb0a02140c98d8314871309a410f802b191a0c5c1a085d119a908ee0158c8d26be087e0158c8d0476087c128c3470685087e1c4825119b2167c67582a115ca00ac646820f098e132c552825304d232cc5eb80631c4e0324618821f128116a6233912e8b3f0944015888b19190e2662a802b191a08ec1a1834919e60e242cf8cdf099e094410784c50a0613d44e981a922f607ac0fa8e2714ca254c61880e71645167e0158c8d04760d246798251062e3364262912f0e1e119c67582a10bb6195462387f4871333cc128802b191a083c262850109ea06445eb8c771c4e04a4618838919be495c67386e719c61b5c08b8958871333cc0158c8d041e09440c88bd71c4e30c463b8129098a133c10f8952868715742af83b284a300ac646825119b2301414f820f0992131c1a182c50b3e16a412983888b530944262859f24ae337c602823b19b200ac64685010a06178c62a81bd13ce133c67983490b5233522f1c02b191a0944022876a8b530eec659836f1581167e0158c8d04a2011426284cb19ba339c1358c0519b2140427a8c55037a1ba436c89e8868700ac6468c1d14e209ac6734251980a2f5c08c825119b20a7c11d802b191a1314265850109ea0e2c162822704d2167c1a98cf30686339c37386d718ee24440fa8166868709a41a1459f97ae09a466c8c050a0613d462a81a9037a06444ae4343805632341078675068633bc659809105aa1cb21a1c4c9098e0d0a1c5c26914e1094666c8c05053e08ec0158c8d04a2089c5724251898a132c12881670715101e129836315110e3609392848717094466c8c0500563234107855f0ab6131c2658c55037a257c0c889e317ae31dc1298cb300c600a404781270165094666c8c0504a231540de829f0056323410784c9098e2b9416289e304d6094c673838999660d0e30486ea84a322fc5eb8269154908ee0158c8d098a132c9748cd9099613242ae855f07660c541af83b107aa0d9c659823b180a315419781bd13f908ee129802b191a083c8e18ceb054208ec9a88e2719ce30c42ff82d3153908ee0158c8d009613142658bd7047605ac62a8191065e265a11dc4c50996140c27a8584847313fc27a8454844717fc99a4207808e3e8a048c2d525c1014630182388077133c2378ae88057085c0158cb3042200ec66c829904be014430480910eae1de411182f3137630c416d8cef040e08e626484c70bce45c2111c21f137630c210fc11719c5024612f803b19b20a6411c821d043e02442ef8cea80a300ec66c8299042e0144103c2c101550146048805118ed0246262803f006e337c3878c0480a300ac659805117ae018c12f82390076336414c8ce70bb2087c3ae8faf0422131c26284cb0122011c7d1870f0052338c2338c0501360474060409180a22f5c01d8cd90532339c10b8cdf012204ce15f80aa812300ac659806304be08e401d8cd90532176410f875b0e2601040948e2518aa04cc2178091031e0e32099c25f047200ec66c82990bb2087c3ae87a7005632cc10884c9098e4b8c4488cef19e6183c8b9405199ce097c01d8cd90532085c2628a7104a2))) (q (q (ReplayFast.packedGroup 6 0x14468a86390992131c2f985ab0b9e175436b85fb0c1e09ac30d8cb90f360b249874081813e00d408e8289017e3ebc3bf80b501560854028863904e2132426382bf0452173c3078081198a094c16482f2810309ac17e4009800e0024144809f04e202d426484c718b2020467b81bd19fa047499d8faf0efe031431c80ab057e08a410785cf00a2183c67f8cb70592095c17b40c599fa02d42ad854d1a060b142448bea81030a2401a8271013e020464880e30eba3ebc26284ff09ea031467e811d0182119c2368d031f464aec009804700a21152071c31706990316138809f051202046488035062e33ec2f282250eba3ebc07180c50181038e2358cfc8103131428084f5069e342c0408cfb01c6133c3738cff04d61b5c5644081806a13148978fbd08ce10bc06280c10e561fa4390815117b609a40c8808082a310bc262925719fe09ac23d40c5823a33f2003c0090512027c18b84c5057209cc06283b706820d3c6838c59196e342c16786370b3e00d430082530ede231c3f687650e762f6c61a82df145633e40038c7b07d6049c0ee81fd031e05442678cfb24ae082c53840c585720024144809f018a341c65b82cf0b3e3ee43bb825305e9031615c827307f203146358ccd037a0b2412989dc818b0ae413983f906920a2404f8271098a0b3c2cf87731f723ebc3bb82090b4631446688cc5006a06f407182c30189168e14482b904e60fe4167809f062e094c935811d14de318a1fcc3490512027c13884c51972347469082530b46231c68a8bdd01c6495c6884273857200241448271016a0c5c1fc827302650fe6144809f1a0e32dc648859f049a313a139c289013e0c5c1398cab19120b3c2cf86010ede1d9416f82ff871e3262139c28904e61d541a642738512027c7dc859f199a0b2413942b980120bfc15c8289013e0c5c1fc85ab0b5e0d146a585ad195d16be144809f1a3a32542d6c59f20060d322d5c349068234821fcc00905fe0ae410882710992131c26283f90b560d0468a86090bda038c4a285cf1a2244bc32d8fa88b571a4c1ae82890b530f1405543f985720a2404f83170b460d041fc8cab04d60d343aa875f1f721e6c6b685a704f10fe62ea83f88b47175468e83f98b3e4ef41fc42b98512027c13883171a0e33dc2cf876f1f4e1fa41a68c91069e342c15c8cff04a317f42ea825085730d3c68582110c1217b4071894519f60ae47d443f98bfa094217fc289013e0bfc30483f918d63194167859f1f721ddc10443f9876e09c418b855f0aba29bc1d98309059e0b346208c4485ff157c1db8271062e157417f83b3061229bc16782cd049601a462242ff801231641848244801309c42af855d05fe00241db83b287170b1405543078992131c8b942c38b523302105c2290cca083c13884ff0a02185410582b91289082e04f82890b3e3ee43bb82cf041234520aac55d2565002e11380aa80130a2404f820b062e00240aa8755069a0b0c01a81350716226c18387e10b5e16ac1af836304f21dbc005805721ba087a1c5c20b0f121e1c3b88e8304f209cc2d682c90e32015c2828cb919123324181c2b901550b0e18b8289013e00240aa8755069a13242638c5b189a083c1a782c30f0e1dc4741827904e6319c31882c90be6314430785ce858731b434283170f060c0c628835f18e905567dc815504f209cc8d685ab05920c0c183835f026a308c0e48c5080130024144809f062e31ac68e8135058632ac1a687551f72055413c85ab060d0b0e144809f0992131c107834f1a96226c3c587870f361dc4741827904e6350c31885a10b4e0b242f985cf199a182469e825184d62f9a004c289013e09c405a83170ab613142a6859f0ede3e9c004825118b60d34626834f18da038c630912f24ae0b0c244434d806e097c10e42518f0a3e9c144809f04160c5c01a813511361f84183835f06c6168c2d782250016015c40e821f997233441a78c8880130a24167809f0b3e3ee43bb82090ede1e147d3863704160c5c0048c651a2a350401a8135069e0c1c65185a304be3d5a104c26b05e90026342889b060e3194004826b0bfa175436b85b0807702d42a684010ab6122c2628bed00762f2a071c209080202d42f6802b0ab613142a6828901c6122c1288bed08de087c1178ae9009e133c5e5421f97da11bc05a854d0802156c24582c526e60f1c10f8bca84a302d401582890bc2131428184f502320e2c9b981a904d209446338301899e06444be4251851200e404f846f0c6a3ec210fc4cf043d038e104802b0512083c02882510586027c18080e302320d341a3926b18d50d36104802b04a20a24161834281c7157c2ae80e317950c0610785ed0992131c134825317962f4c02786090dd608ba161c34d05720e2c5e5425185121a4c262850309ea04fc26781a904a20ae4538826902de2f32128c4f50a0604fc0d48317098a0d6412881bd0ff6279c4b084c504d22f84129837b17a60d9c502425189ea140c0d484c517ba2f7c134897c841300ac1078c1d05060b0c1808051041209442358d13099e00ac04f84c5037a0fe499d87271f72167c69943f993ce0bbc4fb4277831e0e32128c039013e1a6c3cf87a91f721cc42cf80c5037a3472104c3010bc20fe4128846b04ee30741418209068e318a104c02b013e0eec2cf87750c6e08243428cfc8413) (ReplayFast.packedGroup 6 0x122c01d8051000a08245e58be317da06f423789e4841302d40a7815100760824040cac30101082614f80b50a9a053c2ad8151091600ec02889e5037a31ac633820918c2177402c4209805a04643f787f70e5e3ebc04880c118a202743048fd31845001668c8bdd18b6347468882a3023200b42ee846f00b21fcc3fb8fab0e423ebc20480c1018e00140a3807a829f17b4000802b016a156c2a6863f055e3ea42428662818b0acc055403b84a600ec000802b18a2031410b814f05060a7c1518fa91972087c6648cc1072e18fc2f98249196d053e06280b50ab613142a6820d041200ec1068cc9018a085c628803500a2333405a83170ab61534660848b0bba11bc02c87f30fee3eac39d8faf0d36087c66881bd06923fa406389ef196e30b408c8227029e2f4c13b8c72841b0314000802b04170abc05540c58076097c64440598c661db201dc051000200ac062803b041a097c304809f1b1226ec2628cab185201643fb8ca70c6608d464d9257041508d607985dd0ca1027e10984c9098e027a02cc113013a00d410984c9098e3ebc3d38059193603cc34d80c1195e36242f7863f0b9d03ce2358c9e80b31ccc16d8113013a131492b8bcf00b203cc112c491193d083601d825f04d6328a105c269179d04ce12f8c94807704cc5e2820b000200ac0998135041a09a45ee8bed17ea0aac1518fa900762f8a106c34f04d22f72105c001005604cc062805104d206f4109933f04162fc47e989f905b62f1a105c4c70996011455f41518ab613142a68208826b084c26484c70c7e17cc2e7413384d21824099826b17d104ce000802b0b66011411782af0c12014433d40c5818a18241358c64818b2f141348bca813f18fc846409b84ae088a028c0010056191410985010a0601440628283053e3204099809f05020e441d080170136316c61b8d1519ee141401a826b041a04d465c836f05a601741118363110e4aa204fc0510abe157404f834f06920eba099c4c9098e180c2f685ce813f14042818001005601440628283053e027c11a837109ea1b940998d211a1e0fbc36a836516b904ce2ae85010e0a13d4372854d09ea1654071c3c11905027e64082170a02140c27a80e3072e027c1b6821f196e32f437286d506c230b416b8b0a81c70d6465c83090919031602880010056031415580aa813f1404281809e818b0144000802b0c8a084c26484c7018a183c2e785f720ca31d2062c051000200ac32282130992131c06285cf045217b40a88a70818b0144000802b04260c5c26384cb0c0605440628cb918a204cc0de80350f321e5c7d7877d1fd230b40568c81044e00a402f82fd02322f4a062c6030bf601440558151000200ac1098317098e132c157822704f600a402b80c500be038c1058c6518ce2f2c2e98119005a0bf43bd87e90eca1c8430d823f06fe01ea105c0b50ab613142a681bd1a2a34645ee8bdf023208ec6888209891244ba071c4f50a0606a428089dd12ba0b445f083a106de27841b18c5903222f6a062c20b018a0efc0de87950f3227743b28faf05a208fc071835f07420822062cc37018a3452105cc23018a3192104c9e113ba0d8c1698c3482a3094c1358cc481c7343c62f8bc918750146000802b0c8a084c05a80510506038c1ae82c700120c1c2fd860f10560d54000802b062e0c241d08151069a32546268c89193206f41b289e082a31d543ad872f0f2e04cc0a88d0f077e317a0a8c2d105bd04ce65c83bf18a1038e071825304d2097c6448875179d038e02883c71549031608991188103319c2378c6080a300040158645042614042818c8100a20e5c1ad8081013f12341c8836c81030024003882b0536020461482d31911020664485010a060d14648836f06c629ca028c00100561914109835506ba0c242468009000e0a6c14f8c9480131324263917c800f20ac538400180120a2413880b500020d040038304808f00dc01a8c4c800f00240008345068208540038289013e02d418b855b0992131c26285010a9a13d431c80510dce020401a80c51a5e327c69b80e304c64b0c36b875d0ebe3ebc3d3879b02a204645f282091a4e17c409980470b9e44ec2fd842f0c3d082634d84cf017228620a8c035098a03042338133247e349a099c4c509fe13d409940c5842a0144144809f098a13fc27a811d018a328c1a6875d1f5e0304233846b026634a2062c26b01c60474144809f018a054436b8209113a0bfa104c11d0512027c262875d0ebe1d5c7d7879b0ef20304310861b05ee119c235842f0bfe0b3495d8c3d1a464c146604151871e3492071c5d90baa32ba062c2cb24d2169c2d082fd0ef61fa48728be7195d02066318c4d18ca047401b85d904c64392000c009042a001c144809f016a156c26484c70a9a0204631811d018a18e40288c6501c6119c24285f10b9e17ec3078c510592095c17b92670ef6000455440e3801208540038081018a0144631828904e202d426284ff09ea038c2358c6102673e8c95d804708a9038e631821500a2319426284ff09ea02ac15f912f18c211341358437154d031605a828904e20e2a040c28904e202d4040838a817f11ac67a408180120854003828904e2140427a80510102344c69781bd017e0d243738d3704d61b5c4f440bf816a04ca040c009000e02d41448271023a02040de8133042a)) (q (ReplayFast.packedGroup 6 0x1a62195ce1f0656380a111c2d30e2a088a3ccc00d002e03722eac12907ed01762ea86d300b91e5e71982cd1dbd1e5679b82db1c791d5e1ff87568167153c2a980b28f23362c79b878b81223c523c4cd551c1e02446f74787850e482a3c2c2851e611e0e74b82851d551dfe1fe83ff0946033a3bec0ab0eeb3c0c8ea828705423ba2396c72d01551dce18587908ee30ff41ff80cf0edf1dac251476d89f2410a3b5cc810c921292389c71301551d9e0b988970f8a0fbc7cc8ec48ec715c461c475f8cfa180c340475d9d9a0a1c768475b85320a1478a475787fa1294067475596420e144c84025802600940b391ee8e7b008463c473b8972215a399c7331c220a2479c4733853e0a1c7004731a6a21a02397c72f19b60a7c603472f85120a1c605472d8e5a1cbc1448dd48e5f1cb479a829f1bf91cb615082a3051637ca31bc01f002203722e8c5d1050a18da395c2d31e291c9e19b8e9e8e474f1c055419f833e4d3468d471f8092012c68b471984562bac2464297852e1c6414b8eb48e330a1474e471390723a7414d8dd28d9338041518f3e8d670a241458dc08d571b0c84183708d3701044ff46999bd60a2477546378ba20a2c73342a7854e18dc6004679853a497493c465b853a0c6c7014637853a0c6c68242a7854e0a8c65442a786360a9c6824633a39218ba310c25f04d2354230fc01f0022035230ec00f244d18560538ad88c030c7c64845fd833617ee02181648bd70a2472d45a58bda16922f1c5e31e120a1479d45e3851647a210ec5e3043a39ea2f1c31b063a39822ebc0450455174e20184b91fb9174673a829d1cb516c6026841a8b5f02dc79345ad823e04546d845ab9c2a0a746ef45a78b6643fa2d1c3c301550a4e14983c324750a4e05583d90de20a0c2d18ec70b4e083c2f982930c7e1b2401182808527169c1ec85a31d8e0a0c75685ab1b9a0a4c75e901724a60f0490b45ab87b24c248e145a787b23a642d382851d59169e1ec8e990b463b1c652829b1b99168e1ec829705060a7415182a11d32373475e80a707820a042da91748b3f264c1bd8b0c898f05cc2908856836b0044047410780be042408381b51fe24dba248ca2f14fe0f4c5694005952e0014539448d83ea022c0d1447b8af614b4823445590be4582204c6f10d910fe60d481a302fa080a1dfc81306dd0e2e14086490376159a1c4c1b11b1d0d960548ad886c714048bf435f8a021904829434f9a5a42ec804434d9eee449a1a0c3e511710c1e2ee803908090c06056810685ff045c08f8d5a85e735cc08c8dd085bf25dc544837f15450b5e10983a119390b462bd9076858714b428841df8af642e2033c06703bd0afe145811505730b3405082ab9f920bda13bc6ab209109ce1bc896c84930034888423f829a05144da423d801e440211dd201252908d63098372844f052450440bf817e4182112c4fd017e420a10fc5eb0bd2411a10ec3331ddd085e0e686711765083687681e684130044049415183fe0fd209ac56f0fe103ce0fd83f680bb01742ff82d3047902fe2f486e88103434c0b4407b809e4d3a02cc2bf00a3474c055404785823c0c055403b8a76418201ac0bf1a7634c2002ca8107a2288a000c07b062e00ec0028047006a016410e87570ef20144000802b010231ac3ff82fd1826317c087811918462f2c4518c4a81030c5c01d8005008e00d402c821d0eae1de43ad879700a200040158c13077e347461b87ff05fa343c087811917ba228c63f407b806a16a202dc6251905016601a8051000200ac02d80ab00b20acc33c4059806a00140288cab189a011c01d8c95037a01ec614805913c632248d88c4080f7044c106405b80b6014433e405b800a0144626803500760004015809f0c1232240628c95037a016665582d513b900d6002804700760144000802b053636246268cab006a016c02c8c9a80b7027c3048c89098a495c5e781190122016c3b38723032201ea02cc09f016a1004079855b09fe153427a86270b2a128c64f848515722ad42598aa6806b000401580051b12014414d8c4d050600ec05a855b0a9a00d464d84851946131428084f5104632bc3709240806b18fc65582130ab6132426384ff0a0217c42e7861510ee12ac61482db10ee30a41128a78800b014401d800500b20204000802b006a29c41578678806b13fc2808283053e05447d48c5b1a2a17cc09a8d11006a08bc30a804510ee2f7461b81190fd5020602c800500a2000401584ff0a020204141820902a1020601d8a7104521b4402c800509921314356808118ca1b5c63640818da2131426486ad15860202106c2db1fd23d8c17b4151853e0a8c68c40819a2a1b5c6904059800a0144000802b069e01640a8820d010234e2106c2ab09fe1404104c5f3026a08bc3e9861482a313d4002834f0a021b9c01d8ad0829f319c6a384cf1a55020636b8d4680b30a8c000802b055600ec538400580760004015814f000a0aac1a78c1d00b20a8c538405989ea140c0d480b502a213146338bed1a560c046a34005816a15340a7855b02a2122c01d80051a3234442378abc800b001405a814f02a200ec0408c1d0506011405a854d029e156c0a8848b007601444f281bd18d6319c6308c4b0bba016401c87f30fee3eac7d78405085e0e2448480c1024e02746114005816a15340a7855b02a2) (q (ReplayFast.packedGroup 6 0x3e140d685ce892b357c54644438a761aa40b08443092a068c8a18a96955314b43529324954f12b487a4a91911a165a51dc6a9152110463168a3a82bf057c2084a91a1062a4254ed3591ec102be0db858d015d2a463548a90952f495437340af8d8602ba548c44302c2125480992550dc5128603584a106012a3626288890af62a0e7c290ee95031efc672881894f72c645b28237157929de8688f7494e73aac74b82850155274e2b989d294e3198405549dd93ba0d5a2c2d3870b0929be2e7827d120d161629d888303021b0c2c2836e947702349c54a1994320dba33dc66110e20cf433d862d1f7928ae32b848686db0e441cb836c94470dbc2a0895c943325742a690ea9413414c6654a058d821af43754415a2aa4c4420a49f781720d324f7c46f1e3527a619e80aa93cf18b47e3434d869a06fa4f2cf7f15b90efe31685371f8d02be83d80af0a2106ce0be858d0a7607a469f83bf036647024f0c95d06dd06ae0bf80850355277e0c9811b0381111630b844493bb422c1aa495d8a22184c9b843bf82fa14ec361895d1fb21ef483884cb02760efa4e9d00f224d042e35d858322c205e408549d186de404c4ddc85d178922663618181113126ae28b92cc933f07b4853499d884212b485449998502003c117499180be0c024bed11307ca143c881497387ca06dc1da490d80820ca406b4907858208fc16248dd803205ec8ae48cd85824a94162477d85821df2464cdcf060922e64ce89990926266a277c45901e2456c277910c8fab18d47cf87d4915303a45c847e981d64eb2325c24d1dfd03a60748a1a84731184325421783ea1e92074c0e90472352453240e98fd208e40748bab1152085c80c8b691172254c4648b4b103e2efa464d01903622eac2ba8bbf1646242446648b991522da40d881f507ee0fd41db83c3079602ac8648f9d258d085e11c87e9115222e492988c90cca0a4c0fa821691531d4c48347e984721b6c5dd448da41e0b020aec15d091914860fa8d1e8473286c4e9852104721d561eb81f307e908e63aa8521047244840748953175622a45d0475584720fdc29082390eaa416c1e083c307221fa43588bbd01564f1c0988c1d1a9d1fa629082390b3a13e4862854f0fd212943aa905b01d20f041e1838f0d62062c38f8b4a8fd31d541ea83cb0a4208e42ce851320b629940b991d70e9e1d0446e8193028a0fdc1e087e9177923760748071025e04c4663935303151d561fa82398a4203a40fd88dd047214c483384230a9e12948f5928510a508e629081fb0eaa0f544a980e9175624344be85331106025c1228991047212ec4b98aaa8473364c6c382ef0471264653d837b161125f64a98b2305de26ac56448dd8a4207ec4a980e9175623745654425884a19ca3aac43f0ea925ce1bd8b6091bb01cc1778a3b07da2c6a315c65f0c561a023aac0e9175614840fd89530172036c0b783ef07821d5456e897323d6445c11588dd1ab2188417684bb14ed1d560748bab0a4207ec4a980b90aea0edc1e08a65036207143a18f9921d2039c3aa8b0092e7148407481fb01b62eac4a980b915ba237404b8d4d022e3562465c00d274922a625d8075213a4e9c6b945219436274c0748bab0afa2eec29083d706c6245c4a980b9097a4d8c3ef873711522da41bb91a7169522a645c907b2066038497d8ba08a432eec0748bab115214845328b6911960ddc5a548cb92e6469c1e584c68a43148445c8a6502e623244658856915322a45dd4973975612e4466d1651741232e46588cd097212bc5d082211765259637890d681d303a44b98965177525ce4be91d912e525f64b990c303f607cc4a98f7f12fa2ecc4e98a65174211045de497d9eca13e4861857908b625ee7b691eb2276453c33085b092e703a45dd496181c243a22d8c681090616c4244495d8b1a1efc672939a8b0b161400c8246928b198419e92570d01085e10b8952923707fc1fb49118cc240ba074c0e9143524268c09396917f195c64545858a76220c2c24899a70e0db2074c0e9172116161238bc5001a1612255c4ab019d03a644c88bf01d2241e81188b8917f1d4c074cd49117e22e492986650ce22994464829303ea254c0748bb291932da41e68b22917f40645df8d490ade2da446588cd14ca45847cc87d7117e0f0428f89530fe246d45d048bf96962da41ba8aca9133286c5c88899117e409c0f7895323320f0c0b782ed1645231e2d991a30dc522fe44c89d311530f548d388a891732efc3858bbc9153408c1ea8bbf0ade29945a58b2307a646542cb48a38196426a44dc3c324c522665b489d306f62b2a448d0530a21221e931936490ef414c8184875816e06fa412c8251ebd0d8e3788362888312d42204363836e16341f2911306c63d9a42fc533215515b62b6885e88cb1194460456d9f7e15b242fd20d1b0a47c4977449d8b764a9c1a741a58a6a07b40be81a4815f01ac27f8567093a02ba424c045264108fe025934e844f08fc113895e90731b8c641481d81f6116c3cc47ff8c6e48623c3c55307651e163c28299053638423c2cf07053e37aa146d20b0f0e0a343c247878f0e3bfa3fdc7fb0fda0a746b047fb86360c7c91445eb8bd636da3f6cddb05463bda3f5c5b720091e9e3d392248fd32cbc1bf899e8fc348746f847d39e220c7c91247a7863a17423cfc31b063e) (ReplayFast.packedGroup 6 0x3c74322846d013a18b418380c107de28dc3ab833b8752414c82282d6860f121c1fd8cc313dd03065b88b7f083212cc5bd409d9bde3c8478e846d0ebe1cb460e82830bda326419d862f146e3c6c2178e3700720c1c04e80c08d0b04a4752464f909a3b4409483228c63094c1348d8283432d140a289c881833eb4060406199a2094c1348d83008a32ec65c8f2118be09ac78f85ed183a4d44141831700c21b443168097012630bc51d801d0dba414c92b8f250c62176c32787f310021a5c34e868518720d1c78b406199a2094c1348d8304d63c7c24583ef197232ec2f6804500c20fdc0d0867d0896111c288870119ab09041778c5c8343025c0d0863299331d7c340833b1932121c5c14cd184a6097c7684ccd8bee1b8a662cdef04b2355253dcc9914f508b6116822b0b6a46da661c52d0a6e3ef2660c227132d32f62a9914083cf05f40f34cb79e2a09646c54cb39e3a096c7a644258a6e4e2c81084249957408c63a4c9f8dd214dc04b4c6398c6403221bc437193d2ed64a08cab097e12d45da4cab96e612dc5ba42e79b160b9c6cf48918c5214ec44847618ec238ca5a5cb4b1b3d328e21b8f49193f10f46cb4aad9e92096c78d4437886e10e46cd44bd897612f4556461b9b5e38dc722861b1c6509be1338eed063a397a133c31b066639e2132c2651e0209bc6bd426584ca099c6cd4c9b9c1e37bc1708df2993332647a78c9b1c1906760ce895c8c3717fc2ec861b23da49b264ec8af147d2d2e6c587611ab90b9e1708d828587131416142e396963a9216ec2e705c63c8c16e8f3685cf3cb47a282e11e310b8e17382e31e29326e2358f4a8833320c5c186290c5a106464cd2b708da11a47034c7f9e3a360c78d8c7f193115b6294856c993310e45cd4c91a0d2405a646cd8b0592360a644c1a10332144262fc20f0426011a4f7c20f141103ce4f78a0b203203ca627c017001e02524f7c6811912282c4fc89eb05d602ac4f7872d120e347c094812504d2313a4f7c0f30c5a19f43018a0b13d632343228c5f18d619cc4f781df9f7e077c7de49ef890e284c12989ee991b3224505867d109a27ac1f783d518ea175439a44658afa1192645c69f1ed103ce079867d1416322464581fb0d0244846254c8b941648dc50e4c8993d630d64fc82ef11dd27d66268c3481e703cc91b8a0a8f8715ec10f40f394162874079867d109a011c50e89eb014e1914340875f0ce627d406b90c30af214e43e149f5801a0104123873491d327d44f182ef11d1098e131824d04ae3c02131ced104c63c7a353c291045608bc35386e298ff3c742348f1a98f73cc41648f1c98f3045c63bce37049a38ca43fc87f05e229d2639c94110fe2c4a635d19918e9319e822882298cb083c82292a498c716349d74c5f855a368262dc5cf09924e020c1c18303cd122e2458b1298b3444c0844c559c16095c6f74c519d7e095c752472b8e5638f41648e368e570b343954c4f9aba0b346c54c4d823e04647044c4b8c0617b43174bfb97f6366408b8d5c891725040c2c2ef1549031e0c2836e80a7012c029848a8187030c00180c6988f29a43858a6a80fb00b403e4c459c1e0b546f74c3fa09e4aaa61ec0ad25810186030808f03320fda4f7cdef13de3c8261dc001181130e67928f1b099e39b261acd55023a054a618cc311aaa044c6ae472d858a1cb2618c115023236ba275c6e322661afc37684ea985f024c04b853b270109b613682551e3d30b6362870298531a341ac4c239a4234442678c5a9827362c6cf8d8305920bd43bd87770eca3ee47da4c0f81220b547eb4c0b84d609a46cd4c059b1636740508d5c8f2b1e5416782cd1c8d1cd639a8261049a360a16dc2d505b638da5fdc11f022a390a5faced1053a3c825f8c60317891da63cd876897d717c488d4b8d96fe2e342018b7497d32fa461780e701e224f25f4c8f914a203ac51c4949816e25225f3c57517052f9647c80b9149d2f8e22e828097c30a6c74b4bdf89b63f6a2ebc5d70456013c0d14a77a45e29dc1154bdd97ee25725edc5b727812f5e8ce89d8970b3ac45c24bd3827648625e7cb3708062cd249dc0b7017a24ea40cc0cb103205ec0bf88a2979b3e848744bc987a622aa24ac15f09292f1e4a089f716f12efe7588b88977b2ef4482807912712ef603a807315312eee0a380e895d73e145754bb387020ddc5494ba1878640a25bec14713ed2da61e1919896c31a545e14b4b9d860b847554b49978a04aa597c6d91c152c8e06d857b23152c8622d8672963b15cc2ba8baa9637051c4e94b0b917e120a584c13f00e20692580d11d15a92bae8d283b090cf14a42bb91f501ae08f44334adf89622b7a574c77f1c812b760658fb295b704948a740bf8d8602fa565c4b1224925ce37889728c2b0ac430a430788de0c1a411c6f3187d0896287822485670acc41148a18ae6228244ec5d91139057e297815e893f155424f4ac98cda19a433880cf0b9d2b0e36193b283cb16fc0f24a37815a28da560c6c115b5200e1698802957f17bc6da4abb8aee14a416382c1014e4afa11aca970d9a08d255cd0d123c12ade58e8a3d947a03ac53047e98cce1fa255ad023190508e6335827d047105662c486cd25f1022622f91fd081605640444aa788b22a9a557ceab05923a92255c3fd07fe12aa555c6bf15521a7c81f9326952f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ca499b8c76888f097402380b10cc2495404882b505061a7451b818d088e244c4f580b91579111e325936d08d604744a5418d9c1e37bc34288031b5d02c6023869d01221a6c652871b015a04b40fa869d0d36011c0488ca504ba1c6c056812d03de02c400f800f002e084c3bf873901560b9c612863f189e18b4223844b08924c344348ac701d2059c0c685110d0e094c61c418da332063234dc04701560974048863f0d361e24316832905011e265638241143a02dc3424739808e179c39c80908d3b320c12e804701222a94325869d0f120ad4330925517064db423586848f13011c610863f0426179c3bf90530c4a027c3168ca50f12022c042871b003e02b4574812d085a32223c4cc4f0e351a763168b790d3a19845c184bb0972255234ec0ab05e22502342cdef049a3772173cc950536302212ec73505ce011c2f380910c7e084c312877f20a6173c552825d056a0b74489851f026207bc3b289eb1302322c074816914fe051c342425d81221cd4023863f04ba3294318d27302550976048804704ba244a16ec2dd023a31346cc42e78e6a2b1a16ecc4d1aa9097631f8ca5050202b461840918cfe0b74023809104ba0b9a17dc2531bdd09769a88c1d041e189432c877f0dd6411450288228123011c16e888b0d3a043c17d828301220b7412e82e7008e1a7428f888b0efe083c08782fb140a04c40f787652516013c31286eb050618c4645898113d603a40a38e6d1d0e303c6b3476587de0f2c3188f83130227ac07487159d7228ba17dc88b015618c417d469d808e0b7444589f50c62244a12ec2dd04ba0114173820f008e22d404d805f0cfe18b43128c1d26a202543758a050d424252214c0450be6083c1179275140a1ba2136c09d154909763188aa48123027412e8090813b02741368d8285cf0b9c929842884bb0bf4609877b0eca1a747918f371ea20b2412e442985ce10a41918c330e291cee6de8e07099e384238ac631158d1a765ec878a85f71a7417d877b0eca1e2414487908e03090405b8a1c885310a420ccac704a61062214c04705ba0c8c21482e7041e1dfc56382410e2a19644fa804526a24a1402f80cd01260fdc223930d20be13246448687185110a602382dd0576012c8a7832285cf320c16e809b08522c4c173812702e10b9e02382dd19062c4c55287010cb21984173826d008e2e0c10788b50be641a438186ed154a222c9868fbf198a094c78e846b1e351c0616e8047154a222c2f980ab045e01143804429841e011c2f988b508122a9444589410e2a198432c90690e0615843768a0b170602e462a930d1c1210a45da471585e202aa34ecc9b05121a72048c0911bdd1c0665b8289198910a62518c27085245e234ecf1505aa3cda342ce6d05aa3a1a191c72b18b90b8e5ba84ad170d0b7616e832305c6016216ec05906461a14023866114fe1cac16e81710d2f077446592968d0b0c8c53f80ab05da244a32ac5ef17dd194e37e89568647016439a865302520c8c74b465380b21cd4020865301461f1c9b092ff01ad194e325872b18f2249a171ca7f0e560494171464f85de2502325c64b1e39093e791824f1e0908fe092823e8bab32ac929423f80d2077494b4061a50604aa023c0610cfa31ac023413382662f72023c0470d01050e829927a808f19f40309283008e2fc4095864e808f018433e8cab0cfa01842ea80470286191463a814b182a01b442884c90d8e257436f8c82808f1754030867d2506011c148823f1886194c0698c830c5a4df488d8b83162627b4461465380c219f43078bc525062fec4a0464f986225022eac6291905168684f8c9e8943427c42e824a884f0034765433b8ca6168432a43078a3a1cea13ac0b91e4d024662287151aaa024470741df814e47e204dc72b1625019e1698fd70135018634080670d2e018433e8aa50c5218943168c5f03be147c53f8275008a4d4404a83ef003a017c3958645067509d62ea884c83bf019c34b80610cfa2a9431486250c5a317c04b83290a760fdc0f5886f14fe4a7c0ef93511412191439541df812e14ec62f884d008e010432282750126414c62d40f3808a47c2033c6810d2e0184552901900c21a5c33e80671e3a03cc6c18f21023e12843168913154a0fbc1fb851f0bda180c4c0842703221cb47368645009e19cc9a781df060e31fa250cf2117ea193c768406780c21a5c33e8067154a147c31680f307ee0fbc0f783cb094219c45178acd1562260456284b3098d128603086970cfa019c55283ef07ee128428f86250c5a03cc4c084270e5a19141ea867303be121c53d4427879607bc0878291024a0a0c15680d305fa22343bb8fb9180a28bc0c884268943019c55286290c4a011c322884d0a3e317c07983f707de04941d0875720a6173c1d48c8b0d22260453f80e90d420b4c0a381691c41019e2508685154a0fbc1fb8c5f09420a4411f82ad019a18b44898a7f17f60b240518fe303ba2bdc033802b220a07fc43788908943011c322884d014e2a94314862518be0fdc1f7827520320f5c33981ff10de2b0429d9095122600245fd84a123d6318a34bc061154a48dc563468593ea244a327c03121b510661358f1e84af1b7436f90af185d030614180d4813b095c12a8d9a80c31a04318806104a6193c9a885ed008a3c840878c5f0d0a1cb46f7875f0cfa) (ReplayFast.packedGroup 6 0x93c5ea82650c12179c0a58c43182a027c45e806d12ba1b7c428405d807e011c33a8bfb00b902766188ca50f2902462f982bb0cc501be15d80da80cf195443b405d9816244a01fc03f0cfe00fc3ab801b0422011c30485e7188630fc01f809d008e32943ca8c5d008e00fc04e8ca50f2a2c4c00d8c430d8618b40238609178a052c036806f007e027465287951116043c53f83ef17ee04cc02e836705861b7c055870f21c60d5c146806715fe10e4048405d85060ad417c87771f722d2c130805c807f1d5c023809d1116006c108860f0cea31d45e2824704ca00fc5638aa50d96197c32e8798807f011c33a801b0c1e2f140978c75213e00fc1f3924b040100fe023809d0036183c5e28675048e01bc41e888b04ca32940878f9514fe00fc141881c813b027400d80ed0cfd044e2de866281db18245a4409d8036183c5a4409b85c612e42578b728123362c1428d7a80cf0b6c77e405d9e0a1d8476f403f8f2e230c01f85e521c900e6007801f0d52059a018c4f90a1643c200dc047007200c4338809100ba019c00d865f0cba262200dc031007219c402e8067008e19d4048801b0136098c652888508122bdc5578a7e80cf00e402386750136098c018805d194a0244338872b120229f453c84b71c863d3414680671e39026e0188039008e017404888850cda162c31c820f0be6012c15d8ac9209e198c26484811b8d01760488031007219c404e809b00b226440238039013619d4131805d01d9026e0238039006219c4048820f110a17cc04d863920d2316204dc0470be60274022809100ba026c117409d808e00e433a82dd013a03b6048891281370abc3958926812300e4023867501da02444458ca50246098c0ae40918226011c07680390cea02440938c511549024602380390226024407680470be6011404d822e822703b461980ed0062011c01c88850c7204b40fa811300b2084c0aa871b189e405c27d850b255a41a20aac0590426221431c865f1921044e02380390062221431c820f0be63242076c031007219c40238675013a044c4458ca502aa04940e18a7f18f629cc33080ec8387044c0aa8125014600c401c8047194a222c33a809d0ce219941f983df021a01ac41e845114e619845668abd158a124c55841558072011c21b8113808e00e433a809d0062221431c812b022601641098c810cbe10241ec8aa48227083c2f99069202e2a92058cf4d1b3210ec7a3405d81620972018c04700ba198432f8155007219d4089826d0062147c11180e11302070c68f83f3150e0f2c5d08a2f152227aa0e1c1ef13d6223451790e903621d343a281c3028a051c54390b101d1088e04e8231024e347a018c26d008e00e402e8031251e1984089849f0cbe055433a8639044608c448982dd146e212402c423184c608c404e426d808e00e433a84188063044c023805d050600e433a888b056a098c136810f024629fc64682fb05923b440188f1e85f73b7c79980318bb200c4872426d808e0174330811302aa0fdc34b83ee84472a3c1fb86e315ee0774350925910de173a089c04700ba044c10780390eae088c50282af0e560aec33086750dd2330c53f8b1919660bec2358aac8447011c02e8113055e0c8a089c04700ba0a0c01c867504c62b1c368826d0c36044c11182fd14fe1dec1698fa71da2227478f411384c6186c089825c84db00e4023867504c6017415a815d8e5629fa02ec04702ba48d402e42239bde088c705414384820bb462e405d808e00e4055826d23a632043ab82130cea098c0ae81550c722b1c0a1851f13d6017432e9053050240c4627405d84c602ac3318abd0bde02f402e41438072011c33a8263158e02ac13691d31902084c0ae8639122610a432e81430e3510a613180ab0cc62af42f780bb00b909b602380390c7219d40ae826304da19740558ac7085204a4652878288530104926814301a90196032844c84db198c2f786e3158d057602380390c7209b42f9867502aa222c4fa820f013a486c1178ac712260fbc0ae801520a604ac09881dd0ec909b602380390cea0274055826d23a60b74640812b122509b601c80470cea0274055826d08fe11442148047007210de33a809d14fe329439544299902491c1468437156109b602380390c72198c33a809d0caa2b1a0aac047007219d42238c83116a09b402f842902a909b633a826c888f011c0aa844701370abc04d4447808e05542f980390c722c4c4cc872a80bb098c02e924485b70a14797425d84ba36ba0aac039008e024633a8263154900e601c92530122011c0aa85f305b600e20aac047012200e40aa865f05b722d431f821320d24cba0aac047012200e431f82130e36029c0568c73154a008c0aa858b04c61cd42f39069025a1c0c376904f261a181c6448c4e84bb045c704405d80ba1e12127c2af0be618fc4cc4017802e468202ecdef00ba36ba01cc0390cfd088e1118dae8287008c0a1936e8073024401c8047064a0abc31f877f194a0b740c68631048106362f3863f04261894829925118ce173a058c11d0226390a01cc69d088e147c0488213008e18fc3bf85e704ba1a740588283056a198492a8447049e18942e79053021e024451b83f707de322c0c681ef079603a401c89810e2a27aa127c10f01222b1c34280398c964db42358039146e093c16d82f90ef2)) (q (ReplayFast.packedGroup 6 0x11545af42358106282c01f823502de0edc86989e513720d3c5ac837b153d0d3e0a38419085a0d3c1bd8a26885b29241ed8b5288332d54527834f87a23ae2157ca5312a62eac1578b5885c72a941bd8b5e846b020c0b78a0b007e27c4869815d046a236c4d880b9135e26c446d84bb136a100c04b897700ee35648a28da2846b434c4f88235172109b61e28ae4846b05bc1db8bbd028e2e0c11a89f7120a0dec498423592722d4c05c826c810700fc29986c30dca0d141a88083030242b44dd836e810700fc505823502de1b0c29986e5068a1a4c374861726fa161c2ca90330a9a153c171883f108225a44da89b1135e332c0d8876301061f144d98f990cd621544f042e3a6fa14cc36183b70dca1a4c5c882dd9102295a11ac03f0d8614cc37283450d8606242998587143102c628b80b0815f2aa41a7869f07c2131429981b70b0e062411a839b015d06be0fe90e682bb279401f412d8d861444409806b06e621cc21685b3234500fe01f815d05c6085c4ec812d007e057410b92d705ba05a40fd859d09f243142a781af01d205bc41d82e3028e2e8c17c91270f8a3e645db84f1094a258453442dd878200fa0d7c16f05c62eba0aec2e3035e256201fc2e3007e434c5c7403f825a0b8c0d7893f02de2e049cc89b7076e133428d803f16ee4d240ae8a552372152459e403f828e0b742788b89007e4ea216ec9d3036229520aec51b09860b8c0968b970b0605bc5c081af127e0edc9a4853114aa06c475c817304ba3f3c37d83c500e21d0c3e780ab02ba0b721edc1b113a50c8e266814719810be62568403099a4ea4745866520164aec33b42e386464e64171812d06464b5c07481fb107605bc1db841907821ac40b482f91346493c21489c1029a02d4201813121e63a3217cc2e30646106441d83c105f20b8c096832325ae03a41db83c30eaa02ac1ed81b1070a291220cc16f13920f041f3c38516890c8e0d7832321a6254a191c1af05c6133419183c10f4a24bc1c288e086470b8c09681af03f20c8c47042e3825a06bc4a0939921a622a40b78be717060edc4dc82e316f227b41f38ae5078a0e1459f43e7828e449c3e587b7017a0f6c2a281b108e6295c25684f117150b8e9a482e287b7100c16ec14711423ddc89c412d943e06bc4778275273204b213ac3c1141506be86982750db609d40d78a1f02de0edc1f380e9163a27645d78b4f028e146c05c81bf13ee1d1c5d187c906ee225c2698b6d08020b749c181f307b640dc7c642dd828e27dc5d18eb104ba4ad45db41af84ea1b6c0d782dd017222a41db83e7083210a64548f271345106605c83b71e4e0e1c54343e7878209d216ec2dd04e90d6e50792cb00ea12ec57141af87ce05bc5d58275076e06bc0d88d8f07822d120d7c16f07ce09d41db89c914be07cc1ad81af20720dfc5b243e782de284a13acb9504ea2e621b3c0b90e861ecc0df92af1ee10d365d58b370712293a13ad0d304e90abe0d8845484eb05bc1db827506ce0abc29a810f02de0edc1e28ae501b6282c49d8b8317222de44f684bb2056295c0d88455069a2d7c09f8ae1215909d65058b83172209d459f4367855e05bc1db8a0b170640ac52b8eb103622e2c84c8f6f0e8603845898f9927290d6e45486d5100d0cfe86988a8864f1b0c0c0836e83e31fa48858e4c82df458c0f8816f23b207ec4dc41f182de3d9429991d903f62e540b791d903f607c41db90d311520b8e5058a570daa220216dcb951716110452b416f9efe05ba131c0b70b4505be2bc82af02de41bc0f98f6509f23db4869857920de116c86185b123d6198456d913a82df05bc4ec826302de2382131d0d3055e03a40b782e304c60edc1e180ab0b5e268a131c3c1055d05be86982e302de098c4a790c3173a01d415783b701d2097417d8a6084bb06c40b9825c84c7434c0b782e3055e098c16d82fb83e6476216dc0e9076e23ec44083c12375098e17182af01d205bc0a390c3076e47640f983c104c61f343a48fcf037e06c405b83c31469098e0a38897270620a45d1416f85c60b6c4a882e305b60abc86990c323b203a41db81f305f601d413180b702de0f1c1c28b4684c7098c0b98a6285b7434c15782db23b20c8e07483b703e60f048dd83851102291216dc2af21860edc8ec8f650a5203a40a382fb05b601d425a840106461d1c0df80b5016e121c330816e8647149c3ce87c9212e1b5c44b42fb87820be61c28b4085c7287c15782dd878204b216dc42100ea12d457342af9372044c5ca426d82ea098a132c8fd14ca296c52f8a630a3202ec05842638a36051c39f81be84c3146c0a3819284bb146c7e781470e7d070e94e81c284632cfc111d3231371070e4d1837913590576200841f0866113c5bb415596563d72099c18f1b1a0dec5ae40df82a6037c1ad412f864e3aec19f8e94825b28041c2896282270e1c55240b18ae21eb204fc117023a353204ecd8d05bd00fe65f8b108037006c01f928300d2052c33f405d93da2e0a023cca3016100fe023801b0f1a017455a801b008e2f14308806302961e3401f85a080bb006c0238bc50c1e1e3401f870900ba317456382ef048101765e2861100c6052c2508c9e808f2fec023803f00ba027c04e801b0baa250204ecc5d013a0902076c5b30225027e02e801b008e00fc5fd84ab0422244c49387950c7e) (ReplayFast.packedGroup 6 0x290c530896d069e2962096c15d01b605a404c80e9022606bc01f86f121ae3f547c883b7025a05641ed88df1d6227320acca43029a05620d7c099035e00fa0acc1090d6223ec9c18a3d1c4504b604c815d01d205bc089803f01763f541db8a5f05b60f0c4c14113807e036c04c86f121ae070a003cf8f0a5215dc85b849d07d610242d985b7043e08ec12283c3000d02660ae803f01b63e441db8113273207540ac825d0132434c0964099831e02649cc8f9104ca111c97983cb17d209b60d8908f1f3a0742132d39911f228e41778a2682b3036c08981d5007e4e640ae8f9102de0edc132826d025a42dc13a8f9120462fa416e893d127224c4490852308422a9c0bc86b902b10b760d88eb121322d5c58790fb0e8509d685b8f9114a223e452683670f722fa4553426da1a60d32132c0db0226075401f9399031e05740b783b7099a0d3404c814d210a1f343a4838917ca06fa0eac99f007d044e86988a902ba0994869811304ba036c01f8f91076e09b429992f30796408c848869305ba25a404c89b3134a263c0d8817901e24ddc0ea426d94aa26dc8dc888084cb00fc06d86f11afa05549ce803e82270cfc368825d02ba036c01f83b704ca09b40d881131b1e0262136c03f01b61b441328a41070a25a2132c6f11afa055206dc0bb15de09b405dc03f078e40641e38265007e3e440ae83b707ce02ec06d82750de2435c86980e913b20f6e75c8b6d079a0ddc58140db8db602f437890d721a64a7421440bb807e0f1c7ea8a6902ba0f9c01f83c704ca05bc1db901707b2494c27d850101761b6c33480bd0de23f541418f91019e161c41a896708123c9c074857725ae2ae485b886725b60f6a05dc2af031e02f47ea8283099a02ec0a386b1270605a441d80db1b850f9e0b78baf04ca0f1c0b783e70db627221edc38b1b9d0f1e1328283079102667c88099132e4e644954275a7322edc758895884cb0f0413240bb8aea3e440a380bb07b608d45cf80f1162902ee7ea8f91028e02ec86281fb0aa2167427d87030cca298c9d48a5a817713340c786d1017509961e3815d04ca00fc1db842d04ea267c21b843a888f2efc49f4275907e09d44db442da1a622a401f83c704ca3e440ae83b7028e10b421d81b1110244e434987431fd63e645c49189162110ee432827514a910b69ce8b94825b04b452943c7878e0574132803f076e10dc1e3842d007d10de7c88b8b13723ac49cc8940885b295c4cf89b8878f00fc1add02306fe2d7a16dc1b11f2222043498fcf0e863fac7cc8ba723122c5a13ac03f1f22033c42f4265878209760b78b8281bf037c5bc415d82ba097413a803f02de416c9cc883b14023e444b18385142228341a78a1484bb057413a803f20464e640e3ca0313fa0ddc4af41afa5e60fac873415d91d2168c0d7803f02ba406450f41af91de00fc0ae83d920460fd413a81f905da48820aec28304ea0f220acc3cd0935037e4a082db137102ee4b788fd14b629a403a8264810702ec4774073943e285c4778a0f0882258a01fc1af038e01cc0ac808302de0edc0fd803f078e256c0fc8bb102ba02e40d8825d01be0aba0aec1f912e2291c1c08a30807f020c0fc8073007e0f1c4f289c316860e045594073807e439c0e3835b010607ec0fc83c702ba15d403983b711c224bc2cb841987a6249a1adc08303f60d6a1edc1b116350d6e0ac807311f90576039803f010605bc82d894a81bf2bc44d14073807e439c03981c706b6057401f8083076e07e420c81b108aa0f6c15790990e8e1f2425d80b9021e14cc4fb8af10ec604fc3499061132a025c4ba807701bd106604181f902b225bc1edc08300e6071c1ad83b704bb2df41574073807e439c1ad81c702ba0564041803f0a660edc0fc83eb078e01cc4b581b108aa269c83080bf21a61ad4345921480e700fc299808306b6071c0ae83b707b606c422a90990e8e1f24157889704ba1a4c039906115150f6e0ae815914b50f1e1e0808286b700fc873808306b60abc04181f9038e05bc4e4815902de0edc03a825d14bd0d6e0ae816f1735071e01f8083038e416c47741c7807e071c873434fa1a603a40b4814905f1071e0ae808302de284c50784bb069e07e41ad8a0121a6071c07492cb02d20524745435b810605bc509810f078e434c06d80ab01760d6a1a7c08303f2258a157d0d301d108d60d88bcc83ef1f2c2a28986835f439c01f4159807e14cc9cf808281332ce47588a4081072e6404c8a0b01060edc0b7803f02b24e64869815d035e2e420e3d00b25761a020d7cb830646295c1ed8b7882b305bc1db8b83035e05648698585055d05662668585069d04b65c28952815f1f2c3e687b70e9211cc2a281c6813340ac0418099007e27c4505816f076e05745c180af21a62d6459d8377136902be1918bc6813300fc4f88a0b079214cc0b786c307c2428c6d6818925ca02645c1812d02b215dc0574159967626d41c08a9e825b0f840c486c325ca14cc6d690a320f627c42c384cd064605a445681f7025a14440ac8fe30b2a25742a8837306221bac11c86770c52173a0fbc097179631845de8403135d02661f081890d8641ec4f881b70a66161c833862d0a9a15442bb86e1013242d485e8301076a0c448d193190b6a19cc33b4083941600fc0418235205605bc1db81f717060d3e52b81b11282))) (q (q (ReplayFast.packedGroup 6 0x36c28f80db246e036c980858f07de0f54090841386f62b1a1efc0691495097606d8772804b03a480c802504ba256a1b1d0450475097603488fd0a2a130c2b7858f06c624d40bc810b22c20f4442b874d0c4621bc1a683df04ba46d44a3425d896610c412e895087bf036c48d436387aa0da441783f0804b036c80c851f234e0f54012842d13b5009606d91a707aa0d8c074851f0796009428a84c3259e215c8af874d0e9e188c3a0819302160f7c8b282dd028e22846fa843117350f7e9e680db234e0f541b180e90a2a130c28f802507964b3c42b915f0e9a188c3a787410326042c2c7801b0ade0f7c26a84d30d26100421886e3067a18b40558b1505d62ac21efc41f01b6147c01280e9027e051c0de8845236a270421a84b30862273c911845b094a1a4c093812506ba3ef46ab41938a2a229c4d691b5028e22845b1843903250d8e0348a4b01b6147c4b7837b145d0d3610a820f06990d169c48f7d0ec50b764e0830713910b1694d80f30345079619a8e4e818f14ec0fa81ab0f7e1ef43618fd9003e0044013813b018e0794123418590562a92034c0f5030a03d403482c5219a2502162c0f511660b12168c14d05b90b162c780f5190603d424582c501ea2cfc03480fd154a0b1e1ba8b5e858b03d41628185830a2c4a07cc4b701d6199c3a587d70f72203c24b854301f10b1603480f5128214ec29e907c836728ec6414189a75232144ce40898af6102c26f80890d3e2c2a0b7c215041e0d5a0acc48d058d03f60be81e9206a16341a28ce5036503d66a4806980d203d407e816f00d226e207ec58f01fa01a4102902680d303f407a80690de20f7c168412182b22dba034c069058a06240904341962a244458c427d96c624445b2418986ee0e0454a4069858a048407e834100d209f43f14069a0f606241eb858d0d860dc46678ac300d23f4c0a588c682430b1407e80f5125e056c090826396620dec54341218ade41ec81980e1168201d425f87f10fbe1cdc9e5826302410d061c0891284f318d47cf827885c71bf46f442dd877221d2168d0d723b61c1c3628671153a0c544b9889b06810b1607e88e1132609f61eb82ed087e02aa13dc4c505a1057629683c511062a320aac15d06e103f607a80fd0de209ec6be939d02a909ee89a80fc82df4c8c59f40fd81ea245c59f89b92646245c0b7907b204e038407e81270b1e320c5898b8b04f62de4316902f0cfe18e4212427b8966108486787d70f7212643338b9884530ee400d416f922e26e20add34b169d03e635d83cf0dfd03d63a880f50b1e0814412858f190626e44a082e30ade4df48198b9116f2051c25f80750fe241443ed86930f3a1d0422286e281eb112c162827d0b1e1d4416e88a9110a036c1f2834126ca444c4be882504f605bc185850f01f20494093840901ea056c114841300a90b762c782dd099a15f41b142dd910a036c33080d3067a1a043af928f0a7210341f28408858b09f43a8858f190509f69ce844908961d4413e8b9126fa0b8a132c52d098a099448e88890af60b743208cca84fb22cc45a80db099a051c13e8b830ba62de429b862d0c561a0432c8a0884fb198433d80d3128a0b14095875f04fa03f4339444b81b6221c3a8858f19061d44224902d05c511263a889b8888f036c814443b904e0a642678de0886f2db41bd8ad08867244c1bd8934885b2dbc1bd8ad28853117c5f1441d80961a9a208c4cd17ad02261ff808887cf036c404432d8aee15b2133c32d04cd0f6e141887e84731bd411c402581b600921e4c0db157d0f1e00383f6878b1af4645435981b60d621aec0db06b90d5e06d835686ab036c1aa43c181b60f221c4c47f17d50dae06d8d34854b036c152436781b63f821afc0db18d10d6e06d841c85af191416b411b823637621a8c6dd21650d3e06d8c868113057c044434d81b627721a2c181150106ce3df81b2867f132c46e419f8086067a17cc0db0e3106b637a81ac85bb141c1af42db8d82424a0f2c6c103c909d63ad875c82c7474434c41138a4a3f3c3a187470e821f24261814711421f3c219819281b7001c06d83c11725038e0038c8281b7036c07183c11731038e07183b7078a0f040558a0b1626295c2b781b10226250405b836b272d044e1e080db000e320c1e08a0b01c6295c0d88b13116622d40898a3b02c62e445af84c30a2a3d6c08593bb0e9a107c311841116f210842188b8b04bb488c349823a81c7036c00380e302260f141e088b511664e6c63941598e162db2089c11307820562089c1130e160f045ca41138b520edc81683c113722c4c5058a570362044c1e9825c84cb19840698cbc84bb3e74850423ba12a1b8c3148ac082c706040b1421f88fa3a4a0eac60f0cfd070e33e867f0c4a22fa0d7c4b315f21ec4863416380761b0c1a8834513a1036e1e080db02c62214459880c82df0854109897282c70f04811815882bb1314296895c82b30b8c4dc40f588ae00a407a82051b5504b61f5829681b7036c5ca411383623fcc0b192c7027e2e4498a8b8281b70f0404c8fcd01772d7c1be8aa481330d6c4dc403fa53a0f6a003c0070db60262003c1af007e036c378809921ae02ec7c880cf02de001c08981af007e057406d86f10132435c7ea8f9102de0edc0748169025a20ec0ac83db138e26844e689bf029a0be20acc83b14ba) (ReplayFast.packedGroup 6 0x36c28f8963234e0f54503837b13d504861f980db07be004c91b8b6902421484209930087e70fcc5b4840b16621036543837b1345102e5b483f3081626041bb8a9488172da41f9838106ea26b21f9d35500250f7e00983cf83f60f1a1e1c57b1a010ef60d8911f23ad0d8e34f885084db09b441543398672475a133c267065e0c6472e434d91e6238c3b388d882eb216c06388d0826b05d409a43418a5e3f9490691f11a010cf62b99085029a3de217cc8f1018e255a149d2b9178109ce7c28d5f00520ebc1898aea82eb0be447a83cf04e504d649b88ff079a24a2044c35d02760d5a009cb69026a4d4c4f58913152a022400381f903e60fbc4c08a2f079605d41bf8ad11efe004c55e80e9028e315a044d353026a27ac54a891310f621e456680c70ade01a419e81ff145e2b4c5638a7f0a5e06c451d888312122a1c558881f01122af2009c9e51efe001c0098341052503d60f580f512fd04d65b49353026a07cc0fc80070b1e30d414183ef0796434c074834d0da20d8c386881507020dec3c98a4b077a3ae21b1c8e105de167a1a6c34d070e10da1a6c8e105de264a09ad353026a07fc1e191ae826b2da419e935303d630d41e1801319aa04d44aa82ef164904d629d8883048a0f0c1f783cb018e28ec1e283590c5218b409a886d0dd629ba09ac0c7078a15bc0d8834d026a2dbc586890916c50d66371883101e620aa09ac1b121923e643eb813505de225458a86eb205d0d3649a8375125d0d0629988831e1e0f14375433d878648da19cc1730e9e1d04130432d8a760b1437186e526a244b217cc3d104e50b066d291de85270cb455d40138042004c1078213251e035c33082c084fb430c33085790b6219f43af8643164109de834910e8487091412185bf00320c52139c91f07a623da136c78d17a109964e081f1139d08ee18a90e282ab1b0c0aa420982c214bc18486b7215a0d5413b8bf28327058429786a902a30d741ac8347276903e618e8e94819b036c06980cd251e198419e921f04ca1a043af840b0a71039600c8208818f01a4074802501ca0c5c0a680f902a21ac40878193018e0f6492986650ce2073408488af176e2c7c5b386951c95031e2c780c6832701a4074802501ca0c5c0a680f902a206c42c783d52046317407391951b1e09b41e98bc282a34e0c8288c47096e494c3388a6281f303a428a80e5029a009407c81b1146615bc0a8819309aa414440587c5097e0ee47cc80ab04fa40541a0419381d2009480c80f902a203942c786930dc618b40c980ab07860cc400d41938362053428a80b705a21ff43a184bf1f322d8c8b08ba481f340640348a6b10d621b407480e5029a009451f8151149603e42108a6303261a4c82884bf236a296a0c9c06910d621b411d4151804a043c034858f07aa1d4c0a8411187aa2262072c02501ca2c141778a8681cb036c91b803f807e0094074856f0b1e46c40c981b104e60394063c0c718b903960748515004a14ec07288d511ae2ca49dd84bf096e2e940888bb881cb14ec4418179004a043c0748515098601a42b783d122c2042c07288570e9a107c25f862310de0d34149910506c50a4e43791b5173d09ce5b788a5114e048458683d3121214ec0728b6302222d9a0c9c02500d228fc089c2ef145d044681889e722ca103456040c785de2b1a01fc02501d2145406381b1007e268c0b98111219e044c87480e71609044e0a3874d0e9e1d143a089de82231f6c3a087d90e8a1f5c7cc81b1028e05cc87481110381031e0348a45007f009406d858f00d2043c48d4025822600fc01280e90b1e46ec06381b1032605348e382410f8a408c7cc89352112249a0c9c025007e24ba089c113203200fc01280e90a2a24bc0a6895b03261d4c17c89348327256c47084191155044e01f80c780d223f201fc0e9007e031c0c981b104e6044c0fa93cf06720f6414983f3076e363c5b683cd164d0ce60d8851516c204844058179076e4794670411381d200fc063819304e606c419c902307b2044c5b6838513590ce65e18385260109ce0a685150dee09cc98081f5279e048417cc3d102f2338419881ce84e71bdc455858f07a631720c9c0c700d2311c9e4803f00d2031c623902307be0ddc13940c781d200fc0a690190822064c0638b6f02f20ddc4ed851f26ae0edc1e581ce818f1044074803f032640640128069018e276c4558297870212420c9c411036203a401f814d004a1454212819303ea147c29d935703560edc1e1888307960e44125880b01560be40e7826d0d260a5c0bc80e10dc619d419c8b0c8327053428a92cf032610b41e89378885b0edc4d683310ecd064e9678ff3039e1d1c3a283d10e821f243ec88a503261d2a212c0e9029a0f5406386c302d20fbc1db83c3101602ac34990830dc60db43d783350ba2398433a86fd1cd1104601f80690822292c210851f078628fc05582eb145d1086034837712dd104601f802500d2031c4b78263870228ba089c0e9232a14544058377082100fe0128069148a044c811803f03ea0a4c59883cd160900fe80c902300d2009452280e9246e0edc01f89a28227044c0128b508227009407481131346147c1e18b0501560bac54341138dee056c0348a450afe098c0b981b107aa40cc5a083ef076e3ae437d8112804b163c06d8025084248dc1204421804a)) (q (ReplayFast.packedGroup 6 0x245c1e78a66802b005409042e9802a0ba2139c01504e503fe00a80fe8adb00548da415d802a05720e1c0150385063600a818c80cf00540334549802a27ba2a2c01518c9060e00a81828a8700545044495802a125229fc015150514f600a8b0a8a73005454b4537802a2aaa292c0151409148e00a8a8c8a430054451451f802a412a28bc015117d145600a905285af005416b4409802a1022287c01511790d4600a835089ef005437544d5802a2b02269c0152039131e00a9264896f005489e44b5802a421a1f8c01507e112be00a930c8957005483144a1802a4bf2110c0150441032600a80c8893b00546af449b802a411224cc01520d9125e00a8fe689270054834448b802a413a1cac0151f090a5600a8f86842f00542e74029802a00a20fac0150af6131496e416fa792005414a821702de07d40098acd10f22b4c4f580c70a5e1c2c56893cd11060f142eb8819117e1c4a14ac1f50026204410b816f1a92147c4f583b700260a5405542e587220e3c3d342d385ca3b641698e34852b22345668abd156228bc05e84b90a3a06c47b9419f850e35da0b7c16f033e122c9ab41ab87220fd20cfc51f26ae0e441ca81f5279a0cb429d81ab1106092c3418217002602ac0cf850d0a1613fc81e86e509220a54757812c8923004c391419fa6ae067c0fa848da79a00720cfc1f5279a0cb429d81ab1106092c28f8013015608644158683071e094c767831f063a09a476d8e591aea223c0cf448b842e004c05583d905d63172244c37507062d72239c0130cc511867b0907b24210cce10181e583ca0ccc39340f988c20ccc07c44619ca60c6c72741e583ca395a22fc5ef2651115e12f82691ae9115622a8601195d115618d83351a15112e06d836b17be4c62224c289180110c629d86e68527036c003829287f7058c0b88337066a3d641fd8430888b0914415444386360cd4702443f8af621f490384e6886f1f8418d831d0bd510d626086e488633d6418a8e7700220cd49308e5a885b3da484a8168884b13dc8834419866a0c6c7954411802a220c37543ff980e0a6c64743fd82c60cd419b85ea87f70a246db4277802a03541ec92f3250e09da1b2c365066e0c747a143659d1e0c7c74043078fda0a6c70142dd93f602f4596429584de0d9213dc361054616aa0c5c397031509be26d857c84cf174419b8f1084570a6c431418f991e0a2c654418b8cf2185414d865a82f33bcc18f8f0a82eb004c0558d17209a05c63cf87e081ab035445940d984ce09ba028c213041e4a3c02840d5802602ac2e685c90b8616ec43c82eb1125033e00a82132335009690d822b00961cb200ecb3f150e004c05582eb1609005645a80130156007400380150b8e16e401290c503f61d5c3bf8579031632043318294804b22d4009801d000e033c1ff85c707fa16e4012876f0cc60364396402587f647640128ff6803b007406783ff07fa234c8c18a20804f05e41834025824a1d5a00ec01d1086007408780d5031e22d40098771004e404401288ce81ab033c00e888501aa211c45b80130a3e1dc49ab8175072a0e4c13d802681ab233c00e88950a7a33b406a8837106621040d083d3018e404416e40d5819e007408788b50026147c3b89357072a0e4c013827b004b009442c40278026171c2dc92390cc61042011c24b02e1007645a886f0b8e004c0118281002a035420c84110b8e004c0118281002a16e48d38233112a009c00a85c1003a023c1238d81003a17041238015004e023c3bf8ced0cea342441044198b8e004c0118281002a035405585b90eae077411793c68823004c05580150b721cb46e780db0465009e20c90e7116a004c05584190822033c2c48ce5002a172c0138023003a2164467882f114e031c0349019016e110c8a488d7062a227c0bc83d11b920ee418e81ce88431bc49bf441990de07b40f588b100d2213a1fdc3fb07fe4e8a208c0150046035406b80131efe22c4437806910b10ad615a90d487e744bc1ae425b84b63eda174c21323490b961748ecd05ca38b2174c2e905c238ba1b4c6cd052f0dc41c7836e851f0e845fe4263851e314a104c2871b72133c6fb41a1a046163c0d0820904c605bc12042638026408c10480ab05da1f8a104c3f307aa06840c080c70026082429786c32066220c1b8853f03ea465400980c714ee131405582630fb21d140d7856f00d202dc0e281b105e228ba131c56f035e1fc45ee8ab0835f2f7448941a187e60f541b490230ade01a4063801301560fbc1db80db02b61b0c819852d15520f1437488830c2e06bc422896f1382173c28e81a10e8a1f642c884b9096627244e7866b038506860d8856f038a068405a857b117e117424441afa04615bc03481af052e098a0d7d03307aa15bc0638a87113e2d042e78079035e2d1c2c48461220a19ac2868ac3094d0a5e14b859682b7163c0ad930108170e0456343f393d6004c05582eb13f1068605e81a11fe50f7e6e582991b8905be0fa93ce824313142bd80d12579033698f89ff0ee9004e1f991a707aa033400983df07e6036c28f89d516d60dec56640cd87e6004c22383f301b6004c09091a70a3e0f2c20580c707aa1aa47c180cd02de1b8c314862d05ba104420c8a2f06f6292a20cc4c702e60c1c25988c515822ea2208cb6306f62ac216ec96f259e0b72205c01307e6) (ReplayFast.packedGroup 6 0x38e2d585b101aa001c00980e30a4a124c64140e380260c0c0628027010a06141f18195081a29c415e800701c619940878675265e061404280270b5629c42d880c506060af40038013154a320c5c184710d06094c1b989ed21763b4a071c013060603140428185081a19d42d580d5036e25cc0718625072a0ed40ee82d31625103676b8ee710560b2453a43e38026009c06282bd01b6001c0b482050402043c4b9840d07c604dc0ed85fd0255103606a80070026149464143e3818a25cc2c68185010a0c0c15e80070026320c1b9c5ab0b620354161837309ee1a7c20643738c4a18346f28ee710562f6478641858c2e0c0c0098184825f004c55240f7a486496c7e240ab81aa010c5e285bf22ae49d4055408d81aa01b4045861312ba1a1c27b408b8032003426b86b10a7605aa042c01304be2a92013c08501aa009c2928a710606004c0e2903100ba10545058b91029a398c18d8e7c810b009c06a812f0d3e1baa013c027018a004c00389731905009e18181c5000e004c013820101f1009e097836b06060354009802703020214292853b13c22fdc552408583020dac06d8007240e1ac4343852f010a25741b983e319050216003858b1905009e1818013079a29c418182bd002603540e280071cca115c04680850f1a022c013849d1056461433a84991706026c07b846288af04ac6208aa504a6115a1e6c1c5000e080c07c412f81aa16ac2d88013025e038c249851f265d04be097853b01aa1494840840c825f004c1e6812e881b16ac27b83950d210f36003840e825f0c0c0e2800700260804097402794ea10344f18a2715122a6c54c83cd004d04be0978cd71cad1bd6345933c8ddb16ac06a93290d163f44375c52d015513ae06a84930e0613ac8a946df872a0ed2332c2031b8a2e0c50580b9128117662ae9317076911c606a80070cfe18b42578c830dda30b2206c00715410b7602e8ee284db3f6c2f885ae839b18fc2d741c5800e071406d8b4c838b036c59f80db1402071423886df01b6494c332867104da24bc0e68b4684db071480b850b09f6494c338866501b603541ec8409018e131416e90190342004c0b7840d0dd619d42ec92ad04da22e41bf8a848dd713ec2068a6d0315103632e87c30d0107160d080db1662036c0e2816f0819071606d8a0105ba036c49784710dbe06c42b7801301b60edc05b81c50e863e6497b9161160d0b760d082dc88e3036c0348a0088b31164238864d03111b7e06d8a44835b06b41c542c38a2a0b0a36ec5f3045e29c2207ca0b00d22e4a1a9c35315ae4382141c0ed1f2503ee77282891bc500562bd840f08b603ec92c8589072a07d400a92d482a314b4354815081530a0c0544025850600921fdc28307f510461418bda8157104405546cb850648b2174c2e90155033614180cc8d8b4c1c055427384e602aa0c9c283032509f613e80aa82b30564055415185060542009c013015503b614180ec843f0a0c10f44278506109a35dc28317e510a614184288d730a0c8d546b785064c7220ec28308391a9e14191088d430a0c5914239847202aa34ec2831571149629280aa8d370a0c38d46998506266234bc90701551a1646680aa8cf70a0c978467985061ffa31bc2830c6d19de141873c8ccf0a0c3cc466385061daa330c2830edd197e141922a8cb70a0c8f045a5850616921c5c2830715187e141861e8cb30a0c56d44f789ee02aa325c2830f5d19261418af28c870a0c9a246418506262a1e4c283079118c61418da88c570a0c868461b850648ba308c28322e9183e14186488c0f21c40554601850649822f5c2832531032606480aa8bcb0a0c60e429185060a422ecc283242d175e1418c808bab0a0c8cb45d38506486a2e7c28323f1172e1418f9a8b8f0a0c82645c185062b622ddc2831b4116e61418f8885770aec0554233850608ca15ec2bd01550ade15b80aa855b0ab405542b1856202aa117c283045d16c632c80aa8b5f0a0c33140dd85060372140c283050116ae32f80aa87830a0c1e040d381a602aa054d109054a18742bd80a88b530d241a382088833004c05584e50831168e0158287050a32522d0c30906ad15c62b8859f853e0a1c6a94571853e0a1c0c88db8883303a4116c22d053e0a8470c8e1f099e3702104c73304121cec1448e71099e3cba104c29f041109ee20c8edd063e3baa116c73b05463a147a584cf1ea5077e00282f10269009611680248317062c00980ab025a004c055818b01b6373c31b81df04f6056c0b785e3278a15c42c881a1134629141bd8afc84f7004c055896507b2405c2f19129244a0d84598414981d205240a6896283bf004c055818b1b9e18dc0ad80db063a0cdc9128f110b3e48420c5c15b0026167c0ef83970722036c00980ab04f6062c14e80130156036c13d83070b420d8416e45a18536385216ec0db166109ee3f6831d04f6379c784836105b909ee13d8b308b3f06842b84591950e26040a289ea8b0b28740a28583a60227522b9c2492485056e0b780db02b608ae5008963070227aa0adc0db002602ac0b78573045615c40ad80d5018e14b41e288830d0219f431484f38c8a085a0adc16f02b508ae06d816f002602ac929866903be0a0411e822b09e515fe00981de8ae7373c82685d08ae315c41e78acc8ae3036c1e7816f13aa0f3c1c08b4c8243)))) (q (q (q (ReplayFast.packedGroup 6 0x10047e389ec81df00c40fe801701de05c42ce81158a9e4b9a077c1fd128202b461e9001253e473c179883102a5030e17f8e29022a35ca035c60f0cc213e42ce4031802e001c009860f21a6198407484f90856108c2ce89f303f2129c32285d5001e48f420b93bf0d0216bc2f980310bde49143c286d311da10ec39d4017800e01ac009860f277e434c33080e909f210ac211859d13e6402c0fc80ef094e175491e80170186106404f869311fa23bc3b388e080d7001c03580c3023a02b48f581590cea060a08ec11d02f2129208ec50d00d6030c00380ef02b2003c42591df09f201242ce81a903f903be33a80a8818703bc08e406ba4be01ac30785e50cc210ac4f9810280d701ac2f68213030a01149a880c3039a3dbc62541cd9ed603945744185a4be040e04f89408187084c29980a90c8a150a035c0ad020601ac88291eb253e082c2f68213269e030c0c280370cf906162f687eb0a661522061c531095e214c0618f8e83073aa40bcc54f02e3165440d906e82bf126c411415b862604f20a9ca9909762a6a0a0c3df053e2f8208ec007263e03349df804d214904660af86b081df18fc2f385ae818707f43519390815312a425384f92321029603489e2813f027c2d68152814307140038584813f16b404f407d8baa19fa02bc007240900de30184f280671b0c218402d81524efa013cb5b00d2280a001c0a11a2e0c5c01680330bf604dc00181690a5a438c01380430a8e00dc09f845501aa0f1416d852302b605d432a81cc806f00cc68b802d00860c5c124808e806700b40138d1721c605bc0cd8d17062e02940d58170800700b40018d170066066c74a4033805a009c00190e3000e345c18b8e95047a00cc01b81ff025205c434d87ec806f0c5c68b804321c6151c11e816907d617f406a81ef0306187c88b808d09be23b2019c38507062602016c02721c60f048718003004e00b402b8d17062e3bec6bc81790e3e00cc912861502de05a426f854708aa0e7c36a821f1de211ec21c8ba2806700cc01b85c6806709a4233847f1de217840198439080a1ea439281411c62196474a405782e21fb4324812a805b000c0bc8d79023e09a40138efb1a2e11548718317014a02340b887ed073a00b46ec8ef123961364136402d873a00b408f8467073e11d477885e1087210140c287a9091e1c9403e933300ae0c0471840a58d4e4efc30e823d014e137c1e18389244902861b68026806f05bc1f34027a1c600dc04682b104f6345c0018efb01423bd4013825304d23b3c1dd8d78804f438c158827b1df6009c77b85db1a2e030c76780a5059a0b2c7188e95047e3bba061c2c9014b029438e878105e902960138ef7014a043c17b8f410eed02860138ef70c6a176c13586d701863be40508ecf0592096c2ff87688143009c77b80a1021e4a0c15c8e308143009c77b80a50fde3ee405092831c6102960138ef70c6a004c003865108ce448c71882bf0149030e13586350bb60b3c12887e50fce1e6c7dc87d10f02028432882f71c62119c0879122814b3a541028d78806f438c00180271dee004c77d80071a2e1b540bc846d023a0cec3fa87f70e3a1e3c7d787810e1a030c17e806904d23a546018d788007000c04690e30536009c6b0831b066a345c00980a5006e001c08c8ebb040a365201bc5df04be00dc87240a58bbe097c01b810f21c9000e871829b004e3584009831b066a001c68b831705621c7c13d825f0006029408780ef1c7e049475d40ef859a0aac7e140a5a2463d5405283711c7e08f40be82bf03c2066c6ca40038536438c23380271ac20ac413d863504be177c32882790fe6000c7d380ee86e3080c75d429b86360cd422a90e305361c7c14e82851e863cac15a839d073e3ffa1b6c3c121c50c0e181833506363432181ccb1063e324a046c44301190a6e14d84428157036c29d818106d61b0c0e28297060645347ec80ab00864d34071895c8607016c0c086c306da036c29d836b0026001c10182c5060628a4552436ba53603cc0d4430383020a5c1b6805b058a06a418282a512b90b16094830481570e3c36180130a76036c8a68fd9058a38ac05542bda42215ac9c6412f872a0ba41da40e398e20c6c63e405b804e016c06d86ec815706041b88bdd1549016e06a85ab0156102402d8007002620e2062c52f1a0242ec82440639396271425689bc80b7009c06a805b09ee1a2c346801300c64254042caa5010a0712055c38f004d02161c089b880c7018c036c0070026320a02dc063000e004c02d40638cea16ac2d880d505b9009e2d585b101aa038c0318493004e19d4304848b0e05009e03180130606031404285ab0b62009c036408d9bb60c7c6f5406d838a036c275827b16260b3c77c831f1e25009e03180130606031404280e3057a009c2d580db01aa147c1b5808d20464372031c12f0026001c181808501c6009c2d585b101b601b4134808b0086018c3c680ab190649d47ef408b84d635fa036c0db01aa30540a58c43099201b4287885101162f72102c19b04090af62c58589191e3e5465682cf1625061623583ac81c70614042830301c63a6c06a85b10b5619d415e82dd89264cba15ec675010a009c2d58a710b62031418180db01aa001c0098aa519062e0c589847116f23b542928625085a42ec25c84f70d3e2e3416e82c91da5) (ReplayFast.packedGroup 6 0x22c02c801301da10442d7827b0306036c35a852d0c7203541f5840915ea071400380570c5a025c072819b086e48440d08107043237a41788652820f243c55e8acf097a0aba02bc01300b20fac57a81c501b61ba428386c300ae111421b800508c248440f58107020206d202bc19b00ae112a13dc08b002604c4031807d00b216bc31c80db01aa0fac2048af5082207140038163011a0fec19b833503420c3c6db8de90bfa188413d408b8bde179c2f985b700fa04c4031801300b2058c00380db038a0cdc04683fb066a1954811830f1b6e17f404542af8dfa386a041c0831292284a155c6550b5d01f603e8013026207e431f85af0bde17c469685f3000e097c91e825080fb18fc031801300fa0aac0e282b3072e16bc2f985e70caa2bb4476808c855718fc00993c3002618fc31882aa85330a645ff42ab87de004c031801b0f0a0cc400e83a106ad01f631f847300fa18fc32a847280fb17bc2f385f30b6601f41f7923707aa0914155407d802605bc06d81c5072e345c11e807c8117022c56342ab90562b1a044c25f011204ec871801c8357324c0014131826206ac098863f002616bc2f98063028104c61fb813100c61242098c0db00c6004c300804502622532031c01305564efc094806307ed0aae4458013277e05bc33b80630cce02d41e780ed08220abc1fb83ef003607bc1e5819f0556092c13a8259130227ac0c8888d077a28ba155c01303422b3412382aa855f18fc15a8217009217bc12f42ab84b209d214dc01300360a0e1dc8a1c833f0a640cf4175800e2b32031c0db2386016c0e293bf02de171c03183970566345a031c05b277e18dc20881c501b605bc2e391c300c633c40ba83150cce03b414182470d550a0e02d84110c6e036c9df816f038a470c0318175062a408c003827d8816160a031c05b08224efc06d816f0b8e470c0e28179250e17bc31d8639204a0e2499e855300c60ed41f580f880c7016c20880db277e05bc31b8179250e18e481293190a5a18f48e183150d86018c374427b8dfa2b3a13cc2851ced018e13c866701b6171c9df81c5000e0dd41c0827b07ea0494253814b1daa0bac03181a1131909ee0e283eb071e03e213cc66701b6171c9df80b5038a2af44f58591130215d41bb827907960f5c1ea83bd144909e61fa8125029629fc1698e3b050a39ca136c0db15ea03ec55e89eb0b2202f46dc82851b6d03ee0e2800704320dd41c080fb12c609b40d089a90972269a136c9c513ae02f417142658bde481c8a98fff0821097e1ae890b0039096e1d283a31ffd020e4a4808284a7183c460411b82360f1a08fc63f2785046e12d800703e607ec03980130236005c31f92370b5e0a0c2f3867e82370abc86981fb00e6004c9df81f303f2001c02c912f04a6179408f825f05123cbc7988d8b04d2046a12fc0590026094c2f289f51aaa1b54134834c823f07ec0398013277e001c02c82530bca0abc0f981f90b3e0a7c1438df90daa09a408f834c84a7097c14f825284bf2cbc14486d91e65094e143825284b707ec0398013277e001c0f9872d002e19f43af8645246e19ca129c6d91bf5094631f815884731adc2db8f58844f1a6c0079290843f17bc23f86f4817f14cc8cf80bf21a61ad499483d52429085603993be82bf17340af408b84d2022a07ac1f301e900fe18b803e825b04b400942058772282a0fec4290025078620e801283ab04948914037842600da0e8c5b10471060e1e4805a82f318c402d41598502004a099c2150d16085a078c5b70a91037e55b894f11f603c449240998aa21e1a039c0731efe02644ac809901be01cc4a08f6506fe0e1449a9177125d026604c80df0af243140ac81331416434c4548b1307a6475c3a686230daa225a099c579218a166c52b409980e602642bc895b218a2e6206fc0df00e615e4951915111c101ce099807305f60f6a099cf65013214a413e409d85be027409989b68227282c1dc8b3e81bf458c4dc4073a18601cc087845b0af2434c2ca84f912f501ce04c85791efe1654861853500e629ac5dc8bc3174a11044ed40739efe430c2bc85950a6a075408780df055e060c0bc811307a601cc0d881d1016e1d343a281c104c907565938a3f163e2c542208992839b0bb40094179821e05e464e41858e5a17ac8e941838af2165429a91d9002607f20bcc8af196902667b284fb202e02647b284fb0af2444c0b8409982b23d9429a8579218a02620accf7f0af243145ca411d93d23ef430340ef8c120752035c06b194e0a8464a406b85320a7468c4031802e01ac869803121ce14cc7bf81ed02d203bc2858423115a0474113815900ba3a2a0acc94102a72e0c25d8b78823b05a44fe892b16762cdc59a8bcf064612ec74540ef802e00c487390eb0a9e153429985870426198425281db0a22135429286290d0100c600b806b205600c2035c01303e601aa018cb3f172a0e144dc4017802e15e40b8845b00263d9427c8660802f00c400b90d31721005e08e801681cf126c371401781de00c400b8f9114ae2e545058b991706250458989e50172039c1e9909f16f20fa425d8e492492384a08ec4cd01de14d401880171f22146452b8a0b17322e0c4a08b1317ce06c405c833d272e2cfc3a6874f0e8a188c3ce9079027e0474268869302a62de430c8aa482a714d41f98fc6823b)) (q (ReplayFast.packedGroup 6 0x1c19941ab838a036c133802d1191040e095810282770d94151813b07b9000e0d58e9f06360c0c00141b5896206d20f9c1f324fa1fb4151831d10c507ce14e831b060d06ae19a831f035507ae0e280e905261a540638a1e82770cdc18e8e04806719040e2803302761acc14583371c3d04ee3208033038a1b2419b8db88067071414482a3062e3cfc19b8e750d6e16dc2d28f3d23660c7c7948f5902761694027862b10c205b401983c311da05bc1e041ad87220e5c1ce81ac839f02e42ba89ab224e100c0fb41cb9106085a0decf670e0a18e424941b58aea02e456f8acb027e1ecc58041af8d02312c33e41a18a6a42b2047c0d906aa0072032c045012e023c2988064832717b46664185811208ec00e418380e6006a0bcc6f11905054e29d8542829f0d5c00e4145801e08ba09ac48915460de454440a58406029455041318656370208bc057122903d602b894281bf0f3c0398013277e3f547c88109010e046c06f8073000a004c00388ed002636cc1508dae817f4d44374407d80fa0a7c17340bb8c8a18e43be40878d7e14cc00386f1264e19b433480bb204640640438941273208c205dc15f0b2a154c650849b092e47da043d18700e63e4435f939d0de2406452b815314162e2c5c18b13036213ba041c8f100af250437b808300ae021c1204083806a238202bc0570176020c0f9848c810702ec47e90d300e623bc4a981470a3606c40098083100a279496440bb80ae007441683f10865015e02b80bb00ae001c47e81f307ed02ee47788fd00d2255202bc01302e602ec02b8f8b11de0ee40a280bf126a0f440e78954817f06844aa4057817600d400986f7017e23bc44683b90b2e0f4c02b40bf862e001c7c7895302d24efc4778083246102ee01a81cb03fe0c5c00980bf00e600149df8007062e004c1f7884d07961a741bb89531156239a01ec0050cf900d60098035007a064c07a81a1003a02ec49a40f5807a00d400981930a5e369c26288eb125a08a407a81810d86427c14b864b035d041e00293bf119103d601a8da7002600f40c9892d126602ee1ba8912807b00d46d3803c810f046c4ac403d8dee090201ac0350db6255201ac0c711dd00ae1d083ee80030004262912f0056036c31582b7007900ae26280010bf2132401580350c5a1ab201ac02b098a00042fc84c90a0213d437486ac805700d4015800106123f9201ac02b262e0d1c0438035098a000428192571f0214043ac80130139021e00092330a0213d4373801301762e5201ec55b0a9a1b12015c4c5000244bc01a855b0a9a1b142ae80350abe00aa01ad233000100ae15683b2800303d408380db00020d1c043802b002600d41568342806b19345c1803d006a303201ec46908de3042015c107010e004c00083470a02140c08b836f007a00ac1058aa504d609a469c83bb17d900f62ae855f020e00041a380db0079045e0838001068e036c2af855d0766041c043801300020d1c1058d03022e101c664411789fe13d4621878d08a5021e27a808709fe1132043c001009e17b4117403d84e20eca000c55d0abe041c043834901b60ecc09881070002021c2fb84ff09ea05e40c28bf9007a305c192844c807b303401e842f099213fc27a82a10bba1134608803708d2306c20287171855021e09a810701b6053c6118117041e132c27f84f5089e11342f28086822f041c06d820f098a13fc27a8953089e344c7138117186d053e09a817900560a1c0a7417981ea3fb20a7c135041e004c15d82ad0ab6132427f854d09ea113431684af0dde16546414087810e032209ac107026a06d40c18178826b041c0a780f5000a036c2628134830b036c61d414f820e036c262814f0026061409ac1351722060e0008182830b131450d810702f2060c000810682f3000460f414f82f206d4611814f030a0aa460f41b5898a286a0bcc4c5026a06140748178830b308c0a782a903072fe42678c0c82f313145c84107820e04c209acc6d183e06f4690413189ea13fc227410789fe13d49a8844c81f700ac1448287181103d62ad84ff0a9a13d42418485089e11342f282ba80fb0a64173406387fe0a142244005800a004c04180f5000a01f40988063002605bc0fd8107017a03ec02c85f3046601140098185003608a42b8899a81f7004c07a85d3002604c41f58005020e02f40b780f500fa018c57a81350bde05e40c182770c72409407d8abc826b004c031807d026210440e28005020e02f40fd80f507f606845d6410782de08ac07ac131000a03d40fd80db00260a7c00d40f58106004a045c0db0b520162002c01301160014070c6390b5d00160458013000a08bc2e980db01da1aec03e80630026003412380f501c2041c1438dee820f004c0838cc504b2167a083c2e114fd03d66ff8d531bda096416a8a7e81c30a1c707405791ca248c0d0806902690016031813100fa022c0098059000e036c0e283eb01aa03b420885af15ea102431c827b03061ad4296805701c203d43168621020e068400289eb00d2041a07ac6e90d86111400289eb01ea01a45d940e180c601f4098805907d607bc812816f00262bd402c80db000e0edc09580fb01c200144f589810b22068444682351459015e031813100fa022c02c80130b5e09ec0c1863901b603541f5840900ae05bc812857304d9015e031813100fa) (ReplayFast.packedGroup 6 0x34e2bd84c51a020c0c23a408d872e009c06d85eb0186071400381690d6205bc380808c81870e7c00280d5072219740de4027804e190405b80c30022036c06a81c5072e0e441ce821903e605a426283c509b614b435288830a7103166238a668187071406d8397073e009c35892870c82131405b81f3054e136c1c540b78b7619f2057c16f000e014e2c184131891009e0138397038a1fec0138397038a345c05385c101b61a9c0b781690af601240b282a5004e0e5c0e2830300a5009e06d80af00260e5c0e280270d7204ea057c3c1015701b4052c013010b0044042407794ae2e645c88b1314162f244dc405780ae256a021c0a500e6035400380ab082203b402185f1042e18fc02c870f216e0e22021c07301561044052800700ee016402190d32631010e0398d2d0cf2010a03bc07701570294003877d109a02bc024804d015502be053807301b902ae052800715aa010c2c086810ebe18a4099808e814b192c30d86e281071fe439640778c7e01cc1554035806a0f1a029c01f0c1e16e40dc8566806b434c0fc816900a601dc01a80130466003c308862b01d2001c0418035002608cc007858102b1020e0098251045901de01a801300a6184402ec00700e60014396405383f205a4003825f03f205a401a80072652023a01ac053000e00d4009869d079e01cc00e811b07ee07e407493bf11da05a49188a1e80a7064c01ac03501aa16cc2db809a8087001c12f403580260f3c10a8007109900b64118216804f036c365401983f61a02008c02701b6004429d802d03020dac84f86c3006a1a2c06a80ab052e0e5c1e0860902de026c46484270295004601680db004e484400891f1072e00640b783c100b648440bd856b0a760af416281a8803300b406d8027242205ec00880190ad614ec02e802d01b6009c908801123e20e5c34580d50086004c93d861f0d82026c4644043805a036c0138035000e080c15e4035805a036c01380431a920e3c29d92110ad600d400383f901ca014c99485f5077e2a72029c17d006a00b42c680db004e010c98b92110022001c29d856b1a920e3c1fc825721820f0406a86a50586074454e4043804e036c0aa9386806b009c01680db01fa07a415e40278086009c0b780351549010e013816f005a03f41e080aa806b0b1c0e2402781b6009c0418111005a004c30d8043020a014c01a80770345020e06d802d004e004c30d80430a76220c06a869f0d4a085c1ca809b014a06a40bf8082814b131400984db038a029413f81ad0d4e0a9a052c8c9244a197c18d818e8137145c002408381b6035429d8883008606a411283950a1200b401380130c36071434f84950d42026a01ac01301b61874353803501060bc44f5403581d2004c0e28007018e00d416880b70e8618847cc8a2d159e458454940278a76220c01683c1004e09147e9907b0155009e01680070a76010c1fc929b064e009c0e2800704062a9416c81351625026e00281f2806b00d417c40438a76220c5e2832701b600b40798053038a010c04d862d00ee069c81e804102fa0f3400983f5072210da03bc05300ee02943278b12814b014c0e2801307d6401c0ef821c80ef001c03b409b800e036c4bc835900ef029408b81cd14fd010e01680d500860d44818404381b6010c9a6819b032e14ec4418bc5005a03cc06a80e5065205b435284db072a01dc12b8359154a004c35381ad278d01de07181c480a7036c06a81c5000e1afc26386712032444c4a0820302120cb407c80c30086065c01680db0b161afc93d85e90a82095a016c053002600b40b782f105d6249a016c0db00a61b8c84a86bd2106334c0b7803b0a7600b418a8f590032004402ecee1035100b606d80130dc6192c36084250c52071468b81170026036c06a89eb072a02dc016808c80a701dc371805d00a60f0401d853b01aa07140039081096a18a43168a0b072a451c04d82030005026e06a821703a20ba40038b7900b60c1405a80d31706223404d80af172203142a983e9025d01de01d8027838a001c5528375004d0176371862d072e00ec1cc80530782016c29d80db060a01740268d71083611dc271847d084a1a3a02ec0db007601747dd83c51eb101761e0839700a6016c182805d08ce034c1c792f301ea036c1e0839700a6016c1828bd30c5a0e640e28aa514162de45c88077029a06243e381e703ed06266b18d651ade35a410d82cb0fa9017606d83c1072e014c02d830517a618b401d8243038a2a945058b9100ba0534737824d1cc5014e1e0805b0a76071406d83671fca014c5528a0b210240bc24381890dc64d4403d84e5172201740a68d6b04aa39ba0c4c03b0a76036c125932d00324d3c6eb40538a760f0402d80530dc6036c7f28367000e01ec27284870af9014e06d80d50a76282c84083c100b607141a08b91029a1b8c2f6934f0c5a0e545bc9147042e07440298b8303122e2a029c45d00a502be0e283b7029a100c057912684d72a94340888b105509a61438d9084c70f5c1d54247868e4baa11dc0130476022e04580e8847715ec2744237814e43da019c641038a04ec1cb803283cb079490480f8846b127436f415587c205f42c681548463036c5e98d011ff908ae29d817d06d508660e282a7072e098a09ac23716bd01b6009806d038a408c09a41fb809617b411941f7838a))) (q (q (ReplayFast.packedGroup 6 0x4a015c003002618ac56b82390412089c116401b8056006c00e402b800602bc015872c8037000c00980af00360a8405d86b9053e04c205dc0030026006c2e580a4815f000c009862b000a17ac21f857b19d2139c343801d202e0a6a055c283002502961978319053e36ea050c00307ed026e1508268811b2dac4ea837f17810226010835480af022404680df00ad023607a8087127d022608d8940810b232c86e406d80061df2031c5e9026500fe039811e8073000c0c14021800617bc2e5802100b2309403e863f0b5e00fc0fe8039118200ca01cc00300c601b401c907480db0d2c22f40398006172c010803f00b218fc2f785af00c601cc028815907b2187491e803902de050a031c0030b96008402c863f0bde16bc14084dd09b608da01fc0030b96008402c863f0bde16bc039801b00a2081400e869b0072320c5ca82dd0db219d4922403982a600e2010c03f0b96172401085ef0b5e01cc35380030426006c108827511660fdc094819f04b221e201fc0030bde172c01f8063009232945fe806d0c76195c33d93bf01ba09bc26d9399247901b600185cb17fa17bc01f8063042e1a24343808500da1a8c24d85af00e63ffc09c92d902de320c5ca87030db219d492340858cbe12042d7406d800600742f7803f042e1a242e58bfd00c601242d780731ffe006c2a3816f0409018e00184c90b46084c31f8216807f000c2e58ca501da2ff42d18073003603bc13a803f22ae169c0b084d700c619d4313860501ee067c12c8aa524a62b1a031c0ef0cfe20ac3368ac6807f000c07686250cfe19b42e580ef00e6170c2de85ef0d26018c3548153247a20ac353826b130227ac22380e9007e1d9c53340638c4a17bc2e185bd0a2a16fc98c84d70dd1016e00180888067000c1f740278006097a011c00321c6053a008c0110dc50066001801a8023000c008829104be035431480191ed20f1428a80030efa02ec05381c30b81006600180110522097c044801900060044148877d0c52097c024802306ae0c3401b867c8047000c044825f030a1e840b5401980764b62008c67d000618a4396884d0c8a1a62006c0031099001e39680038006001c02d80db0ba5001e00180db0e62004400980850d02004400980071906000c2f68011056e004c06d80d50de210247f7934f0c5e0034007822107ca04340814011800600442d286808023000c06d80190065000e001806d014a000e0018023004e0f040b781068007008c00880db0006018c903810480c7008c01381c5078205bc03187d31e220e6c19a818f0355018e1e080230022000c01381c501b6001c32b865d01f22874055806307f602341ea80d500060f04011809b03020da436683f501420672055c3c102de004401381c501b611fc30f84811a0203a40f59219029a09e473540a1804e036c28185010abe1764077829680070f0437985c5099216dc0118011004e001c0b780f90006154c2ac8399072606ec1fa80ab011a02840ca86f9189102ae00881c501b6197c06081191a2d02863f0836115e9000e2db8023002203e46a486f30992009c0038003071e1a2c1888c4901422324031816308ea030a050c011000e28740b781c50142152c055847f1a0208c407481eb029a31ba055c027038a178c1bc91be8143009c7ff81aa8007008c00886f30992009c0e280db076a0fac09693c70006038c1324023804e036c06a800701a60f040508049054a3fec7fe81690b8e09242a3861f026e02ac0fa80af0b6e16fc2e280f9046a0fac1ea8c5d0ce6008a057c3c10142034c06d8ffd02d2171c7fd861f054a01242a38137015603942d980ef01f20da405740e58782034c06d80a10b8e3fec7fe8169054a01242a38137015603942bd802701aa071404d853f23ce1f4a072c57b01b603540e285550606455c26e853c8157009c0e280ab0aae038c1f583b481570f1429680d505b6148a050c3c101a6035405580050cba11fc32b80a110fa15b428a80fd01d2001c8e280e481fb0014240847901b60e6c07e8399086903960e28d170d260392050c0050cba03e40e280db000e02842c1810907d60792084c007143a0014240847f016a071406d83b7037e1d1c3e481090a56138410f928906ee3122084c0e903d6225a055c027038a036c13382e50ba20c74912868b015604168f386ae81570f040e2814901b60f0401381c5063a48941cc839b07ea034c06a80070a5a04140ff818b015605745148590820b16340f786a081a7009c46481c501b6001c1e080050cae197407c808d02d2034c13e408d804e23240e28437011a0ff207ec21f000903e606a83d9081103ce30586ce81870f0c0f540ab82520fd2046c0db2412034c9944027804e02aa033c6292652288a013c3c1004e32940468067004e030c0e28007158e0bc41c0824102de160a033c027000a19741cb863f01b603540e280070022174c0338d170d26034c07491c501cb03940748011038a0edc1c082f112c62384063880b03620482072c9eb018e05d2069c0d501a5023601380050c7e036c06a808d0cba00440b480d3878a14b40e5408d804e0e7c002863f011a13142bd80d30b1a0e2a069c02701b6034c0b7823d0d35034e0138005011a15ec1c883f5072e036c2f5839f073a071400381ff01a613740728555090903960138005073e15ec262863f0715) (ReplayFast.packedGroup 6 0x1cc27881dd03b2015c020809e80c3007c03991cf21a64aec33f859509f200fc00184f520de00d42c3802700c232941d383a91a8a04ac00b83e118e901867c8807300b208fc25285610ac60106014907b09e2021201fc211041e009a001c66f0c72000a01ac67f0cde18e4039801f239e434c95d8035007e165427c80fd000713dc10b86630be6000a01fc5530aa200d433f866f01f2038c27b84d3194a00fc03e4035803e473c33f86390b6e00d402080e301be329400b806b062204ac0e480268083154c2a884c91f22161c0208fe30092078c2c985110d7a1b1c07980c2809313f40ed859c8083154c2a7820c806b19fc31c906f0b2a13e427e8035008247fc25240418b9a16dc039849f03ae128201ec4bb007900d6002859509f241bc26485cd0b6e01cc00f867f0cde161c0b88395006a158c2528125008202ec18881c9011101062db863900d6018401340359a8a034c652812a8053001406080d306220fa2013cd090025007e00f8035008201cc2d582150252167406e84f9192d007e0398049003e16c42d590d315f600a404b85350f4a16540cd854f004e023c92c81328053007c2d5807321a62bec1038049041e0114105867f0cde13dc03285350f4a16540cc819b0052017c04940298aa6153c022820f01661294215815b0051007e00f807301c219fa00fc67f0bde17cc03e400f8c7e0a04324800f003e2ba203ec05901da042433186d30eda0172035c0730b5e082a024c071000a13c49cc90d31f2222a4046804f173200141e98a0b067226e201ac0350073048c094859d022a41ba01ad0d300e62bec486402380da008c05390d3004e01cc0248f55273222ea000c0010aa6157c2ac8565006a11fc32b92330716016201ac001197a48cc05b806c800348cc000803501ea003403e8474806b0004919805900e600d401c400188fa11fc000806b15ba48cc2dc806c80d748cc23f804d0199000623f809b00d613140008fbc8137001423f847708fa159c1ad862b01dd02360028b12811700145c140899062004a001c00308a20082041c1b707c20c24061407b800a320a02ec0051729014e2568458809f001452b4047800a26e201ec147039d00d6002800d0cba191c1098073006a103c0a98201025900e600281788007041c072843d033e000a01aca71002200e2019c005141500ae08681110dc100960028b8313da2e4405c814d1b7d00860028b7880270014552400981aa004c35f80870b160074210932725e619b433490310f461b9433a8063001214dc010816901b23f940128545090e119408840218dca018c19f802101b248640064021800a1b94115807b0a8a47c405f8cc702560fe2009c53b003a408c009401b800a2e4a009c005044500460898005806600d402e83a9074e011c027800507b200ac01e801b041e004c0108a1d0022020c2fb857d0982150c322867c804300840278005006a00cc1ea83d7079600ac01e801b02de004c4468053175a299c4ea808d017a020c5dd83bc80a7004c010803d009e0014019803500560f541ec801b02de031c02980838d52004202ec04f000a00f40034047806a00ac01e8047002615842b1860f0181013e01a802b007a011c02785610ac607f4060404f809e00d4015803d008e004c919824f01321212027c02b002648cc243803d8afe00d401e8083011203dc05a802102de004c00c8583018a2874055848d006604a41e583d5009e0174046408983c200aa041c88b005501762b783bc809f064404d402b805600d61e78020805700ac0278013006600d41af8005194a048412d808906ad013e019803506be00840b7801300b201f400683a104a2094c002800f003e15ec0b38354807b245c0104035804205bc009803307aa007408b896306ee281a015c01300da003405385ce804300ac00980330042046c1d083a3074a048403680591ffe0012010c08f004600840068049019900ae00980350bda08bc015800f02b2191401e804f002600d4148802b2466063424340358056013c01a808300ba1b7400782508107013c01a800500bb004c04186e3011617dc0a2403583c2013a015c04f03c2017402781e1006a0284107802b026207fc0038655000a195c0a94035802600d4365801a809f013c00980f70285013e0098073277e013c0398005002648cc32d85f724fe08bc007808b82b2001a027c013014201cc9df80052466196c07481f9023e001c027923d045e16d40ac4047808e00cc1d08006808f006c002801300660e841d183a501f604bc23a823a8057006c1a3801302a248cc00980330742022a00dc013003600740158019015e0a8405283310632172c7a140038006011a041c003010504c6001826281f7000c07d408f8006023a03ec00300f901ae001806a825f000c397412d8006050208ec0030239026600180988243000c2d1411f800608b2012c0030049014600180508237000c14740cd8006033208cc00304e5045e00182288223000c34b410d80061a12084c0030f09041e001828c820b000c9a141038006242a07ec0030fb903e60018ca081b3000c06c40f7800648da07ac003184903be001890281db000c92240e58006491a071c00324050166001805881bf000c83a40db80060a52069c0030761030e00183ae8183000c1d940bb80060eaa015c00301d2466401540af8ba6)) (q (ReplayFast.packedGroup 6 0x9c002939921a6011c454814700a6279401040058012001400d805d27320032004c029001200cc002801b000e01cc04580b90006009c02e8051009e06c45658adf07da06d43a187b3027e01c445481c11ee2130c28c8047080200fc29a81a1089e00d420f810a8013001400d802900ba00242bb88a90016008489081ed001b011c1c38012801700cc002801b00e6022c0018027096202e4058800b1612073a004c0050036001c039808b0006009c01484b100ba01442cc9067008e008429380750db2425c3d587b90fd20232003c001204600d4043805d06fa004a002c58f0003001c02e800120460012003c00101aa4c9c33686bf001219a40af849701cd000600d807b0002008406a856c8003035403d8019085e003425c84bf0966022c014802708b64bb492c800f0002004400380d10196148424e85cf06160264255400f802a0472003c0010022121c515865d000d003628e800d008e003c00b804f00820354046807b003200cc00893bb006a014401d909f06c6074c3528625042e0744013400f801e013c00bc0690065003e00680471152004c3a587d71f3201ec29d842f011a003c01992f7006a00ec84f81810d2618948288345027e022c0d4811d00e22f143218ed4801f010c046400d802601ec1bd803500f2003486387db070200749be88a90e8200cc034826102e6013a006c56f0065001e24d851500590016009837d0069000e0018005000e003c02b80390019003e0078021021e001c002800300e6008c46480172056007a011c5310846484c160401f821e001c002800300e64dbc8ef800c801f10bc0878007000a000c039800f121a23248158016801f10bc08793a70019001e012802121a600140018073000e144c29a88a9001a02d400f805709e2013c019808b008e00fc0d88984800f001c0018005001a029c01180250042434c03985950aa2154c2b4800f00ae005c7aa81a5003d003e0018681000e003c002800d0b7619ac05a842b0a1a19bc10984f101924e64015825d06160f2c09e813f009e00cc1de804680570074040813d00c6040a011c0050006003401185950b3a153c89b4023800600140068007001e19bc00b866b0b2a1674340854f094a077406f8063004500968698005000601cc21185312562214c026800c803f22a4005c033011600f40234007800a000c0364005800a015c022802b004a007c2a792590aee15442a6820f0006161c04f80070d0219f438880ad0062005c33585d70016040402480ff0232012c1a984fb05ad00169cc801f09e200ac012857700063e4400386810cfa06bc2f680370cd614cc07880050039011600f854f00aa1294215804480ab017c022c045005602549cc809280570094039801f0aee44bc2a78003084614c487c92b1089a017c02293510b3a001c1c68157019d0096039801f0aee44bc2a7802521f239fc95840258056009409290e7000606ba012c02b00e63fb400f854f094e19ac27892590aa6154410780031f220094340404b841e17b402a8216805701cc7f6804b277e035c051802a804b17b4012405581e218ca015c01f0a9e1294285850d09f2129c33592590a9a083c00186810bda085c02a80f1005501562f685870c65007e00f80030d010016002807680a300145cc4043800a193a020c005036500fe00289ec806b00145af4029800a2502013c005171500960148216803f419c8758c4b001f19f4001c005004a000c33a801f015207747c883e921a6003c01a93990a6a05c448c91eb004e05b48564035800a000c33a801f004a3e4405481dd001e434c03b801c801f00140078025000619d400f80a903ba3e441f4914b21a6179c1848035220a128c2b08563018201ac8ac85a0806b000c33a800f2296179c2c384f90a1a13fc319400f800a00940018675003e02a40ee8f9107d2434c875854f0aa2154c25180f90a1a00d4007834e806b1b0c29986250b0e010c033885109ed009606a8035004a009c00186750a9e128c21592590aa601cc8a590d3257602a42f3810501c616bc652806b015a015408c400f800619d4251850b24b2179c31f849b001d00d600180730cea02a400f81d500a200942a784a30a1649642a985510bce00fc9cc8035010100fe01285530aa200fc815801701a500fe00180730cea02a400f81d500a200942a784a30a1649642a9855121a6179c0b4803581a618fc007813301bd003e007882305d1009e0018675015201cc73f801f024e153c251842b2296024c04b80452056005c02c4025800619d400f914b0152165429a8025024e025a012c0030cea165427c84a30ac6158488290eb21a6179c07e80d3018632940358f9700b6009400280030b2a13e487585350cea128c2b084f10062020c04e4025800a000c2ca853521d601cc33a914b21a64aec0548171096e015404083090139007e2ce906f09f23062001c01f0cfe000c2a78025004e49c428240258006154c2a8801f007e00d433f866f0c72473c03990d3257617cc0358091042e00148698f9100e600a406d902b09e20f84186824700ae007401281c68007001400f803f006a19fc31c91cf00e6434c95d8f910b2a13e400185b700c201ac03283e900820c44946406580c241bc01a801f00e613c40ee805700de027a020c67f0b2a13e48378f910de60104014856325061292020c6f31f22) (q (ReplayFast.packedGroup 2 0xc013808d00e6022c4f88029096202e407581870f761f043da87371ee210040058021007e15dc2cc93b1008d002e1908b328013002c0048028801700cc046804f0362001436880010b1e001c38688170e4201cc0458003004e014456f83ed09da0bbc0f8802f02ee05cc03f400980660004039808b0006) (ReplayFast.packedGroup 0 0x33000a0004003800900a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30872 : (runProg 6 (evenMask 217) (s30872,get4 s30872 0) p30872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h28 h62 h64 h78 h84 h87 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u32 := (R u64 (R u28 (R u24 Z1643 24) 28) 64)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3845,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z826 u78 78),(R (R (R Z5125 u62 62) u78 78) u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1731,Z6044,Z1731,Z1731⟩,⟨(R u49 Z2588 49),Z6969,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z166,(R (R Z4362 u62 62) u126 126),Z166,Z166⟩,⟨(R Z1091 u87 87),(R (R Z5339 u84 84) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1989,(R Z6260 u16 16),Z1989,Z1989⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),Z7244,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z344,(R (R Z4785 u84 84) u87 87),Z344,Z344⟩,⟨(R Z1275 u29 29),(R Z5515 u87 87),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2233 107),Z6516,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3255,Z7456,Z3255,Z3255⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4950 u62 62) u84 84) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 Z1427 28),(R Z5765 u32 32),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6793,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3988 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z906,(R (R (R Z5192 u62 62) u78 78) u126 126),Z906,Z906⟩,⟨(R u43 Z1789 43),Z6096,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2653 u56 56),Z7044,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4476 u32 32),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1110 24),(R (R Z5377 u32 32) u84 84),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2041,(R Z6328 u104 104),Z2041,Z2041⟩,⟨Z2976,(R Z7307 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4816 u32 32) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1312,(R Z5574 u87 87),Z1312,Z1312⟩,⟨(R u43 Z2249 43),Z6594,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3353,Z7535,Z3353,Z3353⟩⟩,⟨⟨Z609,Z4988,Z609,Z609⟩,⟨(R u93 Z1503 93),(R (R Z5805 u62 62) u126 126),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u49 Z2491 49),(R Z6857 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4084 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,(R Z5237 u32 32),Z982,Z982⟩,⟨Z1859,Z6152,Z1859,Z1859⟩,⟨(R u113 Z2718 113),Z7138,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z270,Z4620,Z270,Z270⟩,⟨(R Z1143 u88 88),(R Z5398 u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2072 u56 56),Z6374,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u107 Z3033 107),(R Z7366 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z463,(R (R (R Z4866 u32 32) u62 62) u126 126),Z463,Z463⟩,⟨Z1338,(R (R Z5623 u62 62) u126 126),Z1338,Z1338⟩,⟨(R u45 Z2308 45),Z6682,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3434,Z7703,Z3434,Z3434⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5027 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1546 93),(R (R Z5866 u62 62) u126 126),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u113 Z2513 113),Z6913,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4206,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1001 24),Z5295,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1930 109),Z6206,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2776 120),Z7194,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z300,(R (R Z4749 u62 62) u126 126),Z300,Z300⟩,⟨Z1161,Z5448,Z1161,Z1161⟩,⟨Z2203,Z6424,Z2203,Z2203⟩,⟨(R Z3099 u128 128),Z7415,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z501,(R Z4915 u78 78),Z501,Z501⟩,⟨(R u28 Z1361 28),Z5674,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u109 Z2325 109),(R Z6748 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3498⟩,⟨⟨Z772,(R (R Z5076 u78 78) u84 84),Z772,Z772⟩,⟨(R u93 Z1610 93),Z5998,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2530 49),Z6939,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5151 u32 32) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,Z6066,Z1756,Z1756⟩,⟨(R u113 Z2605 113),(R Z7003 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z176,(R Z4376 u87 87),Z176,Z176⟩,⟨(R u24 Z1098 24),(R (R Z5353 u32 32) u84 84),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1993 u104 104),Z6294,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u113 Z2924 113),Z7263,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4791 u84 84),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1281 93),(R Z5526 u87 87),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u107 Z2237 107),Z6524,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3262 u128 128),Z7464,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4964 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u28 Z1435 28) u32 32),(R Z5771 u32 32),(R (R u28 Z1435 28) u32 32),(R (R u28 Z1435 28) u32 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6801,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4020,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z927,(R Z5200 u84 84),Z927,Z927⟩,⟨(R u107 Z1827 107),Z6110,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2665 120),(R (R Z7062 u16 16) u104 104),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4512,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1115,(R Z5383 u84 84),Z1115,Z1115⟩,⟨(R Z2047 u104 104),Z6336,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2988,(R Z7321 u16 16),Z2988,Z2988⟩⟩,⟨⟨Z390,(R Z4825 u87 87),Z390,Z390⟩,⟨Z1316,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1316,Z1316⟩,⟨(R u107 Z2269 107),Z6634,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3373,Z7584,Z3373,Z3373⟩⟩,⟨⟨(R Z615 u92 92),Z4994,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1507 93),(R (R Z5821 u62 62) u126 126),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u49 Z2496 49),(R Z6871 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4124 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z986 u84 84),(R Z5248 u32 32),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1879,Z6164,Z1879,Z1879⟩,⟨(R u113 Z2726 113),(R Z7146 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z276,(R (R Z4668 u62 62) u126 126),Z276,Z276⟩,⟨(R u24 Z1149 24),(R Z5405 u84 84),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6386,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),(R Z7374 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z475,Z4880,Z475,Z475⟩,⟨Z1342,Z5640,Z1342,Z1342⟩,⟨(R u45 Z2312 45),Z6696,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3458,Z7777,Z3458,Z3458⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z5034 u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1571 u78 78) u126 126),Z5960,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u113 Z2517 113),(R Z6921 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4232,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 (R u24 Z1006 24) 28),(R (R Z5310 u62 62) u126 126),(R u28 (R u24 Z1006 24) 28),(R u28 (R u24 Z1006 24) 28)⟩,⟨Z1955,Z6220,Z1955,Z1955⟩,⟨(R u120 Z2815 120),Z7199,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z309,(R (R Z4758 u32 32) u78 78),Z309,Z309⟩,⟨Z1167,Z5482,Z1167,Z1167⟩,⟨(R u43 Z2212 43),Z6432,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7419,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4927 u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1407 u92 92),(R (R Z5696 u62 62) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2329,Z6756,Z2329,Z2329⟩,Z3506⟩,⟨⟨Z808,(R (R Z5085 u78 78) u84 84),Z808,Z808⟩,⟨(R Z1623 u87 87),Z6010,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2550 113),Z6943,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5169 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,(R Z6078 u104 104),Z1775,Z1775⟩,⟨(R u113 Z2616 113),Z7007,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z189,(R Z4404 u87 87),Z189,Z189⟩,⟨Z1102,(R Z5357 u84 84),Z1102,Z1102⟩,⟨Z2006,Z6306,Z2006,Z2006⟩,⟨Z2942,(R Z7293 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z354,(R Z4796 u84 84),Z354,Z354⟩,⟨(R u93 Z1293 93),(R (R Z5548 u32 32) u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2241 107),Z6574,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3320,Z7484,Z3320,Z3320⟩⟩,⟨⟨(R u28 Z579 28),(R Z4973 u87 87),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u93 Z1494 93),(R (R (R Z5777 u32 32) u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2457 u16 16),Z6814,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z933 u84 84),(R Z5207 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1838,Z6118,Z1838,Z1838⟩,⟨Z2681,Z7071,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z239 65),(R Z4572 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1129,Z1129⟩,⟨Z2053,Z6344,Z2053,Z2053⟩,⟨(R Z2995 u126 126),(R (R Z7326 u16 16) u104 104),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4839 u32 32),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u28 Z1320 28),(R (R Z5596 u62 62) u126 126),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨(R u107 Z2273 107),(R Z6658 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3380,(R Z7599 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u45 Z622 45),(R Z5013 u32 32),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1516 93),(R (R Z5837 u62 62) u126 126),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2505 49),(R Z6895 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4156 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,(R Z5270 u32 32),Z992,Z992⟩,⟨(R Z1886 u104 104),Z6178,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R Z2757 u56 56),(R Z7175 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z286,Z4708,Z286,Z286⟩,⟨(R u24 Z1153 24),(R (R (R Z5415 u62 62) u84 84) u126 126),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2176,Z6394,Z2176,Z2176⟩,⟨Z3052,Z7402,Z3052,Z3052⟩⟩,⟨⟨Z483,(R (R Z4887 u62 62) u126 126),Z483,Z483⟩,⟨Z1352,(R (R Z5652 u62 62) u126 126),Z1352,Z1352⟩,⟨(R u109 Z2316 109),Z6716,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3464,Z7788,Z3464,Z3464⟩⟩,⟨⟨(R Z748 u16 16),Z5044,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1591,Z5972,Z1591,Z1591⟩,⟨Z2522,(R (R Z6926 u16 16) u104 104),Z2522,Z2522⟩,Z3719⟩⟩,⟨⟨⟨Z141,(R Z4264 u84 84),Z141,Z141⟩,⟨Z1042,(R (R (R Z5325 u62 62) u84 84) u126 126),Z1042,Z1042⟩,⟨Z1964,(R Z6236 u16 16),Z1964,Z1964⟩,⟨(R u120 Z2821 120),Z7218,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z320,(R Z4767 u78 78),Z320,Z320⟩,⟨(R u24 Z1213 24),Z5494,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u43 Z2224 43),Z6440,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7437,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z512,Z4936,Z512,Z512⟩,⟨(R Z1411 u92 92),(R Z5753 u32 32),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2334 45),(R Z6766 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3522⟩,⟨⟨Z812,(R Z5099 u78 78),Z812,Z812⟩,⟨(R (R Z1674 u92 92) u128 128),Z6018,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2554 113),Z6960,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3890,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,(R Z5180 u78 78),Z894,Z894⟩,⟨Z1780,Z6088,Z1780,Z1780⟩,⟨Z2648,Z7018,Z2648,Z2648⟩⟩,⟨⟨(R Z193 u84 84),Z4436,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u24 Z1106 24),(R (R Z5373 u32 32) u84 84),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2021,Z6318,Z2021,Z2021⟩,⟨Z2970,(R Z7299 u16 16),Z2970,Z2970⟩⟩,⟨⟨(R u24 Z365 24),Z4801,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u28 Z1308 28),(R (R (R Z5564 u62 62) u87 87) u126 126),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨(R u43 Z2245 43),Z6586,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3325,Z7531,Z3325,Z3325⟩⟩,⟨⟨Z596,Z4982,Z596,Z596⟩,⟨(R u93 Z1498 93),(R (R (R Z5788 u32 32) u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2484 u128 128),(R Z6850 u104 104),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4060 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z957,(R (R Z5225 u32 32) u87 87),Z957,Z957⟩,⟨Z1850,Z6136,Z1850,Z1850⟩,⟨(R u113 Z2708 113),Z7087,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z262,Z4592,Z262,Z262⟩,⟨Z1139,(R Z5392 u84 84),Z1139,Z1139⟩,⟨Z2060,Z6366,Z2060,Z2060⟩,⟨(R u43 Z3009 43),(R Z7330 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4859 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1324,(R Z5610 u32 32),Z1324,Z1324⟩,⟨(R u107 Z2277 107),Z6674,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3412,Z7603,Z3412,Z3412⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5019 u32 32) u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1536,(R (R Z5852 u62 62) u126 126),Z1536,Z1536⟩,⟨(R u113 Z2509 113),Z6904,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u28 Z997 28),Z5282,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u45 Z1892 45),Z6190,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2764 120),Z7188,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z296,(R Z4735 u84 84),Z296,Z296⟩,⟨(R u24 Z1157 24),Z5435,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2199,Z6414,Z2199,Z2199⟩,⟨(R u64 (R u28 Z3070 28) 64),Z7408,(R u64 (R u28 Z3070 28) 64),(R u64 (R u28 Z3070 28) 64)⟩⟩,⟨⟨Z489,(R (R Z4901 u62 62) u126 126),Z489,Z489⟩,⟨(R Z1356 u92 92),(R Z5666 u32 32),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2321 109),(R Z6725 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3491⟩,⟨⟨Z753,(R (R Z5054 u62 62) u126 126),Z753,Z753⟩,⟨(R u93 Z1602 93),Z5980,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2526 49),Z6933,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3759⟩⟩,⟨⟨⟨Z161,(R (R (R Z4306 u62 62) u84 84) u126 126),Z161,Z161⟩,⟨(R Z1067 u29 29),(R (R Z5333 u84 84) u87 87),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1979,(R Z6244 u16 16),Z1979,Z1979⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7239,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z331,(R Z4774 u32 32),Z331,Z331⟩,⟨(R (R (R u24 Z1225 24) u32 32) u56 56),(R (R Z5506 u62 62) u126 126),(R (R (R u24 Z1225 24) u32 32) u56 56),(R (R (R u24 Z1225 24) u32 32) u56 56)⟩,⟨(R u107 Z2228 107),Z6502,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3213 64),Z7441,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4943 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 Z1417 28),(R (R (R Z5759 u32 32) u62 62) u126 126),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u109 Z2357 109),Z6782,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3546⟩,⟨⟨Z822,(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),Z822,Z822⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6034,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6965 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z827 u78 78),(R (R Z5128 u32 32) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1742,Z6048,Z1742,Z1742⟩,⟨(R u113 Z2602 113),Z6988,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z167,(R (R Z4364 u62 62) u126 126),Z167,Z167⟩,⟨Z1095,(R Z5346 u84 84),Z1095,Z1095⟩,⟨(R Z1990 u104 104),(R Z6276 u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2893,Z7246,Z2893,Z2893⟩⟩,⟨⟨(R Z347 u87 87),(R Z4787 u84 84),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1276 u29 29),(R Z5518 u87 87),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u107 Z2234 107),Z6518,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3258 u128 128),Z7457,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4958,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u28 Z1428 28),(R (R (R Z5766 u32 32) u62 62) u126 126),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6797,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3996 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,(R (R Z5194 u84 84) u87 87),Z907,Z907⟩,⟨(R u107 Z1815 107),Z6102,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2654 u56 56),Z7051,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4496,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1111 24),(R (R Z5379 u32 32) u84 84),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2043 u104 104),Z6330,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2982,(R Z7309 u16 16),Z2982,Z2982⟩⟩,⟨⟨Z380,(R Z4821 u87 87),Z380,Z380⟩,⟨Z1313,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1313,Z1313⟩,⟨(R u43 Z2250 43),Z6602,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3357,Z7536,Z3357,Z3357⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4989 u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u93 Z1504 93),(R (R Z5814 u62 62) u126 126),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u49 Z2492 49),(R Z6863 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4104,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z5244,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1862,Z6156,Z1862,Z1862⟩,⟨(R u113 Z2719 113),(R Z7139 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z271,Z4624,Z271,Z271⟩,⟨(R Z1144 u88 88),(R Z5400 u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6378 u104 104),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3035 107),(R Z7367 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z466,(R Z4867 u32 32),Z466,Z466⟩,⟨Z1339,Z5624,Z1339,Z1339⟩,⟨(R u45 Z2309 45),Z6690,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3451,Z7728,Z3451,Z3451⟩⟩,⟨⟨(R Z694 u16 16),Z5028,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1547 93),(R (R Z5872 u62 62) u126 126),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2514 113),Z6915,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4208,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1002 24),(R (R Z5296 u62 62) u126 126),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 Z1931 109),(R Z6210 u104 104),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2785 u126 126),Z7195,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z302,(R (R Z4752 u78 78) u84 84),Z302,Z302⟩,⟨Z1163,(R (R Z5452 u62 62) u126 126),Z1163,Z1163⟩,⟨Z2204,(R Z6426 u104 104),Z2204,Z2204⟩,⟨(R (R Z3100 u92 92) u128 128),Z7416,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z505,(R (R (R Z4919 u62 62) u78 78) u126 126),Z505,Z505⟩,⟨(R u28 Z1362 28),(R (R Z5678 u62 62) u126 126),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u109 Z2326 109),Z6749,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3500⟩,⟨⟨Z773,(R (R (R Z5078 u32 32) u78 78) u84 84),Z773,Z773⟩,⟨(R u93 Z1611 93),Z6002,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2531 49),(R Z6940 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R Z5155 u32 32) u62 62) u78 78) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1768,Z6068,Z1768,Z1768⟩,⟨(R u113 Z2612 113),Z7004,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z178,(R (R Z4384 u32 32) u87 87),Z178,Z178⟩,⟨(R u24 Z1099 24),(R Z5354 u84 84),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1994,Z6296,Z1994,Z1994⟩,⟨(R u113 Z2928 113),(R Z7272 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4792 u84 84),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u93 Z1286 93),(R Z5529 u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2238 107),Z6526,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3270 64),(R Z7477 u104 104),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4966 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u28 Z1437 28),(R (R (R Z5772 u32 32) u62 62) u126 126),(R u28 Z1437 28),(R u28 Z1437 28)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6809,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3561⟩⟩,⟨⟨⟨Z35,Z4032,Z35,Z35⟩,⟨(R Z930 u84 84),(R Z5201 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u107 Z1828 107),Z6112,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2666 120),(R Z7065 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4556 u32 32),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1126,(R Z5384 u84 84),Z1126,Z1126⟩,⟨Z2048,Z6338,Z2048,Z2048⟩,⟨Z2992,(R Z7323 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4828 u32 32),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1317,(R Z5588 u32 32),Z1317,Z1317⟩,⟨(R u107 Z2270 107),Z6638,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3375,Z7586,Z3375,Z3375⟩⟩,⟨⟨(R Z616 u92 92),Z4996,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u93 Z1513 93),(R (R Z5826 u62 62) u126 126),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u49 Z2499 49),(R Z6872 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4136 u78 78) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z988 u87 87),(R (R Z5256 u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1883,(R Z6170 u16 16),Z1883,Z1883⟩,⟨Z2731,Z7150,Z2731,Z2731⟩⟩,⟨⟨Z277,(R (R Z4686 u62 62) u126 126),Z277,Z277⟩,⟨(R u24 Z1150 24),(R (R (R Z5406 u62 62) u84 84) u126 126),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6388,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3044 107),(R Z7390 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z477,(R (R Z4881 u62 62) u126 126),Z477,Z477⟩,⟨Z1343,(R (R Z5641 u62 62) u126 126),Z1343,Z1343⟩,⟨(R u109 Z2313 109),Z6702,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3460,Z7778,Z3460,Z3460⟩⟩,⟨⟨Z724,Z5037,Z724,Z724⟩,⟨Z1572,Z5962,Z1572,Z1572⟩,⟨(R u113 Z2518 113),(R Z6923 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4246 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 (R u24 Z1007 24) 28),(R (R Z5312 u62 62) u126 126),(R u28 (R u24 Z1007 24) 28),(R u28 (R u24 Z1007 24) 28)⟩,⟨Z1956,Z6222,Z1956,Z1956⟩,⟨(R u120 Z2816 120),Z7200,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z310,(R Z4763 u78 78),Z310,Z310⟩,⟨(R u24 Z1202 24),(R (R Z5486 u62 62) u126 126),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u43 Z2214 43),Z6434,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7421,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z509,Z4928,Z509,Z509⟩,⟨(R Z1408 u92 92),(R (R Z5700 u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2330 45),Z6757,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3517⟩,⟨⟨Z809,(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),Z809,Z809⟩,⟨Z1654,Z6012,Z1654,Z1654⟩,⟨(R u113 Z2551 113),Z6944,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5170 u62 62) u78 78) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1777,(R Z6080 u104 104),Z1777,Z1777⟩,⟨(R u113 Z2617 113),(R Z7010 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4414 u62 62) u87 87) u126 126),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1103,(R Z5358 u84 84),Z1103,Z1103⟩,⟨Z2017,Z6308,Z2017,Z2017⟩,⟨Z2946,(R Z7294 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u24 Z356 24),(R (R (R Z4797 u62 62) u84 84) u126 126),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1299 93),(R (R (R (R Z5549 u32 32) u62 62) u87 87) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,(R Z6578 u104 104),Z2242,Z2242⟩,⟨Z3321,Z7486,Z3321,Z3321⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4977 u62 62) u87 87) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1495 93),(R (R (R Z5781 u32 32) u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2474,(R Z6833 u104 104),Z2474,Z2474⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4052 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,Z5210,Z934,Z934⟩,⟨Z1841,Z6120,Z1841,Z1841⟩,⟨(R u49 Z2682 49),Z7073,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,(R (R (R Z4582 u32 32) u62 62) u126 126),Z244,Z244⟩,⟨Z1130,(R Z5389 u84 84),Z1130,Z1130⟩,⟨Z2054,Z6350,Z2054,Z2054⟩,⟨Z2996,(R Z7327 u16 16),Z2996,Z2996⟩⟩,⟨⟨Z406,Z4844,Z406,Z406⟩,⟨(R u28 Z1321 28),Z5597,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u107 Z2274 107),(R Z6662 u104 104),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3388,Z7600,Z3388,Z3388⟩⟩,⟨⟨(R u109 Z657 109),(R Z5014 u32 32),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1517 93),(R (R Z5841 u62 62) u126 126),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u113 Z2506 113),Z6897,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4166 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 (R u24 Z994 24) 28),(R Z5271 u32 32),(R u28 (R u24 Z994 24) 28),(R u28 (R u24 Z994 24) 28)⟩,⟨Z1887,Z6180,Z1887,Z1887⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z7177 u16 16),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z289,(R (R Z4724 u62 62) u126 126),Z289,Z289⟩,⟨(R u24 Z1154 24),(R (R (R Z5417 u62 62) u84 84) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2177,Z6396,Z2177,Z2177⟩,⟨(R u64 Z3063 64),Z7404,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z484,(R (R Z4892 u62 62) u126 126),Z484,Z484⟩,⟨Z1353,(R Z5663 u32 32),Z1353,Z1353⟩,⟨(R u109 Z2317 109),Z6718,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3467,Z7792,Z3467,Z3467⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5045 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1592,Z5974,Z1592,Z1592⟩,⟨(R u49 Z2523 49),(R Z6928 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3735⟩⟩,⟨⟨⟨Z158,(R Z4280 u84 84),Z158,Z158⟩,⟨(R Z1063 u29 29),(R (R Z5328 u84 84) u87 87),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1965,(R Z6238 u16 16),Z1965,Z1965⟩,⟨(R Z2839 u87 87),Z7219,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z323,(R Z4768 u84 84),Z323,Z323⟩,⟨(R (R u24 Z1222 24) u32 32),Z5496,(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨(R u43 Z2225 43),Z6442,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7438 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4939 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1412,(R Z5754 u32 32),Z1412,Z1412⟩,⟨(R u45 Z2336 45),(R (R Z6773 u16 16) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3524⟩,⟨⟨Z813,(R (R (R Z5100 u62 62) u78 78) u126 126),Z813,Z813⟩,⟨(R (R Z1675 u88 88) u128 128),Z6020,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2555 113),Z6962,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3976,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,(R (R (R Z5181 u62 62) u78 78) u126 126),Z898,Z898⟩,⟨Z1781,Z6090,Z1781,Z1781⟩,⟨(R Z2650 u56 56),(R Z7024 u104 104),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z194,Z4440,Z194,Z194⟩,⟨(R u24 Z1107 24),(R (R Z5374 u32 32) u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2022,Z6322,Z2022,Z2022⟩,⟨(R Z2971 u62 62),(R Z7302 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z366,Z4806,Z366,Z366⟩,⟨(R u28 Z1309 28),(R Z5566 u87 87),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u43 Z2246 43),Z6588,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3326,Z7532,Z3326,Z3326⟩⟩,⟨⟨Z602,Z4983,Z602,Z602⟩,⟨(R u93 Z1499 93),(R (R Z5794 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2485 u104 104) u128 128),Z6851,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4068 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,(R Z5229 u87 87),Z958,Z958⟩,⟨Z1853,Z6138,Z1853,Z1853⟩,⟨(R u113 Z2712 113),Z7092,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z263,Z4596,Z263,Z263⟩,⟨Z1140,(R Z5394 u84 84),Z1140,Z1140⟩,⟨Z2062,Z6368,Z2062,Z2062⟩,⟨(R u43 Z3018 43),(R Z7351 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4860 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1325,(R Z5611 u32 32),Z1325,Z1325⟩,⟨(R u107 Z2278 107),Z6676,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3415,Z7608,Z3415,Z3415⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5023,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1540 u29 29) u32 32),(R (R Z5855 u62 62) u126 126),(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,⟨(R u113 Z2510 113),Z6906,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4188 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z998 28),(R (R Z5283 u62 62) u126 126),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u109 Z1918 109),Z6198,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2770,Z7189,Z2770,Z2770⟩⟩,⟨⟨(R Z297 u78 78),(R Z4741 u32 32),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u24 Z1158 24),(R (R Z5441 u62 62) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2200,Z6416,Z2200,Z2200⟩,⟨(R u64 (R u28 Z3071 28) 64),Z7409,(R u64 (R u28 Z3071 28) 64),(R u64 (R u28 Z3071 28) 64)⟩⟩,⟨⟨Z495,(R (R Z4903 u62 62) u126 126),Z495,Z495⟩,⟨(R Z1357 u92 92),(R Z5667 u32 32),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2322 109),(R Z6732 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3493⟩,⟨⟨Z755,(R (R Z5056 u62 62) u126 126),Z755,Z755⟩,⟨Z1604,Z5986,Z1604,Z1604⟩,⟨(R u49 Z2527 49),Z6935,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3760⟩⟩,⟨⟨⟨Z162,(R (R (R Z4308 u62 62) u84 84) u126 126),Z162,Z162⟩,⟨(R u93 Z1076 93),(R (R Z5334 u84 84) u87 87),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1986,(R Z6250 u16 16),Z1986,Z1986⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z7240,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z333,Z4781,Z333,Z333⟩,⟨(R (R (R u24 Z1226 24) u32 32) u56 56),(R (R Z5508 u62 62) u126 126),(R (R (R u24 Z1226 24) u32 32) u56 56),(R (R (R u24 Z1226 24) u32 32) u56 56)⟩,⟨(R u107 Z2229 107),Z6506,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3218 64),Z7442,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4944 u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 Z1421 28),(R Z5761 u32 32),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u109 Z2360 109),Z6784,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3547⟩,⟨⟨Z823,(R Z5115 u78 78),Z823,Z823⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6036,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,Z6966,Z2575,Z2575⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z829 u78 78),(R Z5132 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1754,Z6050,Z1754,Z1754⟩,⟨(R u113 Z2603 113),Z6990,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z172,(R Z4372 u87 87),Z172,Z172⟩,⟨(R u24 Z1096 24),(R Z5349 u84 84),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1991 u104 104),(R Z6280 u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u49 Z2902 49),Z7261,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z348,(R (R Z4789 u32 32) u84 84),Z348,Z348⟩,⟨Z1278,(R (R (R Z5519 u62 62) u87 87) u126 126),Z1278,Z1278⟩,⟨(R u107 Z2235 107),Z6520,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3260 u128 128),Z7458,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4960,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 Z1429 28),(R Z5768 u32 32),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6798,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4012 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R Z5196 u84 84),Z908,Z908⟩,⟨(R u107 Z1818 107),Z6104,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2659 120),(R Z7054 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4506 u62 62) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1112,(R (R (R (R Z5380 u32 32) u62 62) u84 84) u126 126),Z1112,Z1112⟩,⟨(R Z2044 u104 104),Z6332,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2986,(R Z7311 u16 16),Z2986,Z2986⟩⟩,⟨⟨Z381,(R Z4823 u87 87),Z381,Z381⟩,⟨Z1314,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1314,Z1314⟩,⟨(R u43 Z2251 43),Z6622,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3359,Z7537,Z3359,Z3359⟩⟩,⟨⟨Z613,(R Z4992 u32 32),Z613,Z613⟩,⟨(R u93 Z1505 93),(R (R Z5816 u62 62) u126 126),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u49 Z2494 49),(R Z6869 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4116 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z5245 u62 62) u126 126),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1863,Z6158,Z1863,Z1863⟩,⟨(R u113 Z2720 113),Z7140,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z272,(R (R Z4644 u62 62) u126 126),Z272,Z272⟩,⟨(R Z1145 u88 88),(R (R (R Z5401 u62 62) u84 84) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6382,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3037 107),(R (R Z7371 u16 16) u104 104),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z471,Z4870,Z471,Z471⟩,⟨Z1340,(R (R Z5630 u62 62) u126 126),Z1340,Z1340⟩,⟨(R u45 Z2310 45),Z6692,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3452,Z7773,Z3452,Z3452⟩⟩,⟨⟨(R Z695 u16 16),Z5031,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1550 93),Z5956,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u113 Z2515 113),(R Z6917 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4214 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z1003 28),(R (R Z5301 u62 62) u126 126),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1939,Z6214,Z1939,Z1939⟩,⟨Z2787,(R Z7196 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z304,(R (R Z4754 u78 78) u87 87),Z304,Z304⟩,⟨Z1164,(R (R (R Z5471 u32 32) u62 62) u126 126),Z1164,Z1164⟩,⟨Z2205,(R Z6428 u104 104),Z2205,Z2205⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7417 u104 104),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),Z4922,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u28 Z1365 28),(R (R Z5685 u62 62) u126 126),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u109 Z2327 109),Z6751,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3501⟩,⟨⟨Z775,(R (R Z5080 u78 78) u84 84),Z775,Z775⟩,⟨(R u93 Z1614 93),(R Z6006 u104 104),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2532 49),Z6941,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5162 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1769,Z6074,Z1769,Z1769⟩,⟨(R u113 Z2613 113),Z7005,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z185,(R Z4388 u87 87),Z185,Z185⟩,⟨Z1100,(R Z5355 u84 84),Z1100,Z1100⟩,⟨(R Z1995 u104 104),Z6298,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u113 Z2934 113),Z7276,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4793 u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1287 93),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2239 107),Z6528,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),Z7480,(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨Z559,(R Z4967 u87 87),Z559,Z559⟩,⟨(R (R u28 Z1439 28) u32 32),(R Z5774 u32 32),(R (R u28 Z1439 28) u32 32),(R (R u28 Z1439 28) u32 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6810,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3583⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4042 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z931 u84 84),(R Z5203 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1833,Z6114,Z1833,Z1833⟩,⟨(R u120 Z2671 120),Z7068,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4560 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1127,(R Z5385 u84 84),Z1127,Z1127⟩,⟨Z2050,Z6340,Z2050,Z2050⟩,⟨(R Z2993 u126 126),(R Z7324 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4833,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u28 Z1318 28),Z5590,(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R u107 Z2271 107),Z6640,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3376,Z7597,Z3376,Z3376⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z5000 u62 62) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u93 Z1514 93),(R (R Z5830 u62 62) u126 126),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u49 Z2500 49),(R Z6885 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4140 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z990 24),(R Z5268 u32 32),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1884 u104 104),Z6174,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2734,(R Z7160 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z283,(R (R Z4688 u62 62) u126 126),Z283,Z283⟩,⟨(R u24 Z1151 24),(R (R (R Z5410 u62 62) u84 84) u126 126),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2155,Z6390,Z2155,Z2155⟩,⟨(R u107 Z3045 107),Z7398,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z478,Z4884,Z478,Z478⟩,⟨Z1350,(R (R Z5645 u62 62) u126 126),Z1350,Z1350⟩,⟨(R u109 Z2314 109),Z6713,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3462,(R Z7782 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R Z746 u16 16),Z5039,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1589,(R Z5966 u16 16),Z1589,Z1589⟩,⟨(R u113 Z2519 113),(R Z6924 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4248 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1008 24),(R Z5321 u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1959,Z6226,Z1959,Z1959⟩,⟨(R u120 Z2818 120),Z7206,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z315,(R Z4765 u78 78),Z315,Z315⟩,⟨(R u24 Z1204 24),Z5487,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u43 Z2216 43),Z6436,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3143 109),Z7435,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z510 u78 78),Z4934,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1409 u92 92),(R (R Z5705 u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2331 45),(R Z6758 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3519⟩,⟨⟨Z810,(R Z5090 u78 78),Z810,Z810⟩,⟨(R (R Z1672 u88 88) u92 92),Z6014,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2552 113),Z6946,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3888,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5175 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1778,Z6084,Z1778,Z1778⟩,⟨Z2626,Z7012,Z2626,Z2626⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4416 u62 62) u87 87) u126 126),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1104,(R (R (R Z5361 u62 62) u84 84) u126 126),Z1104,Z1104⟩,⟨Z2018,Z6314,Z2018,Z2018⟩,⟨Z2962,(R Z7296 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R u24 Z359 24),(R Z4798 u84 84),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1304,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1304,Z1304⟩,⟨(R u43 Z2243 43),Z6582,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3322,Z7492,Z3322,Z3322⟩⟩,⟨⟨Z592,Z4979,Z592,Z592⟩,⟨(R u93 Z1496 93),(R (R (R Z5786 u32 32) u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6837,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4054,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,Z5219,Z936,Z936⟩,⟨Z1844,Z6126,Z1844,Z1844⟩,⟨(R u49 Z2688 49),Z7079,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z247,(R (R (R Z4584 u32 32) u62 62) u126 126),Z247,Z247⟩,⟨Z1131,(R Z5390 u84 84),Z1131,Z1131⟩,⟨Z2056,Z6352,Z2056,Z2056⟩,⟨(R Z2997 u126 126),(R Z7328 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4847 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1322 28),(R Z5608 u32 32),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u107 Z2275 107),(R Z6664 u104 104),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3392,Z7601,Z3392,Z3392⟩⟩,⟨⟨(R u109 Z659 109),(R Z5015 u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1518 93),(R (R Z5845 u62 62) u126 126),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u113 Z2507 113),(R Z6901 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3672⟩⟩,⟨⟨⟨Z87,(R Z4168 u78 78),Z87,Z87⟩,⟨(R u24 Z995 24),(R Z5274 u32 32),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1888 u104 104),Z6182,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7181 u16 16),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4730 u62 62) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1155 24),(R Z5424 u87 87),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2178,Z6406,Z2178,Z2178⟩,⟨(R u64 (R u28 Z3065 28) 64),(R Z7405 u104 104),(R u64 (R u28 Z3065 28) 64),(R u64 (R u28 Z3065 28) 64)⟩⟩,⟨⟨Z485,(R (R Z4896 u62 62) u126 126),Z485,Z485⟩,⟨(R Z1354 u92 92),(R Z5664 u32 32),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2319 109),Z6722,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3488⟩,⟨⟨Z750,(R (R Z5049 u62 62) u126 126),Z750,Z750⟩,⟨(R u93 Z1599 93),Z5976,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u49 Z2524 49),(R Z6929 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3756⟩⟩,⟨⟨⟨Z159,(R Z4284 u84 84),Z159,Z159⟩,⟨(R Z1064 u29 29),(R (R (R Z5330 u32 32) u84 84) u87 87),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1975,(R Z6240 u16 16),Z1975,Z1975⟩,⟨(R u120 Z2867 120),Z7223,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z328,(R Z4770 u87 87),Z328,Z328⟩,⟨(R (R (R u24 Z1223 24) u32 32) u56 56),(R (R Z5497 u62 62) u126 126),(R (R (R u24 Z1223 24) u32 32) u56 56),(R (R (R u24 Z1223 24) u32 32) u56 56)⟩,⟨(R u107 Z2226 107),Z6444,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7439,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4940 u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u28 Z1415 28),(R Z5756 u32 32),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u45 Z2338 45),Z6779,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3525⟩,⟨⟨Z820,(R (R (R Z5105 u32 32) u78 78) u87 87),Z820,Z820⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z6022,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2556 113),Z6963,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3985 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z904,(R (R (R Z5185 u62 62) u78 78) u126 126),Z904,Z904⟩,⟨Z1782,Z6092,Z1782,Z1782⟩,⟨(R Z2651 u56 56),Z7029,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4448,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1108 24),(R (R Z5375 u32 32) u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2035,Z6324,Z2035,Z2035⟩,⟨(R Z2972 u62 62),(R Z7303 u16 16),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4811 u62 62) u126 126),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u28 Z1310 28),(R Z5569 u87 87),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u43 Z2247 43),Z6590,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3328,(R Z7533 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z604,Z4984,Z604,Z604⟩,⟨(R u93 Z1500 93),Z5799,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R (R Z2486 u104 104) u128 128),Z6852,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4072,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z959,(R Z5232 u87 87),Z959,Z959⟩,⟨Z1856,Z6142,Z1856,Z1856⟩,⟨(R u113 Z2713 113),Z7098,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z267,Z4604,Z267,Z267⟩,⟨Z1141,(R (R (R Z5395 u62 62) u84 84) u126 126),Z1141,Z1141⟩,⟨Z2064,Z6370,Z2064,Z2064⟩,⟨(R u107 Z3028 107),(R Z7362 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z455,(R Z4861 u32 32),Z455,Z455⟩,⟨Z1326,(R Z5614 u32 32),Z1326,Z1326⟩,⟨(R u45 Z2299 45),Z6678,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3417,Z7623,Z3417,Z3417⟩⟩,⟨⟨Z688,Z5024,Z688,Z688⟩,⟨(R (R (R Z1541 u29 29) u32 32) u62 62),(R (R Z5860 u62 62) u126 126),(R (R (R Z1541 u29 29) u32 32) u62 62),(R (R (R Z1541 u29 29) u32 32) u62 62)⟩,⟨(R u113 Z2511 113),Z6908,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4192 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z999,Z5289,Z999,Z999⟩,⟨(R u109 Z1924 109),Z6200,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2772 120),Z7191,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4745,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1159,Z5445,Z1159,Z1159⟩,⟨Z2201,Z6418,Z2201,Z2201⟩,⟨Z3080,Z7412,Z3080,Z3080⟩⟩,⟨⟨Z499,(R (R Z4905 u78 78) u84 84),Z499,Z499⟩,⟨(R Z1359 u92 92),(R Z5669 u32 32),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2323 109),Z6739,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3495⟩,⟨⟨Z758,(R (R (R Z5074 u78 78) u84 84) u87 87),Z758,Z758⟩,⟨Z1605,Z5994,Z1605,Z1605⟩,⟨(R u49 Z2528 49),Z6937,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3761⟩⟩,⟨⟨⟨Z164,(R Z4312 u84 84),Z164,Z164⟩,⟨(R u93 Z1077 93),(R (R Z5335 u84 84) u87 87),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1987,(R Z6252 u16 16),Z1987,Z1987⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),Z7241,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z335,(R (R Z4782 u62 62) u126 126),Z335,Z335⟩,⟨(R (R (R u24 Z1227 24) u32 32) u56 56),(R Z5509 u87 87),(R (R (R u24 Z1227 24) u32 32) u56 56),(R (R (R u24 Z1227 24) u32 32) u56 56)⟩,⟨(R u107 Z2230 107),(R Z6510 u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3220 64),Z7454,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4946 u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 Z1422 28),(R Z5762 u32 32),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6787 u104 104),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3548⟩,⟨⟨(R Z824 u78 78),(R (R Z5117 u32 32) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6040 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),Z6967,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z6052,Z1755,Z1755⟩,⟨(R u113 Z2604 113),Z7002,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z174,(R Z4375 u87 87),Z174,Z174⟩,⟨(R u24 Z1097 24),(R (R (R Z5350 u62 62) u84 84) u126 126),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R Z1992 u104 104),(R Z6284 u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u113 Z2921 113),Z7262,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4790 u84 84),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1279 u29 29),(R Z5520 u87 87),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2236 107),Z6522,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3261 u128 128),Z7459,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4961,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u28 Z1433 28),(R Z5769 u32 32),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6800 u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R (R Z5198 u32 32) u84 84),Z926,Z926⟩,⟨(R u107 Z1819 107),(R Z6108 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2660 120),(R Z7060 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4508 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1114,(R Z5382 u84 84),Z1114,Z1114⟩,⟨(R Z2046 u104 104),Z6334,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2987,(R Z7317 u16 16),Z2987,Z2987⟩⟩,⟨⟨Z384,(R (R (R Z4824 u62 62) u87 87) u126 126),Z384,Z384⟩,⟨Z1315,(R (R (R Z5584 u62 62) u87 87) u126 126),Z1315,Z1315⟩,⟨(R u43 Z2252 43),(R Z6630 u104 104),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3372,(R Z7554 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z614 u92 92),Z4993,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u93 Z1506 93),Z5820,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u49 Z2495 49),(R Z6870 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4120,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z985 u84 84) u87 87),Z5246,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1873,Z6160,Z1873,Z1873⟩,⟨(R u113 Z2725 113),Z7142,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z273,Z4648,Z273,Z273⟩,⟨(R Z1147 u88 88),(R Z5402 u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6384,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7373 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z472,(R (R Z4874 u62 62) u126 126),Z472,Z472⟩,⟨Z1341,(R (R Z5636 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u45 Z2311 45),Z6694,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3454,(R Z7776 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z696,Z5033,Z696,Z696⟩,⟨Z1556,Z5958,Z1556,Z1556⟩,⟨(R u113 Z2516 113),(R Z6919 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4220,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u28 Z1004 28),(R (R Z5305 u62 62) u126 126),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1943,Z6218,Z1943,Z1943⟩,⟨Z2807,Z7198,Z2807,Z2807⟩⟩,⟨⟨Z308,(R Z4756 u78 78),Z308,Z308⟩,⟨Z1166,(R (R Z5479 u62 62) u126 126),Z1166,Z1166⟩,⟨Z2206,Z6430,Z2206,Z2206⟩,⟨(R Z3102 u92 92),Z7418,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z507 u78 78),Z4924,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1397,(R (R Z5691 u62 62) u126 126),Z1397,Z1397⟩,⟨(R u109 Z2328 109),Z6755,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3505⟩,⟨⟨Z776,(R (R Z5082 u78 78) u84 84),Z776,Z776⟩,⟨Z1617,(R Z6008 u104 104),Z1617,Z1617⟩,⟨(R u113 Z2549 113),Z6942,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,Z6076,Z1774,Z1774⟩,⟨(R u113 Z2614 113),Z7006,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4392 u87 87),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1101,(R Z5356 u84 84),Z1101,Z1101⟩,⟨Z1996,Z6300,Z1996,Z1996⟩,⟨(R u113 Z2937 113),Z7288,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z353,(R Z4794 u84 84),Z353,Z353⟩,⟨(R u93 Z1292 93),(R (R Z5544 u32 32) u87 87),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2240 107),Z6570,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3318,Z7481,Z3318,Z3318⟩⟩,⟨⟨Z565,(R (R Z4969 u32 32) u87 87),Z565,Z565⟩,⟨(R u93 Z1493 93),(R Z5776 u32 32),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R Z6812 u104 104),Z2435,Z2435⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4044 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z932 u84 84),(R (R (R Z5206 u62 62) u84 84) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1837,Z6116,Z1837,Z1837⟩,⟨(R Z2678 u84 84),Z7069,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4568 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,(R Z5387 u84 84),Z1128,Z1128⟩,⟨Z2051,Z6342,Z2051,Z2051⟩,⟨(R Z2994 u126 126),(R Z7325 u16 16),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4836 u62 62) u126 126),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u28 Z1319 28),Z5592,(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨(R u107 Z2272 107),(R Z6654 u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3378,Z7598,Z3378,Z3378⟩⟩,⟨⟨Z618,(R Z5012 u32 32),Z618,Z618⟩,⟨(R u93 Z1515 93),(R (R Z5835 u62 62) u126 126),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u49 Z2502 49),Z6892,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4152 u32 32) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z991 28),(R Z5269 u32 32),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1885 u104 104),Z6176,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7173 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z285,(R (R Z4704 u62 62) u126 126),Z285,Z285⟩,⟨(R u24 Z1152 24),(R Z5411 u84 84),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2175,Z6392,Z2175,Z2175⟩,⟨Z3047,Z7400,Z3047,Z3047⟩⟩,⟨⟨Z480,Z4886,Z480,Z480⟩,⟨Z1351,(R (R Z5650 u62 62) u126 126),Z1351,Z1351⟩,⟨(R u109 Z2315 109),(R Z6715 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3463,(R Z7783 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5040 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1590,Z5970,Z1590,Z1590⟩,⟨(R u113 Z2521 113),(R Z6925 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4252,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1009 28),(R Z5324 u84 84),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1962,Z6228,Z1962,Z1962⟩,⟨(R u120 Z2819 120),Z7208,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z318,(R (R (R Z4766 u62 62) u78 78) u126 126),Z318,Z318⟩,⟨(R u24 Z1207 24),(R (R Z5492 u62 62) u126 126),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u43 Z2223 43),Z6438,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3145 109),Z7436,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4935 u62 62) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1410 u92 92),(R (R Z5707 u62 62) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2333 45),Z6760,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3521⟩,⟨⟨Z811,(R Z5094 u78 78),Z811,Z811⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z6016,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2553 113),Z6950,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3889,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,(R (R (R Z5176 u62 62) u78 78) u126 126),Z883,Z883⟩,⟨Z1779,Z6086,Z1779,Z1779⟩,⟨Z2628,(R Z7016 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R Z192 u84 84),(R Z4420 u87 87),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1105,(R Z5362 u84 84),Z1105,Z1105⟩,⟨Z2020,Z6316,Z2020,Z2020⟩,⟨(R Z2968 u62 62),(R Z7298 u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4799 u87 87),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1307,(R Z5563 u87 87),Z1307,Z1307⟩,⟨(R u43 Z2244 43),Z6584,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3324,Z7513,Z3324,Z3324⟩⟩,⟨⟨Z593,(R Z4981 u32 32),Z593,Z593⟩,⟨(R u93 Z1497 93),(R Z5787 u32 32),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2483 u104 104),Z6849,(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4056,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,(R (R Z5220 u62 62) u126 126),Z941,Z941⟩,⟨Z1849,Z6134,Z1849,Z1849⟩,⟨(R u49 Z2694 49),Z7086,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z261,(R Z4588 u32 32),Z261,Z261⟩,⟨Z1138,(R Z5391 u84 84),Z1138,Z1138⟩,⟨Z2058,Z6358,Z2058,Z2058⟩,⟨(R Z2998 u126 126),(R Z7329 u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4848,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1323 28),(R Z5609 u32 32),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u107 Z2276 107),(R Z6666 u104 104),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3399,Z7602,Z3399,Z3399⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5018 u32 32),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1519,(R (R Z5850 u62 62) u126 126),Z1519,Z1519⟩,⟨(R u113 Z2508 113),Z6902,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3675⟩⟩,⟨⟨⟨Z88,(R Z4172 u78 78),Z88,Z88⟩,⟨(R u24 Z996 24),(R (R (R Z5275 u32 32) u62 62) u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1889 u104 104),Z6184,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 Z2763 120),(R Z7186 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4732 u62 62) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u24 Z1156 24),(R (R (R Z5429 u62 62) u87 87) u126 126),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2197,Z6408,Z2197,Z2197⟩,⟨(R u28 Z3067 28),Z7406,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z488,Z4897,Z488,Z488⟩,⟨(R Z1355 u92 92),(R Z5665 u32 32),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2320 109),Z6724,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3489⟩,⟨⟨Z752,Z5050,Z752,Z752⟩,⟨(R u93 Z1601 93),Z5978,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2525 49),(R Z6930 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3758⟩⟩,⟨⟨⟨Z160,(R Z4296 u84 84),Z160,Z160⟩,⟨Z1065,(R (R Z5331 u84 84) u87 87),Z1065,Z1065⟩,⟨Z1976,(R Z6242 u16 16),Z1976,Z1976⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),Z7225,(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z330,Z4772,Z330,Z330⟩,⟨(R (R u24 Z1224 24) u56 56),(R (R Z5501 u62 62) u126 126),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u107 Z2227 107),Z6498,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3211,Z7440,Z3211,Z3211⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4942 u32 32) u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u28 Z1416 28),(R Z5758 u32 32),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u109 Z2356 109),Z6780,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3545⟩,⟨⟨Z821,(R (R Z5109 u78 78) u87 87),Z821,Z821⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z6032,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2557 113),Z6964,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3987 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z905,(R (R (R Z5190 u62 62) u78 78) u126 126),Z905,Z905⟩,⟨Z1784,Z6094,Z1784,Z1784⟩,⟨Z2652,Z7032,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4464 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1109 24),(R (R Z5376 u32 32) u84 84),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2038,(R Z6326 u104 104),Z2038,Z2038⟩,⟨Z2975,(R Z7305 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R u24 Z372 24),(R Z4814 u87 87),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u28 Z1311 28),(R (R (R Z5570 u62 62) u87 87) u126 126),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u43 Z2248 43),Z6592,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3351,Z7534,Z3351,Z3351⟩⟩,⟨⟨Z606,Z4985,Z606,Z606⟩,⟨(R u93 Z1501 93),(R (R Z5800 u62 62) u126 126),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u49 Z2490 49),Z6853,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4082 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z960,(R (R (R Z5233 u62 62) u87 87) u126 126),Z960,Z960⟩,⟨Z1858,(R Z6148 u104 104),Z1858,Z1858⟩,⟨(R u113 Z2714 113),Z7126,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z268,(R (R Z4616 u62 62) u126 126),Z268,Z268⟩,⟨(R Z1142 u88 88),(R Z5396 u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2067,Z6372,Z2067,Z2067⟩,⟨(R u107 Z3031 107),(R Z7365 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z459,(R Z4865 u32 32),Z459,Z459⟩,⟨Z1327,(R (R (R Z5615 u32 32) u62 62) u126 126),Z1327,Z1327⟩,⟨(R u45 Z2301 45),Z6680,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3433,Z7628,Z3433,Z3433⟩⟩,⟨⟨(R Z692 u16 16),Z5026,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1545 u32 32) u62 62),(R (R Z5862 u62 62) u126 126),(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨(R u113 Z2512 113),Z6910,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4200 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 (R u24 Z1000 24) 28),(R (R Z5290 u62 62) u126 126),(R u28 (R u24 Z1000 24) 28),(R u28 (R u24 Z1000 24) 28)⟩,⟨(R u109 Z1925 109),Z6202,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2773 120),Z7193,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4748,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1160,Z5447,Z1160,Z1160⟩,⟨Z2202,Z6422,Z2202,Z2202⟩,⟨Z3092,Z7414,Z3092,Z3092⟩⟩,⟨⟨Z500,(R (R Z4911 u32 32) u78 78),Z500,Z500⟩,⟨Z1360,(R (R (R Z5670 u32 32) u62 62) u126 126),Z1360,Z1360⟩,⟨(R u109 Z2324 109),(R Z6742 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3496⟩,⟨⟨Z767,(R (R Z5075 u78 78) u84 84),Z767,Z767⟩,⟨Z1608,Z5996,Z1608,Z1608⟩,⟨(R u49 Z2529 49),Z6938,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3764⟩⟩,⟨⟨⟨Z165,Z4352,Z165,Z165⟩,⟨(R u93 Z1088 93),(R (R (R (R Z5338 u62 62) u84 84) u87 87) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1988,(R Z6258 u16 16),Z1988,Z1988⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R Z7242 u104 104),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z341,Z4783,Z341,Z341⟩,⟨Z1254,(R Z5512 u87 87),Z1254,Z1254⟩,⟨(R u107 Z2232 107),Z6514,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3237,(R Z7455 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u107 Z547 107),(R Z4947 u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 Z1423 28),(R Z5763 u32 32),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6788,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3550⟩,⟨⟨(R Z825 u78 78),(R Z5119 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6042,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),Z6968,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30872 ok30872)
