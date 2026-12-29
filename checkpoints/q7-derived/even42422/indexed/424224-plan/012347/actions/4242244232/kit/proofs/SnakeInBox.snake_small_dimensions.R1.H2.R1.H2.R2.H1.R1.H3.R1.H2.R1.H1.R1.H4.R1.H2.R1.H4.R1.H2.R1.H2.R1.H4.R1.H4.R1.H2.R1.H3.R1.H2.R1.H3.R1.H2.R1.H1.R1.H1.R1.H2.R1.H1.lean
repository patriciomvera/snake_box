import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32975 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 219445) (lf 8386546981433380) (lf 3589)) (node (lf 45435525) (lf 14587881629712) (lf 45435525) (lf 45435525)) (node (lf 17070641) (lf 16520352668736) (lf 17070641) (lf 17070641)) (node (lf 120483) (lf 22844298252) (lf 120483) (lf 120483))) (node (node (lf 27017941639) (lf 199017) (lf 6697285597029418) (lf 27017941639)) (node (lf 14645746213) (lf 12528176360478) (lf 14645746213) (lf 14645746213)) (node (lf 8247326714725514) (lf 29980392460) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16524545476812) (lf 6626775655276558) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 28089589385) (lf 42778670) (lf 6697973865543730) (lf 28089589385)) (node (lf 15450532403) (lf 17477865619500) (lf 15450532403) (lf 15450532403)) (node (lf 32401366729) (lf 6202225919532040) (lf 32401366729) (lf 32401366729)) (node (lf 125557) (lf 6626913899537428) (lf 125557) (lf 125557))) (node (node (lf 6484940155332744) (lf 32241664067) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 10981929802819608) (lf 14592978744374) (lf 10981929802819608) (lf 10981929802819608)) (node (lf 111317) (lf 8317823746088968) (lf 111317) (lf 111317)) (node (lf 199939) (lf 12943999662136) (lf 199939) (lf 199939)))) (node (node (node (lf 75403) (lf 209815) (lf 8317827504185380) (lf 75403)) (node (lf 46485157) (lf 20433624088) (lf 46485157) (lf 46485157)) (node (lf 28642218693) (lf 14045649344584) (lf 28642218693) (lf 28642218693)) (node (lf 62245573) (lf 12943973445644) (lf 62245573) (lf 62245573))) (node (node (lf 40705675) (lf 200053) (lf 13079544888362) (lf 40705675)) (node (lf 16243075668650) (lf 14040004859934) (lf 16243075668650) (lf 16243075668650)) (node (lf 15146256012484) (lf 29980442686) (lf 15146256012484) (lf 15146256012484)) (node (lf 34288819943) (lf 12938347837454) (lf 34288819943) (lf 34288819943))) (node (node (lf 47003283) (lf 26220216374) (lf 8390122273298482) (lf 47003283)) (node (lf 15719492147) (lf 27669332014) (lf 15719492147) (lf 15719492147)) (node (lf 124627) (lf 12665894236168) (lf 124627) (lf 124627)) (node (lf 126647) (lf 8316588406111252) (lf 126647) (lf 126647))) (node (node (lf 49627803) (lf 8947295231422480) (lf 49627803) (lf 49627803)) (node (lf 8740173357) (lf 14180672379958) (lf 8740173357) (lf 8740173357)) (node (lf 128733) (lf 16374323223564) (lf 128733) (lf 128733)) (node (lf 198925) (lf 16243339876414) (lf 198925) (lf 198925)))) (node (node (node (lf 39129733) (lf 212301) (lf 8385997494050854) (lf 39129733)) (node (lf 87595) (lf 14588952215576) (lf 87595) (lf 87595)) (node (lf 60661447) (lf 14595942033484) (lf 60661447) (lf 60661447)) (node (lf 12674084653025352) (lf 32779587596) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 10611335695) (lf 21915271184) (lf 6697698719199280) (lf 10611335695)) (node (lf 8468059663) (lf 17477865593900) (lf 8468059663) (lf 8468059663)) (node (lf 27836386959) (lf 14526160865322) (lf 27836386959) (lf 27836386959)) (node (lf 15195755089) (lf 14315164835860) (lf 15195755089) (lf 15195755089))) (node (node (lf 8139287) (lf 27700010048) (lf 7331431348993084) (lf 8139287)) (node (lf 5552520258781471764) (lf 34124382254) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 45639) (lf 7329775102217224) (lf 45639) (lf 45639)) (node (lf 32831035) (lf 14315704852516) (lf 32831035) (lf 32831035))) (node (node (lf 10069198377856014) (lf 17474107497488) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17062723131) (lf 34124365882) (lf 17062723131) (lf 17062723131)) (node (lf 24422989) (lf 23932724236) (lf 24422989) (lf 24422989)) (node (lf 218393) (lf 6274522567693348) (lf 218393) (lf 218393)))) (node (node (node (lf 43851399) (lf 212315) (lf 14315958607910) (lf 43851399)) (node (lf 8200149547) (lf 16513108074520) (lf 8200149547) (lf 8200149547)) (node (lf 28104298121) (lf 16521161138260) (lf 28104298121) (lf 28104298121)) (node (lf 61707947) (lf 6696319766251534) (lf 61707947) (lf 61707947))) (node (node (lf 14177456430726) (lf 26213924894) (lf 13492667058224) (lf 14177456430726)) (node (lf 15179471377) (lf 14591636570156) (lf 15179471377) (lf 15179471377)) (node (lf 15192072783) (lf 9776422983688) (lf 15192072783) (lf 15192072783)) (node (lf 32409232049) (lf 11427324644372) (lf 32409232049) (lf 32409232049))) (node (node (lf 9855475836790792) (lf 17481641819208) (lf 8601229849581628) (lf 9855475836790792)) (node (lf 25684176535) (lf 32538676) (lf 25684176535) (lf 25684176535)) (node (lf 108183) (lf 6627324605788168) (lf 108183) (lf 108183)) (node (lf 17557085609182) (lf 12942120613930) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 42283665) (lf 19352551440) (lf 42283665) (lf 42283665)) (node (lf 17062190623) (lf 34124396602) (lf 17062190623) (lf 17062190623)) (node (lf 54885) (lf 22038988812) (lf 54885) (lf 54885)) (node (lf 207143) (lf 8315628480913444) (lf 207143) (lf 207143))))) (node (node (node (node (lf 34311) (lf 214327) (lf 7331290688813092) (lf 34311)) (node (lf 85543) (lf 17474107523088) (lf 85543) (lf 85543)) (node (lf 101059) (lf 16521157978176) (lf 101059) (lf 101059)) (node (lf 8530729332999330) (lf 12668020744204) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27015844485) (lf 207209) (lf 6627329169190954) (lf 27015844485)) (node (lf 25413638827) (lf 21231596574) (lf 25413638827) (lf 25413638827)) (node (lf 10891856397) (lf 14521858541582) (lf 10891856397) (lf 10891856397)) (node (lf 16317982808236) (lf 12113714110478) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 28093784713) (lf 24470383668) (lf 8386823738390578) (lf 28093784713)) (node (lf 5516420680164066322) (lf 25192494) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 28105347729) (lf 7328125834763272) (lf 28105347729) (lf 28105347729)) (node (lf 13097123361892404) (lf 8597238751192084) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 7612490269928584) (lf 34134096992) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 48590489) (lf 14043220836406) (lf 48590489) (lf 48590489)) (node (lf 111257) (lf 10189546724364) (lf 111257) (lf 111257)) (node (lf 205711) (lf 24738058296) (lf 205711) (lf 205711)))) (node (node (node (lf 6836920372497540) (lf 219457) (lf 8601364067310628) (lf 6836920372497540)) (node (lf 46485129) (lf 16513104898072) (lf 46485129) (lf 46485129)) (node (lf 28642216581) (lf 8951013599386696) (lf 28642216581) (lf 28642216581)) (node (lf 60132005) (lf 14318905096204) (lf 60132005) (lf 60132005))) (node (node (lf 53302923) (lf 215971) (lf 16378081366058) (lf 53302923)) (node (lf 8468586027) (lf 14589760677918) (lf 8468586027) (lf 8468586027)) (node (lf 16247379040964) (lf 15349987703844) (lf 16247379040964) (lf 16247379040964)) (node (lf 34288291535) (lf 13075786791950) (lf 34288291535) (lf 34288291535))) (node (node (lf 7120103941) (lf 42762298) (lf 7331293373167672) (lf 7120103941)) (node (lf 8202250789) (lf 32538670) (lf 8202250789) (lf 8202250789)) (node (lf 6128983214411523140) (lf 14315161690120) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66973367) (lf 8317825356701716) (lf 66973367) (lf 66973367))) (node (node (lf 58030753) (lf 8947707548285968) (lf 58030753) (lf 58030753)) (node (lf 16793237037) (lf 16517131452470) (lf 16793237037) (lf 16793237037)) (node (lf 114331) (lf 11427307333644) (lf 114331) (lf 114331)) (node (lf 208141) (lf 16245755795536) (lf 208141) (lf 208141)))) (node (node (node (lf 51718789) (lf 215375) (lf 7330603762476070) (lf 51718789)) (node (lf 5370334616419582986) (lf 17475181248536) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 102985) (lf 16520087396428) (lf 102985) (lf 102985)) (node (lf 120427) (lf 6624851509913614) (lf 120427) (lf 120427))) (node (node (lf 10615537167) (lf 21915301904) (lf 6697973597108272) (lf 10615537167)) (node (lf 14914706983) (lf 23110641708) (lf 14914706983) (lf 14914706983)) (node (lf 7825252091006094) (lf 16383600024618) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 29678185) (lf 6274108103346196) (lf 29678185) (lf 29678185))) (node (node (lf 41759383) (lf 51167296) (lf 8598068753628220) (lf 41759383)) (node (lf 8470687283) (lf 14043220831284) (lf 8470687283) (lf 8470687283)) (node (lf 42519) (lf 6696731277808648) (lf 42519) (lf 42519)) (node (lf 34157225194) (lf 16789606033444) (lf 34157225194) (lf 34157225194))) (node (node (lf 25677872791) (lf 16512031156240) (lf 25677872791) (lf 25677872791)) (node (lf 8740691487) (lf 27412961338) (lf 8740691487) (lf 8740691487)) (node (lf 113365) (lf 26348652556) (lf 113365) (lf 113365)) (node (lf 215327) (lf 6907841270010916) (lf 215327) (lf 215327)))) (node (node (node (lf 70153) (lf 213345) (lf 8601364335746086) (lf 70153)) (node (lf 6051088909) (lf 11840988928030) (lf 6051088909) (lf 6051088909)) (node (lf 7614145052117128) (lf 34124396640) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6561611630829422668) (lf 6485350971100174) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 6581132813) (lf 23102248995) (lf 8388197859500080) (lf 6581132813)) (node (lf 10703752285149200) (lf 17477865603116) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 15187876425) (lf 12112894105608) (lf 15187876425) (lf 15187876425)) (node (lf 16593399685296) (lf 6907839122527252) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 9857679021583368) (lf 17482178690124) (lf 8598481338927166) (lf 9857679021583368)) (node (lf 33201942183) (lf 27405621300) (lf 33201942183) (lf 33201942183)) (node (lf 126663) (lf 6909074462504968) (lf 126663) (lf 126663)) (node (lf 33356401) (lf 16790411339818) (lf 33356401) (lf 33356401))) (node (node (lf 22051) (lf 7191375148781584) (lf 22051) (lf 22051)) (node (lf 66682550) (lf 26868748352) (lf 66682550) (lf 66682550)) (node (lf 6381115388755739682) (lf 12941557517324) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 203051) (lf 6626916047021092) (lf 203051) (lf 203051))))) (node (node (node (node (lf 71301) (lf 205113) (lf 8597928093448228) (lf 71301)) (node (lf 10351222040579618) (lf 10878103600152) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 11428729413) (lf 32555072) (lf 11428729413) (lf 11428729413)) (node (lf 27576901) (lf 14317294477324) (lf 27576901) (lf 27576901))) (node (node (lf 27017945737) (lf 203117) (lf 8597654020845610) (lf 27017945737)) (node (lf 31859235499) (lf 14039999610910) (lf 31859235499) (lf 31859235499)) (node (lf 5984022775292528652) (lf 14523737596942) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 15195754063) (lf 8386131711779854) (lf 15195754063) (lf 15195754063))) (node (node (lf 14317315498638) (lf 42778676) (lf 8316592432643122) (lf 14317315498638)) (node (lf 32527697042) (lf 24444431406) (lf 32527697042) (lf 32527697042)) (node (lf 14390073069712) (lf 5991532002289672) (lf 14390073069712) (lf 14390073069712)) (node (lf 126583) (lf 8316176089247764) (lf 126583) (lf 126583))) (node (node (lf 15482395) (lf 34134097020) (lf 15482395) (lf 15482395)) (node (lf 8202774059) (lf 16517131436086) (lf 8202774059) (lf 8202774059)) (node (lf 47643) (lf 11701380979724) (lf 47643) (lf 47643)) (node (lf 209815) (lf 13494292351036) (lf 209815) (lf 209815)))) (node (node (node (lf 9703941) (lf 200005) (lf 8596691411293222) (lf 9703941)) (node (lf 48581257) (lf 12527371054104) (lf 48581257) (lf 48581257)) (node (lf 8036082504795268) (lf 26876100680) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 29150759) (lf 16792815695884) (lf 29150759) (lf 29150759))) (node (node (lf 9432437527680004) (lf 212349) (lf 6697286402335792) (lf 9432437527680004)) (node (lf 6589009423) (lf 17475986571294) (lf 6589009423) (lf 6589009423)) (node (lf 6020121941324106766) (lf 14525086070822) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17487022116046) (lf 11291507836948) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 9716666117399556) (lf 32255041594) (lf 7331430812122168) (lf 9716666117399556)) (node (lf 15718443557) (lf 27405621294) (lf 15718443557) (lf 15718443557)) (node (lf 32940337813) (lf 6625950216243208) (lf 32940337813) (lf 32940337813)) (node (lf 64612568) (lf 11429486808100) (lf 64612568) (lf 64612568))) (node (node (lf 15143559836820) (lf 11839109879824) (lf 15143559836820) (lf 15143559836820)) (node (lf 16793233965) (lf 17479207811126) (lf 16793233965) (lf 16793233965)) (node (lf 128715) (lf 12939141589004) (lf 128715) (lf 128715)) (node (lf 220433) (lf 6203878945082404) (lf 220433) (lf 220433)))) (node (node (node (lf 3936775) (lf 212309) (lf 6909078489036838) (lf 3936775)) (node (lf 31586604683) (lf 14039206893592) (lf 31586604683) (lf 31586604683)) (node (lf 10890807817) (lf 8951426721556558) (lf 10890807817) (lf 10890807817)) (node (lf 62773995) (lf 12116139991054) (lf 62773995) (lf 62773995))) (node (node (lf 21378702983) (lf 21917384728) (lf 8316454725253168) (lf 21378702983)) (node (lf 8737021485) (lf 12530055408684) (lf 8737021485) (lf 8737021485)) (node (lf 107089) (lf 15349990849584) (lf 107089) (lf 107089)) (node (lf 29678129) (lf 6907426805663764) (lf 29678129) (lf 29678129))) (node (node (lf 48049811) (lf 42793024) (lf 8387374836385852) (lf 48049811)) (node (lf 15986353703) (lf 25195572) (lf 15986353703) (lf 15986353703)) (node (lf 6165082517612825622) (lf 6697143594672136) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32815677) (lf 12941583743014) (lf 32815677) (lf 32815677))) (node (node (lf 7821947101064334) (lf 12526304652304) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8471211551) (lf 17482429013050) (lf 8471211551) (lf 8471211551)) (node (lf 65119) (lf 11429454825484) (lf 65119) (lf 65119)) (node (lf 199973) (lf 8596691142857764) (lf 199973) (lf 199973)))) (node (node (node (lf 9290325648739332) (lf 220075) (lf 6697148158074922) (lf 9290325648739332)) (node (lf 14641550861) (lf 21231590430) (lf 14641550861) (lf 14641550861)) (node (lf 14871377053832) (lf 14527762571272) (lf 14871377053832) (lf 14871377053832)) (node (lf 6561611630827837484) (lf 8385307078052878) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 10884489743) (lf 14041901471788) (lf 16791205105712) (lf 10884489743)) (node (lf 63267501) (lf 13767013339180) (lf 63267501) (lf 63267501)) (node (lf 15187876369) (lf 14311925749768) (lf 15187876369) (lf 15187876369)) (node (lf 31255155) (lf 6626776460582932) (lf 31255155) (lf 31255155))) (node (node (lf 24872563351) (lf 28479367203) (lf 16793889460292) (lf 24872563351)) (node (lf 8668024526163094) (lf 28479367220) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 111193) (lf 8386818101245960) (lf 111193) (lf 111193)) (node (lf 33350209) (lf 14317315465264) (lf 33350209) (lf 33350209))) (node (node (lf 87715) (lf 13763255242768) (lf 87715) (lf 87715)) (node (lf 34141465758) (lf 14183613110336) (lf 34141465758) (lf 34141465758)) (node (lf 117443) (lf 16377544461324) (lf 117443) (lf 117443)) (node (lf 203057) (lf 8315765919867940) (lf 203057) (lf 203057))))) (node (node (node (node (lf 71303) (lf 219451) (lf 8598065532402724) (lf 71303)) (node (lf 48057991) (lf 11840183621656) (lf 48057991) (lf 48057991)) (node (lf 11428727301) (lf 34124396608) (lf 11428727301) (lf 11428727301)) (node (lf 30722629) (lf 12943168136204) (lf 30722629) (lf 30722629))) (node (node (lf 71179) (lf 205711) (lf 12942105933866) (lf 71179)) (node (lf 31859235493) (lf 16513910210590) (lf 31859235493) (lf 31859235493)) (node (lf 31864494789) (lf 14522665423892) (lf 31864494789) (lf 31864494789)) (node (lf 6597710796861000782) (lf 8386544028643342) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 13380115) (lf 34142485556) (lf 8317829383233586) (lf 13380115)) (node (lf 7664330261) (lf 32535598) (lf 7664330261) (lf 7664330261)) (node (lf 16520779501712) (lf 8595175556261896) (lf 16520779501712) (lf 16520779501712)) (node (lf 13167629817138230) (lf 8316450967156756) (lf 13167629817138230) (lf 13167629817138230))) (node (node (lf 79499) (lf 7047339124469776) (lf 79499) (lf 79499)) (node (lf 5660817894048293914) (lf 14043226085430) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 6237280849675981850) (lf 12938336279564) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 200969) (lf 16380510395452) (lf 200969) (lf 200969)))) (node (node (node (lf 18094597) (lf 213321) (lf 6697147621204006) (lf 18094597)) (node (lf 23665920136) (lf 20433630232) (lf 23665920136) (lf 23665920136)) (node (lf 20746823) (lf 14183617829964) (lf 20746823) (lf 20746823)) (node (lf 64868007) (lf 16793889441804) (lf 64868007) (lf 64868007))) (node (node (lf 9434640309031940) (lf 221565) (lf 8315767530480688) (lf 9434640309031940)) (node (lf 14911036943) (lf 23102250028) (lf 14911036943) (lf 14911036943)) (node (lf 32132931275) (lf 14524550246442) (lf 32132931275) (lf 32132931275)) (node (lf 29679213) (lf 12665897381908) (lf 29679213) (lf 29679213))) (node (node (lf 55915157) (lf 26894700608) (lf 16242520936504) (lf 55915157)) (node (lf 15719492117) (lf 16521157978158) (lf 15719492117) (lf 15719492117)) (node (lf 7755433910044820) (lf 5992768952880136) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 64598200) (lf 12666437398564) (lf 64598200) (lf 64598200))) (node (node (lf 81439) (lf 19342580752) (lf 81439) (lf 81439)) (node (lf 97855) (lf 28476211258) (lf 97855) (lf 97855)) (node (lf 113245) (lf 19891496972) (lf 113245) (lf 113245)) (node (lf 206101) (lf 7329778860313636) (lf 206101) (lf 206101)))) (node (node (node (lf 39654023) (lf 221525) (lf 8386822127777830) (lf 39654023)) (node (lf 16103487915146) (lf 14588962711576) (lf 16103487915146) (lf 16103487915146)) (node (lf 5912387943877872648) (lf 17482429036622) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65920747) (lf 5851894829828110) (lf 65920747) (lf 65920747))) (node (node (lf 10877042234502) (lf 17480959458328) (lf 13080350194736) (lf 10877042234502)) (node (lf 15183667759) (lf 23117984812) (lf 15183667759) (lf 15183667759)) (node (lf 10892384785) (lf 16247776401468) (lf 10892384785) (lf 10892384785)) (node (lf 15194169905) (lf 5992770563492884) (lf 15194169905) (lf 15194169905))) (node (node (lf 6414433838244998) (lf 34142485568) (lf 8388199470112828) (lf 6414433838244998)) (node (lf 25684176563) (lf 27669332020) (lf 25684176563) (lf 25684176563)) (node (lf 126681) (lf 8597099701624840) (lf 126681) (lf 126681)) (node (lf 6885977045520137278) (lf 16377557605414) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 7824008685366414) (lf 13763241607184) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17062196767) (lf 32241664058) (lf 17062196767) (lf 17062196767)) (node (lf 114335) (lf 12941289080844) (lf 114335) (lf 114335)) (node (lf 208165) (lf 6697147352768548) (lf 208165) (lf 208165)))) (node (node (node (lf 9293625259201028) (lf 202083) (lf 8315629286219818) (lf 9293625259201028)) (node (lf 8200149517) (lf 21231593502) (lf 8200149517) (lf 8200149517)) (node (lf 61709003) (lf 29973563404) (lf 61709003) (lf 61709003)) (node (lf 32408718029) (lf 7330050785432590) (lf 32408718029) (lf 32408718029))) (node (node (lf 10884489737) (lf 26217609260) (lf 7331017689952306) (lf 10884489737)) (node (lf 91699) (lf 14591639726124) (lf 91699) (lf 91699)) (node (lf 15192072721) (lf 5217063493704712) (lf 15192072721) (lf 15192072721)) (node (lf 64349875) (lf 12114519416852) (lf 64349875) (lf 64349875))) (node (node (lf 24870464137) (lf 28505339988) (lf 8390126299830352) (lf 24870464137)) (node (lf 8739122741) (lf 34124382260) (lf 8739122741) (lf 8739122741)) (node (lf 25473609) (lf 13074981485576) (lf 25473609) (lf 25473609)) (node (lf 32817729) (lf 13080633310258) (lf 32817729) (lf 32817729))) (node (node (lf 10280715588487714) (lf 14038133151760) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 17071673) (lf 27412961344) (lf 17071673) (lf 17071673)) (node (lf 118467) (lf 12667215434764) (lf 118467) (lf 118467)) (node (lf 202035) (lf 6697697108586532) (lf 202035) (lf 202035)))))) (node (node (node (node (node (lf 5637) (lf 220469) (lf 8597653215539236) (lf 5637)) (node (lf 60119717) (lf 14587888969744) (lf 60119717) (lf 60119717)) (node (lf 17068593) (lf 27681397824) (lf 17068593) (lf 17068593)) (node (lf 124611) (lf 16240641856524) (lf 124611) (lf 124611))) (node (node (lf 52761223) (lf 201065) (lf 6908391831135274) (lf 52761223)) (node (lf 14641547789) (lf 12528183700510) (lf 14641547789) (lf 14641547789)) (node (lf 105037) (lf 31733897228) (lf 105037) (lf 105037)) (node (lf 16524545476780) (lf 6697144399978510) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 23798817423) (lf 51167278) (lf 7331292567861298) (lf 23798817423)) (node (lf 7933290003) (lf 16515792429100) (lf 7933290003) (lf 7933290003)) (node (lf 28105872017) (lf 6624438387743752) (lf 28105872017) (lf 28105872017)) (node (lf 16807938613) (lf 6697282644239380) (lf 16807938613) (lf 16807938613))) (node (node (lf 7610840062175368) (lf 32263430240) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 21449081646132) (lf 24452822070) (lf 21449081646132) (lf 21449081646132)) (node (lf 56994457) (lf 8388192490790920) (lf 56994457) (lf 56994457)) (node (lf 201607) (lf 13081438616632) (lf 201607) (lf 201607)))) (node (node (node (lf 83595) (lf 211265) (lf 8599302482993188) (lf 83595)) (node (lf 48582309) (lf 20417898520) (lf 48582309) (lf 48582309)) (node (lf 30789702341) (lf 14183080959048) (lf 30789702341) (lf 30789702341)) (node (lf 62245541) (lf 24723353612) (lf 62245541) (lf 62245541))) (node (node (lf 44899979) (lf 202101) (lf 8598066337709098) (lf 44899979)) (node (lf 16243074880676) (lf 14040012199966) (lf 16243074880676) (lf 16243074880676)) (node (lf 16245767640260) (lf 14522669618212) (lf 16245767640260) (lf 16245767640260)) (node (lf 32409243343) (lf 8316450161850382) (lf 32409243343) (lf 32409243343))) (node (node (lf 7400970914441363) (lf 24470419510) (lf 8601365946358834) (lf 7400970914441363)) (node (lf 7126927893) (lf 28476211246) (lf 7126927893) (lf 7126927893)) (node (lf 108179) (lf 12940772145160) (lf 108179) (lf 108179)) (node (lf 66973427) (lf 8598063384919060) (lf 66973427) (lf 66973427))) (node (node (lf 49624725) (lf 10877021469712) (lf 49624725) (lf 49624725)) (node (lf 16794286651) (lf 8951011183467574) (lf 16794286651) (lf 16794286651)) (node (lf 113307) (lf 16786641656844) (lf 113307) (lf 113307)) (node (lf 199949) (lf 16793095694398) (lf 199949) (lf 199949)))) (node (node (node (lf 43324037) (lf 216397) (lf 8597103728156710) (lf 43324037)) (node (lf 7931189803) (lf 20426293272) (lf 7931189803) (lf 7931189803)) (node (lf 54365831) (lf 16520084242508) (lf 54365831) (lf 54365831)) (node (lf 24753131276360) (lf 11015017736206) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 10615529999) (lf 26210238480) (lf 6908804953305136) (lf 10615529999)) (node (lf 14914706987) (lf 23100680236) (lf 14914706987) (lf 14914706987)) (node (lf 32132404879) (lf 14527771484202) (lf 32132404879) (lf 32132404879)) (node (lf 15195755057) (lf 16239310198804) (lf 15195755057) (lf 15195755057))) (node (node (lf 14430743) (lf 28496930880) (lf 13081960807484) (lf 14430743)) (node (lf 5552520258378024980) (lf 32244817966) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 61017) (lf 6204150064894984) (lf 61017) (lf 61017)) (node (lf 33355323) (lf 22053703716) (lf 33355323) (lf 33355323))) (node (node (lf 5155429569463331854) (lf 12526286301200) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8740695599) (lf 26876088378) (lf 8740695599) (lf 8740695599)) (node (lf 32815701) (lf 24738033676) (lf 32815701) (lf 32815701)) (node (lf 220441) (lf 6485628801799204) (lf 220441) (lf 220441)))) (node (node (node (lf 52240007) (lf 218459) (lf 8599302751428646) (lf 52240007)) (node (lf 6588487181) (lf 17475181279256) (lf 6588487181) (lf 6588487181)) (node (lf 29180138181) (lf 17483234342996) (lf 29180138181) (lf 29180138181)) (node (lf 121453) (lf 6907426000357390) (lf 121453) (lf 121453))) (node (node (lf 14177456166022) (lf 21918971934) (lf 8598479459878960) (lf 14177456166022)) (node (lf 15183667729) (lf 23110647852) (lf 15183667729) (lf 15183667729)) (node (lf 13040393745) (lf 10188741416968) (lf 13040393745) (lf 13040393745)) (node (lf 32408707761) (lf 6274520420209684) (lf 32408707761) (lf 32408707761))) (node (node (lf 9857674860046344) (lf 27431583820) (lf 7331843934292030) (lf 9857674860046344)) (node (lf 25683650215) (lf 34124365876) (lf 25683650215) (lf 25683650215)) (node (lf 114375) (lf 7331012052807688) (lf 114375) (lf 114375)) (node (lf 17557085600958) (lf 13079559568426) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 21650550928) (lf 16512031162384) (lf 21650550928) (lf 21650550928)) (node (lf 5733016363415923758) (lf 14045636759616) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 54887) (lf 16239836547084) (lf 54887) (lf 54887)) (node (lf 208167) (lf 8385997225615396) (lf 208167) (lf 208167))))) (node (node (node (node (lf 9739) (lf 219447) (lf 12941300627492) (lf 9739)) (node (lf 7394315783) (lf 16512034332688) (lf 7394315783) (lf 7394315783)) (node (lf 102083) (lf 28486707264) (lf 102083) (lf 102083)) (node (lf 117349) (lf 12942899699724) (lf 117349) (lf 117349))) (node (node (lf 40178309) (lf 209257) (lf 6908804147998762) (lf 40178309)) (node (lf 31856089771) (lf 21238936606) (lf 31856089771) (lf 31856089771)) (node (lf 14651005453) (lf 14522663851022) (lf 14651005453) (lf 14651005453)) (node (lf 16524543891628) (lf 6486175604827150) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 28097987217) (lf 42762292) (lf 8597929972496434) (lf 28097987217)) (node (lf 24474633362) (lf 32241641518) (lf 24474633362) (lf 24474633362)) (node (lf 32401365649) (lf 8594763239398408) (lf 32401365649) (lf 32401365649)) (node (lf 64349909) (lf 6697694961102868) (lf 64349909) (lf 64349909))) (node (node (lf 7612490269927560) (lf 34142485600) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 94873) (lf 14180660314166) (lf 94873) (lf 94873)) (node (lf 47699) (lf 21512068108) (lf 47699) (lf 47699)) (node (lf 206083) (lf 16242534570040) (lf 206083) (lf 206083)))) (node (node (node (lf 68101) (lf 220481) (lf 6274522836128806) (lf 68101)) (node (lf 48582281) (lf 20433627160) (lf 48582281) (lf 48582281)) (node (lf 30789700229) (lf 14595397822536) (lf 30789700229) (lf 30789700229)) (node (lf 118375) (lf 25260226572) (lf 118375) (lf 118375))) (node (node (lf 13904191757451) (lf 199555) (lf 16790399799338) (lf 13904191757451)) (node (lf 6589011471) (lf 14589768017950) (lf 6589011471) (lf 6589011471)) (node (lf 106063) (lf 16247770109988) (lf 106063) (lf 106063)) (node (lf 17487022118118) (lf 7331837491841038) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 11415071237) (lf 51150906) (lf 12943984982072) (lf 11415071237)) (node (lf 8202250773) (lf 34124365870) (lf 8202250773) (lf 8202250773)) (node (lf 6128138514200037396) (lf 16789062871048) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64868023) (lf 8599300335509524) (lf 64868023) (lf 64868023))) (node (node (lf 58030741) (lf 11839094151184) (lf 58030741) (lf 58030741)) (node (lf 8740170285) (lf 24460181558) (lf 8740170285) (lf 8740170285)) (node (lf 108235) (lf 11702186289164) (lf 108235) (lf 108235)) (node (lf 197903) (lf 16795511613520) (lf 197903) (lf 197903)))) (node (node (node (lf 51726981) (lf 216399) (lf 12254374290470) (lf 51726981)) (node (lf 5372024291182269986) (lf 13764321644568) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 9816541705) (lf 17482160601164) (lf 9816541705) (lf 9816541705)) (node (lf 29153899) (lf 6695220254615566) (lf 29153899) (lf 29153899))) (node (node (lf 4866635143709463558) (lf 26210269200) (lf 6909079831214128) (lf 4866635143709463558)) (node (lf 14910508559) (lf 16515789252652) (lf 14910508559) (lf 14910508559)) (node (lf 8389164252632206) (lf 16795916888106) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 15195230801) (lf 6485214337452052) (lf 15195230801) (lf 15195230801))) (node (node (lf 40185479) (lf 32255041600) (lf 7331843665856572) (lf 40185479)) (node (lf 7664854567) (lf 24452820020) (lf 7664854567) (lf 7664854567)) (node (lf 60999) (lf 7330049980126216) (lf 60999) (lf 60999)) (node (lf 32828013) (lf 11704633152550) (lf 32828013) (lf 32828013))) (node (node (lf 25677872783) (lf 19359885328) (lf 25677872783) (lf 25677872783)) (node (lf 17062723119) (lf 14596199980090) (lf 17062723119) (lf 17062723119)) (node (lf 113357) (lf 27959271436) (lf 113357) (lf 113357)) (node (lf 217375) (lf 7330053738222628) (lf 217375) (lf 217375)))) (node (node (node (lf 3359904263) (lf 215393) (lf 6274935689863210) (lf 3359904263)) (node (lf 14641550885) (lf 12528165346334) (lf 14641550885) (lf 14641550885)) (node (lf 14320680929416) (lf 17486992439408) (lf 14320680929416) (lf 14320680929416)) (node (lf 6561611630829422636) (lf 6626088460504078) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 10876100109) (lf 23128211500) (lf 8599304093605936) (lf 10876100109)) (node (lf 10703754299202576) (lf 7191378906877996) (lf 10703754299202576) (lf 10703754299202576)) (node (lf 10891858449) (lf 12250333583368) (lf 10891858449) (lf 10891858449)) (node (lf 32408969392) (lf 11702202553364) (lf 32408969392) (lf 32408969392))) (node (node (lf 9857679021582344) (lf 27700019278) (lf 8599305972654142) (lf 9857679021582344)) (node (lf 6697699689188502) (lf 27412961332) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 102039) (lf 7331286930716680) (lf 102039) (lf 102039)) (node (lf 33356385) (lf 12942925920304) (lf 33356385) (lf 33356385))) (node (node (lf 26147) (lf 7261743893483536) (lf 26147) (lf 26147)) (node (lf 34141465758) (lf 16519547359296) (lf 34141465758) (lf 34141465758)) (node (lf 118501) (lf 13078996995084) (lf 118501) (lf 118501)) (node (lf 208171) (lf 6697284791723044) (lf 208171) (lf 208171))))) (node (node (node (node (lf 75397) (lf 210235) (lf 6909215659555876) (lf 75397)) (node (lf 10351220965000198) (lf 10878110940184) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 13578310213) (lf 34124382272) (lf 13578310213) (lf 13578310213)) (node (lf 27576869) (lf 23649607692) (lf 27576869) (lf 27576869))) (node (node (lf 52765321) (lf 207213) (lf 6697972791801898) (lf 52765321)) (node (lf 25413638821) (lf 14177439088670) (lf 25413638821) (lf 25413638821)) (node (lf 28105348805) (lf 14525079779342) (lf 28105348805) (lf 28105348805)) (node (lf 17075330639) (lf 6627325411094542) (lf 17075330639) (lf 17075330639))) (node (node (lf 7330465535302792) (lf 51167284) (lf 8598067411450930) (lf 7330465535302792)) (node (lf 16654588003474) (lf 24460160046) (lf 16654588003474) (lf 16654588003474)) (node (lf 8458639374389392) (lf 6202638236395528) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 31254071) (lf 8597651068055572) (lf 31254071) (lf 31254071))) (node (node (lf 15480339) (lf 34142485628) (lf 15480339) (lf 15480339)) (node (lf 8471209515) (lf 24460165174) (lf 8471209515) (lf 8471209515)) (node (lf 63051) (lf 12113699413004) (lf 63051) (lf 63051)) (node (lf 220075) (lf 14318926078012) (lf 220075) (lf 220075)))) (node (node (node (lf 18092549) (lf 202053) (lf 6274935152992294) (lf 18092549)) (node (lf 48587401) (lf 12527378394136) (lf 48587401) (lf 48587401)) (node (lf 8036632260609156) (lf 17481623715912) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64872167) (lf 13494536666124) (lf 64872167) (lf 64872167))) (node (node (lf 9434636550935556) (lf 213919) (lf 6908392636441648) (lf 9434636550935556)) (node (lf 14911036967) (lf 16513913380894) (lf 14911036967) (lf 14911036967)) (node (lf 6020685853485732878) (lf 15349988228134) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17486886587598) (lf 11428946791444) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 40184467) (lf 42793018) (lf 13493740800056) (lf 40184467)) (node (lf 15718443541) (lf 27412961326) (lf 15718443541) (lf 15718443541)) (node (lf 32941386437) (lf 7329637663262728) (lf 32941386437) (lf 32941386437)) (node (lf 64612536) (lf 11704364717092) (lf 64612536) (lf 64612536))) (node (node (lf 29577265306) (lf 8948669620967440) (lf 29577265306) (lf 29577265306)) (node (lf 11122667829094444) (lf 26862452794) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 104091) (lf 13076581066764) (lf 104091) (lf 104091)) (node (lf 198933) (lf 6626091413294116) (lf 198933) (lf 198933)))) (node (node (node (lf 10228231) (lf 214357) (lf 7331290957248550) (lf 10228231)) (node (lf 23130358922) (lf 14176638508056) (lf 23130358922) (lf 23130358922)) (node (lf 14112033289) (lf 16520352677966) (lf 14112033289) (lf 14112033289)) (node (lf 65919723) (lf 12253578945550) (lf 65919723) (lf 65919723))) (node (node (lf 27821153927) (lf 26212352024) (lf 8386823469955120) (lf 27821153927)) (node (lf 6589012497) (lf 12530062748716) (lf 6589012497) (lf 6589012497)) (node (lf 10892384841) (lf 16385212210224) (lf 10892384841) (lf 10892384841)) (node (lf 15195218481) (lf 7329639273875476) (lf 15195218481) (lf 15195218481))) (node (node (lf 41758343) (lf 32540224) (lf 8598481070491708) (lf 41758343)) (node (lf 5586648824694721558) (lf 32535604) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 111315) (lf 6908249828777992) (lf 111315) (lf 111315)) (node (lf 16807942717) (lf 13079022697510) (lf 16807942717) (lf 16807942717))) (node (node (lf 7824008820896918) (lf 19344159760) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 17062196791) (lf 28479367226) (lf 17062196791) (lf 17062196791)) (node (lf 48671) (lf 11704333781004) (lf 48671) (lf 48671)) (node (lf 202021) (lf 6274934884556836) (lf 202021) (lf 202021)))) (node (node (node (lf 9293624183622660) (lf 221537) (lf 6908254392180778) (lf 9293624183622660)) (node (lf 8200149541) (lf 21238930462) (lf 8200149541) (lf 8200149541)) (node (lf 104011) (lf 15352396292104) (lf 104011) (lf 104011)) (node (lf 32408721101) (lf 6485625849009166) (lf 32408721101) (lf 32408721101))) (node (node (lf 6581131785) (lf 23128227884) (lf 8390122004863024) (lf 6581131785)) (node (lf 32392960657) (lf 14041891248172) (lf 32392960657) (lf 32392960657)) (node (lf 15192072777) (lf 16236078438408) (lf 15192072777) (lf 15192072777)) (node (lf 30729779) (lf 6697145205284884) (lf 30729779) (lf 30729779))) (node (node (lf 24870465161) (lf 28496937044) (lf 16245742162000) (lf 24870465161)) (node (lf 8668436978551958) (lf 28486707252) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 25473621) (lf 8597924335351816) (lf 25473621) (lf 25473621)) (node (lf 33342017) (lf 23664316464) (lf 33342017) (lf 33342017))) (node (node (lf 91811) (lf 7262018771392528) (lf 91811) (lf 91811)) (node (lf 8740698681) (lf 14595931543616) (lf 8740698681) (lf 8740698681)) (node (lf 117411) (lf 16789862894604) (lf 117411) (lf 117411)) (node (lf 207153) (lf 8386134664569892) (lf 207153) (lf 207153))))) (node (node (node (node (lf 75399) (lf 198973) (lf 13491056445476) (lf 75399)) (node (lf 60649127) (lf 20417895448) (lf 60649127) (lf 60649127)) (node (lf 5840188786643076100) (lf 7262026287585352) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30722597) (lf 14317562913804) (lf 30722597) (lf 30722597))) (node (node (lf 3938827) (lf 209263) (lf 8316453919946794) (lf 3938827)) (node (lf 12942929384612) (lf 21238939678) (lf 12942929384612) (lf 12942929384612)) (node (lf 31867642573) (lf 15349983509524) (lf 31867642573) (lf 31867642573)) (node (lf 6597710796861000750) (lf 6697969033705486) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 39660179) (lf 24470388790) (lf 8599304362041394) (lf 39660179)) (node (lf 15718443571) (lf 34124362798) (lf 15718443571) (lf 15718443571)) (node (lf 43603) (lf 11291504691208) (lf 43603) (lf 43603)) (node (lf 126707) (lf 8597925945964564) (lf 126707) (lf 126707))) (node (node (lf 41760403) (lf 10464712994832) (lf 41760403) (lf 41760403)) (node (lf 5660817894048289818) (lf 14043233425462) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 114397) (lf 13488094190604) (lf 114397) (lf 114397)) (node (lf 201993) (lf 16792827258940) (lf 201993) (lf 201993)))) (node (node (node (lf 9710085) (lf 214345) (lf 6908253855309862) (lf 9710085)) (node (lf 24739661960) (lf 13764315349016) (lf 24739661960) (lf 24739661960)) (node (lf 54366919) (lf 8458432923343948) (lf 54366919) (lf 54366919)) (node (lf 60657319) (lf 27944591372) (lf 60657319) (lf 60657319))) (node (node (lf 9434640309819908) (lf 210303) (lf 8386136275182640) (lf 9434640309819908)) (node (lf 8468059687) (lf 14041878649900) (lf 8468059687) (lf 8468059687)) (node (lf 28105873039) (lf 14525087119402) (lf 28105873039) (lf 28105873039)) (node (lf 15195757137) (lf 12940775290900) (lf 15195757137) (lf 15195757137))) (node (node (lf 55913093) (lf 27423184960) (lf 16379960414264) (lf 55913093)) (node (lf 15717386773) (lf 28486707246) (lf 15717386773) (lf 15717386773)) (node (lf 8600134121530516) (lf 6203875186985992) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64073912) (lf 12941315307556) (lf 64073912) (lf 64073912))) (node (node (lf 10069194215795726) (lf 19344153616) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8740697655) (lf 25198650) (lf 8740697655) (lf 8740697655)) (node (lf 25475669) (lf 22053668876) (lf 25475669) (lf 25475669)) (node (lf 211225) (lf 11429472128036) (lf 211225) (lf 211225)))) (node (node (node (lf 43848327) (lf 210263) (lf 6909215927991334) (lf 43848327)) (node (lf 31451858058) (lf 16513104920600) (lf 31451858058) (lf 31451858058)) (node (lf 5912387943877871624) (lf 16521157984340) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62772939) (lf 6203738553337870) (lf 62772939) (lf 62772939))) (node (node (lf 7258857692533894) (lf 21918941214) (lf 8386960908909616) (lf 7258857692533894)) (node (lf 15179472401) (lf 13766999703596) (lf 15179472401) (lf 15179472401)) (node (lf 13040393801) (lf 14526166108222) (lf 13040393801) (lf 13040393801)) (node (lf 29663793) (lf 6203876797598740) (lf 29663793) (lf 29663793))) (node (node (lf 78361) (lf 26894712904) (lf 16243057807420) (lf 78361)) (node (lf 24878343847) (lf 28476211252) (lf 24878343847) (lf 24878343847)) (node (lf 111255) (lf 6626912288924680) (lf 111255) (lf 111255)) (node (lf 34291445439) (lf 16789874468902) (lf 34291445439) (lf 34291445439))) (node (node (lf 42286745) (lf 14038120562704) (lf 42286745) (lf 42286745)) (node (lf 8470158879) (lf 32555066) (lf 8470158879) (lf 8470158879)) (node (lf 25473617) (lf 13078728558604) (lf 25473617) (lf 25473617)) (node (lf 197927) (lf 6908253586874404) (lf 197927) (lf 197927)))) (node (node (node (lf 20573393543) (lf 204131) (lf 8597104265027626) (lf 20573393543)) (node (lf 14645748269) (lf 21238933534) (lf 14645748269) (lf 14645748269)) (node (lf 53843595) (lf 28364526604) (lf 53843595) (lf 53843595)) (node (lf 32408717997) (lf 11701397246990) (lf 32408717997) (lf 32408717997))) (node (node (lf 9575649051678728) (lf 26220194862) (lf 8316180115779634) (lf 9575649051678728)) (node (lf 7933291059) (lf 14591647066156) (lf 7933291059) (lf 7933291059)) (node (lf 28105874121) (lf 11014210853896) (lf 28105874121) (lf 28105874121)) (node (lf 64874163) (lf 8315626333429780) (lf 64874163) (lf 64874163))) (node (node (lf 29173822101) (lf 17483252431956) (lf 16386939738216) (lf 29173822101)) (node (lf 7664855577) (lf 32244817972) (lf 7664855577) (lf 7664855577)) (node (lf 25473561) (lf 8386955540200456) (lf 25473561) (lf 25473561)) (node (lf 29672001) (lf 14317583900722) (lf 29672001) (lf 29672001))) (node (node (lf 10280714512909316) (lf 14175564766224) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 17071665) (lf 17482160576576) (lf 17071665) (lf 17071665)) (node (lf 118435) (lf 12942094390284) (lf 118435) (lf 118435)) (node (lf 211253) (lf 6908803342692388) (lf 211253) (lf 211253)))))) (node (node (node (node (node (lf 5639) (lf 210231) (lf 6697971986495524) (lf 5639)) (node (lf 60115589) (lf 16512031178768) (lf 60115589) (lf 60115589)) (node (lf 11263474171670576) (lf 17482429013056) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 124579) (lf 16790399767564) (lf 124579) (lf 124579))) (node (node (lf 20573393541) (lf 202089) (lf 12254911161386) (lf 20573393541)) (node (lf 14645746189) (lf 8949358694788126) (lf 14645746189) (lf 14645746189)) (node (lf 14651005515) (lf 14519711049742) (lf 14651005515) (lf 14651005515)) (node (lf 8460567284127916) (lf 6908250634084366) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 28093784719) (lf 42793006) (lf 12943179675698) (lf 28093784719)) (node (lf 5514450355327091730) (lf 17477865633836) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 32401366673) (lf 6694807132445704) (lf 32401366673) (lf 32401366673)) (node (lf 16807930421) (lf 7330601346556948) (lf 16807930421) (lf 16807930421))) (node (node (lf 7612490269928596) (lf 42793056) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 48590489) (lf 24460162102) (lf 48590489) (lf 48590489)) (node (lf 111305) (lf 8599298724896776) (lf 111305) (lf 111305)) (node (lf 201987) (lf 13493755480120) (lf 201987) (lf 201987)))) (node (node (node (lf 99979) (lf 213313) (lf 16377276059684) (lf 99979)) (node (lf 43862665) (lf 13764315342872) (lf 43862665) (lf 43862665)) (node (lf 28641168005) (lf 8458432386473032) (lf 28641168005) (lf 28641168005)) (node (lf 64342725) (lf 13081949796364) (lf 64342725) (lf 64342725))) (node (node (lf 53288587) (lf 203659) (lf 13491861751850) (lf 53288587)) (node (lf 16243075668644) (lf 14177443814430) (lf 16243075668644) (lf 16243075668644)) (node (lf 16247379040970) (lf 14523474927652) (lf 16247379040970) (lf 16247379040970)) (node (lf 34288819919) (lf 8386818906552334) (lf 34288819919) (lf 34288819919))) (node (node (lf 76309) (lf 26220230710) (lf 6697974670850104) (lf 76309)) (node (lf 15717393957) (lf 25198638) (lf 15717393957) (lf 15717393957)) (node (lf 109141) (lf 13078211099656) (lf 109141) (lf 109141)) (node (lf 64874167) (lf 13488908961812) (lf 64874167) (lf 64874167))) (node (node (lf 49627797) (lf 10877029858320) (lf 49627797) (lf 49627797)) (node (lf 8202775085) (lf 14592981903414) (lf 8202775085) (lf 8202775085)) (node (lf 114379) (lf 21513644044) (lf 114379) (lf 114379)) (node (lf 203021) (lf 14319999819844) (lf 203021) (lf 203021)))) (node (node (node (lf 51712645) (lf 210255) (lf 6626916315456550) (lf 51712645)) (node (lf 7931188747) (lf 16513104904216) (lf 7931188747) (lf 7931188747)) (node (lf 60657287) (lf 27412971596) (lf 60657287) (lf 60657287)) (node (lf 24754071587912) (lf 6202639041701902) (lf 24754071587912) (lf 24754071587912))) (node (node (lf 10611334667) (lf 21915287568) (lf 12668033331248) (lf 10611334667)) (node (lf 14910510607) (lf 23102253100) (lf 14910510607) (lf 14910510607)) (node (lf 32132402831) (lf 28364558378) (lf 32132402831) (lf 32132402831)) (node (lf 29679153) (lf 16789066016788) (lf 29679153) (lf 29679153))) (node (node (lf 14433815) (lf 28505319488) (lf 8316593774820412) (lf 14433815)) (node (lf 5552520258781464596) (lf 34124396590) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 45591) (lf 6485625043702792) (lf 45591) (lf 45591)) (node (lf 66975475) (lf 16239850215460) (lf 66975475) (lf 66975475))) (node (node (lf 25677872795) (lf 19344156688) (lf 25677872795) (lf 25677872795)) (node (lf 8740695583) (lf 17481623703610) (lf 8740695583) (lf 8740695583)) (node (lf 32815693) (lf 25274906636) (lf 32815693) (lf 32815693)) (node (lf 210207) (lf 6626366291203108) (lf 210207) (lf 210207)))) (node (node (node (lf 43855495) (lf 207763) (lf 16377544495142) (lf 43855495)) (node (lf 14642600491) (lf 11840973199390) (lf 14642600491) (lf 14642600491)) (node (lf 28104297097) (lf 32244818016) (lf 28104297097) (lf 28104297097)) (node (lf 16806894157) (lf 7329638468569102) (lf 16806894157) (lf 16806894157))) (node (node (lf 74257) (lf 26213939230) (lf 14317300785200) (lf 74257)) (node (lf 10700453750265872) (lf 16515789258796) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 15187877393) (lf 21510494216) (lf 15187877393) (lf 15187877393)) (node (lf 32408983760) (lf 6485626654315540) (lf 32408983760) (lf 32408983760))) (node (node (lf 9857679021583380) (lf 27423209548) (lf 13494546106430) (lf 9857679021583380)) (node (lf 25683650199) (lf 26868748340) (lf 25683650199) (lf 25683650199)) (node (lf 126687) (lf 8316174478635016) (lf 126687) (lf 126687)) (node (lf 17557083503806) (lf 13491876431914) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 18979) (lf 19359891472) (lf 18979) (lf 18979)) (node (lf 34275683999) (lf 14183076237376) (lf 34275683999) (lf 34275683999)) (node (lf 58983) (lf 16789594458124) (lf 58983) (lf 58983)) (node (lf 197931) (lf 8597103459721252) (lf 197931) (lf 197931))))) (node (node (node (node (lf 4650039322884967428) (lf 198969) (lf 8316453114640420) (lf 4650039322884967428)) (node (lf 13838868007) (lf 17474107537424) (lf 13838868007) (lf 13838868007)) (node (lf 104131) (lf 17483234322496) (lf 104131) (lf 104131)) (node (lf 28627557) (lf 13080339177484) (lf 28627557) (lf 28627557))) (node (node (lf 52761221) (lf 199021) (lf 12667228024874) (lf 52761221)) (node (lf 25412589221) (lf 17475986551838) (lf 25412589221) (lf 25412589221)) (node (lf 14649952781) (lf 12113708605454) (lf 14649952781) (lf 14649952781)) (node (lf 122479) (lf 6697281838933006) (lf 122479) (lf 122479))) (node (node (lf 12116140825736) (lf 51150900) (lf 7331430006815794) (lf 12116140825736)) (node (lf 32528492194) (lf 32532526) (lf 32528492194) (lf 32528492194)) (node (lf 32401363601) (lf 11015016163336) (lf 32401363601) (lf 32401363601)) (node (lf 64342741) (lf 6908801195208724) (lf 64342741) (lf 64342741))) (node (node (lf 79387) (lf 32255047792) (lf 79387) (lf 79387)) (node (lf 8471737907) (lf 14592978747446) (lf 8471737907) (lf 8471737907)) (node (lf 47691) (lf 11289062546444) (lf 47691) (lf 47691)) (node (lf 207763) (lf 16379973524536) (lf 207763) (lf 207763)))) (node (node (node (lf 3412485) (lf 222127) (lf 6626366559638566) (lf 3412485)) (node (lf 48587429) (lf 12527362665496) (lf 48587429) (lf 48587429)) (node (lf 8036632798268098) (lf 14595405162568) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 29151847) (lf 16243057784844) (lf 29151847) (lf 29151847))) (node (node (lf 10339228171) (lf 201607) (lf 6486180168229936) (lf 10339228171)) (node (lf 14911036971) (lf 16513910226974) (lf 14911036971) (lf 14911036971)) (node (lf 14919441935) (lf 16383598451748) (lf 14919441935) (lf 14919441935)) (node (lf 16524813913294) (lf 8317824551395342) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 11422413333) (lf 42778682) (lf 8316455798995000) (lf 11422413333)) (node (lf 15719494197) (lf 26868748334) (lf 15719494197) (lf 15719494197)) (node (lf 6128983214411523092) (lf 5992631513925640) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64875193) (lf 16787447009300) (lf 64875193) (lf 64875193))) (node (node (lf 25274954900) (lf 7189451003418640) (lf 25274954900) (lf 25274954900)) (node (lf 16794286645) (lf 17479207796790) (lf 16794286645) (lf 16794286645)) (node (lf 128723) (lf 12114504722444) (lf 128723) (lf 128723)) (node (lf 211217) (lf 31717382248) (lf 211217) (lf 211217)))) (node (node (node (lf 13491068014725) (lf 218447) (lf 8386134933005350) (lf 13491068014725)) (node (lf 5372023466279846922) (lf 13764328984600) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 10890808841) (lf 14596203128910) (lf 10890808841) (lf 10890808841)) (node (lf 28628523) (lf 7328538956933134) (lf 28628523) (lf 28628523))) (node (node (lf 21378702987) (lf 21917368344) (lf 7331292299425840) (lf 21378702987)) (node (lf 14914706959) (lf 23117981740) (lf 14914706959) (lf 14914706959)) (node (lf 8389164252630158) (lf 14525088692272) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 15195230769) (lf 6625951826855956) (lf 15195230769) (lf 15195230769))) (node (node (lf 48050839) (lf 32263430208) (lf 13494277670972) (lf 48050839)) (node (lf 8470687271) (lf 24460160052) (lf 8470687271) (lf 8470687271)) (node (lf 36375) (lf 8385581150655496) (lf 36375) (lf 36375)) (node (lf 32827965) (lf 12254388970534) (lf 32827965) (lf 32827965))) (node (node (lf 25677346447) (lf 12526288923664) (lf 25677346447) (lf 25677346447)) (node (lf 17062723103) (lf 27674057786) (lf 17062723103) (lf 17062723103)) (node (lf 49759) (lf 31717382156) (lf 49759) (lf 49759)) (node (lf 218399) (lf 11704350037028) (lf 218399) (lf 218399)))) (node (node (node (lf 3359904261) (lf 217441) (lf 6486041923969066) (lf 3359904261)) (node (lf 8199099917) (lf 21221628958) (lf 8199099917) (lf 8199099917)) (node (lf 14870436743304) (lf 14521856968712) (lf 14870436743304) (lf 14870436743304)) (node (lf 6561189211801688108) (lf 6696457205206030) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 6581132809) (lf 23103045676) (lf 16241447194672) (lf 6581132809)) (node (lf 10703754299201552) (lf 7472853885685804) (lf 10703754299201552) (lf 10703754299201552)) (node (lf 15192072781) (lf 12937530972168) (lf 15192072781) (lf 15192072781)) (node (lf 32408445104) (lf 6274932737073172) (lf 32408445104) (lf 32408445104))) (node (node (lf 21649239701) (lf 27691645006) (lf 14319985139780) (lf 21649239701)) (node (lf 8668436978558118) (lf 27674057780) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 126615) (lf 12937542531080) (lf 126615) (lf 126615)) (node (lf 33356353) (lf 13080364874800) (lf 33356353) (lf 33356353))) (node (node (lf 84643) (lf 13763247902736) (lf 84643) (lf 84643)) (node (lf 66682526) (lf 26876088384) (lf 66682526) (lf 66682526)) (node (lf 120549) (lf 13491315428364) (lf 120549) (lf 120549)) (node (lf 198961) (lf 6908391025828900) (lf 198961) (lf 198961))))) (node (node (node (node (lf 83589) (lf 212283) (lf 7331428127767588) (lf 83589)) (node (lf 10351222038742022) (lf 11840167893016) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 11427678725) (lf 32244817984) (lf 11427678725) (lf 11427678725)) (node (lf 28625477) (lf 16241447165964) (lf 28625477) (lf 28625477))) (node (node (lf 52769417) (lf 209261) (lf 6909079025907754) (lf 52769417)) (node (lf 31856089765) (lf 14589757521950) (lf 31856089765) (lf 31856089765)) (node (lf 31864494795) (lf 15349981936654) (lf 31864494795) (lf 31864494795)) (node (lf 15195741743) (lf 6908800389902350) (lf 15195741743) (lf 15195741743))) (node (node (lf 14317315498632) (lf 42793012) (lf 13492935493682) (lf 14317315498632)) (node (lf 8202250803) (lf 16806958) (lf 8202250803) (lf 8202250803)) (node (lf 16520780028048) (lf 6273006981097480) (lf 16520780028048) (lf 16520780028048)) (node (lf 33353271) (lf 6697969839011860) (lf 33353271) (lf 33353271))) (node (node (lf 81563) (lf 10464699887632) (lf 81563) (lf 81563)) (node (lf 5658706694147429402) (lf 17479207780406) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 38427) (lf 12251138890764) (lf 38427) (lf 38427)) (node (lf 222127) (lf 25274929212) (lf 222127) (lf 222127)))) (node (node (node (lf 5511685) (lf 206149) (lf 6486041387098150) (lf 5511685)) (node (lf 12668049639560) (lf 20417901592) (lf 12668049639560) (lf 12668049639560)) (node (lf 8036632797480068) (lf 16519550525512) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62770887) (lf 25528663052) (lf 62770887) (lf 62770887))) (node (node (lf 4830535838627795972) (lf 215421) (lf 7330605104653360) (lf 4830535838627795972)) (node (lf 8468585999) (lf 17475986585630) (lf 8468585999) (lf 8468585999)) (node (lf 6020685853485730830) (lf 14523476500522) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 123505) (lf 11703824700436) (lf 123505) (lf 123505))) (node (node (lf 55913107) (lf 51181626) (lf 14318374527032) (lf 55913107)) (node (lf 8201194005) (lf 27681397806) (lf 8201194005) (lf 8201194005)) (node (lf 32939281045) (lf 8385168833792008) (lf 32939281045) (lf 32939281045)) (node (lf 33081635000) (lf 12116681580580) (lf 33081635000) (lf 33081635000))) (node (node (lf 29577262228) (lf 19341007888) (lf 29577262228) (lf 29577262228)) (node (lf 11126791401138220) (lf 27400372282) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 128667) (lf 13488899500044) (lf 128667) (lf 128667)) (node (lf 199957) (lf 6696460157996068) (lf 199957) (lf 199957)))) (node (node (node (lf 10231303) (lf 217429) (lf 12941569062950) (lf 10231303)) (node (lf 31452124834) (lf 14176645848088) (lf 31452124834) (lf 31452124834)) (node (lf 14114132489) (lf 27681407054) (lf 14114132489) (lf 14114132489)) (node (lf 62248651) (lf 12940773718030) (lf 62248651) (lf 62248651))) (node (node (lf 27824824975) (lf 21917399064) (lf 8597929704060976) (lf 27824824975)) (node (lf 15179472429) (lf 23102256172) (lf 15179472429) (lf 15179472429)) (node (lf 13040393805) (lf 15349991373874) (lf 13040393805) (lf 13040393805)) (node (lf 29676113) (lf 8314801699702804) (lf 29676113) (lf 29676113))) (node (node (lf 48053911) (lf 51181632) (lf 14318911397948) (lf 48053911)) (node (lf 5588619561984091174) (lf 26862452788) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 114393) (lf 7330462296989704) (lf 114393) (lf 114393)) (node (lf 6849877879488034876) (lf 13491339560998) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 7824008820896910) (lf 19352548368) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8471207455) (lf 28486707258) (lf 8471207455) (lf 8471207455)) (node (lf 114383) (lf 12116652214284) (lf 114383) (lf 114383)) (node (lf 204069) (lf 6486041118662692) (lf 204069) (lf 204069)))) (node (node (node (lf 9293625257364484) (lf 197987) (lf 7330466860392490) (lf 9293625257364484)) (node (lf 6588484109) (lf 17475986545694) (lf 6588484109) (lf 6588484109)) (node (lf 20748875) (lf 28358748172) (lf 20748875) (lf 20748875)) (node (lf 32408721069) (lf 6626363338413070) (lf 32408721069) (lf 32408721069))) (node (node (lf 10876099081) (lf 26217594924) (lf 8601365677923376) (lf 10876099081)) (node (lf 63267473) (lf 14179322862636) (lf 63267473) (lf 63267473)) (node (lf 13040390673) (lf 16373517916168) (lf 13040390673) (lf 13040390673)) (node (lf 64875251) (lf 6908251439390740) (lf 64875251) (lf 64875251))) (node (node (lf 21649238665) (lf 28479367235) (lf 16383181639760) (lf 21649238665)) (node (lf 8668436843023510) (lf 32241664052) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 23374409) (lf 6909211901459464) (lf 23374409) (lf 23374409)) (node (lf 32825953) (lf 12668316446770) (lf 32825953) (lf 32825953))) (node (node (lf 84517) (lf 14038125811728) (lf 84517) (lf 84517)) (node (lf 8740698673) (lf 27405621312) (lf 8740698673) (lf 8740698673)) (node (lf 120551) (lf 12117457523724) (lf 120551) (lf 120551)) (node (lf 197939) (lf 8597240898675748) (lf 197939) (lf 197939))))) (node (node (node (node (lf 83591) (lf 203069) (lf 8387371615160356) (lf 83591)) (node (lf 60640903) (lf 20426284056) (lf 60640903) (lf 60640903)) (node (lf 5840189336398889988) (lf 14045642004552) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 26511909) (lf 23918044172) (lf 26511909) (lf 26511909))) (node (node (lf 11278859) (lf 218023) (lf 8386822664648746) (lf 11278859)) (node (lf 8316454742348964) (lf 17475986554910) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 31867640517) (lf 28364587050) (lf 31867640517) (lf 31867640517)) (node (lf 34288819947) (lf 6909075267811342) (lf 34288819947) (lf 34288819947))) (node (node (lf 47000211) (lf 26220199990) (lf 16379155107890) (lf 47000211)) (node (lf 8201201189) (lf 26862452782) (lf 8201201189) (lf 8201201189)) (node (lf 109267) (lf 12116138418184) (lf 109267) (lf 109267)) (node (lf 130807) (lf 6909213512072212) (lf 130807) (lf 130807))) (node (node (lf 41760395) (lf 8454714018508816) (lf 41760395) (lf 41760395)) (node (lf 96829) (lf 7473267544726582) (lf 96829) (lf 96829)) (node (lf 113363) (lf 14312731057164) (lf 113363) (lf 113363)) (node (lf 206089) (lf 13494560786494) (lf 206089) (lf 206089)))) (node (node (node (lf 18098693) (lf 221513) (lf 7330466323521574) (lf 18098693)) (node (lf 24742284424) (lf 14039194304536) (lf 24742284424) (lf 24742284424)) (node (lf 60658375) (lf 14183625169996) (lf 60658375) (lf 60658375)) (node (lf 16936995753126) (lf 16245742149644) (lf 16936995753126) (lf 16936995753126))) (node (node (lf 73231) (lf 211867) (lf 8597242509288496) (lf 73231)) (node (lf 6319525391) (lf 23110638636) (lf 6319525391) (lf 6319525391)) (node (lf 32132931271) (lf 14525355555882) (lf 32132931271) (lf 32132931271)) (node (lf 15195757105) (lf 13078214245396) (lf 15195757105) (lf 15195757105))) (node (node (lf 14588969297028) (lf 27431573568) (lf 16792278847544) (lf 14588969297028)) (node (lf 5550549658663143444) (lf 32241664046) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 8600133718083732) (lf 6626087655197704) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 128635) (lf 13078754262052) (lf 128635) (lf 128635))) (node (node (lf 10069198377858070) (lf 19352542224) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8740697647) (lf 32241647674) (lf 8740697647) (lf 8740697647)) (node (lf 25475661) (lf 22858978316) (lf 25475661) (lf 25475661)) (node (lf 213273) (lf 8385310030842916) (lf 213273) (lf 213273)))) (node (node (node (lf 52236935) (lf 218455) (lf 13491324880934) (lf 52236935)) (node (lf 88621) (lf 20433649688) (lf 88621) (lf 88621)) (node (lf 28104298181) (lf 28486713428) (lf 28104298181) (lf 28104298181)) (node (lf 62772907) (lf 6485213532145678) (lf 62772907) (lf 62772907))) (node (node (lf 14175577117830) (lf 26213908510) (lf 8598067143015472) (lf 14175577117830)) (node (lf 8737020433) (lf 14041878659116) (lf 8737020433) (lf 8737020433)) (node (lf 15187877449) (lf 15350799829054) (lf 15187877449) (lf 15187877449)) (node (lf 32409246417) (lf 6907564244618260) (lf 32409246417) (lf 32409246417))) (node (node (lf 3361483273) (lf 26886338632) (lf 16380497285180) (lf 3361483273)) (node (lf 24878343831) (lf 25198644) (lf 24878343831) (lf 24878343831)) (node (lf 108231) (lf 7330599735944200) (lf 108231) (lf 108231)) (node (lf 34291441343) (lf 12117486886954) (lf 34291441343) (lf 34291441343))) (node (node (lf 42286737) (lf 14175560040464) (lf 42286737) (lf 42286737)) (node (lf 17062194735) (lf 34124382266) (lf 17062194735) (lf 17062194735)) (node (lf 12391577405141072) (lf 13491046991884) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 200999) (lf 7330466055086116) (lf 200999) (lf 200999)))) (node (node (node (lf 38081159) (lf 207203) (lf 6486179362923562) (lf 38081159)) (node (lf 14642600461) (lf 12528166399006) (lf 14642600461) (lf 14642600461)) (node (lf 61710027) (lf 28366627852) (lf 61710027) (lf 61710027)) (node (lf 32408705709) (lf 6274931931766798) (lf 32408705709) (lf 32408705709))) (node (node (lf 9575653213215752) (lf 42762286) (lf 8386548860481586) (lf 9575653213215752)) (node (lf 7395894803) (lf 16515789275180) (lf 7395894803) (lf 7395894803)) (node (lf 32401366733) (lf 5850382196022280) (lf 32401366733) (lf 32401366733)) (node (lf 65922739) (lf 8597101312237588) (lf 65922739) (lf 65922739))) (node (node (lf 24872563337) (lf 32241664035) (lf 16799526607976) (lf 24872563337)) (node (lf 8739122713) (lf 34124396596) (lf 8739122713) (lf 8739122713)) (node (lf 23368217) (lf 7331836686534664) (lf 23368217) (lf 23368217)) (node (lf 197891) (lf 16241729263666) (lf 197891) (lf 197891))) (node (node (lf 10280715586651140) (lf 8458424870280208) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 8740172337) (lf 14596199980096) (lf 8740172337) (lf 8740172337)) (node (lf 124651) (lf 13491852301324) (lf 124651) (lf 124651)) (node (lf 212277) (lf 7331015810904100) (lf 212277) (lf 212277)))))) (node (node (node (node (node (lf 9735) (lf 213303) (lf 6909078220601380) (lf 9735)) (node (lf 15691169481860) (lf 19359907856) (lf 15691169481860) (lf 15691169481860)) (node (lf 35395) (lf 28479367232) (lf 35395) (lf 35395)) (node (lf 100003) (lf 12255702310924) (lf 100003) (lf 100003))) (node (node (lf 38081157) (lf 204137) (lf 8597241703982122) (lf 38081157)) (node (lf 23801976485) (lf 21223207966) (lf 23801976485) (lf 23801976485)) (node (lf 14651005509) (lf 29972569102) (lf 14651005509) (lf 14651005509)) (node (lf 16524545464492) (lf 7330463102296078) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 28097979023) (lf 51181614) (lf 8316454993688626) (lf 28097979023)) (node (lf 5516420955310679586) (lf 16803886) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 32401365705) (lf 6905913366551560) (lf 32401365705) (lf 32401365705)) (node (lf 15729994293) (lf 8315763772384276) (lf 15729994293) (lf 15729994293))) (node (node (lf 7612489329617032) (lf 51181664) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 94903) (lf 17479207777334) (lf 94903) (lf 94903)) (node (lf 56988313) (lf 16785836396552) (lf 56988313) (lf 56988313)) (node (lf 203659) (lf 14318389207096) (lf 203659) (lf 203659)))) (node (node (node (lf 99987) (lf 215361) (lf 8390120394250276) (lf 99987)) (node (lf 48587431) (lf 20426287128) (lf 48587431) (lf 48587431)) (node (lf 30791801541) (lf 14183088299080) (lf 30791801541) (lf 30791801541)) (node (lf 64342693) (lf 13494268229644) (lf 64342693) (lf 64342693))) (node (node (lf 44906123) (lf 205175) (lf 14316495478826) (lf 44906123)) (node (lf 6589011495) (lf 14177451154462) (lf 6589011495) (lf 6589011495)) (node (lf 16247378252996) (lf 15349719267364) (lf 16247378252996) (lf 16247378252996)) (node (lf 34288293583) (lf 7331425174977550) (lf 34288293583) (lf 34288293583))) (node (node (lf 11415071251) (lf 17480967322678) (lf 6909080904955960) (lf 11415071251)) (node (lf 15717393941) (lf 32241647662) (lf 15717393941) (lf 15717393941)) (node (lf 15725791765) (lf 13490527963144) (lf 15725791765) (lf 15725791765)) (node (lf 66973415) (lf 14313542688788) (lf 66973415) (lf 66973415))) (node (node (lf 58016405) (lf 10877037198352) (lf 58016405) (lf 58016405)) (node (lf 16793237045) (lf 14592989243446) (lf 16793237045) (lf 16793237045)) (node (lf 128735) (lf 11289867855884) (lf 128735) (lf 128735)) (node (lf 206093) (lf 16793901000772) (lf 206093) (lf 206093)))) (node (node (node (lf 43330181) (lf 213327) (lf 6908391294264358) (lf 43330181)) (node (lf 14376787499) (lf 20433633304) (lf 14376787499) (lf 14376787499)) (node (lf 8106588688450694) (lf 17482160586828) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 24754071586888) (lf 6484114020509710) (lf 24754071586888) (lf 24754071586888))) (node (node (lf 10611334663) (lf 26210254864) (lf 8316179847344176) (lf 10611334663)) (node (lf 8468057615) (lf 14041878652972) (lf 8468057615) (lf 8468057615)) (node (lf 8389164252632262) (lf 16246161070122) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 15195742769) (lf 6203739358644244) (lf 15195742769) (lf 15195742769))) (node (node (lf 40185491) (lf 42778688) (lf 8386962519522364) (lf 40185491)) (node (lf 93751) (lf 24444431412) (lf 93751) (lf 93751)) (node (lf 42567) (lf 6626362533106696) (lf 42567) (lf 42567)) (node (lf 66975467) (lf 16377289169956) (lf 66975467) (lf 66975467))) (node (node (lf 21650812559) (lf 19352545296) (lf 21650812559) (lf 21650812559)) (node (lf 17062723127) (lf 27405621306) (lf 17062723127) (lf 17062723127)) (node (lf 58043085) (lf 25543343116) (lf 58043085) (lf 58043085)) (node (lf 213279) (lf 6696735035905060) (lf 213279) (lf 213279)))) (node (node (node (lf 52252295) (lf 211297) (lf 16789862928422) (lf 52252295)) (node (lf 8199099941) (lf 11840981587998) (lf 8199099941) (lf 8199099941)) (node (lf 14871377054916) (lf 17486992433248) (lf 14871377054916) (lf 14871377054916)) (node (lf 16805829165) (lf 6203875992292366) (lf 16805829165) (lf 16805829165))) (node (node (lf 2285640201) (lf 17480961031198) (lf 8317829114798128) (lf 2285640201)) (node (lf 10703754299202604) (lf 23117987884) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 13040392777) (lf 11700575672328) (lf 13040392777) (lf 13040392777)) (node (lf 32408983728) (lf 6696732888421396) (lf 32408983728) (lf 32408983728))) (node (node (lf 5047131659050690568) (lf 27431598156) (lf 8387375104821310) (lf 5047131659050690568)) (node (lf 25683644055) (lf 26876088372) (lf 25683644055) (lf 25683644055)) (node (lf 114327) (lf 6697968228399112) (lf 114327) (lf 114327)) (node (lf 17556546632894) (lf 16378094476330) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 20003) (lf 17474107506704) (lf 20003) (lf 20003)) (node (lf 50162846) (lf 14595394670656) (lf 50162846) (lf 50162846)) (node (lf 58987) (lf 12254360128524) (lf 58987) (lf 58987)) (node (lf 199979) (lf 6486178557617188) (lf 199979) (lf 199979))))) (node (node (node (node (lf 69253) (lf 201017) (lf 8386821859342372) (lf 69253)) (node (lf 10347922430116870) (lf 10878095211544) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 100933) (lf 32241664064) (lf 100933) (lf 100933)) (node (lf 30724709) (lf 13492657610764) (lf 30724709) (lf 30724709))) (node (node (lf 40182409) (lf 200045) (lf 8316179042037802) (lf 40182409)) (node (lf 31855040165) (lf 13765120655390) (lf 31855040165) (lf 31855040165)) (node (lf 5984586550283113540) (lf 14523469160462) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 15195756111) (lf 7330600541250574) (lf 15195756111) (lf 15195756111))) (node (node (lf 14317311564936) (lf 27431573556) (lf 13080618630194) (lf 14317311564936)) (node (lf 16654588003474) (lf 24442858542) (lf 16654588003474) (lf 16654588003474)) (node (lf 16520780028104) (lf 5780425768183816) (lf 16520780028104) (lf 16520780028104)) (node (lf 32946899156) (lf 7331013663420436) (lf 32946899156) (lf 32946899156))) (node (node (lf 8140307) (lf 32263436400) (lf 8140307) (lf 8140307)) (node (lf 8471737899) (lf 24452825142) (lf 8471737899) (lf 8471737899)) (node (lf 63069) (lf 11426502024204) (lf 63069) (lf 63069)) (node (lf 208131) (lf 16792290388024) (lf 208131) (lf 208131)))) (node (node (node (lf 5509637) (lf 198981) (lf 11704618472486) (lf 5509637)) (node (lf 46484105) (lf 7471614250740760) (lf 46484105) (lf 46484105)) (node (lf 7473132551373956) (lf 16519547371592) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27577895) (lf 16380497262604) (lf 27577895) (lf 27577895))) (node (node (lf 10346570253) (lf 211325) (lf 6626917657633840) (lf 10346570253)) (node (lf 8468586023) (lf 21238956062) (lf 8468586023) (lf 8468586023)) (node (lf 6020685853485732934) (lf 14522670142502) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17487022118094) (lf 8388193296097294) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 11422411269) (lf 51167290) (lf 8386824543696952) (lf 11422411269)) (node (lf 7664323093) (lf 26876088366) (lf 7664323093) (lf 7664323093)) (node (lf 32940337861) (lf 6274106492733448) (lf 32940337861) (lf 32940337861)) (node (lf 64336569) (lf 8601224480872468) (lf 64336569) (lf 64336569))) (node (node (lf 29569922196) (lf 11839102539792) (lf 29569922196) (lf 29569922196)) (node (lf 16794286637) (lf 16517134606390) (lf 16794286637) (lf 16794286637)) (node (lf 108187) (lf 12664262633484) (lf 108187) (lf 108187)) (node (lf 216337) (lf 5992772710976548) (lf 216337) (lf 216337)))) (node (node (node (lf 69127) (lf 211285) (lf 6697972254930982) (lf 69127)) (node (lf 5372024290913567754) (lf 14039199553560) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 14114132549) (lf 14596210468942) (lf 14114132549) (lf 14114132549)) (node (lf 29152811) (lf 11291506264078) (lf 29152811) (lf 29152811))) (node (node (lf 27821153931) (lf 26212335640) (lf 12942911240240) (lf 27821153931)) (node (lf 90673) (lf 12530047020076) (lf 90673) (lf 90673)) (node (lf 8389164117101710) (lf 15349722413104) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 29678161) (lf 6696320571557908) (lf 29678161) (lf 29678161))) (node (node (lf 41758355) (lf 32538659) (lf 8317006091683900) (lf 41758355)) (node (lf 15988453943) (lf 16806964) (lf 15988453943) (lf 15988453943)) (node (lf 60951) (lf 6626774849970184) (lf 60951) (lf 60951)) (node (lf 32823869) (lf 12666705834022) (lf 32823869) (lf 32823869))) (node (node (lf 25677344399) (lf 12526297312272) (lf 25677344399) (lf 25677344399)) (node (lf 8471211567) (lf 27681397818) (lf 8471211567) (lf 8471211567)) (node (lf 48719) (lf 32791128076) (lf 48719) (lf 48719)) (node (lf 198949) (lf 8315216164049956) (lf 198949) (lf 198949)))) (node (node (node (lf 9804456457) (lf 218465) (lf 6626779413372970) (lf 9804456457)) (node (lf 14645746219) (lf 21223201822) (lf 14645746219) (lf 14645746219)) (node (lf 14871377054856) (lf 14522662278152) (lf 14871377054856) (lf 14871377054856)) (node (lf 6561611424266754092) (lf 7329775907523598) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 10876100105) (lf 26217578540) (lf 16378886672432) (lf 10876100105)) (node (lf 46488209) (lf 13767005999148) (lf 46488209) (lf 46488209)) (node (lf 13040392721) (lf 13487288883208) (lf 13040392721) (lf 13040392721)) (node (lf 124531) (lf 6486038971179028) (lf 124531) (lf 124531))) (node (node (lf 20574972553) (lf 27700033614) (lf 8317831799152708) (lf 20574972553)) (node (lf 8668436978558102) (lf 27681397812) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 8670640303869078) (lf 8316449356544008) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33350241) (lf 13492681738288) (lf 33350241) (lf 33350241))) (node (node (lf 85667) (lf 8458012553416720) (lf 85667) (lf 85667)) (node (lf 34141465758) (lf 17481623703616) (lf 34141465758) (lf 34141465758)) (node (lf 124645) (lf 22307425292) (lf 124645) (lf 124645)) (node (lf 201009) (lf 7330603494040612) (lf 201009) (lf 201009))))) (node (node (node (node (lf 99973) (lf 215355) (lf 8386959298296868) (lf 99973)) (node (lf 5299825684776764422) (lf 11840176281624) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 13578312261) (lf 17486992433216) (lf 13578312261) (lf 13578312261)) (node (lf 28625445) (lf 16791205077004) (lf 28625445) (lf 28625445))) (node (node (lf 7047339141565572) (lf 197999) (lf 7331291494119466) (lf 7047339141565572)) (node (lf 31859237549) (lf 21231599646) (lf 31859237549) (lf 31859237549)) (node (lf 31863445189) (lf 14522128550932) (lf 31863445189) (lf 31863445189)) (node (lf 17074789935) (lf 8316175283941390) (lf 17074789935) (lf 17074789935))) (node (node (lf 75283) (lf 51181620) (lf 14317569220658) (lf 75283)) (node (lf 7664330277) (lf 25195566) (lf 7664330277) (lf 7664330277)) (node (lf 16520780026000) (lf 7328538151626760) (lf 16520780026000) (lf 16520780026000)) (node (lf 31247927) (lf 6909076073117716) (lf 31247927) (lf 31247927))) (node (node (lf 79507) (lf 10464704606224) (lf 79507) (lf 79507)) (node (lf 5660817894048293930) (lf 13768355516470) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 63003) (lf 12663457324044) (lf 63003) (lf 63003)) (node (lf 198921) (lf 16243071440956) (lf 198921) (lf 198921)))) (node (node (node (lf 9705989) (lf 209221) (lf 6626778876502054) (lf 9705989)) (node (lf 24742284452) (lf 20426290200) (lf 24742284452) (lf 24742284452)) (node (lf 101959) (lf 17481623730248) (lf 101959) (lf 101959)) (node (lf 62770855) (lf 16381571008524) (lf 62770855) (lf 62770855))) (node (node (lf 9434640309819914) (lf 219517) (lf 12255716467760) (lf 9434640309819914)) (node (lf 14914708015) (lf 23099104300) (lf 14914708015) (lf 14914708015)) (node (lf 6020685853350202382) (lf 14523744937002) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 15195757161) (lf 12253580518420) (lf 15195757161) (lf 15195757161))) (node (node (lf 40184453) (lf 26886312000) (lf 8317830188539960) (lf 40184453)) (node (lf 15719492133) (lf 28479367214) (lf 15719492133) (lf 15719492133)) (node (lf 8600134121530564) (lf 8596275067897864) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33081635000) (lf 12254120535076) (lf 33081635000) (lf 33081635000))) (node (node (lf 29577265300) (lf 12526286298128) (lf 29577265300) (lf 29577265300)) (node (lf 96940) (lf 27669332026) (lf 96940) (lf 96940)) (node (lf 8811378329097370) (lf 14313536366604) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 205077) (lf 6907566392101924) (lf 205077) (lf 205077)))) (node (node (node (lf 37556871) (lf 218453) (lf 8316453383075878) (lf 37556871)) (node (lf 16103487915146) (lf 14588955371544) (lf 16103487915146) (lf 16103487915146)) (node (lf 5911824443228325896) (lf 16520355831886) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62248619) (lf 14315163262990) (lf 62248619) (lf 62248619))) (node (node (lf 27824823947) (lf 26212366360) (lf 7331429738380336) (lf 27824823947)) (node (lf 8737021457) (lf 23110644780) (lf 8737021457) (lf 8737021457)) (node (lf 15187877453) (lf 15349993995324) (lf 15187877453) (lf 15187877453)) (node (lf 29676081) (lf 8596276678510612) (lf 29676081) (lf 29676081))) (node (node (lf 48049799) (lf 34134096960) (lf 8317830725410876) (lf 48049799)) (node (lf 5588619561984091158) (lf 27400372276) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111303) (lf 8385993467518984) (lf 111303) (lf 111303)) (node (lf 130687) (lf 16240118650918) (lf 130687) (lf 130687))) (node (node (lf 7824008820894862) (lf 19359888400) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 17062196783) (lf 17483234322490) (lf 17062196783) (lf 17062196783)) (node (lf 130783) (lf 12254091692044) (lf 130783) (lf 130783)) (node (lf 207141) (lf 6626778608066596) (lf 207141) (lf 207141)))) (node (node (node (lf 9293625259201030) (lf 200035) (lf 12117472206890) (lf 9293625259201030)) (node (lf 14642600485) (lf 21223204894) (lf 14642600485) (lf 14642600485)) (node (lf 54368971) (lf 28362950668) (lf 54368971) (lf 54368971)) (node (lf 31871310509) (lf 6696732083115022) (lf 31871310509) (lf 31871310509))) (node (node (lf 10884489741) (lf 23128242220) (lf 6697698987634738) (lf 10884489741)) (node (lf 32258742416) (lf 14179330202668) (lf 32258742416) (lf 32258742416)) (node (lf 15187874321) (lf 16785836349448) (lf 15187874321) (lf 15187874321)) (node (lf 65923827) (lf 7330463907602452) (lf 65923827) (lf 65923827))) (node (node (lf 24872563349) (lf 28505325652) (lf 16795500073040) (lf 24872563349)) (node (lf 94777) (lf 32555060) (lf 94777) (lf 94777)) (node (lf 23374361) (lf 7331424369671176) (lf 23374361) (lf 23374361)) (node (lf 32825921) (lf 12943194355762) (lf 32825921) (lf 32825921))) (node (node (lf 10277415978025988) (lf 8458287431325712) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 8740696625) (lf 16520084232256) (lf 8740696625) (lf 8740696625)) (node (lf 124647) (lf 12254897001484) (lf 124647) (lf 124647)) (node (lf 199987) (lf 6627328363884580) (lf 199987) (lf 199987))))) (node (node (node (node (lf 99975) (lf 201023) (lf 14315690172452) (lf 99975)) (node (lf 15829951136902) (lf 16513104895000) (lf 15829951136902) (lf 15829951136902)) (node (lf 5840189336935760900) (lf 8458294947518536) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64346853) (lf 16379155080204) (lf 64346853) (lf 64346853))) (node (node (lf 11279883) (lf 199029) (lf 7331428933073962) (lf 11279883)) (node (lf 16241464267940) (lf 13765126950942) (lf 16241464267940) (lf 16241464267940)) (node (lf 8318658068976836) (lf 28369829950) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32409245391) (lf 7331287736023054) (lf 32409245391) (lf 32409245391))) (node (node (lf 47001235) (lf 24470405174) (lf 16791473541170) (lf 47001235)) (node (lf 8201201173) (lf 27400372270) (lf 8201201173) (lf 8201201173)) (node (lf 108227) (lf 12253577372680) (lf 108227) (lf 108227)) (node (lf 126695) (lf 7331425980283924) (lf 126695) (lf 126695))) (node (node (lf 42284693) (lf 10464720334864) (lf 42284693) (lf 42284693)) (node (lf 8740173365) (lf 14180665039926) (lf 8740173365) (lf 8740173365)) (node (lf 113355) (lf 19086187532) (lf 113355) (lf 113355)) (node (lf 208137) (lf 25543364670) (lf 208137) (lf 208137)))) (node (node (node (lf 18106885) (lf 211277) (lf 12116935335974) (lf 18106885)) (node (lf 24742283400) (lf 14176633782296) (lf 24742283400) (lf 24742283400)) (node (lf 52792967) (lf 14595934693452) (lf 52792967) (lf 52792967)) (node (lf 24754071587940) (lf 16795500060684) (lf 24754071587940) (lf 24754071587940))) (node (node (lf 6316368399) (lf 219519) (lf 6627329974497328) (lf 6316368399)) (node (lf 14910510631) (lf 23117978668) (lf 14910510631) (lf 14910510631)) (node (lf 32132931215) (lf 15349989276714) (lf 32132931215) (lf 32132931215)) (node (lf 29679209) (lf 13490531108884) (lf 29679209) (lf 29679209))) (node (node (lf 77335) (lf 27691621440) (lf 6909218880781372) (lf 77335)) (node (lf 5552520258781471780) (lf 32555054) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 45651) (lf 6696456399899656) (lf 45651) (lf 45651)) (node (lf 33356411) (lf 13491071125540) (lf 33356411) (lf 33356411))) (node (node (lf 10069198377858062) (lf 19359882256) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8740697631) (lf 32538682) (lf 8740697631) (lf 8740697631)) (node (lf 32817757) (lf 23664287756) (lf 32817757) (lf 32817757)) (node (lf 214297) (lf 6204153822991396) (lf 214297) (lf 214297)))) (node (node (node (lf 39657095) (lf 210267) (lf 8598478117701670) (lf 39657095)) (node (lf 6588487205) (lf 17475181264920) (lf 6588487205) (lf 6588487205)) (node (lf 27030030985) (lf 17483234328660) (lf 27030030985) (lf 27030030985)) (node (lf 65918635) (lf 6625951021549582) (lf 65918635) (lf 65918635))) (node (node (lf 14177456430730) (lf 21918957598) (lf 7331842055243824) (lf 14177456430730)) (node (lf 15183667757) (lf 14179318136876) (lf 15183667757) (lf 15183667757)) (node (lf 10892382737) (lf 29980414014) (lf 10892382737) (lf 10892382737)) (node (lf 32409246385) (lf 7329776712829972) (lf 32409246385) (lf 32409246385))) (node (node (lf 7656974857) (lf 26894727240) (lf 8390123615475772) (lf 7656974857)) (node (lf 25684176551) (lf 32241647668) (lf 25684176551) (lf 25684176551)) (node (lf 126675) (lf 8597237140579336) (lf 126675) (lf 126675)) (node (lf 34290392767) (lf 12254925841450) (lf 34290392767) (lf 34290392767))) (node (node (lf 21650813585) (lf 14587878473744) (lf 21650813585) (lf 21650813585)) (node (lf 17062194719) (lf 32244817978) (lf 17062194719) (lf 17062194719)) (node (lf 52837) (lf 14315683858444) (lf 52837) (lf 52837)) (node (lf 202023) (lf 12116666900516) (lf 202023) (lf 202023)))) (node (node (node (lf 40178311) (lf 209251) (lf 6626916852327466) (lf 40178311)) (node (lf 8199096845) (lf 12528167971870) (lf 8199096845) (lf 8199096845)) (node (lf 54367883) (lf 29979867148) (lf 54367883) (lf 54367883)) (node (lf 31869737645) (lf 6486038165872654) (lf 31869737645) (lf 31869737645))) (node (node (lf 21647138441) (lf 51150894) (lf 8597655094587442) (lf 21647138441)) (node (lf 15449483827) (lf 23118004268) (lf 15449483827) (lf 15449483827)) (node (lf 28105874065) (lf 5991119685426184) (lf 28105874065) (lf 28105874065)) (node (lf 8813030826419378) (lf 6486176410133524) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 29173826201) (lf 32255041632) (lf 29173826201) (lf 29173826201)) (node (lf 8739121689) (lf 24444433462) (lf 8739121689) (lf 8739121689)) (node (lf 56994505) (lf 14311932076040) (lf 56994505) (lf 56994505)) (node (lf 199555) (lf 16791485081650) (lf 199555) (lf 199555))) (node (node (lf 5263726381305709572) (lf 14175572106256) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 17070649) (lf 27674057792) (lf 17070649) (lf 17070649)) (node (lf 120515) (lf 14316489167884) (lf 120515) (lf 120515)) (node (lf 214325) (lf 8316178236731428) (lf 214325) (lf 214325)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3138df2103802618763e312088e26aa84ba8f89ac61119a828dc9afe317a3ee6c08c9a3068d9a125a3f73f2a3f33bf910231f63ef12e88e26aa85326b599e23378fca3bf8fda36ba3bf20085cd5a4c4822389aaa8efa3e25a49ac58f8c4ba2389aaa1959ad614c99e26c0813a326849e3f28efe440911a6bf8c1a366a3d333689062469afa3fc889232263c36aaa372368880617363bf8ee9ac61998a666c263bb120a3b72389aaa5a4c4466a0a3726bf8c5e1088fba3c18fce563d9e2337c13a1318491299c3da8ef48e30f68a661169ac63379a2e8f088e14d6cfba451d15a3f348e311088e1450c3da008840d3d9c3da10348e32389b0a3d99b023138a660f6840e00880966789afa251891a56384e21299a953d9ca663d990eb1db9ad53d9cf6629983da43a9a9644fccae12a50eb13699e13d9c45a1cea38a2999589238da822388a663d99aba1a383da4d64ff3204809631488613c6c8120258c522194e1332b84b1238ccde68b8a660f688e22938e11238da8229983da2388e136be8096314840d238dafe3178c1e0f38cde68b807a3848d6a31f91024418efe3c18fb63da88e20038261384ccde68b807a6bf8c5e29983ce3848efe3ed88e202a9a123c69a51384c80e307905e440913e20f8c7e38489063328d0e6c04fef4558fc93d9ca661169ac61a583ce3798cde68b82321848fee3c18fba3fa8efe4409afe3078c5e2388c7e02a9a5235a9a123c6c20617b4cdf29983da0238cde6c08c461034cdf6788cc60238a6611683da103a3ba2f78c5231384426be8946246a3b66b19a826ae86965a48e421b88ab639b495300c84ad251c9522cf8945299c3da12e852a149850e6c09ad66789a96326813a8f490ea6be881231484421169a826b19afe3178a6668b8ff233788663c68f65337cc1a2048a4a29a9b0a3a9865a38491424518f063c391064488c86337889224188613d9c8123d988693fcc3d208b823a6ae87221a5849e3f4914a18a8ff21824f670148b9623d89493c6c03621f827a2c388dd299dafe3069ac62048c9a6789ad612e824a01a86563d9a3e26ae8f1a241886221a8afe29988de21f8f4f8d283693c6cdf204e8c9a0f481723d08f4e3bf8f1a3f291261278cde1d1862238796ae0908b8e0da63e36c28ea668b806a04e8c9a12e98e28f88cde05ca3eb449a3e74328f4d8f8c812241886221aa3df2bfa3db2e48a753d9c06a204813a0f4872208c849e3f28efe3d08f6605c82622418a4a21a63d73d2a3a7452906543ad9e201c852a6c0891a149850e6a5813a12e83da11085de6a09afe31790ea3bfa3a543adb026788c2a203813a32683d26b58fb63f290ea8e4849a1278bd268485761c88dde6bb9aba1888036010823a09081b20e583598f4c13a32683d212e83da0098056025808e6be9a2e2038c2a24681723d08f4a3bf8f0e3f29066127883e1c88a4e6aea3c66c263cf04e84e205c55774528fa5478d58e47886321919ac6699a3ba6aa844655d63cb08ea3c737c86218eee3ba68ba3c21169ac58f0c6321999aba6c2a3bf3138df2188802610363bb023840e1168bde3139ac66c286366aea3b708e86218ecc146478a3af1038bda12b63ab04ea3a63bf8fb63f28422124868e17d86166ae63a73d0817155dda82478859e55da3a38dc85621599a126c181468e7ccba12b639b3058c466c08c9a36684968e5ccda3f29156446535b185861a0098bde1034d17678859e684821e0749359343cd0e2f68d158e4c3d202a857a109638f2fa8d016a6cf5a6a4d17a3e241bf06f803207053d74f59a9a6a489d226993f94f5e38e6a493de26b93d58e3e38e60f89b2612638f27889ca60d638b6b587fe6b15af70f99aaf0cb86216a6c9ee27589be61d5a934f993ee26e93d169fc0a6317842569dda7669f9aa21619aad69fc55a1549af569dda866a6856e6a45a7369d9a726a1855e6a45a778e29a7e1549a758e2c5761539aa18e1c3320548b6d682e3868e29a921559a098e2c56a15499fd8e1daa268085826a14d0b3048d4634263832aa8aa6050814a2db637f0518cae12d637b31b8ca2359637717982218dcda826aa854e6a5636f00f801e312886568cc1a28da543f17185ae50f5a1f6879a321919a6d687c64e1929a1d8dac32a0e863372eaa3358d9ccba35663631898bfa12d635f8ca83b28d6c33a01448e33178429235c8e22ab88d58d5c81229a8c4a21a635332d8cb22db634f2c3830d8d2c32e0cc80518d1d0d2323d1664284c8b3238bbe32263430ce8155248c8ea248633f23f899d426c3da0f784753c9cf26426633b2ea887623b89f6264633721d89998cccdfa1884d6332e84b5357cd622fa8d5d8cbc2d20c5cf8a45e8f750c0c3162ad8301335cc9a335632b0a783360ec618316ba1818c9c6f21dd85f61ab63232b48ab204a88d98c7c5f61cf86818c6c32a0e963171dda21b17da2198c4c28a0de630f6c19b0235e9aa98c2cc022f6a307023840d8c0c3d2161871e12562ff0f283f5) (ReplayFast.packedGroup 6 0x2db4ce34558fe9337c2d2299cf2a3e147eb2d889491c9c86a6be46572048869180c0ce2b7440b32683d204e891a10244b33d1840f4568fdd102e39612640130f686560049ac69079aba2999b0a1998409004c6560f68012313840e009808e8f19a2e6ae863e43a401319587ea00483da6c286026ae87266b58cde19c9a9612c9a2d180dafe30784466a08c5e19587ea00488e20f6860217d864e68b808e1038c463149b026be880e12c9a968dc8c9a1088bd23ee915a43b44b38c2808e0f684b290d8d151c9c76e195c7ea00488e26aa83da12e8ce26a587266ae86566b184466a0a3726bf8c5e3379ad614c99e26c0813a3268c1a366a3f61264cdf1c79aee1ac861a1858df208e9b0a19c9a2d195c7266ae83da1959b0214c8cdd195c6ee1c99aba3389a9612e87ea23883da32686566b599e204e8ea66c2866668b823a185a40a1268fca3f38efe3c18fda3eea4013a9cce26a584ba1c99aba678813a32687ea2389aaa0f68df2186a40a1268fca3bf8fda901a3c11c9cce26a584ba1fa801217d87226b585326789b0204e8c9a3a99ac618d9b0a18c9a2e1fa84ba338801217d9a961c89ad6678813a14c9b023268ea66b187266bb840210188e26aa83da63898e690c8f0e6bf8c1a3668cda446911e3bf8f063f2910612685561569a126c180c231b843e1b386d29068e1e6bf9aaa3768f2143cc98a2b74f233019b0236688065fb8c8a25188922194f0f6a58c9a8dc849a3f28efe3f6a3c13a9da9623884466a0a3726bf8c5e108935a1264ce310084ba1fa80122389aaa147851a6c09ad6678874e1959aba18fa42290b864217d9a2e6b19b0a111a4326a09afe31784223068d9a3f18ce23c89129195c7ea004873e2389aaa0f68f0e08e9a2e19c86566c29ac637c84461869a826bf868e1ac8ea53c3c7ea004873e2389aaa0f6a3c61859b0a1a3865a6b184461ac9a826bf8ea76bb8c5e366855e8eb85cd379d1563ed47eb0f683ce0f483d66a09a966ae84466b187ea1468cdf6b586561969a2e8f29b091fac3d66ae83d28f89a95102da2e023823a90540131fa9aba8e880126b1862a18c8636908a41e6b59a2e6c29a9612e840214c903e6789b023f28c9a3bf911a90c840a3368c1a6bf440b2388da26aa4013102801217fc51a14788e290940138e69afe1119a82317a3a21fa9aba6a58ea640f85fe3f38f063ee84260048cde6c08c1a8e74cdf1119a826bf8c5e8e8840a6a5903e3f38f063ee8426004800a0008fd23c390f23f28efe3d087ea6ae8ea617f8402101a39a2389aaa14c9ad6678863e1909a2e6c28cde6bea3562418171337cfda3d08c222f48c9233781722418d01337cd6a8ef440b8e69afe1119a82317a3a21fa9aba2389aaa0f68de600880260158096102808e6789afa68b880e30891e26a5a3ba337a3aa17f8fd2241891a3c39b0243c8bd23248d11478ce1247863b38fc8fb5478dafa6789b02251891a4784de78e69afe1119a82317a3a21fa9aba0f6840e3058c463148c4e6c09afa6c2880e379a39e3459a958ebcfe21088fbf3c38fbd345c3da1038c526be8c466c088e26aa99e2251891a8ec8d158e7e4123268fd643fcbd23c890fd8e6c8e26aaa39e8e69a958e7c4ba0f6a4368eba39e12e88e26aa840a67884fa6c08cae3758d058e7e43612e83da8e7643712e88e26aa83da008840e6788c4613e9b018e8c7ea6ae88e26aa83da90d84ba9079ac6111a3a26a0641f0f6863218d9a2e9079b0990dc7ea6ae88e26aa83da90b9a968dc84466b19afe18a863218d9ad668b9b0a0238c4e10385326789b0204e8c1a3668c9a1278fca3bf911a336a433241891a8d59af990bc8e26aa83da9089ac61119a8215985626c19a1290accba05184b5909dad66bf9aaa6c08d9a2009b026b58dda3a79829908c3da18a863218d9ad668b9b0a146a41f0238c4e103641b2988a6a2b788d65a4c816031898a31a888d1fac3da5a49a2e023823a1faa4171038bde18864133268495903cd02563cca632a8b6d40fc8e25639aa91f1cfde40f85ce1f18d6a3668d863ab9b026c18ca2355640b6a5a40a6aa47eb1fa9a9612e969268b823a2389aaa0f6a3c61859b0a1a38ea66b1865a6b585326789b0204e8c9a1278fca3f38efe3c18fda3eea402902e37215486c66bb64036b1823a0f6862237e8c06185808e2389aaa900a4071b19afe6bb8d9a1fb85cd900c68e63898e66a0841e02780aa0149a1205281428edc3562db4ea78ed9a951fad69268b823a2389aaa0f6851a1479ad66c0a3c61859b0a1968ea66b186b26bb87ea5df63ff3ed91563f656935a49a968f8851a6b5865619c9ac66c28df20f6870e18663fb01086218f8c3da8f88bda2f7862201084b18f8c3da103802200986222fe84b15a4c8e26aa96928e6c4c667856935a4868e8f8a3ee6c286666b19afe12088e2111a3726a09aaa8fe8c46314a39a6c09afa24699e18fecc5e0f6840e0098056025861e6789afa2fea3aa241891a3449b018fbc3da)) (q (ReplayFast.packedGroup 6 0x4558fca2fb843631b9b063459aee1c1804241a47070f9862517fc76a6a599e204e8012699806e14b9b023268c2e12e86b66b183e60f283f63e78fa2455915a3f2901e12785fe6bb879e1de9afe1c7a3c66c286621c1471f1ad9ac60049a6608e9a2e1978c9117fc76a6a5852e6c08c9a44b83f26a0819603083e61b1843e1f485de2fb8c5631b8eae6bf86266c18d6e0108d3225581b9065c3f26a0876a6a583e66848196160858a6bb9b06173c6c631b8765124cd9260a41971da9a9604f83f26a085fe12e86b66b183e60049a660f2842e6b5865212486c60fb8f9e4558fca3d5849a3268c9e6c09b0636f8c6e356843e255809e06583721f343ef0049a660f283ed124c4ba0049a660f29aee1c784923f2915617399e110bc76a6a584ba0049a660f2852e6c099e230b8c9a01b8fbe12643f31da9a9612e86b66b18012699842e40d9a120fc8fcf197866268b9b0a21acdf226243f302a857a0f2886a1098bbe2f183f240f872521ac3ca3ed8fba455915a3e78fce0fc8bc21c9442f0049a6612e83ca6bb85761a687c66b5865210b91563e783ef21a83ed1f1c4ba0049a660f2852e6c087c6678503b06c80be2b7503769482063dcc3960f14c930f28c260fc87063e8915a40745ff17f99e11c9c13e15e8499188c57e318903517fcc921da9a9612e86b66b1801269983ca01b813a1889b0214b8ca26b59b0619485fe3e791563f2849a345857e6bb9a821b18e7517fc4ba17f46230049a6630b806e2fe84ba1ad9ac60f983ca1c98a4a188822e08e9a2e1978f7209847271da9a9604e8bfe2fe8bda12e86b66b183e640e8726009862140ec0126998c2e01b8bfa2f683ca05c8f4a4528fa60ff866243b4727241891a1c9476b67885126b584ba1459b023a7801269983ca30b806e1ad9ac66b586520ff8fa6452903a8e28769446c3e61b186268d88bee00c843d443cb920d950eb05184ad10bcfb63f2842d41ad12a06c503f3fb8f9d187c3e637c861d408d0ca41a4fd33798f9d3dccf720ff90ca3eb4fbf3f4914a3e983f51f1cc9a04e85ce3fb84991adcfbe0f9801269983ca1f1868e1ac86b66bb9a8221a9afe3098c5e0fd8f9e4558fb610a842202a85761649a126a5a42a6c147c73ef87c60f9801269983ca18686162f78c0637c802608b823a6c29a2e30d807619d83fe3e88faa45691324418f6e0988a4a2939afa219844e2249afe6a0901b3178c853fada9613499e13efc4ba43a84970049a6613f99e110bc5761c784961248bc6002842d335cd923354f1321f80513c1c13a05c4eff2038a4e20e47c71f186b60f98efe2fb87671d9843d3bfc3e61ad861939dc3e62fa8bfa10f80361894d17327a3012f3c032010843e2fb8625262c23a238c3e6188486b0049a6601b99e11fbc13607481611f1c01211c476700d86151c8cc2e8bf460f2bf8add173c5ce6bf45ff0049a660f283ed173cf9e0049a6601b85cb309a2fd070c0928d540130f688e26aaa39a17f9a960f48d161119ac66bf860e0049ad61fe81c26bb871e40f8fca3f38efe3c18fda17385ca3619b0631b99e20749a12030843e1a387c5070c8e26aa8d161119ac60049ad61fe860e6bfa39a8c2860e8c18d160f68fbe6ae86c6185861a00d8bee10f4013183a30610084063459afe1119ac617f9a960f4a39a00488e26aa85326c099e24878c9a3668c1a04e840a1269afa3f28efe3f6911a17385d233687ee07281d22419aee6949a123fc886a0e580c22bf961607088de2628dd1183e3063459afe1119ac617f9a968e6801223898e61a3a40a8c39aba39d860e1c8848e6b585326c099e2306870640790223c18f12447910e8f4460f39d88e217f98e69029aba6a5868e8c183d28e680124068bce326860e6c08fea14c8efe1d99ad5406ce7617f98e61a38d161119ac66a583d28e68012678813a1278fca3bf901a1c14e772389aaa34584462019ac5399ce662ac8e758c2cfca3bf8fda8c2630734584466b188e26aa88068c163973f8910b4529109639cd1617f9a962389aaa0f698e58dccca2341630f2389aaa36b9afd8c1e39a0049589639c55a1559b066848c6e030843d345d8e68c18d158c2cdae17363078e685fe6a59a82238a3726bf8c5e8c190363bf911a4409aaa14c9b026788d9a306840a3208cda6be88922418ff18c1c5fe238a3728e6801255b85fe6a58c9a6c08532639dad617f88e28dc80126aa88025834fbf17f9a963ef98e304e99e140dc3d23ed8fca109800a1264f474568f453efc5fe6a583d28e6903e12687223269ad614c9b013e1cfd23efa3911d9d0361d94d1717f88e28dc8d153becefa0064d178e6801255b456f15b85cd17fc5fe8e6801223883da34584ae32b8cba8c38f85345c5fe8e68d15487d9e26c088126be8946246921d565c3ce1a5860d345c0223454f033c08019478cc46341512b0e59a5143bce1e6c24f8737495953caccbe2db4f2345291213c3e3fe1754c332038c32293883d3a9c3da8c1493b24e892e) (ReplayFast.packedGroup 6 0x3b04ecb2eb8ec9699c01269941970659ab9186c3e618643af2ec83ad8c6cbb28c643a32ec83a10e9cbb20e943ab2ec83a93b1cbae3b14ecf2eb8ecd6abce466ab632b2eca32991ec08a25064772df95cd0eccbb20ec56172ec9615419d0660b263072eba30591cc2820a194ca639959d91bc87a2b7646b3988e021bb8fb690ec25a5624a772e5835d254cb9228e86ee2bda44229d895229795ba207884a91a80d222f82d209f828290e8add91ace162868b9247591de91888de56f8ac621f887a23a89aa8d28d322478cc6372644347591de092827609a82ca09f82825328bb20ee912291064670dd8b2a258645b91895be23788da284881e91695b9918c87628188dd917d5ba56fa45b332a45723a891d914c03609e644f567a44b0a18bcf2bd8b9a0b49b022f3644723b89496bbc2826bb64434478051639cbae1f298e590fcb9209d835d90ecbb253264372ea88762b7643338ea42f3b595d190acb02909ced6574a42338e8e71907d02a3e3511f2ec911d419c2865674f233c89065906d08a45b64173808e65904ceea57241a306681a2014640b2e982820de50774549075414ce363984f9b3e6905220264074118809900c2920ef81220c163f73df82c18fcce421c48e711adcbb21f286b5295ca3629563e33848f5939ace421c48e698f7ce3a39a63db27689e627095ba56da33a56f4f1700690ca3c563130a082c98c1c9a227189de56fa30656e51632e987b68c450af21d9161422d0e242b4f634168f61384d17a42242d70f88e110b0c2d62a282c18f4cf7e41363c328e89518efcbae38e8ec58eeca028cd46db23b8b6d1b5c6d62b686d98ebc2823ed63ab09c829a2c183098e8c97e06f639f04280f6014638b0c8a3898e6ca3a8f7638b1ab8732403902b45990298d8ca362088a51402d17a40250b745e90b62a863573918e4e304630f28ea3d9415d05a415509744e90958c2c0de0b46307352887623b898d266ca0a26663032a682c5753c0de0b15b0b2089f496c1caf227a8bb9404d1524045b034358f7f4548f7d6bfce3e38d8c116bec26a0145163352898d44acb9a0c88bba433917a0a087aa44a4f8b4588f896bbcaf62e683220c583796b1ce8e3a28c116abca423a28dfd6aacb9a2738bb96a5c58a8695a8328e8b8e29d5a3328e8a75684cb9627f88ee25059e30a2901d639c2aa5854a6f28e8a6d437d0e2437461708e86150c5c3160b258e30a0901d585c3ba8c655870a9887e2b7556f17da201487cd3a3508c1145dc6f61ab516345e90cd44acf8a0de4f572c48f55448c2a668c511f0ce819a0e850a31bf90a13edcaee28d8fb5446d0de414d0e241450a328d8aee0a0825a0b28f763de917a4598f8a428837a2c88a5943bcb0a39c50a745e917541cc3223a08ba60a285f61e8873240a91663e38379099c26e099805141ac87623750374599161407cba61df83220de4feb17d86813f3c8b6428916641c4fcb17d87313efd1524294fb729682ca3e9d0a24598f793e0c2920c24f570a6830934cca3a386a3523044d174388f99335cf8a45e9045324cb0239a4bcf2bd8bb90fdc07e0fd4a5f2bf8b9229c49532e3884229c47f31559d4d1f1c0e63ed91563cb476731d8c722b746cb32e8d551adce523b146233078c7d173cbfa3009aad125d0e23e0440f12e8d05065c1961ad83f3004847d0fbc40e3e841970fc81961ad801211d41970f987666b584960fb8f9e4558fa245691063ed81966a586226c185ce1b246231b28fca0f9801269983ca327862217f9a8268486c6030843e6bf8c56309862735f8c7d065c6ca06583e60049a660f284a612a80420518bfa32e86264469a126c1868e6a0859602a841d1dac14e2db4767065876d1c7c3e62f3470331b8cba254843d1b2c6ca0fc9aee6bf86b60659ac60049a6656187f2324879e55b46cb0049a660f981961b29b0244f8fe91b2c012699850667843f31ad9ac60048fce69941971ad9ac60049a660f284ba06582b60fc851214b9a966c099e230b8c9a01b813a0fd8f9e3e891564568fca407849a12786ca6bb879e1de8fce1c046cb0fc85126a599e204e84ba0049a660f2852e6c0806e30b9afe0fd8fa64529122065871e6be8cd61b286b63a59b0a37c8c4a21a8e1e297830d1c7c012699806e30b83ca0fd8fa64528f4a24681711b2c2921b287cd0fcc3f21da9a950fcc6b600484761ad9ac60049a666b5865212e83ca17783ee3e791563f283f231b871e6c19a1217fcc9e162813e12643f306582b66b584ba1ad9ac60049a6619483ee3e8915a40783f20f9876510bc3e618543f31ad9ac60049a66194868e1b187021f99aed065c4ba0f9876a6a583f26a08196030842e6b585de1f1871e10f442f17f876a6a598e210b47c717f83f26a0876a6a586b66b1801269986c66bb87c66b586521f9960d17fc3e60fc9a820659afe030876a6a584ba1ad9ac60049a6617f9ad619485de1c7843e1a386c66bb87e6324471f03086b66b1801269986520fb8f9e))) (q (q (ReplayFast.packedGroup 6 0x68c8a768dccc4a2185b075719b062dd942a2bd90661bb8bba4348c8e8d7e4162965b072929066063942a47591de09282be69480fa04381268d295b629d9b058c7c87225a5b0b34a89696c1d5ba2179b09561e2fe0fb85d9476c8ea25851d32ca8961419d066571517b0a7824544fc70e44bcc6e10f512b8d48d59419d06657350bf562942a2bd8b760968bba6c08d09419d42a0639f0e1c3959e0a1958a2bd91d64778b7e2ee90d63df82ca092825a5708b922c09a323858e1a3ba8ed657295d217a921e3754f033c590bd38cc0963148f65378e4769204d2723a895d348cf325704d1f2b48e6d342d42a1bb870e4194bd32b48e7124ec09221848333868f6611f482f23b89911a7c84223541a724a8b6d063d42a0ee94ca57182822bd818e084869e57081a6342469f0638216084942a5718af62e48b021a795ba2dea4824358f7e20b8a7291095ce1bba42920bd42a56e8b7a92090d242090ce384881e20b95b65738eea5728a0a56f887223a895e2478d1a3318dcd20bcb0228688ba572a45a573469f063831e57141a750a8af65708b7692090ce43490d63238f7e0c795ba1a781a66c195b5069ce126a48a3650a82822e981ca47691d22248a1a2818b0a23695ca56f886e23a912a42d895e028818a3c08a5629682ca20b883237881a51a7d5c250a881e561431f2859139069cd223498d1e2f48e3242f869e3c5831e902418f50a95c62bd83ba5328282063912e2e48b0256281a656e8b7a9208bce4358f7e0b1824a1979a3229c9a66386808a0498861069d42a5718b0224e8b922bd91d647781a607f80fa043812644f8a72455c94209a88f6014493b2bd9076435893944fc81e56d915622b894a21c88ee56f41a757183ba53281a617a913d44bd42a5718af60ee94ca0a095c2342cb7692090d63dfa43a0b149533c28f49063d42a5718af60ee94ca034889617a818e5708b922c0913e56e8b7a92090ce43490d64208f7e2548d0a29b8a7238682769108f661bb847d342d5b62c08b9217a942a0a091d64778ff244b847e56f86ee9109a323128e163768d0a37549532c088de2b4895243b513f2c08b9247591de44f8a6e29c89423858e1a09d826a23c88f63d98c12014843a11c513f087942a2bd8282214884e3d9847e1c3959e44f90ce24e513f05e9a920e087b655c418f50a8af6063489744e95c5069d5c650a8af6572893a433889656d83ba5328282069912e68495bd24ee4762ee41a757195ca22595b650a83ba532828247591de433912e56f8b9223b894a2ea884e2148a3a341913e329821e24e81a68d2512f3849a9221c9179225cb0250a88d621095ba2dea482434908244b95cd063cb7692090ce4349a923848c8e06395b622595ba6c1c822561e43a295489750a818e56d82823cc8a56207889668495be45ed12a06495713cce43a50a418f034942a0a081ca47691d22248b0a91888de23595be21b881e44a8a56062818e3c0c05e09380e63c08f31459c876233515b2658d4a90b515756d881e0228c4222b886221b887224b899256f5153020808a29c514f02e8add452c84e29b513f2e388ee081894a2508996213a37144ee41257351370a8805144cc91e2578e1241f512f235a46220788429174d333858d3144acb9e9194d0b3288d09445cbb28d750fb2bd9129428cba6428440b138840943dc6f28c750af28090ad266cbaa26650e32e69b050fdcc3a0fd50cb2ec9585416c3e244f47270f387251c0c3e21c04613011a3f90dfcba60df441f0f3841d182c3d6184449b0f58609109c3ce10944230f384210f4c3d2126449f0f4849d20dc80e20d483b203883920fc80e20f43ff0f283fd258cb9e2584a5b28d8a59294ca3629443872e983850ddcba60dd43832e983813accba23ac496f2e7896d25acb9e25a495f2e7895d259cb9e25943fb0f283f9401d05a4014b334388b312a8d0e22a84f0b4528f093cdd14a3cd4f034568f01418d15a4184f6b4568f693e8d15a3e8508744e90853d7d13a3d74fff4548ffd3c7d1663c7508345990813fed1663fe50bb45e90b9409d17a40950434109135431d042445506f410906d3ced0ca3ce4e3344c8e313dbd1323db4efb4558ef9430d15644b4e334538e312f4d0f62f450bf43e8bd12ccd0c62cc50bb42f8b313c7d0c22cc4aa342e8aa1006cf1e0064f0b3c28019922cc5e10ac3ce10a64870a2837b2e98379920caf62eecb9a2ee46bb37c823e1ae870591fc32a0ed82920e963f32c4a3f1900cb0e9004f571c48f55185c3e61854a5f28e8a5d30cc07a30c45ff0f485fd43ac3e243a51232ec91218dacbb28da637f0f8a37d8f1c3e68f1633f31ba3658cccbaa8cf5abb0f9a331358c3e2358485b2048859219c8122194dff2908dfd091ca46091443f0f7843d129c3e21294a7b28e8a7929cca3a29c49032068901217c81221748632048861264cbaa264488f205888d12dc3e212d44ab0f884a912bc3e212b49972ea8995263cbaa263499f2ea899d3b0cbae) (ReplayFast.packedGroup 6 0x32e84ad478ccae47864eb56a8969939c6f63ed64e3096a4df1bd82c9936c9fa26564d72068b6d934c8720618969933cb762ee64cb352898d931c8228a564c36a4935592fce8a38764bb1ed817e0e064b76b18ec192cc32292bc7aa0df64ab30f8ca230464a70088b963d364a38f58835927c1820dd649b41b8fb1925cd523538c11924cc42218648f1919c3991dc88e2b764733a090b991ac81e25354cb5328375919da920df64633128859917c8f6253645b21d898d913c2960c1644303f82968c0643b2858949574ce3637f430b2c4871690a8ada0c255cf3128865571c1820df418f571818e5738ed690b95d190cc872349642f38ea42b2c4871639c64271c58e65904c86631089498fec0c210f43f322788a60fc63db3e28bb98f2c2924479122099635f38e8ec18c1c8ee26763032c487160c35d7731486556c1c9de2ee55cb2b68311570d096436558b5628a5956dca56562cc8e4348bb9532ca9a258542b26a8d254d5c7a20c8a485475c87628a4fcf02d846d348c7ca0e94d0b2088b823f38a55225c2861bd82cd063d5ce2258d0a57295c606391d64d54d0b063935627c95c5225d42a2258af65714897573958a57088965718b7e2ee90d63df8d2250a4897573958a570942a063935603795b65718b7e2ee90d63df8afe03488960928d0a5328a6a39948972258b921db836d562d5ce5718b862ee90d2323942a45595896bed07622b55bb22d88b2293a301455cb860968e0a296489722595cd3efc2aa39487ca1b748975718fbe5708b7e22549232a682d1225d42a22595b62be89222688bba4358f7e06393560378d232c091565628d2239c4fbf5718b8650a889656d8afa24889a22ee90d690e8fbd42fcb6225348972258b9257090be5734897573889624895c650a8af62688a0e56e8b7a2ee90d63df818e0f1832a42f95c26be8d0a90a5afb092876e0da50bf2c2889624895c628395ba2dea43242f559f022812d3efd42a2bb8f7e3ef8d0a8d750bf50a959e39c828642f5a5302b812d56fc0b22b755ab4258f95567d42a91a8e7155cc25a3ed4d233908d21532cd0a3e9cbd22364d3f3e982c123ecc1223e8d3e263515b020812d42fc70e56749878d489862404d23477959d248d5c65738b7e50a818e4d58d2256e89de42f95c22c0915a2df942a2bd818e4d589de2ee90d242090ce3848922455a425477c2861bd82d1248c18e4d580d223588de207886e21d95be23a8922073896142fcb7e50a8af6063935656e89de2ee90d232390be47795b6208a41629451df063935656e89de42f942a2c28b7e2bd8bba4348c8e3998e02294881e2f488cd348c89657195ce063935634891d727a95b68c1a42d44dc8f62504d230638d2257095c65738b7e50a935647591de44d915b56d80de90a915750a86ee1c3a44d44dcb022e588421a7a3c204681064554d235718d22573506721c8961348d0be2df942a2bd8bba4348c8e3488e653ccc08a2174de330f8d05348ce0290e8a59339c2ae44d418f573818e5718d2257285ea26891d64778ce637880fa043812656d89b627395be56e88ee2e59a128d2894a088835e33c819e6be8865378c18e34895ca17a89a208a4d2327989c256d913a56f4ce75718b7e06389a237895be34895ca44e95b627395ba23b8ce607f9159339d5c62df8de256f818e34895ca44e95b627395ba339942a2bd88ee44e85ea06389a250a83ba2e59a12532821e252828205e8cf255c8f3257088523d9847e1c38d0a5678f761ed9a920e04f332078a4a295886642c80962998d0a11f4d238f689e607f906656d4ce70638d22572913a56d89ce56e88ee17a824a06389a247591de2e5894a33c8ce63cc95c22c09a823858c123518dd544ec126419cb0a9184d2306389e627695b634895b9378d42a2bd818e26889b626a95b656e81262c288d6237869e2078ad25708d2229590b22998d0a43b4d23049818e268869e3484d1f2088a56247908642a4833402902638486a6257896a2ca8b2615e87350aec29e014418f57182ba063431f3468969063d42a4198de24358f7e2bd818e0c780d20809b060b1431f56a942a2bd831e5708de24358f7e342827650a958a2bd8de24358f7e91086f65678e4220c91390c7d42a2bd8b7642f8bba4348c8e2968a56380881e34795b620895ba0c7906556ac18e573958a56a876e1d39d75347cb0a34788d90aed5c6092818e47591de3cc95c22c082ba03e810e049a3f90aec2ba56286320928b022e49a32385942a0af818e8f29af668f42bb50a95ce2df82ba2f3a47290b42bb50a8af60928f3257095ce2df8bba4339a92562818e0aea3ca69495aa1db959e1d3870e7c063cb2e4818e0d75b0709f82828da94c9694c31a0ca95aa53287a20de5067694818e7609b06570906650a91d609d958a1bd959e390a4123868f667a0862e8f29ef5904cb021bb8e6d20ccb0217a883239b5a53063942a41982be0929a52049810e03e9b0657091d64778b028fecb928d28a72)) (q (ReplayFast.packedGroup 6 0x2c48a3e2058e42941c29a2b7437b94183799b9cc124a48eee4c366e375b864a75866df49e88224a266db4b492c220892f5067c19e23f89919b5e26e3408ca63b064ef28091652cbcd1a373472f29a88651cac72e2cb872969fc14693b594f27597d1641ced6601520b482920e30458ff061954d63cd94e63f98f214099050f3c3ce69f66d39698c7d9b3c6be1f7560b57f8ee658259b30c8a409653d94e14184fe66c50c34309101038cfae3ce80e1655cf3a3eb594f653850a655663f131a63d575c91a57558d76358ee663266cb3b597819b1d2b29b0d2aa9afced64a466972eb8bb249592b21ec91b9643c18264347a72eb8bb29a5a6be1e9a6879a195399afe6962eb8bb253f972a9aec7b25bf440b30a84099abcbb299fa6ae1f087ae54366af2eb8bb254e87aa5e0667f99fa6ad9a9c7c25e053cf4f38ed64f0666b2eba6ba9a9a66a3bc98cd9a9cbae3bba6a59aeced23b6a6699add64206093759acc79a1ef96219abcbae2eca6ae58d879a53666af2eb8bb21df878253a56833bc8eda5a066ab5928ed659566a73ba98259a8c1ce058669f07380a2038669b54e8ed654b66972eca6961e3c79a1e3878253e66972eb8bb29a5970e1df95099a5cbae2ec87761e295199a4e3e61fb668f3eba3e605847a71ef87a6543668b2eb8bb258a94de1ec9655999c0a699966871e897819a0cdae1744ee33bd8ee23bb98d199fcbae2ec87961e4877a546667b32783d199dcd863168c8199cca6a94b666f02a8596999666b2eb982e60a8ed660766673188425998ccee304665f32e8c6e359665b0518d61995d0ce933cae693366533e28381993cbaa2ec81462a7c0c207146ab2c48e711a9c6aa2a786a50b7c2de951664b01c88368f58165991c0628bf664332b851643a65ab316a5a998fc13a45165ab309a5aa98d663b3288c6e36e897e356663701ba2fd98ccff2218808a11f63ff2328ff1451cc9e15685d245183d187cc0aa87c44b317484b205a61f33178562174a3fe1094bbf2ef8bc63364f3f41b8f3d7ffc13a15383d17fecada3b08ec631b86ce10f5e1f7ff9e1e7fe864687c662f19786327e95fff7ff9e0a1979fdd7ffc62e18c9da57f8dffe19786327f85fff7ff864687d5837276983598ac9ae26e983960dc9c2279983589bcca23405e53794a042197a26d989cd46220898d988c1ae8d0661f30f8e61986ca822a68bba3e28379985cb960da6613570895d983c272982cb920d766077059fae141a1a1980c54a12a65ff084894197ec27229c65f77f284fe70b65f397ca01671584ea86765f397c9c261399bc197cc4fe13c9fbd70ccd4a2888dd96ebdbae70ca0fe13f9bed70cc4ce1349c316ebdf827f484da6eb5f977e5a0121349c517e5c4da1339bbd6ffe12e6ff84fe7e565e397ca5e26fd84d66ec65e3138a5e197cdc5a80684d284d65ef97b84da13f9f9d97bdc061339bc597ae20670d850a88c5b6b01d807e01b9b69979cdaa320558b2b99589941cae694165e31419f8987fd0b240186897f3ccba12a5dff77f9fce7fa86667645fcf198865e7845dff87f9dfe19d9fcd8fecc6e8fe65df2598b1b2c68bb9976ceca3b38e4e6b165d7376897e37365d3023809629c65cf2f68d59972cb9229b65c73528a0a37565c32df8b7a5b565bf1868dfa37d8ec58f0ca2e28a8aff2bfa3c132accaa240436f2e482760db635b0ca8365068e592068510f8d2910d068c1a20ebe5920eb83aa0a9a35996ee3563b365b72e4832a0d765b304380fa014435b0d68b460db652b27aa52996bca023528dd596acc82969d0c63ec65a32ad8ad62366557049a555967cf8a92050731d39071966e41e1cc6597926883545ec33645e65930a7a319963cc26561658b51985f651c658732080e6960cf3a444657f25f8a2995ec9aa95dc8ea2594fb70968fb50aec2a60ae657318e9e05939c25a939656f0cb89022db656b0cb842d93ae4ea0e165670cb83613edcb863ed650b296a50a1a0656355d8f49957c5368df8549956e50a3fa655728688d5952e54a956a55683784fe6fa655b12f84ea1399bf5955c4ce1349c15952e54a7eb9baa1369f7d952e54a6e984f27e2655312f84ee139a135953c4ce135a1a1952c4c61309bb1951c2360ac6453007a451950c08e94fcc4e3d9653b94e87a61ef94d994ec7b61e787ba546653717d87a27bc6533008804209e63af2dda3ad0c5c2820c5a40994bc092195652b0378bcd949cb8229665232dd8a59943cae62bb8aea5255f3717d939d7bbdf367bb8642943651f7af854e7a647e32ec8bae1f865130a182c97cddf369449efd946c23a09e65172088a55939cb86939651318e9e91943c66e79b5eef7bb864a79d650b42290013fac74e3fa5b1712582c9451d1463f759f76c599f60799ca1297c87628088dd212c84a09d8a5d941cf8a93365032c288cd939c286382a4e593fca1608764fb008812d347caea34764f7051805143fc9928d940d716d81f9006d0fe035801993cc97e28b64ef) (ReplayFast.packedGroup 6 0x4ffc1924ff68e32e58b6625368df4189105a36e47a0da64af0c8a4ad916c8ee27da459a35c0de07e4b1b3e59a9242590ce2c689619e6e79a433689b2d8894a2838b6a2d8a89a0da54cb2718b7a2ee90ce6a48e125325b072de9b05a34cb222ee54cb23a8182532685b2e5a859a33d0ce92065df3e59a9242590ce97764cb23b89fa93264af05fa4ada32c8ee42b68c7282a4c9a01e80625068c30c8a731a2fc25a8eb68ab279a8a9a2ec9c25f268b72208add9dfc9da9df5aaf6ab921d572cab25724e4f3938ec5a2cc9e627697c5a2be2c24a668ab26d9801a29c9ce58e68a33108655a27c82252b689b253872f024872d587c78a5874fc74108fc5a25ca728dc9a31a24d0ce50ace1250a48bf22f8add3e2cf8a66c688f086822a05e89a2258550b1e695098e6e7668e6688b33e85e6152688721c89a622b688326b97fda1fcc4230f8a6d93ac9ba21c819293a687b3108d05a1dc7ce3b167f32b48ab29fc68731ea9655a1bcbea341686b04785ea08a647b2e58b6691ea349a19cb660d964eb1ea8d2a93a68633ff902d6c2c8726c2685f4098f758cbc2828cb8375a16c842250685726a976d907e41e1cd68135e1a8125e453f350193e220893f1904e4122506853a1485ae16c9415a14d37e17196858fad66a060937d336e3ea336684f16b81f9587c792587684b2858221a11c8ee27f8949571c32257168430498229a0fc0c206c6433269a43150fd43e4ca85b24ce683b210a5f9a0de45245668331cf97b5913e60e2c1827297e83320cb8852014a39e9135afb6be90d5a0bc76ea0accfa252661321c89b698464679199045a09ca1a37651db26a91d99aec5de10f84711efc7be9ae6823395a46d2c3cc4221641032c383c209c884a040a5fa204a34a983676f33089012a4c18223a8b8a2e983221df8e820dfa76e3e38a923c7681f8a5891a714681b16d9435a05cbd63564f132058f11a04c8225ea676f2e9a76da03ce523b0676f23a818226ca76e0dd8a8e3c78f8d16ac5aa4dd680b39f8e825e040f323a80f11f1c3ce02987c59f9cb429f968072d98369a00c5e615055ab26b81920e195aa9dc67ff358a7c29fec3322db67f717785359fcc1262375b176c590019fbc95e42ed09642a4d2723a8e1242e8a8e349679f352a79d9fac22a25f82199f9cb6a0da67e31ea96499f7cbda33d84b614f638f10f888231b899d797cbd68e35e5b77e9e5e3669e5923fc81a23f82659f6e75a0995f972fc88162ff881a7e567d702b81b175dc09675d67d336e8ec19f3c08e9e867cb2f68bde3a467c7232915221867c305484b59efc87e18367bb0f683e214d67972ac8ab61b84a7b29ea7959edc08e09e649f2ac8ab61b75fe337b8e91041c87e04188d9783c2829275dab7f89e2276a862e78367b33548a299ebce523b367ab2aa8b6d29ecc3e3108a799e9cbde2fe8d0191ccba691c67a33118f659e7ca0a265679b6a4a4b99e5e39a2188a799e4cb922db678f2ea8876183533327389de4cc4fcf3f3847d9e2c7aa66c678733a8c113f3cfce04b5c3370c8dcd9e0c0d22f364038f2a4019dfc9aa60051d723691d6235677b310a52d9ddc8760676737265899e21d8a314f7c9ce4f7570f2c1a735542c78a1df970d1e3c78e54295199dccd2a95d676f23a81820dda76b56a89619d9c26a09d80519d8c73e1d18742566675f7f0a54e83c675b0cc83659d5c81628f8add95bc042291a56d9d4e5fa2c1a3729cd674f87fa525091c28e091674b2d08b6a0d767470cc88fe05567430f983de1b8673f2af8a4223886e19cede422469b65542c77e54253f727889da26b93f503cca362e08f1d03bc0ee00080f191cc32291c470b0a6811e1c28311040c29604083059cdc2728c365172e0a515542c7761e09509983c3c29834fb73828fb59acc14612963cb0eea3c9261cb3e2614d0b2ba8d099abc7c29ac668b9aba6897ffc4c67ff662b270a629562cb76562654f12fa54d92ec28a92e653b3aba53990ecb9690e671f2eba71d1cbcc4a1cb5ffb0329ff90b7c0b20b7662323fa62144dcb9644d4d230aa8d21455caee45550af2eb90ad0fdc3ca0fd67330968af62dd8a5a4279a9290255b72b98b7656d51230ee91219cbc32a0ed8361393ce4e3919ac64878ec9183ca3a183672b26da72721c895d9c8cb6e261c14a2614f830ed8f8122fc0ba22f888d44cc8ea44c40d703780d59c7ca3e2058b1238e8add9c6d28a3bc92f147dc77a1dd91f59c5e25a710891a89367132e583658b0c8122068b9628589418a9e2a68b0891a71865cb2c0a5c99c3cb968b965fb2e4a5f98bace922db62e7204881a2534d7b8b9a1ca35ea2e9789ddfe789862e76b5f97355899d048ca1a0485bff7e59bfd9c2c3ea978850297b67079808539941ce5294155c71ec95c59c0e19674e855684a65fb2c1a5f9234d086436412320488160488b0e23466ff282a6fb20688169326503204881694066e79b98ef63ba92aa30466f72c0a6f32e48a719bbcb0229c66eb)))) (q (q (q (ReplayFast.packedGroup 6 0x79a68ff1389f7da1bcbd6a1b5ebb7ae84d26df65ef23080ba223654f58a94de1e89621921cade8d4a8fd885cd4a8d761ffa469fce3b05feb7faa552953a0dd7fadfae80684ca7e242ff1d686fe096a1fe45542e30bf82e22b75fd330b850698d55c30a686dd500cbd63878e6d4efd4024ef54075708bb9500d4023bc94050b6cf8e3e58f1e4258a8e25b42370b6823609e5e371bc8f9a9215afb2bc887226d9afa2ee5827454a895188cd921884f873e187253b7ce3a3b34ed33b7981e6098ed26085e13191864e7a45e03650993e2b75daf3bc95f9766ccfa251594f65393c1764dd928859e0219b863a7845d937649d9a808864e7f45d9b18f86727fa5d937649d9a1909dad780e216780864a78d621719d866a191a215978e5e297b850a1379ba5a76e9da01d807e78b69db766807a8035957019995603969d730983f9a74c42600283d1a73cb6a0ec65131bea511a72cd4a8d5a4b58c2cafa8c269c72de89de92069c30cd83a1a6fc3ba8da69bb0ca83b134fcd3e945676b0968d3e455661b06487920dfa61a9da69b71ac842da6ce9aa4758a317cdd3aa7cd938da6bc87a23669ab2c28a31a69c03601081b9655d9560fd69a305184b556ac32256a699f11f846e02d843d3cfcc2222980ee3cf8835a66c932150699737c8619a64c3220a287a20e1698f2e588ee27ea829913c3c29136943028805a07380e5a41cc220f388364188fb9981c1e66914a8b981a94122cca8a2a688b10c0c3020c4826e2b08ace0a5a905935cbb20caa4d5a62c6fe3ed4887263899622181b1a61e6ee387698304d81696dac0aa15884256d3db6aa609b4e01e9bb9a60c06a01c9da1765dd96193a0050eac32a0ea6607a60a60613984ea7166607a609c2a13fa605a60c50214184ee7056943a60a9426ea850a981694313da941a60dfc26f184f2806697f7a49d622939e7da5ec76691d691b32f84a9a3aca3aa3a691790da78ea3aca4238740d727b80d5a35c9eaa3568d3277a3da92e67c339484b632f8ec19dccad60e86417271a962977a21b43395c5628c05a306891a614c8a620d581b02f80c62b782f62c0a4515f7c42e18680362fb843d5c3c1caa3c97d227b981d330ccc212b47bfa46a3f21efa91a3b789fa21197de2c483721f5981a4d587a23e38c8e5c3978aa0e97ae93b8a5e20782fa905a6895c3d81a27a90e29338b7e5eb970e38596c2186a2195f7c7be4339a925f7832292b9852628a7435948eea59364db5c88eea5c958a338e8d4a9368ece05e87720df58534339a9261497dd61bd23622fc29a39088bd614e4ae5958ed6594581b5ca8ed65c957dfa46a42e21157a35de950b3ba977d211d7823b5977d1efc372a4687be26889c627a950a3b98ef25e88e3a2c492da4b7984e43b82fa1c488de235a87621e88455e8c9c662c57471bc8809542d76e8fc97165ac907260148bf1c4a7411efc7be90ba9191efe91a1ef88be933950a3b998a2a0e98b2a5e9851542d7faa0e9806a5e97c922fe91a1ef90ce6a488be4d5950a3b9a3f25d1550b6a493568fc971522fc7be5db8ee65e847bf060a91a542a4ce1ef88be571a9665e2a83a5ebd7ae3b98ef263157af6058ed6606578b61b8ed63bc97dd22fc7b21df87a260688be5ca47bf542a91a8fca4ce06087be571a9665e2a83a5eb97723b697a95e2d78a3b5986d571c3820df8a8aa34550b4339a92a45950a92b95c61df9655542d0cea45a91a8fc87bd22fc71239087720a686e62c48a3a97e82720c3843699f88bd1efd50a1ef9781977cf9697790962a08969211c8466b1514b3868b0245249af26ba7711e3d50a1e349872d98985948cae6948668b2b9a8e9945caea945667f99fa68939dccc29f0471f1b1871e39d84b520cc79e20c55bb2be95b9443c36e443687ba1e8941a5ecb7e4386977220899da5ccdd624c8dcda59caf227a8182a59691b072a919a5bcdf23874bd32ab8bd1995c9c6a58a655a5acef6505696721c8b19a58c9c6a45695f33e8a0e252695b6308ef660558af62b8ef660169571bda8bda54c25a56267f32c2a7f2398694f3b9932161bd7da3b9986da52c6fe1bd9725a51cc4e387694313e9bb1a4fce3e39c67b7013802e09e423b08ea7b5743cc3e3875b3b6ce81e6743693b2918a421c169373bda9333bc96f5a4bce3a398692b5af8eea5b0582f5238eea5224edf3b798323ba982d3b7cede3b59829a49d6c63b596c1a48ced6523691f5708961a46c3720f1679b9e6a4cda2ec9c20648d2a9778381a2ae8baa2a97d5a2ec9e6a2e5a832c09a81a45ce126a48182474c3820df8a9a47467770a08381281ca069dd69131ea96fda43ca16a0b690b23d815523cccfa25288f29f085e215064d728fa4d5936cd4a93669078d28b6da40d3b227197c9a3ce8f24ec89f25f568ff31a8d59a3ec94e25188ee28b68f727a89b64ee474b1d2977da3cc9ea27993c5a3bcc4a25368eb2dd8a51a39c8ee27e8949374ca0e37464db23ba4d91b6cbaa1b648532148a71) (ReplayFast.packedGroup 6 0x3bb8ef24a093062a389a294092b626f89a6463a2c24b14a8f8868eee3bc92824c198e23e58f5e4258f923df8f8e0c88e820ad804a00f8a8e4b1a2c206d918e0f181828019cae28392b58d3c5ae2024a8f2e788ea2e28f1e2a389620649205886d1ca6389a9243383221df8bfe3018c0e2fc8be29b982b64a0804a00f930e4c78af68c892ce8b081b64658182886632326aaa89886d30e07289c653294ce0f192ce4af8a0e72b61433b9a0ff3b6930d801c282060aa097feca1a940493f204881a24f5e271f2804a00f82aa63981baa6e52df17d877687b52d7204a6f14a0d2824b58ef24b75daf77f9e2618c86468015d533908bb20aaa755753cc063038be22ff8bf29b94113044822943accae43a5cf733da7853bfcc1e2298efd6a6cc4ea5b59cb6848d59580c28693755ff07499c957dc5ea37655f30378d3d57bc3ba9c451770a185f645d55eb06aa9bd579cb028c355e30a4a9fd34fc6fe34f55df1bf825a8c455b32be9d4d568c7ca9eb40d70a0817e035838515ad5a2155856a85055a3754855273d559b0e581bd564cad238d88f955fdffa55ec602a5e54d32e1a0fd533c182a59a96288654332b6a32204a81c28d35363376a4aa375535f3fe8f790bfc2fe58040d76a680d547ce61293351ef0ee87cd0bfd35e5338b760bf91ee06391f238e90ee578957a38094d24d890e227a90d24398c8e3d8a68a20895e676b943239c80de2aba4ca57baa0e55f557b47b8e65534ce020bf94ce55e877238e91ee1aa943256c818e566a7621db86fe4289f020ee94d155ece3a06391ee55f959a1db95b21de873e1aaa24a1bf9431533c2fe57d91ee38ea21150bcb7aa34535f0bf95fd005c06600542ffaa091ee0bf8e65479ce0a09691561bda5590bfd57a90b942e0bf935e479818e3468e3a47b91f216b90ee35295de57a91eb037887206189be07ea3e225a51e70bf935e90b942e47a91e647b8ede8d7a32e5778afa037a4666b1959238695f2096915642c8a6622595a21f294ce063646738e91ee8d78e8a2f5a2918e2ea568c2632f38e90ed8a4ce1e884cb0239c42ff90b942e47b818e47c85ea9088b0257c82fe11f80d256486fe9da42ff38083ea0bf959183fcaea296493f2e5893d822ca122525daf38e86a95d7e06e740857a83755af2d78365533d59256b94ce5d795f1582c08209e4d3f0968d3d581e46620255fb0c8a32d569caee5d7556f17da38947bc18e47c91ee5648ef256651f347c95fe3bd960547cceee76b51ef58095fa1c3a5be1db818e1c5aa8647b91f23bc875a50b95a282295f21e18e0a8a451f356995b21e1a76255b51ef58095fa3b7aa8638e8ec63a2818e2c0a92e386960a3bc91f247b921d582c71650ba08a57f5603580818d446c80a446a4cd57eea861c38716063aa9658095fa57f8ef658187ce063870e569828656691ee47c86ee56c876e9d885f683fa92e380960aaa395f583fc32a2bd82862c28b0257895f62dd825a94aa5124d88f7a0eea712323a51657955fb063aa861c38716580aa963bb8ef257e9592568a08aa4b8b0293995f1822ce0206395921d6870e56891e647a86ee1db95ae17d960a57c825a9569155582c70e3868e16487861a8d7a212a46a0fe15f855a822844e85756035828ef23b69601aa5c18e50c8ef250b6a931cf8809aa3cb7655c6a8b2de8bb9aa1d57e55eaa833bc818d221c0a222980e69608c890e6cca236f8de1050c39a050888606f564f593967a3bc9685a9fe9265ae6a7b0af805e03a6a7712e85eda9cd6ba3b696f13c8c68e1c14eff01e8efd334cf223346a6f317a3b16bdc98a6bd835da9ac08a924584361097c63bc9839a99cad23986a63a989e6613f9ec1a98c4da1349e75a97cbfa3876a5b12e876d6deea5a6de84be6dd6a5b13a84c679968dfa378c89a95e3d2202575f1df83225d751d34238f8e4744fa72c28fa5a94cb0aa93ce421c38e71a92cc3a20ea49b92683f5a91d0ee5b2401b0368019a86ea1a9456a430ae8adda8fc2722c1830da23c87223aa88d5bed6faa8cd6ba90baa31a8ece3a258896621b8d1a2b7aa372d6a35da8cd6faa8bd6f23b696ed5bee42e5b196c23b996f95b1ced65b16a2b2dd8b7e5b96a270ca8a75a88cef25be6a1f3bc92295b1cef25b16a1b4278e1290c6a179698c89a84cd2e3ac6a0f061a84d8f6e4ae277a3d9335c80a33598e1a82c0de8c2880607e575f1bf975309683155c8d7225d74cb732d89015c8d7223bc9751a81cbd63878e61a74cb0a90d644f37b8b6d8e4cb960caa3ca0d7410391381029d458532c288dd005cc22614400b005800a1a5860a2f284292f1cc62327857ea7447273798fee8e48bc61c96a0384ca0aa15e9d41a7fc3b68da63b38ec8425a7ec9ce93369f79c792b1a7cc32a34869ef0a483a1a7ac5b6594561f05281b953edb7e0739a39535d61ea7a94fa1de94d5a7ac7761e194d98f5e3d605c69e7229a649941cbae94169e30ca91ba46da349587c77e58769df246a6497aedeba)) (q (ReplayFast.packedGroup 6 0x107c42265e869a2af86ee2b084121b98bca126996e1829596003841e1de968d126cabe1bb8ac210486e6a4e442365e869a2af86ee2b084121b98a42291842210a800e126870665b449b65e869a2af86ee2b084121b98b5a12687ae1de8ec65ca44cf14084ce66363632a9a7a9038c06219782be03883f96f1c4c271644db1369bc66fa84de7055bc714284e283744db70aa0f2136a1a16e9dba613a84fa1319f9d6e9dba66f184be7015ba713284ee6e9630330fa8e960fc9ea27c983d06cca3a9e4404b00f804a06c62c32baa36188cd53a54b8ed654d621b0e582060f1a1ff8fc87cd83fcb96904583b60e89e227693d960ed3d227c9839801cad23af898d260cbaa2ae89822db5f975f688226055f5300d804206c5f4ba3e8a317bec7cea0387d94d6cc9e15fa6664d683d17badc5e80785068af5edf1b197dd7aedeba16b85c659e5ebb4de85b25025b7f7b89ede7b99e6a6df891222794c96dedb7a7ae53ff1c38619481e3ea05f93fd401d006481483b22988397b3cdc295f5ecb535a54d7acc066a414f3f0198f3d532c07e5325eab016a69d533c9be5335e2701faa49783ce5287f5dff13aa635060c1829055ce32919ce16f8c04a6f8483f30e883d478c51e478524b2de924977dc6b21865daf7e5804d261cb562614153054a76d330c152330514b2e39149766e6fa0135d979bf804d761c5ae169818d754ca1a9fc5d3332ea7fd748c3ba0885ce32b0a73d347cb823475be3011a4a520fc07e20f5b430ee8359682c46e0be8471180c7e210f80ca18050db38f86a93d7cbd62fb8e3e8a44f5b3d68f5e6a490da571454b2a2854a0bf456f1fd856d03ac2be03a590f2e58b9219554cb30ea5960fd53fb4fea5627f453fb01b89160758169090c2428f148532e388514d7cbdaa97533326a93f94bddf522469f494bcd3324cd89d652552d730ba645334cc2a334883d4b0dd867be86467a252bf85c9fc21919df54a0d28215985626d052836f885726c7522f191922d49ad26a7ac855a7a5526b159854e7b35257047a301493e59210b9ef147dc1921e4837d013d1f6013925d48ccee64b0521b2bca432384924d07dd0e63d881f5483cb0a23651873bc918547fd2be3b592c147dc04e4958ef249a51cb2e3a6ed401d1fe3bc920d2a3ca8e4aa8ed64ac4bff2da83652c6ca16766496326988ea21c90ce4398e12415a432258857220246af0c8a4e9048c7ca1ad82aaa73404f4a0802e2ff804a00f86ae048804e0728b1a40189c646792aa2dfa4824398f6247f84b606e818643e91ba47281fa16791f6a9487ca04b9a0947dd19e47291f648e51cb03791ca2c2927147dd19e92090d63df8af64779219472c81220580d203788da49c50071ab9291349d1ae03792bd2c6d2821ab81220138b1a9af86ae4aa4b1b46c931648c93262718bfe3018b7e3a4a48243390d26a48c8e45592f62e4a4d647383227834a7321c89b62c6483376b9dfe18d864a765404f4b586ae2ff8c063038bf22f891864ac91f61ab929249e8b7a4a091ca49c89b6048919e2e792aa3a0804e46e832292090ce6a48d269028d1a1dc8edd013c6ae4aa929249e8b7a4a091ca49c89b621c81224678bfe0128bf200f98e60ee923a0a1804e47f84b610f8a723318cce06385e6a00853e1ce83ea48685f61bd8dce34688323fd8e9619f4a7349e88722048a729b791327b2857e7aa4a733a088122c0a5ca2e48a724868e02092874e17d86f61a090063aa404f1ab923a0138c061c192aa49e92824a4927226d8bfe2f8929a3408a1e332a23217d9219472c6ae2ff8c063038bf22f89ffa47252d71aba6c14a2c7d2585524f433a321492cb8a4c351d33b591ad41fdd2274c86967384a7f0bfa70a97841b70d1a3b5048c1b604886ae4a092924618a7e46e907e4aa4a7f4a489c620483220a287a20dea5fa4a241b70488b121ab928228f8816012803e4a4918648e829a941a6ea754a9f69a591ba06d8e866438a7e1ef927929fcb7a23a89c62e7832206091d25328a7e3c741231ab81224a0522f1979ee9048d2aa2ff8c063038bf22f8812249e91f79b9a8ad472e6e64a6507f0a48ed6a7d412323a929226a88122ff8c063038bf22f8a5fa4a28ed69b9a9f64a6829204891ba49c8b8a28d88222baa47241f909e2478e9629446af1ab91ca469a42e83f9315472d1f63bc91ca48b8ef21df83223b9a006492837a09f828a9c7a3f2493524b204a5fa4bc522f3bc86ae46b5007401917147dcef21ab8a8e46b82929c74a8f3bc8ee64c946af1ab8ee63bc93261ab8ef22bd8a8e8019e2649282861be91f69c6a4ce4358f7e0b2825a48b51f749286fa2048b0248ba5ca4b5873e17d8e02092868243dd35e94446af4a08a8e204a21a4c392ee3a087462c0a5ca2e49d523808a7248991f6490824a1bf85f643d92060a18ff6402902638486ae1a987321ca8a9615e8b2a15f896d886d30e2a38eda4c59e26490a4e648960074a089b6268a5024af4a8f8868ef2470a21a) (ReplayFast.packedGroup 6 0x3ad98263d800e65a8b562ce998e25384fa57540e7637800a65180e265c8e3266088a6003996a28e8a4e3bf95da417844637997ce65785a20f340e363d998a637800a651805e1bb80e264c82be2a98ac20c3800e65a8a3a2ae81e60399d763c68e3223785322838a126638d9a4ce40e7003996a63781e6662800a651805e1bb80e264c82be2a98ac20c38aba66088da3cf88a6246944a66386668c09995038ca3a2918ac22a9808e09e834a0c4405f0178a4229188e265d800a6518b5e28e8b3a05a808e09e83660bb841e65c405f2908a4623880e21a380e665c86be65798f6003996a0029946118998a63781e6016805d039d8f665b997600299462af8ac21bb862a1b880ea11298dd038d8f62908a46238996e65d800a65180e2637844a118995e65c869618a8b5e2ce869a0da40e32908a46238996e65d800a65180e265780e611180e905acb5e2ce836903ac00e65a81e6034997600299462d78b3a65c87fa0da8a3a2918ac22a9808e09e83120f09389039c00a651862a1119971038c05a003996a079800e034800a6518a3a2ae8aa60389d763c68e32a6688dd038d98a317800e65a80a666088a60398f2e64e8de6038405f029800a6518a3a9228fc23ce80e622488a63c69981003c00a6518a42291800e637805e14998f665d844211685de65799722389ce265b841e18a86961b99385017c00e637800a651816a95099320178442116995e65c998a0298c5e063998222980ea3cb8de610a868e1a5a3ee65b418f0028e32651416b00299462af8aa61168e6d003c00a1179945002ca3a291800a65c816a003849264c408b3179b69003c00e665818e0fa808a00299721198169022e30214f4077022a8a1003c18e12e80766628c2619d83fe05a800a65c800e66084226578466662816a0228fb2431818e0fa8a3a65a849a2198892232841236c9985126cc4214f442305a800a1159971104cc263178c81003c18e12e80766628c2619d83fe3ea8f6e3e78de605a800a65c8a422918a4e115995e098800e08ca48a3c8996d05ac41265a98de018800a65c998a309849a3eb8fb23ce90c605a81ca108889222a80de66198f67aa860a645998e1898c7e3178621189cd6a35b8a2e25f9991108c41265a998a63780621268fb24318c260029972113901a657416b63780621268fae3cea3e6104996a06384ba002997219499861a499921898dc222498f6108890605a813664586df083a4f1108c8921088a311a4c00a65c98de018841265a8c261268fae3ce8fb243186526618c5a1a4860a6638d6e31f46933168d7e320465322a862703980a6188c44e6574413637841266180621268fb243186226624413637859e1048626662441363780621268fae3ce859e104991663d81e603980a6657998a65a818e12e83ea63d853e98e9992361a5a9189c18e0fa860a14f462336c88aa322460b28e8892229998224c8b0d126c18e12e849a8bf44cf28e8a46124c2f2582418f0638abe3808aa639843cb2299eb1063d9968c0998e0bf850663d40e36da8621002c00a65a83ca65d84e60fa85360bf400b0f299761ff800a65780e26648c6e0f786ee2908a3e2af8aa60638ca23048c3e39b418f0f29976133818e66399763a785e2124998913bcdbe3288d59108c21664e40e3038800a6578452637998a0188c26316a9d63ec90c6189441f65e87e61bb8abe2b0996e1b7871a1a496fd104c0a207680e50f2c6ee2af8aa639b83ca65a83ea8c0998e13ba3020fec53e0bf43cb0f298de002845265743cb0f286ee2af8aa639b43cb63d80e28c0998e2a98fba1bb8ac2034830e64c82be0fa85060bf853e17894523649989038c652197959665d400b1bb84120029ce2108400b12698f610783fa3e78de63388fae182998201f80e20f2800a1ce8b5e28e8a462ce836a0d980820ba82791a6c08228f8a3a2918b3a484827a0ba80fe9f6400b65d993a203834a64c846a10486ee2af8ac21b8996e00282323c580aa188d9160e587cd11aca4229188e1038c3fa182998201f8fae3cea3e610784121bb98de02986e603880e664c993a0d298de22899861b9807e0fa8a3a65d84fe11a821688693be6458822a60460b3ec90c63eb8f3a8f9841e0fa8a3a63d806e2f2862265d84fe18298de02986e60398892217890605d460b6628c5e1a699861828892979460b2d58a3a2ce86091a6ca3a232885e24c85460bf46233eb8f3a63d8bca3ec90c628e869a8ed98de2328f3266295ce24c8c5e665862266363b710780a61b980e2565d9323eec34a64e46e707386e52f2c41e0228092637993202982be0389eaa1b9c1e6645993a88699691a6d8f6661869a0228092637993202981ea038469b6618fb24318b5628e8b3a6628c5e9798892182e41221743fb12683f9107c41e126cc26662441f1078fba3e88abe1bb8ac210486e610883fb0fe806e63d441f2af86ee2b084121b9842265e869a1078ce23e7849a9229989126c002a759989108c62ea4e996d))) (q (q (ReplayFast.packedGroup 6 0x59cc5c616b96718cae9a68ca633316b94398b0cef24eb469f3bca969089ca0e1a7419f0678225892ceda5eb98b9890ca3aa1fa40d59ad7ae62f56674ae921a4b6565f59a9666486965d624e2423bd8ef262462436218eee62261ef58798b63bb98b986ac992013617b3bb96ed6e5db965ec558f5638d05856ccfa0bf6137a70822583cc806892606b38f8e3673d604f3bc9569625e49e39c587f3b6955d50ccad261f9431560c5e20bf53833b6940d4d9d36616b85ba56053674d985a24e0588f6238eda3b99889623d88e3bc989503bcc8a96080ed2c6cb1a0bf5ff338086ee3995feb2ad8ada3985fc31c3847d7eacb0a93b5f9f1c38e657c0ceda7c057635d88eda3b997557c0cee652e57635d88ef25d65ecb5318ef252f55c339095c17ace3d25d15eab086a342043a5b20aea9c1635c43611b4ee33b898d63bc8eda6335e9323a89aa9865e17352a3b92c9cb261cc5cff33fa661738cbd6a67588326e9881046c11a11c5cd302b90190e9cab22ad83a5730cb8e3b05a977409a968374ecb3b38eca2b6a9cd0a3c0360a3a47514edcc27c044c314e84c1487d21e0fe404b01287ce3935cc32019ed5718d4963bc949970acef24695c0751386f25184a730648a7247d404b20680490e9cec62da83a56facef25095bcb367a19967acbee67a452f14b82fd6f1dac68d75ba73bb940d6e5ceee5ed5b6b1a9854e1ca5b1782a8d9282b5b0b2c28e6167acbfa356556722a99151a6d5661a640f347d80f23e359973bd8ef253057bf3bb94b9559cef63bc95651a6c69a557507b3bd8ef25ef4f035c88ef63bb9755337cb628d749bf03789be07e441b105841a3c0431333790790a5c2960c4599321e8d65663cdba67a598b38e9987987a6d5660e73628a4f2f3998e363874e4f3cb8e4d65ee91a8d759772858cfa37658830649b0961fca0e04a98515f9c99e013561fa568ef23ba981155ec3221eaa59a9e246d35f9987e3bc98811b3c6ce1b495792aee04e8af863a89049830318aba2db8982587483f926883d65cc02a00e8b122c2812d266d4be3b694b9089c1aa0ee8a0a26684da17aa5b2089596f3b9aa2165ad492a489485657d7ae60359477859ff2191a1ed64ed93a73f857a81a593b153855673444f335283ba13c499b0ee899964cc5ea088499b06a8a0a2668ad658288ee64c53134c293123b6928d64ccbe6300a37634495f5266c1aa8da44f306a8a0a265899a2d9a771139c4f264c84e613a9c6164ce5f686a44f38089fca13c9bc93c3c67685e408b1588f0e02259170298c5e9614c1f307871963de13a15c9ce9221c06622144db20684d92d1cb3e2d18155175cd4607144f78e585d5137c816206898e01344c30bf9fea63d84de13084f67e744df7f084de7df58f77faa552140a75d132c4ca0bf58df2abaa65627cb828b044db205960a01340f32e780f1132c4da132989e1319bc5627c4ca84d84f270144cb13d84fa1329bf55a1c56281646671999e91582ca0a26455db021a7a1487dba648755d7021959794f8e65535df8e1559cc1487d21e5358506a3f54d76ea84d66fa545351494d6777864685654d7197862e77654537eaa62e763539311a9391512c3229079355320d44a3209e05512c62e18c9d9d4fec82227395b54e4c2422db538716781f20769b3926bc18626b41af06ba3314cede827c3862e7bd4b8f2d88eba2674a6f2e38b0229b52f72e3a45d4b7c32a90f41f707da4cd487dba67f0a0f21349c29484c6f24b7512714193f9430d4d67b290c21e787b654350c3a4494fd41bc34a8c6505f2c2a92d408cdf277d49232afa3526bf48af2be90763df892222b483730a807220d501b05181b90f4cc9e15f83d1357cbae2ea8d5d1f1c05a1f14feba3a8e613eacf523ea96493f0cb8e1b64fbb2c08add3ead67a3bb967d3dbd2f66e54f539d08ef23bd96853cfdae63a59add3cbce8a3a3921e96e4f2322f923d3c5ccca6074eff17d971d39acb0239a404b205804e765804a352899d39bceea5dd4e6b3868e61338e9a66ae4c970929b163fa4c8722f9245320c65e7f54bcb6278d4a6304bbf1ab953528fc5e60bf48cb158a09d1ffcef253c47fb3bc96e91f9cc1a3258c7e4308d35180c766180471b02a8c5e158a3b11b9cc4e6b143078e783051a6ceee55646931e4877a545465315e858a82c462b14d862795282fd188cc4611c460b14e9fea0bf4533a1e8d0d148cef65c8451b2c48e69126c8ca3cc442314882fd107c51a0bf43ff00c8d610f3e6923eb418f3158892321416b327800e3618c5a3f580eb4108d35039c5320bf400f156a679002c00a651800e2af8aa6038c46239c400f03899721c5800d017d06e3d48175003c00a651805e637800e65a998a63d81e603984ba14c998e3068d9a03a998222998a2246902244991122ef8c8103ac00a6518b5628e8a462ce9d763c68096252827a2838a1264c933a4e4825a4ef40e7662800a65198de2ae8aa638c998223688a603aa3029f399960399931) (ReplayFast.packedGroup 6 0x2e4a5d2a25824a1a28ff64008e12125a4328c49525093c9529728d0a092824d602c20a6e29ece7cb4d0b095995ea8697fe333d90660240fb9a781ca268854a0f6847a9c580d203e82020848806443835a095995e09288223428cce9bedd3a87ca0a19b1d3ca4e2939a939932d9b0c7f68a19d3689f88866b363b71528ff237684ca32e8952288a5d635183da9a7a6c23138c12385a6c6201a71611885428ed66c7095995e4f3882271381d274e66c3399a6bf11885429add3ce8ede3b6504644f6bf8c123988a4291364c74f3995e09589d69314ccf208aa1a8a78cce60166ab2ecaa419a8c2ba8da669f2a393164c38eda9b147a71e999ad99ec2ba0ec53cf4f393c9822cc663596023352804e3508bae78bd9f6783dac62909d311c0de0e1c0557f352804e3508d3a2eb99f68d59ac6290957d5a1d68673a854e735568715596856b7da061559a8d623c1f20799c514c7c46e31ba99d1f9df6672fa016307a02115bc54a15b8dce868a1a635c8ed28d78eae8678c5a1f99ade11884466a7a06e3f18596837a55a74053074a6931e3bc93055fdc8a68654f8b3e2a481254d88e5fd456f254854a373856e78b41773f78f4605bc16e001817515bcb960f6856e9c3a6923b4a35e2d8894e31484468d78e3a2ac8b62398894e822872d96ed812522982a93996bd15bc4461c58ed215ba35e3b78b6a9c48f7215c964d8a9c32a9c45e2f1528dce78b44373a39ac696e84361f35e330ca87cd254c54a78c895155bc28a55b5e33373846278bced26d8e35e6b7ce3a3a2929d4f5dc5e1599bd1254c54a2548dce3b4a35e3b78e3a2d08b6a3a283660ee929e4a9c70e1f3529f39c8e662c0a9452accaae2ac8f3f31ea4b5254c9523738f3d32fccbe7f84f3f2c2a6923b491d638e8a270708e61254cdce152895237384ca3b4a35e2d88e8ea68a735254cff24f58a268aaa296714a2ae00488a699e44fb051a83d095d78a5f4424f65797f665a9b628a982560938f3e2939c4e8a79d3a13e8e9602881361fb92a64a789515fdd7f25fd8ed65fa42bf6d882be6b75b6378c9b622469e2d15cc57282c85627526697608a66e6224cd32938cd19a4ced29f9a35d6b7d9da6b7891a6b4668b67681ee00453ef4fb93c699bc8069c55ac36769ade6b09ad2201891a5fb454399b99da0749a05132c542132667b079805d99bc1da0799b31999c32e09e60f31fda0f18a4ce668d78e3a3a2a291998caae3984bc73fb8bc53cfdad29729ae63cf8a4e605664b9aa9651724c2be72458f763d855a1559d49991d3c65fb89de60745731598572735662f3168c6282a4fd399b8fd20fd43ef82883ee82757e720597e598ac8a6532456f3688d8a8af43ef0fd83ee15b4f071348f05984c516416660732684e23e165f73c1a56298d4f0701b8f057ffcbc27ff65e7074a1f1109c54e10964a33fb800d104c54e3098c5e10491024418de63e88426000a2fd4f4d3d260fc9de60f53334cc93ed20dc13620d53df01c81ee244a4a205d4837075a5e1017c07213e891a01788354f4d3d227693dd978c89e2448c2299265ab306891aa7953d34fb89e64f463bb04da6a1701dc061bea3b9577caee577659b0f0811e1c595ca90a6597323989d961d7ea60388225f465830ff912d598cb0a432565b598965a208966d730cd4a730655b32fa9a1611e62a61189d261c534727493e905fd3469ad817e06493b94d1d34654981865376553527a89e5254eff3bf9775949c25a2bba525953ccae39d876b1da84b5661ce3aa6a99853cace763ca4f173c597e994fcd9a306aa6d6e4db4a6e48a4e6e7650332f8e918bacd6232e814e8ba5fef7109fee134a11193cd6ae20896a993ae01e71784d284e64df9819b89935c8aa8665eb394487867ac5f337cc857e7b04ce7339a78d738c40673864ab27f821d929cd1a486649b84ca28615da0a9922c4060bf6477239a79d907c5ae907646701381aa1369dad8f6da9e0739d01374ccfa3744fc732780a6318857e1098fc634d562f1dd878658b639316885ba4de5ecf2469f2157fccfa57f55af2dea3d94b7c5eaa09483b3088839449c1364494ee30839ecd2cecb3a56b4ed33b88ed1172c3ba4b7406301885c920dc91a20d5dff3099dfd6f8c0326f849872d2898567dcd4234e8d4a0138c115d4cbaea8e556f1e8956d500cbee500559338f959157fcb42a2654fb2bb9751050cb660504e570eda391392d9f653e81da57f48fb3958ad239288f9391ce46a1d643f1bf82c1907c17e581574716b9745905c5f67464a732bc8a71904cbaa395a8b5892c8ea89243070a483be4478305903ce0219f63eb8d5a7d1121d00a40986a61ca857a1219cfa8f8c5de0bf63d3205881a5f95f47177821978dc78a78d42af0ab84321b85e7b7d19e7a1929ef1234c8d224763bb1bf96958edcef23b99419504d38250463b30138a0a137639f285a8298e5cb0239863773b69561892c9a6419604f2c0aa4d61fd87e3b9a04d61fd87e558566b8929669)) (q (ReplayFast.packedGroup 6 0x141c0fa1788505166e01e72f859a8025d476e29bca79d4593751a2ba164a285751dd46164a01e6f29c5d751e00a6f29c4963ccc5a6454d4f2498d4e63c9bcb3178c2631fa5a698d58f38ae8596750499f956a35d141c2fe7ba98f21518cc23729bca5a085ea783844e1148e669ac85061669de232f8bd2267929e2888c4aa9490ee1f78e360ca81b238745077519b321419cbd783dbca5a082fe1518a7e667e6b26675de3802a28a1419c49667c92635385066675bcb65e8545667e2be1659d45666e91a3b04a7f29fa0ad539d2065395867a4f843d5e2d78a8088eda6195917309a6d201859076a385fe68158a36a39ae21629a055a0e64a5a0967e3b996893eeca3a3ee58937cc9ea1161d892161a0b215da139624e1268a3857e82745871648586816529f267920e2885113342882259a50632208a213cec9128a74d4f807859672f4a7f6f485067d9492771785966cc45471518a7d245e2ae8048506714490f6f481d67354653a0789162439c4d15bc56e82ca05a1629cd515bc56e194857e752456f84e859673a41678ac859674f4107353a4969b9930503ec56e03e854a0418ed28689c161328cba8678d9230681662418b9624981caa1184aa8d984ba315816e31f910a3d249278678cba7058e3a2498b96a3e8f1a2c08e6229aa391059e19e3068d9205981ca319891a245a1968668ff28ff889244e9a9e8cf805a645a06d319d8925fb41678678d9238e8166249c8922c28c8a39c91121188f3a6a7a9429969d01231d8925fb97f23ba97e9059c16628c9bc9182d7b241e9779059cff228ca196783a19904dc136073a5a9041c56e03e84ca041854a78b856e03e84ca705a1a28678c1a35a854a18281ca4b7a65a3fc9d028658136246807222181666a78f4a112910a81b8c5e31f460b15b80fa1329c160418e3a152a65a70c9d0243b8136118990618241071328cba705a1a28678c1a3768d6a152999a66781062e589fa3598bee3158c6631f910641888c6249a2e9231dc16867a1a286598a24a79a9d041e1a28678c1a3768d6a254891a8658ff28ff88c6224a8262809de26a7810681b805a74081ce64560235e29861778cd6a867889232291123ceaa5231b844a111843e6a7a17e3998fa602781c2a9e9de1783e6462439891761e3da70559070739a9d232e17e81b8696857460b03ea1a28678c1a182856e70c8892a77a1963149d762e4a021182c3da0f886091dace1632443ff05487690afd88e9a240fb15b80fa0af84ca32e84aa0ff8ed238e8bae15283da132a70e101840216aa3665758462232a7120d68b3a086981b606a349232c3fe15284ca9c383da3b48bae10185aa64183ba8d995d61c3964e8cfa65a23245c31a6953116fcbee319aa050ffc4ca1528d5e32e83da2e5a2e63b483fe10185aa356a65a575846264185424fb45ab2e58d52783a4950ffc2fe0ff85c216f85a90ffd3ee761964d0afc0fa15ba65e13299060ff854a38e964e0af844a1188e723998ab62c09a9a1b8a66ea6f88c999bc46238e8e722ad844a2c08e666a686e25c8811e07fa6950afd64e0ff854a0af870e111a65a08683ba232c7ce23263132fbaa05232d0c22329d354d0d86a3bc985d0afd3060ff854a32e83da38e8bae996821a08783ba0f089a239c8e6611e8b0a2c08e02313a46231ba33e6b189724d0a31299b97ee0af94890ffc3fe1325ac384b854e829529f118929d0ffc54a64193ee0ff846299685414fbd40a1a793c50ffd90638e8e7239986aa2c28b02a6aa4624fb988e6b080860ff812d9a5c53a96e665f03e8ed1641cda236ba2b503ec56e03e990615284ca78bcb9678b8cc238c894d78bc3da352804e3508bae2e5840678b63936f884b5641cdda132854a27e8cba2858d66996a6be575cf5e39953674d993ce761a6494d9c2fe4d98ee68e440fb15b854a1328dda35a9906072a65a03e844a084846257584ba8eddf2a7a8a1f272a40fb15b854a13280fa37699069968a1a268821a0eea3b61019fcd8edcff20f68d42352804e90b8e3a3469ac68088b920d3a3b6966c70ea1d644f608971e5aea4e660363b73998e028c4a7160af880651f948648694758c4c6d27cba3129a597ea55096d20a0a9898c4e9525ab9f373bc96d57cbd47a5278ef2528590715b854a13280fa37689a20f6a42e38ea65a70c905ea9490ee3808c4e11886ee67da0221508e162dc93be9b199067b38aee096a50aa549f357b3d38e3bc9395641d33e602cef24cd42bf0afa7154d0cc4e0f6834e0cfa7b68d8a44d0a9d3424cf8ed64cd40fb132854a15b8dda03ea69e2c28a0232e83daa9482a631480966439afe3fa8e62070a7e674c87d21e942a732e8d662c2a9ae118a93d041ccba406a3a235982a60418bb2319a7be75d4d0b0958822657424f9bea29903ec54a3fc856e37684ca32e8d6a346a3b60728a0a966895299780fa1c38462602821a0ee8ff23468d662f58bee1f7a6c21bb89523fc83ea095996aa9f8afa0938e023978e1e) (ReplayFast.packedGroup 6 0x6c553775f489a65ff4f3f8d58f3d1b2d3764de8ef24df414305085ea1b2414305086cb7168fa915be66231e414303e8dc615b86ca3b7a35e88681422d083651b2c6ca15bc5e20bf80fa37184de15b9de28d799723a284661c3861a4499bae4da936e17d937165cce3a11d9d3639c99722ac5d3730f8e6573ae01671584d284c5b8ba989b8972acf3a3ea5b1781ba0de15fa1a56b7c36a0ca83c56a5ceae3b45a7b4f08eea4f24007001800d681e4de7b558f763d9a95667c0660169c4d655dfae6a7a1966249955664da9e740a196221a19d624e196229a19d565dade6a7514f4539a45449d12656552d76148255436e3f2436843d135c4d64b545431509d8560edfae20fa195561d5866984017229a8de005575f5d785766fd81ea84b575f8a081ea712568715e9bf5593c7263e74597165aa6d4b5c7263e792d5561c3f66b4514f6e281ce72a51274499c520739d3d449c1ea0779b3142fdd3e15ea12d02cc0b24534f3b5a1975d3ccd5868044c676919b8a07a9f2530bcb022c28f191facb421fa4a7f2d090bd213dbd269e81ea82946cb6249681143cf9e1c844a736784a510acb0a614906a66440fb03e842a143884e110844e29f983a399854631b8cba1b28e3a1c08e721778b0aa6a8b968e4872ea3e484f143842a03e884e1169b166678e663b48e3a39c8ab62c09a9a1b88a261a5a20e364a209213c0fa1518c2e681884d289cf02936971d213c5460f8842a3b48c2e32e8e3a2eb850e03e8a7e31984661c58a262e5a2e68e48e762138d61289ce3a28a8a2628ca9b2a6aa7e60d68e623b183c63128392a454c6739ca9aa2e591268e44c2f60e850d16acb96a11450f10a80fa143844215185aa1778ed21c0997916ac50e03e844e10a84421518e660f78ed24c18bae38e8e722c28c2e8cf8c662e585aa312a8f9319cb0a2c0a4623cc4c2f03e842a143844e3998ed238e8e722c2a6928d7872e2d08b622538f31143cc2e10a80fa3b48e3a143845a1778e6639ca5422c08b0a0d68f1a08589463ce8c65143c42a3b48e3a4c1850e30b83da03e85ee11684065758e723999ac62a98ab62c08b0a6a68ec63878f1a1b88bfa1f38d5a0ca8f322e586d93cccc66a6a8f39143c42a30b80fa3b4a35e3b78b422d88b6a0d9850e085894a3198f3a3fc845a8cb450f886964e17b850e15b4c2f1518c2e03e8f32681c5de7f34f3310a854630b8d5e3b48e3a4c18cba0f88f322e5a392449871639d8d62252884f253a532210884e16a8a2d666cb96353512711d8e661aa8e720208b022c2812e8dba8f93ccc0fa10a854630b85ee12e8ed238e8c663cc84666668ec6996a7e62899125666c0fa1518c2e10a8ed238e8c663cc871666683c611985ee12e83e288691260e48a3228aa9aaa6c8d5290d8e623128a42041599b03e854630b842a3b48e3a3198f3211985ee12e835a289a65a4494a27a6a8a26a6c4f3310a847639c8b02a6a8b0a3cc8f39353e75a3584c2f151842a5938ed238ea35e666a55a12e8926353a0ae7d9a0b282a9fd230ba62e9b4583b60ea2b635ca2b9667e25a364a25560ecd7e364a2bd4c6e6f6387503b9aa90394a5c6aa6948475367cd9e3bb8ef64c24d9f4a38eea4a849ef27b98390b9c2e6396a43529fca7e8ab8d928aa4a7f3678daa8ad44a74c692fe3bc929510ac0fa29f844229f80fa151842a2e59a0628385e21138cc225384a61cb8e65129dbe21294c53030901929fc0fa29f8c52143842a2e58cc2025894d314c0fa29f842a2e5a8e68b98c523708a1666796826b3c45a1b9599f15b858606fa21a8a94c53251809731480961788f6529fc0fa10a85466b38dc217882fe29f999e65e96816b3c5462e59a0725285e233059632f498515e2da8e15d9acd12bdcea12b42575e282551b9c3da1b9595f2af8fe9641e2a2828859674e55976b599da0759a05059c16682946538ae85fe75045076419ae1138dcea138442b65880fa1108429138e29a12bc8aa6b4442b65880fa1418dc235a845e11685e20bf84ae8aa80128aba0a689480a63068c5e31f9102379842a1a38696399a3ee97a44af178845a1178dc21388cba12b802256544e30bf8bd26148ff2138865273a9841194c6528a7865265745831609d3573ac89e2289ad9658c50665880f9735d0ee04b596315185e27f3512755991268aaa0127baa0a5559db327359d426f29cbd449dcea65891266ec9f6669881d60169565449deea82b91266f45eeb6f28c5e64599d9751dd467a85ceb8ada0164499c55658cc1a309a019649c2f21aa458f002992615e9961160c582735857673a458316385828165d3774da09e15ea12578bdf8a7d9857a72f5e0f8aea1321629d41249c9266f4450714180fa117844211685e217a8dca7838cc22f4a6b238c929d783db623999682950856e161a21a0d64bff2d08bfd716c56e624c58688698913cec6528ab8f3a716595f2449c5959ad66a65744e38a79c4e138a129778c56e5a046e738ea35e3998bd231e86e5))))) (q (q (q (ReplayFast.packedGroup 6 0xa18b7e94a536f4de9c154dacbae3ae9d3105dc92605d85d94cad3be4dc936e4ca937e47993691e9cfc61f987a6559856282a9bd220da0a50ebc3e21f483ad08fc23e10b408711b8e721aa80862c29a514f5e0aa750a13259385d5131e21a319408b3f1808a13151435d79789416dbd26cca6125a1501b8aa9ad6229a2953f4df2a36b9ed50b7c2de5fd9a9d3f1cfc636d8daa8674fc78668dae8aa4ea760d984533cda8e1349a612eddbd271599da0f29c4d0afc2be3b447c7153855e84945d780583f68a645bb6ec83f671345976f4855e712408b4de85da0938fe255d83f67d9a0160229cbd050c1423f1859515cc5ba70544c77059bd25f99c5502ec0ba23344af84c84c671542df81b9c1686787c66a742bf03e811a36e8dbe0b7857233d8cfa9a7968225482be12b83da147a06a11890ee39ca6320958b021f99112828854e84a44af0b780fa04685720af80ae33e8952261a69e33d84ba36e8dbe35a8ca214da7ba051a06a12b810e049a5b25a4aa6a0958a461e991122c084e69aa85d630447a7713a0a28039bca8a644af02b89525a0a69e03e901a9898c1213980761f9a6b616b9faa93142bf33e89525a08dba36f8ca210a825611c847a1478ff21c382be1f9a6b608a84ae0e587dd12be49a1e984ae154a12d15cc2de03e811a36f9a7e15c95da18a49276f4854e6fd457304680fa36e8ca215c8c463448e323a98b96a0147e77169c151e9e282712891289f45936b4a29a22aa29515cc0fa0468dbe11c42df03e811a36f82de15c851e76142df03e811a36e83ee36f8d6a11b84721c387165a08f3a0f8857212e8cf633ea06a55989522498c6a1648126095aa6a2069112748a6f61f782de1e98fb9164c7e61644927254968203e811a36e8dbe3288d6630484e659a807620688220958b0a459481b865856282847e72cd8bb20f18d4d164c0fa33e8d460548bee1f4859228e8b928ba459316f8ab62c2a9baa0d83c60d6457303e811a36f96824168f3913aced64a844e72c08e1639843ef205881a86a41432ed9b31046c14203e859203e81428df811a13a80fa05085863ea905a15c892612e85b9046c11a050899e03e814235a84ea32b8dd611c87e62858a1a084810e072a49213984ba0fb44e70bf84e634447e713a80fa05083e232b811a8f4847237587e633d8cfa8d58ec26239ac51f9ccae0bf82d605384e611c8dd63448a0e0599a0a9c4459774081d686644eb05080fa145997a04644e797c85863058c3e1399bae13aa06e8699d0202a859513ac4ea1f94c1f07485b92eddc160789c51046ced203e81420468593147815f31191420b5411b03e81420468cfa0578dd62858a0e11c846e11dc7160b5816700ca4f9057c5ea03e8dc61378142990859e0468cfa33c8cae0f896820b59afe0598032008a42a0578466735415f11d91261c393ce0a99ece5d89be20929eb22ed9411046cd6a03e9906375847205784ba04681ca2868212080aa6a0fbe3b681b9fae8699d023f4a195046c0fa0578cf605084ba641846e1bb84720348dd62688d6a32b83e21c38716254a69e81a988e3048a426b383c630785ba4f581d255981463dc811a280aa6a5a0859282c83ee7d9411b11c8a2297b811a2c2a6a94f5d3ce7178b7a5044c1f70593d65a045bb81b9fae6f2a19d057d90611c8dd635a80fa0508cae0bf8d123108c3e0578a1a080a5f21399bae2548256972911207de19613aa00d057c0fa0508cae3448c3e31082fe641846e1bb84720348dd62688d6a97c84e67e7a426254a5ca59a8b82717815e7059bd216e8c1e65a81f69135c5f4f382a65d882862f394116ebdc166f48c1e6cc5acf7519f29641c0fa0508cae37185169908d1231089525a089260598912641588f31e88c241857e70229b314dedfae7169d02865806e0fda562a604fc707b81d274f4f6732b8d11362cb96a3646e71b98d8a866988e6b54d8b07a81ee6a746e7705988e67645873629bad050c0fa0508c4616186e63b484628a446e705085863d98fc68ec84621b94fc78d78b62021846290b86e68cb9a525f94f6705085866b380fa7618f660808dd53d9e69e0218c460f684623d9a06a43ba42a6944f670218f65161dace03e814231183da1619caa3b48eae38ea35e9b58b422d88b6a329937a3f18d8a4c18f3e6f18ab2985a71221e8e62082872e250537b03e81421618c463b4a35e2da8e3a9b59ace7179caa11e87163dca711161dace11e870e1c585863b7a35e2d08b6a0d991ee3dc8f3a15086c9161dace7618dd6161820a4de45876b38586761847a1c58f7277845871619681778dace4ded37a5a05d873ce9681717c5863ea5adf6b78359716e196244a1996b3c0fa0509c5a14a8c462ebaa368d78b422da958e37184de6b35c5b71696816ebe1a635fa19d3f1e06e837a1a66a7a19e35f8fc5362cd8a36ba2b917fdc5e6fd85fe6cc42bf0af9a9e70581ea8664bff8d58bfe3b05b176249a9d65cc98e801888292d414305086294ded26a) (ReplayFast.packedGroup 6 0x50809e1368d6a07280860f780fa12e8cf633a8cfa057844a049aa6a375821214e81762ff82bf33e895281aa2123424177713a00e8a68176865415f02780fa0508cfa12e8d6a072821e286847e3fc851e664815e201824f8979c4298fa111057cd6a072862a0878a1a3fc99921768fe23f6910a3cd8fee17f8506057818e30888a699da942752418f8a8a63e84a415f194a131050c09e02180fa36e8142115821d028c0663f885d27409a9e0289955019d5768e995861758062803806620e414303e809e36e8086063814211f812609382fe1c0815d093cbae03e8dba0218c6e1368d6a0f784ba33d8cfa73d9ac6a9a8a42072862a088936e9538d620d38132a76824e1768806749a252710a25620da24d093cfe23f795763d1816216e414303e80860278dba0504207750855684c418f03e809e36e808631b8ca21368d6a07283de8de8e6674d8bd244e81424d88e16582825611f88eea9a8d1225484ba444936e713a00e8a6a24e201817701ba58d057e54a050c44a087409f0218ed20278142115821a3b786be47b41430278ed203e9d368a4411b74d9bc5027ced22eb81ca02180fa3288c6e04684461158e3a1c5870e2898d5a3ea843e44e801e00d809e03380ca92a8fba343a7a6340a49291484ba1c18c3e7649956050a5ba1fe96f5050cdae16ca29a93c96b5046cc6e3289d3689b8d5a02bc9fe23b8bd2264408b2ab8ad2987408702282be04680ae35280fa36f8206021862a73480fa04680ae36f808618a8ca212a811a03e80ae36f808618a8dba05083e2081808a0af9d9a3508d6a32884ba33d8cfa73d818e8d586ca21384e615c956601d8bb605d8819021c2be0f680ae03e811a36e9d9a311815e0228ca28d5820636f8462021420f26c89de5ff415f03e811a02b8dbe36e8142057420702b80fa0468dbe11c80fa04680ae36f8dba1b9808a0af9d9a35283da3118e4e081a65a566964e1b2420704680ae03e8dba36f86e6057c08a08186ca0578f39081c51e3ce86c905dc8366f4408b04680ae03e8dbe022859602281ca03e8206049810e07f84629e8811a03e80ae3118dbe33ea63214784ba14e82be0f699f636e9d9a328a35635aa42239984e62ad9a9a1b8820e4df817623287e65c4417724981762449f21083c0fa04680ae36f853a36e820e58fa8a6592420f829a252881853a1a59621081c0fa04682be02b808a3288dba3508dbe0f69d9a03e8c46393822a0e5847a6b1a356966408b07280ae03e811a36e8dbe328821e049820618a84aa03e811a02b8dbe18a83e20af8dba7668d4235a8ca212e8cf633e9cf68d5aa6a022936e09380ae35a80fa0468dbe36e818e0af8d4a34684e6083884e1e9889e610420f5968ef2597420704680ae03e8dbe36e821e118811a0af80ae35083da03e8dba7668c466b18ca28d58c1236fa42239984e62ad9a9a1b89d22a1d418f8669d3e8aaa1f282940af0af8e3a12980fa0468ca20b7818e9908faa083820617b862214a84c611980ae8cb9d361aa92964568d0200b8d89081c0fa9908ca217782060bf8d063119b89083cca2083897e3b88d5a28b893231aa32e2c28466236418f0b782be38e80fa046818e0f38622449845e1198e660e684ba1458faa42faa0278b890e36a9bca41643cf32885de3438d062f5a61e13b8aae20b418f0b782be03e811a32883ce661893217b8faa12e851614a905a78b93d6309a6363ec90c611d8d5a0638a2d11dc11a0af82de03e83ce66189361298faa17b8516160858e24a8bae3ae8b6e1888cfe38e8d5225ea33a0418476139914e11986aaa0d8359188d3ee69e869e6e944770e283c62c4a5061f343cf32885de4de42df0af8e3a04682de0f38fc611d93ee1b980861188597996862911dc2de046847618a847269f81fe12e872511dc3ce3f180fa04682be3ea8ca231191e23418d02100847635695d61c38462289822a0ee85c21ed87ce86487c6827447738e84a6354810623b913a139a0fd0f3c2de0af80fa0468ca225f804e3568bd67978d0624d893257583ce28ba65a57686290f3ce3a1298bae082820211c84022ce835a60683650b7c2be38e80fa0468ca20b783ce3418bd6311a61e18a8aae33090fd0f3c4ba0b780fa3ea8f3a1478fc621385725598bb67d99bd277f806e0f342df0af80fa0468ca20b785963418de2311862274d905e11d8629165c2de03e82be661893224d890638e811a32884ba33f8faa3ce884e1478fd23f98a2e3568b0a65785be4da8a4a60e859636b93ee30795653f9c4a635481053f4ca423a2936a3b142df03e811a328937a04682de0848fd23ea999a3ce4fd30b7821212e80fa0468ca23408c461c94bb736b8562559484f867a0aa1589d411c9cfd26b342df12e81ca03e811a328847218891e23408f3a24189322ed816e3ce8f428f98fe61c9a6820b7472782aa1321c99d41131c84e1319141593dea27b5854e7b055db8cb8b0a118a9ad4dfdac286650bf42fa0a54decd0e34189fea055373)) (q (ReplayFast.packedGroup 5 0x2f482de03e8dc64b5968217882fe09aa3d211091260f38cae6289e0e0fcc8aa6ff43cf01993ce17880fa021844e74d84420f79afe90a82a60bf80667b386fe12a9fed0b7c086081844e2f4826a0198ed28cba35e3b78b8e28b9126188426b03e8ca20218c6e0818dbe35584ee11380660f79d362f48e3a89b8e721aa88ee1888106264914e3a289360f1832a8d84207081a3d2150806602183de03e82de8d78b623298e8a18886ca37598f665e84b633d8cfa09a9cf600c80225688c768e3929e28886564178a6a9f942df01985429ad4207150806602180fa32886221b28d6a0f382060bf87029528c4638c8d1224182dd081c54201986220f38e3a03e8dba0fb808631b8ca20f78cf673d8e4e139820618a847e1c7870e6ab912e39780ce237957d081c0fa019862233e83ee1b280860f784461479d7607d82069c083f24fc93da3bc93b10f3c0fa36e83ee0218c6e328806610a82560d393666a7a4d6867434f09580860f780fa33ea06a73d895213991122c385910b7d59608180169c04207081a19d0accede3b4426b33d8cea0f784368fa41f774d9afe43b415f09695b503bd11209540af4cc9409028c21e5fa406701985de0bf85ea0218452113844207280fa02b8faa028815e03b8a12658415f32b9d3634140ef24198a27fba4ea73a8d7e005815e24c892e6ff899622a984a39980ee256872e724415f74e858a84a40af01985ea021844e03e8ca231b8d5a02b80a1050ccf267640a301985de17a8d0e03e409f4439111019c0660bf809e05080860578dd62868a1611180fa9528cae0288c4234440a303e808611182fe9528cae0288d1230f997a25482569729111028c1f6713406702780fa33d81420578dd62868a1601988620088086111862a03e8cea12d4067021815e115821a03e809e33d814213683de019a35e0ee8435019c09e35a8142021815e111845612e824e03e84da0f7a06a1c387160868dd62868a16072895209580665d883ba4448822139a6f60289cf609a878631d843a0ac87de66b8fb9093e2a2803a29a63c9ad1019c0fa09580860f7a06a11184ba1158d6a05d8d0a20884e60199cf69b38c762ec83923ee406705d80660288fe216685da6c59e25087d37627389aa5f2415f05782fe050809e02180fa087844a9528dd632b8a1674d8d11087c0fa027814205782fe35a81ca087a4fe286847e3fc8c463d9999263d84ae063824e20184f63088c8a31f88a63169ae1063c18e713415f) (ReplayFast.packedGroup 4 0xaf4177072847e02180660308e6603ea63a8fe822aa938b0230b9a9a927839605d913668481c505dc10e35a806602180fa98e847e8feaa4e30b81762c0996231b8ca23999d360308d123878c060d38d4a071813207d88068959c42894a5e289341f7328a63a34486e612e81761768fe23f7910a3d181f666781627149c561388c8907ddada6769ad69789ad105dda9e8678206865410f021806603e826a112810e3b482de8d7a55a18a410f03e808609a845674d8e6611280660f781ca07d8202049810e07f8cae43a8fc614e84ba4a697d66bf9f2a39c8b02573981205d882a209889e3cca19909ac08601980c209a870e10f8bea2f5844603e8d068df853509ac47e021806609a80c239990da3b486225758e3a10f8e722c09a9a9278f72681426b11f8ed238e8e7230b95d638e80fa74da6d602183de09a85864c1811909acca267242071f9801507dc44a18a418f063a195019c08608184520818086112862a03e8086019820609aa3d202d845643683de32b81f6117426b03e8086081844a1158ca20198269117c16612d42df115844a328826b4c7a3f2a94816612d8629081c26a021820611380fa74da2920b743cf4f693b23bc93e10b7c086081844e))) (q (q (ReplayFast.packedGroup 3 0x5d84461c3a3fa37580c210f8bf22fa8bd635a83de2858a1a0828d1218a84ba2678952027910e2c3409f095809e0934177021806603080fa11f826a0af8c2e05d818e08181f50afea4e6194207063817611f808601980c24368f72681853a6d893cd07dcfa6021806603090da3b796820959a76624a0f24f380de65a418f05d847e019808603ea63a8fe86e6658aa4e0f38c2e138901905dc0fa0218066043847e09a9d3635a80c20f781ca05d8dd68ec8a16286820a98c853a06381f60818d122c08beaa93843d09ac51e43a420774d81f63448bea0468d0a25441f774da292) (ReplayFast.packedGroup 2 0x3e8086019809e112a37e18a409f043808605d84461c3809e030418f03b8951030c086019a3fa37580c210f8c7231d8bf22f58d6a0f780fa18a899e31484fa43aa64e27e8a0212e89520638b0e24e8fba0e3a5b5063c25618a8146093911228e8b0240ea766026409f03e8086019810e)) (ReplayFast.packedGroup 0 0x30c086110809f))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,10492577332614661),(2,55399466),(3,10492577332614666),(4,14315832778760),(5,7710694214153),(6,141381939357200257403511378953),(18,8988606925980830),(19,105667),(23,3840053633884173),(24,20080191621641),(25,49355836),(29,16315023723145),(33,49368124),(34,62245575),(37,32398205605),(39,49373244),(40,7262026292306496),(43,4330717661055984144),(44,8670640303837831),(46,7614145051562631),(48,49367612),(53,1043558275920834343441),(56,33074268809),(57,31859231276),(58,7336301135749762094),(59,17483253717573),(60,1126785397235119832602),(62,61962300),(64,7507624616862340),(65,2356327814541448683170),(68,7332185673638533),(70,4602061817912062114),(72,34273574542),(77,3842321367702025),(80,3392699551301261832),(84,27702433451),(87,3418736003410457),(89,13764334261897),(90,1164148172610763511306),(91,18427031855117),(95,14177456390159),(96,3876957338484241),(99,17483254829125),(101,14311925769224),(103,4348802641728185489),(104,3501489495608205956),(105,2310120247737570400922),(107,16383070518923),(108,17209721459866),(109,8811376984816277),(111,27690344591),(112,32936921749),(131,14167104061457),(135,14183077026368),(137,16590036112008),(141,14590177782404),(142,14592597373077),(143,47802007),(144,64317083),(145,12252776573075),(149,66687048),(153,6836921314907270),(163,1163827537165161588667027),(165,7612490269921415),(169,17475185946640),(171,16929735402631),(172,63036606),(174,6836922120737924),(176,19248976242696),(181,31854777994),(182,1356446416869584292819982),(184,4439367421650092697),(185,2263624662077564859017),(191,88108),(192,605503826327652803201282696),(193,1995748864086720455825),(194,42021524),(196,11581713253936136),(197,1587452352362197524),(199,11768014990773262),(214,49365140),(219,28637741189),(221,19657937923086),(222,1750392832935080982),(223,19662099985422),(224,19662099983374),(225,10066995192540174),(230,16868412056236),(232,11016497343630),(233,17552641704095),(234,25543392910),(235,2346237706000219839620),(236,13078081645710),(242,3699591022661129),(244,10492576661261834),(251,54625934),(252,1921854083212937288201),(253,39209687077),(254,16241463478316),(255,2310066204542041168043),(258,3948149370017293),(259,16524545476653),(260,1034911716619192127013),(262,141381929598674942388611847172),(263,25412061740),(264,31859234348),(265,10351221368704518),(266,8953285927080584),(267,47802002),(269,2356489872998527747230),(271,30917873286),(282,108211),(289,261990553533758829917880745222191),(292,14593398482057),(293,219929),(294,14596634151561),(295,10492234943190538),(297,123043),(300,529606906683235115471876),(301,61429386),(304,16243075667108),(306,31724757162),(307,28368513673),(309,3838056739380745),(310,32397664910),(311,62496963),(313,64612053),(314,21910831680),(316,17555867385489),(323,26677798259204),(326,64056985),(328,16517127504438),(331,31859237420),(332,4331810448400815276),(337,31724754084),(338,31724757156),(346,6696732094128687),(347,16937802911398),(362,31729752721),(367,32138703060),(368,32253730846),(370,28630131333),(371,61695643),(384,2272956331816524533398),(386,62971962),(387,8670639898856598),(388,63530635),(389,47802005),(390,63532211),(391,32931145362),(392,62988304),(393,12942929122468),(394,25279157412),(405,15696548432516),(409,4401294476116772885),(420,10874337394223),(422,32253706782),(425,10911423485731878),(426,64581785),(427,2038411621419466262),(429,34291150495),(430,32931931799),(435,2051487105161052909223),(436,28507678796),(437,13081444705446),(438,8811239547181722),(439,8460701360284303),(450,14868010840721),(454,3947878653644303),(456,20080728492548),(458,11052161512006698),(459,32935873173),(466,8529821067821),(473,8142874722520726),(474,33081371320),(483,17479216169535),(495,4582881094558301713),(504,58556086),(506,33750622413),(507,9432784883685892),(508,1921889121069324066347),(511,10874471606302),(524,8597655107217461),(525,7226434788877),(527,5782654703653),(529,34116763706),(530,55939717),(532,14872049166469),(534,15696548434117),(535,14595962014340),(537,15696547383940),(538,64317077),(545,3947874484231689),(547,15833181032070),(549,5047131594090096648),(555,7586881547922321928),(556,11547631627283976),(559,48055961),(561,63019084),(564,6362888918982235204),(565,27970078856),(568,63530642),(572,8494579929413805),(574,2282522399502236216994),(575,7297136859622022),(576,16108059989642),(581,4258729338926561325),(584,2282486371669034747034),(590,15695473642133),(591,31730014915),(593,31730014916),(596,66689100),(599,11759150178276422),(600,1667725404525515783565359),(601,11759150178276366),(602,11759150178274318),(603,11759150042745870),(608,4511425703008870543),(609,32131618447),(610,63530645),(611,16383207118022),(612,14321487285390),(614,17475173384728),(615,34287998607),(619,11759356201950737),(623,4902700982944932366),(635,7191375158485521),(641,27835835019),(649,63007798),(655,32392946220),(660,11970670340647492),(661,11969020535539732),(662,11970670340647444),(663,16590439289480),(665,221977),(667,32805067460),(668,1750181246073060890),(669,27556656276),(670,4403867079425468548),(671,33750620868),(674,16243075663917),(675,66684513),(676,2254584679219609105),(679,14178668060298),(680,7732335187937758230),(684,4602061197691931810),(686,2199420569735734548533),(703,28642218644),(707,16315023724741),(710,16588959982124),(713,5659164228560118810),(715,32408428655),(716,7732475925962986522),(721,29706755211),(739,8989291306385038),(750,24202299093072),(751,747279640837596029672982),(753,13706939178440231),(754,4602095270048606286),(755,1750639122732821512),(756,102072),(779,56986277),(780,22280833894933),(793,7331290166622225),(800,3429009824908079669),(801,21917661238),(802,48347796040),(803,213845),(804,33081633464),(805,360851261554021277342380566),(810,16314218419850),(813,16451657373322),(815,34157226667),(819,17482421410880),(820,586654599859172118112772),(821,600638190227451559449),(822,4849821353400899628),(823,66968779),(824,17276284510351),(825,1163670469095689225311364),(835,32274487468),(837,219935),(839,1948551218563944980),(840,17548070436506),(841,7050295149339145),(844,1159188325357606077547674),(847,1533938095216669192),(851,16453532210848),(855,63037151),(856,62740106),(862,4295744674372833360),(871,83569),(884,8495816476287149),(889,199463),(895,17212950832818),(900,211791),(913,17557084794014),(914,12116140036113),(915,8988606929140898),(917,7226149641728657),(921,125112),(922,64604885),(923,16806871098),(925,104107),(937,14183645110865),(940,13449173917031486),(944,34291182830),(945,34291182782),(946,17555460275854),(947,34290130110),(948,130288),(951,66968766),(958,7009925527627107332),(959,12519846472243),(960,32259998262),(961,18427031603725),(962,7154040715702963204),(963,2253715536025596480021),(964,7085755747341444),(965,8458284880412736),(966,28506688165),(967,7516303143849202714),(968,21917646902),(969,219983),(970,8283612747749018),(971,33211656376),(975,2356255545080960076962),(977,201485),(979,3970006381315034244),(980,62964270),(981,24603865748),(982,9612010123181582),(983,64343736),(984,221969),(986,201493),(987,8317831812784205),(988,13147069030543),(991,215833),(992,14868144796308),(993,3736558744915471),(994,1750639123547045401),(998,10102389892739120),(1000,201509),(1002,122926),(1005,4403895196725782),(1006,16934843550870),(1007,17548210693279),(1008,8810758510844570),(1010,2898338761752727808538),(1011,3609365743040274564),(1018,33077440723),(1019,199467),(1020,27432946341),(1022,213813),(1023,215861),(1025,99886),(1026,211767),(1028,215863),(1031,19662509981206),(1032,32933507763),(1033,211771),(1034,213819),(1037,213885),(1038,305071034699754558386605986948),(1039,153381),(1040,208751),(1044,64087768),(1045,222017),(1047,66971849),(1048,8141979756105360),(1049,11757088458445326),(1050,14871378629256),(1051,13082109488277),(1052,8597867883039),(1053,215881),(1054,32237716026),(1055,2198483468341934059022),(1056,213837),(1057,217933),(1058,219989),(1061,217935),(1062,48318088),(1064,2092665373828857369),(1065,211839),(1067,17555867407561),(1069,7444104811786046486),(1070,174927),(1072,47791167),(1073,208745),(1074,8670227179323015),(1079,220001),(1080,24202299085329),(1083,64590520),(1084,2273262788112291802255),(1085,10878027027984916),(1086,1750639123141246489),(1091,7507628108890246),(1093,1792762621681473227908),(1094,896201130673089572912),(1095,11016496292491),(1096,41755271),(1098,2217922837779799710874),(1099,32125832838),(1100,1016519721563463126084),(1101,27971127435),(1102,54366865),(1103,32126619270),(1105,2021521471535063050),(1106,60140237),(1108,15147331818117),(1109,23381421615641),(1110,7047339814490758),(1112,19661164658202),(1113,14871378629316),(1117,5588619562386745881),(1118,23932512403),(1121,13419658134032),(1138,28642216084),(1140,13420732400152),(1141,4331069512449335432),(1142,11758256690334734),(1143,9857678894707208),(1145,4403895599917593),(1146,1984368424414622225),(1148,1985002572049323081),(1149,10068167992557082),(1151,17481641804360),(1153,14175572082191),(1154,8530729332963374),(1155,27029768328),(1156,3429221882072428085),(1158,7572182309449),(1159,31721608356),(1163,6486178019953173),(1164,8950600603832385),(1170,51165773),(1171,6697559158193202),(1173,20574709905),(1178,8385585190298159),(1184,8385307062066700),(1186,17479216475281),(1193,50164382),(1199,2179928567371789265456),(1200,4257672157977434165),(1207,32408441489),(1212,7047339126856216),(1213,16246438725771),(1217,63014512),(1220,66668128),(1222,16868812359828),(1223,16448698802340),(1226,7471614266465296),(1228,2217327442460668109328),(1230,3753481068557148213),(1232,16519547359297),(1233,3680011623722160656),(1237,38401764895),(1238,3908494740427785),(1239,64345812),(1240,2264094128735836004514),(1242,8988468420640427),(1244,2255217721830289937),(1248,9912675500560),(1249,14312722932233),(1252,8812959148119219),(1263,28491950096),(1267,34129084432),(1268,8458294955917905),(1271,1804294742163609613),(1277,14175569224269),(1278,6677217972756),(1279,63533747),(1280,16936052304056),(1281,23034067988560),(1284,17474099642896),(1290,14538717854997062),(1291,1750498178957590033),(1292,8707408576999577),(1295,8454714006200856),(1298,2199942180328199199),(1300,3320924260654934576),(1330,5232362018853),(1331,3418322745441809),(1332,11971292036370964),(1333,1755508914752541974052),(1337,7258857687505935),(1342,1533409159787852825),(1346,15192064058),(1371,1127379202644706617887),(1372,2092913038017704470),(1373,203557),(1374,2199871741654482457),(1376,63267372),(1378,7984500744212),(1379,2217886738614036551834),(1380,4458051561527805090),(1383,7050432593597062),(1384,34288004767),(1385,2995146326294041),(1386,1043666891112028323350),(1387,1750498179494460945),(1388,9856644067895313),(1389,6677218756628),(1390,1551520861901215186039304),(1391,4439367835580961415),(1392,13081444705433),(1393,6351137682297994766),(1394,16998448837256),(1395,16864778488452),(1396,33618519730),(1397,118456),(1399,9857474078457369),(1400,41759374),(1401,64072340),(1402,27824827537),(1403,14112767423633),(1404,1533938095216669201),(1405,32408445073),(1406,1587346799245663240),(1407,8848146066405549),(1408,9857678894707220),(1409,600638190020214928398),(1413,25543126161),(1415,32267878996),(1419,12901973559),(1432,16933229772423),(1433,3718014185317646925),(1434,66693204),(1436,8458829121741329),(1440,130094),(1444,32130567823),(1457,34124120628),(1470,78388),(1475,16519539228689),(1480,32260022326),(1489,2952652173258278592017),(1492,3085207542072463889422),(1496,34139046454),(1512,32237715514),(1515,34146927188),(1519,10460552266264),(1527,47802023),(1538,5357936956420112),(1545,3970782161138690185),(1547,16513100972056),(1551,8458294943588881),(1552,27432884296),(1556,27970079880),(1563,21917630518),(1567,34132754974),(1568,11759356200902175),(1573,16930540973746),(1575,23380213668425),(1579,16520355824206),(1589,15898943250596),(1591,125127),(1592,19662509981209),(1593,34273574545),(1599,3716533751274545679),(1603,30659676804),(1605,3947878920768009),(1609,33057745545),(1612,16589353198222),(1614,3320853201739079211),(1617,1755761610436258590773),(1619,7046782928591424),(1624,27970072712),(1626,34131181592),(1627,34116764212),(1628,1206402730291992617123490),(1629,16588954753681),(1632,4331843912636899470),(1633,8988539421563024),(1634,17555741061324),(1635,4349823117623302152),(1637,16513100972568),(1644,19662107328025),(1656,19662509993503),(1658,32677945038),(1661,8988677405264034),(1668,27836909713),(1671,4401293662086260232),(1676,16797136956052),(1684,7047339143139972),(1689,14311925762056),(1692,3428939870916075016),(1693,4294123993434185224),(1696,32805067412),(1700,211743),(1701,123007),(1702,32939009701),(1706,12391577135651401),(1707,2356363878522562372770),(1710,65889938),(1713,8989294401258658),(1719,15143557736592),(1723,1749582148462719508),(1725,32538453664),(1726,3419216906848264),(1727,17005177570466),(1728,181017),(1729,24202298038801),(1730,64612553),(1742,3753197108367465481),(1744,25274689681),(1747,26349742085),(1754,760669921259686640935789103),(1758,12117487992877),(1759,3753903143583244332),(1762,6626366317426733),(1764,8598477320792588),(1765,32237453882),(1777,8988401048061090),(1778,3947871134829069),(1786,5569589186673688),(1793,12527371059769),(1802,13420731859480),(1804,4602167298820759696),(1816,13764315349528),(1840,4602343564680724110),(1848,15761504034989),(1850,6626366302746669),(1853,4367980190405057186),(1855,4367838968524921506),(1859,32946903764),(1864,14317315236494),(1868,8812546831262891),(1869,62245560),(1875,99953),(1876,32812405393),(1885,28507736741),(1893,34288797329),(1894,34288804035),(1898,4257884226819512373),(1899,34154317454),(1917,32530854579),(1919,20080192932365),(1920,4439155489703537726),(1924,8596278272615957),(1925,17555867406990),(1927,3753481068554002485),(1932,50162843),(1933,1173050752139017754),(1940,2180469280802050449461),(1942,4403828862649164308),(1950,4402210521131023413),(1956,896327197103316811290),(1962,955710540241453155426958),(1966,16512026968625),(1970,17475181249048),(1975,50161319),(1979,8597929985130549),(1982,33616920222),(1984,20434420248),(1995,27420301336),(1997,14031812330036),(2001,11909982395528),(2002,4331774300477556880),(2004,21245010063),(2021,7472847441398336),(2023,125111),(2026,32400839364),(2032,24608065672),(2040,34157226730),(2042,125079),(2044,59961),(2046,32399263377),(2047,10491890137583117),(2067,109239),(2074,8707133160381090),(2082,17487961642190),(2125,2226567281819565497482),(2128,51183169),(2134,32408705580),(2142,15191802420),(2144,1755761533252741914129),(2171,32267872321),(2175,50150553),(2180,64596664),(2181,34291180239),(2182,25682068111),(2188,34132754462),(2192,2217886527369828997274),(2194,22962928652814),(2212,34288027832),(2217,27563999391),(2224,9908640838672),(2239,20079520532996),(2240,64346835),(2241,16383072373902),(2242,9856648229432337),(2243,32805857940),(2244,33078227156),(2245,1921890387707124543029),(2246,25543392918),(2247,11759150178275854),(2248,24202298039885),(2249,5588619768545176086),(2250,14181755332240),(2251,66949816),(2252,5354630364278801),(2253,16383207117454),(2255,16524806543015),(2256,13904193068171),(2257,181077),(2258,13353362459780),(2259,5766898775895334417),(2260,8425243860378778),(2261,8989020060222626),(2262,29577265311),(2263,66974958),(2264,17209454072986),(2265,16524812852395),(2266,21516594318),(2268,16863704746628),(2269,8947704990302750),(2272,17209454042763),(2273,8811378329081483),(2274,345333391439504313953297),(2277,64612565),(2278,4403021346264126598),(2279,8494579525966481),(2280,16452047937679),(2282,14661992661145),(2283,2093088959872381460),(2284,32408962705),(2286,9432437393461764),(2287,66974910),(2288,8458914655447184),(2289,64317074),(2290,6836922121267857),(2291,9436912354597380),(2292,62490254),(2293,11440149518095364),(2295,34289594552),(2296,46473772),(2297,207629),(2300,93849),(2301,28938422462472),(2304,7085412153373329),(2305,14500436403843120),(2306,19662099985433),(2307,5557059042780931108),(2308,8142461599575702),(2309,1755652250386472659470),(2310,195413),(2311,600638190020080710673),(2312,66957496),(2313,125081),(2314,126105),(2315,130713),(2316,22967089928777),(2318,16593123120273),(2319,9856098070964232),(2320,40183943),(2321,16247379041997),(2322,1750639122740687368),(2323,14592981893145),(2324,28494080647),(2325,5984586550283639364),(2326,31998188233),(2327,16247378249867),(2328,16864779538629),(2329,34142502545),(2330,16247378252869),(2331,4439684908055106198),(2332,7444350964144305695),(2333,8988604097698891),(2334,3754221039612924550),(2335,49888921),(2336,24202299088921),(2337,595927079599154979709465750),(2338,60115500),(2339,6269972180642316),(2341,4602202692574348450),(2343,14937676148402),(2344,13694355192698378),(2345,16436994808393),(2347,19661701529105),(2348,19661701529102),(2350,19661164658193),(2351,17557219559636),(2352,55447416351),(2354,17555867409094),(2355,47270111824),(2356,6020684891277254161),(2358,16517127503926),(2360,5047133655950176790),(2361,8601357543961),(2363,16590439289540),(2365,3500820990655270020),(2368,34157225131),(2370,548644650502140644844564),(2371,26883437141),(2372,9857680237408788),(2373,23376050819604),(2374,14592593963652),(2375,3212555706864001583),(2376,23380216818196),(2377,11970669398223385),(2378,1750638641696484369),(2379,15696548432533),(2380,28494080651),(2381,3429009538082957855),(2382,21239725623),(2383,3842318691487238),(2385,6414433838246534),(2386,12942928594989),(2388,3826243860237945368),(2389,32399263889),(2390,65885839),(2391,12942929381519),(2392,150285),(2393,15143559833747),(2394,47802011),(2395,4511848055745124499),(2396,1755652461492973095444),(2397,11759150178277902),(2398,11759152459979278),(2399,8460701361315983),(2400,32125834919),(2401,7473132524833344),(2402,6414017737549336),(2404,25543392915),(2405,28671613377097),(2406,17557085581982),(2407,19735533101081),(2408,27029221000),(2411,17555867407024),(2412,6836920374334601),(2413,28630400660),(2414,8458838260875319),(2415,34275421363),(2416,27405892148),(2417,17555867394193),(2419,16524812864206),(2420,15147331832453),(2421,16593123631247),(2422,8988400770710690),(2423,10105486972067342),(2425,2021310365301480973),(2429,3523665805986317),(2430,55937177),(2431,3970394376047501961),(2432,8319617449678500),(2433,3842111725903373),(2434,28630398100),(2435,28628824721),(2437,27563996308),(2438,458919543002286356446746),(2439,33079806680),(2440,27827715723),(2442,3699591022135817),(2445,20079520533005),(2446,16455819415183),(2447,3948284123815949),(2448,31856088719),(2452,24266304924686),(2453,3418735867608593),(2454,62740111),(2457,14589372738180),(2458,63028861),(2460,16866927020693),(2462,1792762621682010100868),(2463,114239),(2465,8947705116130871),(2467,10312046829900804),(2470,17475986292766),(2472,3500504195612087428),(2473,8941237028019743),(2474,1163698193149439382459524),(2475,24460951071),(2477,66658320),(2478,4149727123420287110),(2482,17471549767738),(2483,17480431259294),(2484,20149866646628),(2485,8988952148429004),(2486,4583130353959238725),(2487,7473131847715392),(2488,3212344186721561108),(2490,29847547545),(2491,29583837332),(2492,29046966420),(2493,55937172),(2497,8319617449679524),(2500,27563999386),(2504,2310156276534588028047),(2505,11759150178276425),(2506,11759152459977801),(2507,15143559574164),(2508,1071661547869930533913),(2510,4258093259770067988),(2513,27827707019),(2514,65880212),(2515,548607702689322720577556),(2516,14664681468548),(2518,29577265291),(2521,7507624615810182),(2522,4403895196725768),(2525,19662099984910),(2526,16315023723157),(2527,8458418553920064),(2528,2471391812835619350),(2530,19661701529113),(2533,14936870577318),(2534,1750392831999753745),(2536,31854774916),(2537,32677944012),(2540,4602132324233353360),(2542,25279158947),(2544,17555458446986),(2545,2106899606564699736713),(2546,66713317),(2548,8989227832695505),(2549,10877042234505),(2551,8495194101336202),(2552,6605676246559),(2553,65894548),(2554,8423313525252744),(2555,12005440782898246),(2557,12942525941905),(2558,8811378329097355),(2560,8495676748289169),(2562,34124133952),(2564,7473132532173370),(2566,5355798461165585),(2568,4169151857939541654),(2569,16593122058385),(2571,8494579929420989),(2572,8534117087797),(2573,7472851218407561),(2574,28642218649),(2576,14320675143825),(2578,8493544830476942),(2579,4902735617424890888),(2580,16512034308657),(2581,7254657331396666),(2582,14665219675337),(2583,161561),(2584,161589),(2585,29581211808),(2586,16589353202321),(2587,32274501292),(2588,8945497771111967),(2589,17557085580446),(2592,7255758857345600),(2593,5911824375046506504),(2594,8493546444507281),(2595,3083782433929296648777),(2596,12427655529667142),(2597,3970782161138690180),(2600,16315023723140),(2602,8458432382542400),(2604,7191370993541696),(2606,1043991538481925733910),(2607,2093088959878151705),(2608,1071661547870741610009),(2609,8988604112669841),(2610,17555867409097),(2611,28325467693081),(2613,4903334301642531342),(2616,31729223835),(2617,16593127055053),(2618,64342227),(2619,8636419751910090),(2620,8458012549489216),(2621,7257889295340096),(2622,4331774299940685968),(2624,3718012876016095296),(2626,14110350187659),(2627,8494579525974673),(2630,65886379),(2631,12425591528131598),(2633,34116763700),(2634,32237715508),(2635,66971864),(2636,16507732263476),(2637,32237716020),(2639,60666040),(2641,32946890917),(2642,12523602733593),(2643,17476657136193),(2644,4088064381053465),(2645,2093088959743933977),(2647,8494579525980845),(2651,32943220915),(2652,16593391553200),(2653,16386294125710),(2655,4402420664750877220),(2657,8636831934548116),(2658,4403896404685334),(2659,32400841389),(2660,19661703626254),(2661,64318643),(2663,15830223511716),(2664,61429391),(2665,27687461007),(2666,16521854556304),(2667,15903242946696),(2669,25684174482),(2670,25543126158),(2671,21380014734),(2673,24202295128593),(2674,2356309588417957430434),(2676,16933231366806),(2680,10669538705438),(2682,8536398520849),(2683,11016497345166),(2684,34273575071),(2686,24202297252425),(2692,6885977045511994415),(2693,39355208264),(2694,3876132708717076),(2695,21902950964),(2697,27556658836),(2698,28479633972),(2699,34116502068),(2700,40157236),(2701,66968787),(2703,14661984791688),(2705,16929712541748),(2707,110775),(2708,103095),(2710,96813),(2716,34124120116),(2717,32258727981),(2719,66617396),(2724,5766898775761119792)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32975,get4 s32975 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32975 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93396ce5b596de43388226be8e12034a88d00bcc76137804e0fb803e00b9006136817a765a466265929246e927a1f0924a273a59e9dd44df00f802e76592b1013c03e00b9d964ac803e4a483ee00f804e00b9006765a4662828baa2048996474a6ea97e87de48e927a9b789ce8b187b646e43ef00b9d967fe91fe4ad403f00b9d967fe803e48c92b500fc04e00b9006765a4667fe8baa204803e0fb91b2473a6ea26583c297e87921f7a6da7ce43ef00f90061e58ee62e8804e00ba3b23469d969198a0a2ea881246991c29baa5fa26583ee4908c421f792ee4b1828a3ac8a362088aea45fa2c62a8889a0479ae900fe14200f43ef39f930d00fc02e40184da05e9d96919931647389961e4a7764b49a9249289cea33402f013802e205803e2fa8c763308ce604b899e2a392b64a480de2f8a4ca27e83ee24f9316137900636f8bf12f8ca8e330899e4a48c7633992b62be80de2fa802e00f812e0138baa2048c0630388162f892c63358bfe4c58e3a67da3d23b7925e05e8f7269388224bb92263ee86fe0e795fa4704cd7267930d2ffc99e3b692912fcc5ae1e59a3a3dc9aa12a3d18e267ca8e2ff8b7e2fa803e31d8ce63308c063038bf22f89d9a67d89a28f48ede05e899e1dc8f72461a48243390e66a48f629dd8ef246e9272a7ca8d6401843e49a4bff4658c763358cf23308af63398bea3018c0e2f893264aa8d264b38bfe67d9b068f490e605e8f62a13900533cc04e205a4ca4c94ce701388127ea4cd73b992a9330cbea46b8bea70a919d32bc89e6bc4ca7096a43d31ddd4e4c14c731d08065319c8020194c537e99fca1939d8d310d24238a93150fbc04e76b89fa0fb4c1f838a07215e9d052ffd30e27792cd2facb12204a5fa2f887160a54bb75dc976620897691e6cbb653696361e696292edcbb61e4a6a52edd51a1e5950d2cece129ca41a30ee81a12ccc24a57941030f0836e0404b2f2e48d328c34b270a1a4e1068c5ca0684b0717d86f6402902638491761a9872a2a5857e25b8b2a2c9460f2128f121834ad3448910d0c1c59e0c18a012a2d6724ef4a475dda7e254b4a1309ca72d281dcf2737935a75743370cda1ca8768d7687743370cd8d96360a1e50cdc3368734a0335e8d8e369a2f50c1cd8636ca2f1028c30602849032faa41224047e71f99d71196c25a0c89aee196a73127fcb3ea1949f752f97ba5d698be47996f127bd6d245586d1275d4a60649439265c812684804d260c1d267c471f1c793d24f69346502471f60f871e61789d6621497b2e5a8e5256c14a06c492f3998e021fe46971a5a99d249cf2a12d42973cb8e7103fc0fe0a547b32c287b1248ce3e43b44bf2de8b761b444072f6840612f490f185a56610b48df3a18e2a55b48cb496925e393458b838a1b61629d05218d7b659f879e5d5484f2bb8a5920ee00a191a20120bde6e18c9e7120ad4069ca4827346a579206d6dea3296cd1fee9fa8d1989d1f9c662758469390a869290947e32cbaa19179c5e6a0943bf28782290c1e8f6a40428f0ef828e0c1409f27c809d1f1c9c6600433735ba1d10a3c2922ec833645e83a218681aa2fb8df60a347b338fa46d1ebca3a3f0419f28287ae2b5829e06747af06a911e84d47a738a87baa84478f26a98051e0ced65ca44eb13a92ad1dac9aa62c44bf33da7050bacb060ba441312f84111b2cabe1b247279f1849911dc9a611d471f07289ed016c05a8ee44e738d84e51c1c712570470338d8769121c79e12146031f886011b9cb7a7a4428f291828d1b2caa63fa469f2b289211a5ce3e50046931c59431194cac626045ff179997505ac55a05a45ef95282d62a245db27da445175c9ce4ec45bb26d97e1166cd2e47a45971469725164c2820de41131798111163c9c65f842bf1e082bd044ca1a04441430eea9be05083a9161d61e60345831e8944915ccb961b69129150c9e65f6453b5cb9742892973514dca362e18f1d147c18672245071198e7113ec69258c44f71df8cd511dc8222e0847513bc3223f244e366399e5131e46239944af16d96450c4cafa0c4a88512aceaa906915511dc87244c42eb0ba9825117c28655c44530c894f905dc78e05d444316d8d2a47a43f31be82861dda3890f3c46211286e10e6c8e62cc434f020a5190b7d6c2a52948d0afc7b21eb94dd0acde127bf867679b426b7b69b8e0799a4905dc1769a1972905de6ae05d424f6ef82076db864670d41f7191a22d065ca06339417794e94fd050c2aa1f4410f6999a2e1918195041c7761e1963103ec1e207b99c1030c1ea6c9409f27693b5021c21628b4067021809e114809e04185e20bf808611380fa3718dbe0308066990996204382566e2a21a3b7410f05083f273a41073b48e3a2eb80c2021806602780fa1138e7274d8aa69b5890604182b28d7a21a2d08b6a56384ba1778622319893279d9f2a691a62a7c8410703e8086027844e74d80663998ed238e83de3288c6e98e839a35685de04186223a28c668868ec5) (ReplayFast.packedGroup 6 0x10082fd149c5260bf451714582fd144c5120bf44a312882fd177ccea0bf453f12e8d0d143ccfe0bf432733d82fd0a3c2aaa0840db53080de61a403b7d185de118853d006d8ca60784de1d69a966338bae4bf8e3a5ec8e82006940a03694b61bf803a639955a1df832222698e25698f8e62d902a28e8b0239a873659e8bfe153855a1c3aa527c687027c19e9e2f986cd00ed81e13780da52d86fe1db82fe006940a632875a5ec92fe5c8828635d91e617d98b641c955a0ca83ba00ba60a59e824a01186160e7803a7d18afa049985d036c01a50283c20368b121c240db2c4801a502981e13797b26a598ce4bf972203687ce96f871648440db2fa828d006da966338e3a006a42a52d401b35e955a07298ca1db981e137875a5ec8e824be93021bf967a7ae877a2029046412904e40290263fe90363df8d825c8828617da3261ca86a61cc8a8638b8e26123848a1058b220c982d200680da3818efa19f850e3aa4d836a598ce6078bfea7c4d7b07298ca60784de5ec90725c8a3f252d9eba2264d77607878659e4d6f1d18065355c61aa6590511dbd81e5ec874212e876e0194d531df8f9a4074bff5ec92fe1cf80660d083522ff9eba0ee85c26328ed2569a66a394870e62d95d63248e6a2f88cf12ffc73e59e877a1bf92fe226880a556904a2ec82aa32398ca3b48e3a45595a21ad98b632c8e8a3ee8e6a31a85011ebcb361eb428f2ff828d34ce1d677b86767ee4d2f193a1692f1c65e8f1882d258c9627e09fa218d9f85068cde62f1402f00b81a1040c02e0404b2f00b8b2d2b4c02e2b4428f00b828d065c02e065411b00b811934ac02e3cf4d2700b9971344c02e40e43af00b83ad10dc02e10d4ab300b8ab1342c02e9764d0700ba6a9340c02e9a84cfb00ba67933cc02e6f148fb00b88f9339c02e81a4cd700b9cfd330c02e7aa4c9700b9aad321c02e6bf469f00b869d31dc02e3934c4300b9cf5304c02e96c4c0f00b9591302c02e4d84c0700b8e550aec02e0ae4c0300ba3992ffc02e900430300b83012fec02ea724bf700ba4792fcc02e9d94beb00ba3c92f9c02e925426700b82652f8c02e34c4ba300ba3552cdc02e6b14aeb00b8f4d245c02e8d2450b00b9115140c02e304405300b805113fc91613f85021429bbd26ec2bea1c95391f9e8aa5f497fe26e981d199c02e2b7a6aa0e3a341197c7e62ba865e1994aeb7c7867679c482f2ba922e20b4aeb75b9d7218b9d611f9c7e67624aa330fa96d2a3e8f25c393c126ce0fa7e186467724963258a12218ba10d258c662192a0f924fc02ea4f9cf522fd33e509949a53394a9205c02ea1b8d063008ca26f148134bc949d13fe04213f9c791fdcbfa4c645e31c79339168c71e78744872cd8b520d743e32dba3622af8e7102bc4860f880ae26c89c662140af02b84874fd848627089ca4fa44874fd93e627c98710f8d8a64cc89de61d42cf38e8e421f4404700b9122447a76500edf4603482ce3dd900a4099b6a121402b00e802a20483e248592a22df80464668af616891b6a7884a613a893e49492361d391e61bd828601992861db8b022e4a92e38085e2325835d178d19a48d82860f683de0ee834a460a52a49b8afe49d85e2277a78211c45a30f8804646692160a092a21688fb64a18b024949072a939235168c3de0f986ee1bd92369e5aa4d011c4a601187160f88b124a892162048c0a00a8be6168874e01984ea1dba3de38ea98e38790ee9d445a30f89251011c4a61c583e22c492a22048c0a2f980463e082723878ed68f792ad011c3e249f871661b8c0201183de2fd83e6168a42e17a92ae42691fa9f5817e3598d2e41f45a30f683de16842e70b98a5d168c71611b43e312988122058ef23028c022fd8be60f882fe16892090f8c81620088061fd88123b98ef23028c022fd8be64c883e246485ae48243e316783e20f683de14f8cfa4b288be11c8dd60498d1a352966522fcc0a3008bf62f98a1a28292ba4b68af28c8896248248172048ef23028c022fd8be648288162a388123bc922a471873e22f832278d8c852a3c8123bc9265205c8123bc8816499499f2dd86f211748172048ef248a899e24f88162048ef217d9245267c812265cef2a5348172048ef249988162048ef60f683e6265873e01984a61db84ba2a34997a878811205c8123bc922a2048ef23b988164c8893e49148172048ef61bc87861a9900a411aa9249883e60f7a0661bc87861a9900a411880a1d59581204d3124a39222204881626591be24f925a48f85f61dd806636784a61db92022678aa21a9900a9014aa312e83da0f98a8f178a16e7e99bca703499f0f883de0f985ae46283ba9474997496930a41c923e3c891a2569a04e4b9493f39483de0f987ca0aa86e922fd1aa499889b1bf873e13d48171d69309204c6f248f86fe22f91a1189c3e20f6a7ba18947c33ba84df13796e91e5cbd697344dfa4c96bd136c02e0f8a4f50fbc73a44696ed013cef65bb403fa8a96e62688a1a2858a0a)) (q (ReplayFast.packedGroup 6 0xc88e823e38c8e04481aa53c8ba6a94aa4e7e796ca2b88b0238096e26278b8614d96d229488e62e5a15a91a41ab04482625b696ba5be944e06a938e1368d8a5a582861ce961216b8786202904e3dfa30a5b296ee1ff831e166d0ae2d8a215136c11236581125ae96ee09896da0c783f335295a1098c1125bb81125ae82620c7ceee137426304496ba06a938e09885ae584426304496a2255859a1ff96ee3a0aa5a5a596ba1dd96fa5138286362826205e81aa4e3873a0fc880a5b29046412904e3848c8e40d8f7e4178e0256084da5b88aee2e182d22948eaa034881e33188d64838dce268886e0c744db06a8262a698b0a38e802a28e8e6a21284e64328c7613699f60e58dd633f8155166ce4204496ba5be944e06a938e1c3887658496f216b859aa91426304496fa0988d8a1b981aa1bb8876365426304482625a582aaa6e87ca365426304496a21b996ba06a938e1ddaa5a1ff82623b28d4a58496da16b81865609d05098ea5a04496a25ae87765be944e0a1868e1b98d6a06a938e2ec873a58485ae0fc880a5b2904678596da2e781862c2905e38ea9965609ca27449cfa647991a0d2839232286061808ade7229b264419cce21b806a3da86a242d8aee098431385e96b906ac1125ae84f204496fa06aa9be0aa8d8a0ee827e51382d6054819e5b496e25b6993228696ca208831203485ea08641ab04496ba5be944e1b981525b88aee0b596d20ca83ba1ff8d225a58286584878636281aa5b6817a1ce87e220290464138e123dfa24a0b496ca0348a1aa968a3e08a47e3044859e5bb8e3a20696ca26984761f88d1a092a74a3b0447790c84764238e96965481b286a8411ffc11236546e704496ba13ce17a137433b27189ea20641130ce96c25b1833a044a42e51141130ce960e04484f29e29a92433833a5b0aa5a2df8eea92084de26886e65ac8d4a37287c314b8dd51b9c9c626d89aa4e296aa25e96ad044ea5a1b987fe0ce83ba5b087c2054819e28f82d60b396b65ac96ae5b18cde5aa85e6044a8a29554cdf26d87e2092a74a9298ec11f8c8ea3478cc61f847c30cea9291b9c4f20ceaa5a5b087c20ce96c23a08b7e5be94464e2873a58386e65aaaa7e4178e02560a5ae5ac89c6061a48243390d238490363aa8cc63738dda3468a0e95e96ad1b9c33a5be938a1b9833a5b087fe1c396c621dd5a204886b63ef8d4a33846e70ce96c22df90e24338e1227a94465a3828694a86ee560960ea9f8d7a8a48d1a352a4d25ac44f35a7833b3bc84f2586833a1ff94565a98322a9682821ce996e3bd84de21d8d5216785ae4e5a5c65b786e629c96d65b3897b85692dd21dcef6137996e38e802a1bb90ee56095d65b38a725b78d4a0468dcd13ce42e65b43ef3bc96190cec87665b833a3bd84de3bc96faa8a969a58696e6515aa5a1e182861be83ee4e583ba13c82d628f96de5b5803e26aa78208a43ef3bd84de3bc85ae0fb89de271897a5b5487765b833a3bd84de3bc873a1f298e64e595a21ad961a5b996a635285ae1dea32a5b79aba2718fbe1bb91190ceca3a65b8bb200a8e3a2c0a9360548e6aa968c76a4b8e1667d8cf25608dce375842285681560e48ade1ec9061055ce3a39a802a67d8cf231d81522c08a3a0ca8bb296d82760118cde98887b2288404709d8a3a2fc8d020318d0500ee5b609d8b0238e8b9228e832a2ec802a448802e0118bf22b5839ea96887633b833a055a2422d8803a3b0a93e44a4cef96d802a00b91222fc80462b5839e21daa5a2c08e3a10885120869d223988a6a4bd812628748772e48a3a2ec81ae9d18b8e74c47af2c09a323868e3a28e8d0621d88821eba89525ee15a25e96dd337c2aa0ae839e1f4815667d8cdd0b3cada0b3a319214c27621447ff53b87fe53d4c074e19b3a0739c21103cc461034a779139485280e1ae81e857683a433b0ee833a34043370ee835d0c1c3360c18d9a280476f3218fb90cec33aa4243af0668b45054c02a00b832a2e482d60ee91220678bb20d780462fc8ab62b682aa0e78a76054876e00a802e0ee8b920ca835e011839e4488bf206782d61728ab62b682aa29d81520558bb206c8a3e0eb84223ae8dcd054cb62054aa5a301803a39c4c079f487d129dc02a00b83ba2e4832a0d780460e785ea748476f06c8cee05542d70ca83ba448802a2858b9629d82d62fc88f6a0b42d728585ea376832a0ee8a7600a8c0628585ea08a808294ca15a1db82d66de4d97a9c96ed363d80638297f9362dc065ae419f0ee819d361c39ea4242ff0069996522403b00e82fd205e7f60bf44bb12e881524fc93e0bf45ef12e85ed360e95e0bf440710182fd35edce20bf4d7795782fd343e39e0bf45e717982fd044c1120bf4cff37482fd339cce60bf4cd733582fd0b5c4ba0b545ff17f82fd14cc4ba14c4c4331082fd33dd5fe0bf4cef12ea91933ae98e0bf4bffa2282fd23cc8f20bf4beb9f782fd2bee8020bf4a879ae82fd1dbc4ba9e8470b33b82fd14ac52a0bf4403) (ReplayFast.packedGroup 6 0x29ce56205b4a5737ca98527dc67676049ef05d87d68b59e3e19da029275cb9210b86160098a79272c2fa08483c526dce660a59fe28d849b32e884363b0499b6969f9a7e488a6095497b7eea16a1919ded05ac13a05a496f71f864a70d49573979989234d98a3b448cb852a67285546eb39486e922fc8be80c864e7f548bf19d8646889489b7819d9e1929e451ffc7fe19d9dbe6db9bca793477f1dfa0467f7864e76947ff71fa2ee6f2a0c51dfc77e88d864679547e37a09ef61929f551f1c4be25497ae03b88d293346a31a898211e2e03e36b9fb91dfc64a19d9e091b9c1121cd86e6608986262298ba57c94b91cdd4124f046e727d8eda1a8c1125dd94865c791e660346072ec832a00a8a3a2128c0206c82ba37b87b231045d765389de175409f181809e2a3460718193c22788019181c9de27693c5027c6061a6a45a02797ed1a6c4fa1f193c5181c01a5faa45a13e459f3bc9545160c2e20f142db2e782d9148ca3a2c0885234144fb13e97fe27293c113ec9f227093b913cc7e610cc05e1a6437f552805e5ff431f550805e5fa430f7218646729428b4d2805e4f042637e69dd6191a10906ac18e84140f36879a5d017ea5a0c781aa13c805e35280f25608dcd03ce2163a28d4a3b78e5200a8326310a29222086be31e405f06aaa520c3837e03c828a0c88112017889a51094aa29c9499017c1aa7e78806167830e0a2aa5a06a831e394837e04482622d083520d58b922e58ec613ea4621c3aa4e16b9f0a6e19f122ad805e11b86c620b405f0399a9a7c583ce01788a66904263201859e13c830e0a2aa5a0c781aa0df80f20c8877e0dc811200a85222c08e5e57584fa160847a11f84320398c4e1008dce3768b3624589a28d888e6098835e0f18a1612fa61a43e94a9098c372092834a6bb826222f45832c08ab639485826a683cd160ce5e2c08aa6167aa5a2eb85822f78dee37ca29274c86060d28346098a835181c11226c882e0f181fe1559c8e72e86467454583575802a3878c0a14d8bea0108166084839914de5322fa4523a9381a913ed442569967513cc30e03c8ef606a831e394837e0a283221df811200a82fe3d486fe5699aee630824a2c0a30e1c3aa52a4f8e6a385986a33c8be629c98ad0c7c28a06a837e044831e39084f290a94c513cd5a681398c50c7cee603c41ab03c81aa14883720a287ce0df80f20c8877e06a802a0c7aa5a5898ede31d8d1a35283265d08a72060972e17993a1136c34a79e439b2f181110dfcef203cc28a04480f2006837e2268eee13c437f03c801a0c397bd03cc28a136830e04480f222694ba0dfa04e52b437f0c381120a2889a3b694be50e83221df873a28d8b860df880a581a41e411817a275933691da4710dfcb860448e0a2928a36136828a3a08e420c383221df8ba61ce86ee43b94969438bd20df909e45794d22948eaa18c881e9548cc61cc8b96253839a40c437f2e18a3650e83226a4a47292b837e2399336a3189d503cc30e0a2811213e8606569899a0a2830e04484fa18195a652e8e8216783222e9943a16b933697194a647d80f23e3949e1608535181c59e136830e0a283221df873a52b98ba6388e8259a8f8e3e5902a323909659b873616b855615693be971aa526269856892887225b89ee160c8e62e5a90d13ecb02a9384db0c3828a06a83720449462569974a28984f65d8430f1c58b12908a3f20c7428b0a2a3f20c3831f06a97610c3e42e0a2c1aa044828a51b97060a097b6a62a04e5e9428b3bc81aa0dc811251c970a13eaa4e7e78b0238090a25ea41ab0c784da0a281aa0c3868e0dc81123bc947238e8af6a1d8b422d884f65ea8b76577825aa558f7a3df8e0232390d64178a56920881ea0489a225044f700a8e3a39a8049136c28a41e81a90a2c30e044828a1e2868e0dc873a17d83226788f8e3e4902a40487328c98e7a388a87506ac1121bc828a1ce81aa1369072354940e16b967d136c1aa044831e136801a13d907252e44f706a81121bc873a41c84f613cc5b259f44dba968a3e06a832204485f60c7830e1e2868e0dc873a38ea87639e873240ca5c634598e2275a99106ac1125ed831e51b86f20a28fb65e9830e1a3837206a8e3a39a87ce232431f90b830f04486f21ce830e2378ee63b697b50c3c1120c397ba41c98d10c3c1121bc828a1e2873a3bc97c217d8d524d58f8e3e4902a404872a1a9854e5a242b72c08be28c342632c0835e8d8a45294c81c632d85eaa1241ab3bb8019062c34a0c34113044818aa8c944d062c1125ae84f2a9681125bb82b60988d8a5a596ba06a94f21ce96a26388e8213d8f8e3658582167903638ea8762d08b6206296ca96b905e5b68e020c796d2283a82d0c7ce8204481aa53c96ba1ce8b8a2a48eaa4e38cc6a09418b0ad81120988d8a06a94f25ae873a5a898e23e48f7e38ea8762d88b423e5909613d859e35a82828c2938e9718d0e5b696d2892a4320629145098c11206a94f25ae86e65bb96a2a9698e2))) (q (q (ReplayFast.packedGroup 6 0xdd915d065ce0200a81121ce86825fc96525df95362de87aa0c887061f6983232088de5c984ee0f1948e43ea73227389aa60597da601884a06547072de95365df965200a8c761f384ee0f1948e971878e43e46833808cc600a870613b83c61a0950e58a946a5da82822bda6ca9718c765db8772064a6528c847072df802a1f390c23b58c7612195391a0cb7e1ce8e823aa916e437915e6a4802a0f186821c1943692c81923b5947e97194911c1c322902877231d89b91a0cb7e548941e2bda4828c88ed6273952654e859a54744ef87f8705121ce02331873aa028eaa45790261e0a6ca0b9c1121ce84ed078c52e03980728568326194802a33981e23808cc6044873a20b82e654b831e5dd98225928b8a3a090723aa971e4578f560ddda920c6e78a52142e714b80723758e5e1bba74a00a8ce68c08e020c9a15a1778cc6044868296689525a0831a8c4966a359a8be1fe996a0b982550c6cd1a1218ce6385a60a310831a31a8d463ee827e333819226aa5de0dd4683380802a1ce950e54d95223b58b7e3a0953a3aaa21667d916e5498e1643789aa9339529078e74a3808cc600a81120178dd60788ef23b9954655aa216a1d99f65538f5638589aa509a95255541e30178e0200a81121ce9512557831e3b68e822e295623aaa87667d916e3d58e1642294229499551075c1e207599d107cc1de30140c36ce81f2030430f0c39c9d194c112039883201c832619487121cc8b12a4b87d291f46531e280720c9a15a039852e00a81120ac83ba1948c9631d905ea4b879a37583962ab8b8e28846531e280e604482b20ee807200a8ce614b868285684222549682398a3967e78b0a59a87d21b9825619487fa4fe855219386767e0479b325a35d066c19a304478b01c83260398733044883200a87323258c76a4b87ce1af8ab11ccc1121f686520afc79a26e82be1de805e53a43af0eb8c111a0cc521a09dda1929df91a0c6463c3465322f8899182c32aa6e8ade1949fe22cd8c6a34245fb26e879916cc11252198229da980d148e68e77f42b30aca6e276244f32c1904512adffe98d44172a9a30239843370bfa81a4cb41ff2c48f8105cc9d25f4411b0ca833501cc07274d80e600a8ed238ea6d61c28b96575811a2cd85023568a421b683462a4407305c870e3b4895630fa30238e802a01c9d0e37b841678c8ec501cc52e039807205c870e3b489561c28e5e30fa30238e8bae3ea842200a88521398cd607f84aa24584721d98ad638e802a11c8c6e3b789b2361852112ac88a2b780ca11c41ff3978e3a2eb81fe22295bd07fc02a07f8a6a0bed1362fc41ff00a8bf62e58e3a0d791ca2bf82fa567833607f84561f390c23b38be613c849f84f87f228044172eb8bee37b84a905cc70e3b48e3a3988b128e5905e01c86ee039852e0448a2605c832a127841600682fe182961e2dd828609691e661a93fa94a88c61888b960cd449f185834a01c80e604487e23b48e3a8e5905e3988ae22c485fa87b86160d28a263ea852e1a0801a16c849d1a0c42203981123bd999641e934226785f62738e0e7af9b8297d9e6d17eca2604486a296e961e3ba84db2dd948e5f689e605b41733b481121f390c296f817112ac57233c449f36a9ee5105c41634c8daa77ca1e219d9fbd105cdb636b8a7a1e241a7044873a3828b8612a4073039811201ca7a63b488d225599861c38ab62c28a1e57a861a1f390c205cc8be136889905be4826c08b2501cc02a0448906143870a24c8faa3b48c861c38a260698b363a2816e17d860a01c85b239b977d01cc422039852e04480727dfa0e6192883e83d8a4a743407304485fa17d83d6039852e1279fbe7ed9baa35f880e01c813a05c9fc63d28c6e3c284167d8449f14b8112192868204e8f0697d8f422f08fee127468370b9c1e7438a4a20f416f24d892a3b4802a143870a321870e0698b5a300890610880e614b816e85ba0d67039fa6309a5f505bc02a1438ed21c28c861c381a639e8a263ea892a24d89321bb842233181121ce816e28e91ca29b8c02092834a38086823fd8ffe402916a1cc862200e87ce43086a6153a1011ccc73a16b85b660a801a2df8ea905bc70e289871600a870a1438c863b48faa24a893624c89a21bb80e60448bc61e781a62d68e8a300816e1568732743896622f8eba8914967380867622f8eba7f9416f10880e605b9f81069cbae3b187ce0ca86ca0694733044873a28985f63ea854e15486a64038ffa1a090163c990de40a85561568e7a1cc8b222ca8966302801a92082fd302c11216d85b21889a123634bc73ea860a16c950a1a8416f1c38ed22eb8faa2418422044800a300816e2f1834a06d8e8a7439ed105bc71605b86466d59dd25329dd636b88a66f29a221159db105be1066fb9dc620f83f60968fae0bfa3e616d816d300c70e2eba56a2db8dfa4ff4bc7044864a108834a1859ebd2e9c0728f58c312e7df567c386627a04a930cb83420e641a724d81a529ee2ee19d9e4d) (ReplayFast.packedGroup 6 0x41b83aa06d82aa052843e2fc8bee74341f7007834a0af9f3d06acbb22eba6ce99f99bd054e1c6192a16503ac0ea0078072856842214b8112054a16e709a0ee192a1e2070a1c230e891297d415303a801e01ca15a04481528259bde192a0ce070819a82e415303a801e01c83268568d6a108811205481ee06681aa15385d23f88fda55d8fee12a41ab842864a232419b07b891229c83f5065c19600741530078422700854e06540eb0078072108852e03a9c266f78152065c19607d40eb01c8d6a108852e066a1ca81fa0ee36e813a877857e3188c9e0f496823f58eae03a419b0078072108819a06a815207dc0720c980e614b802a5a0846e1c3804906ac0720c98d6a108802a830a05e36e813a832855a327800e5a08fd633c8eae4108c5634d419b01c8422066a0c28178dba832855a065419b01c842205481970509681054c54e159a14e36ea151050c07200a8ce6856842214b834a0508bee3508dd60559d0e15b414301c83560d1802a0c98ce61058bb285685de3108b3633c8bfa13981b69c8a56e32a95e20088279007c0720c98d6a039852e00a8112194a3020658ce60549d0e2fb8dee0508c769f48ec21ad931e00781aa06681fe08182626f281f6793426376f864682441ff6ef9f7280fa5e673283967a0419b06a80728568152039802a33981421949d0e37b8ec214ba3020658bee108832631d86b64c7801e11c807635a811207f82620669bba6e88c221c69b1a0e59b75066c19a7dba5e6731839679f419b2278199098db4e098a0367dd9bc204e891215381ee12c41ff0398072856815200a8ce605086527438dee3b0852e8c081962fb86b64c7801e11c80766d38d6a04481fe0c6a48e6dc431b309a2fe3ec90c631f8c8a317889e6f641ff044807235a8142194a302065802a33981527438bee14b80e61088dee3b086b64c7801e06aa15a11c80766d387160ca917a07b81fe0d783ae4ca831a6f29dfe3eba3e6058813a7a5431b098854e770864682541ff06a80e601ca15a054802a33981421949d0e37b8ec214ba3020658bee10883261ad931e007847201d9b4e1c5832a1778bfa2ec81120d483ba2db932a32a81320588f4a55d83f677f9e4a191848506ac0728568152039802a33981421949d0e37b8ec214ba3020658bee0c98c761ad931e007847201da7d235a811225e849e0e584c606a831a6f281fd131dfb67ef9baa20d9cb5127c52e039865201c81527438dee00a8ce6050a7d28568ec28c081962fb86b64c7801e11c80766df431b6d682931919c0d07fddf2191a16d06ae0661919db5066cc224f74143065832a19480720549d0e37b802a339917a2eca302380a15a039852e3318112254966a2e081aa07f90ee943818e0958a5242a908611f80d2050882e1fe83522db88e624785d634f8811050c19a05041ab14b80e61088072177a15a194a302065802a33981527438bee0c6966a5a0895235a8112397801e11c807606a829276d9b5a0a9dbca77c42930a49dc276e9b5277f8822a8542931539b566f2826106ad66a5a08bb2044864609681aa93b8d663758a1a2308ade0a482aa65a82a61f4837616ba161121e08e859854e84141ab063a46206aa08e153a1650c6cbb2121801e0c6448704490ee06384c67689fda18c9ff5007c02a397870e10f801e00c80ce341431b5a0846e39784867df9f6215d857e15e9fb27f1831a72d44875a08e5e0789f5e15485561569f6a72c9f7a0c6c7d21b090f235941e35a0855e1539f8ea9387d1054c52e01c85de8568326194a302065802a3858c420788bb22e4832a054831a36e99f63518c6e7f8a7221f48072856842214b89525a08376127848630785ae1cd8ef23b98769121c20e4f3431b065807296da6f62e4852e177a15a0c986528c0802a3858c420788c562c08bb235a84220398dd61c984721d983920e38c765a09a760c683770dd848613bd7261e0971d121c79e1ee97810ddc7865d8431b162856a64594d5078cb022ec802a0aa828e1dba41231a8dd60548a21065c07207886520c9a15a039852e00a8ce60dd8dba065a74a1a0a7d217e89a2044873a32089525a0831a608977e54d98322de90fa237948e13b97250c6d6822688e02331873aa028b8a3aa915e6a490269a6831a3b584865e08f5643e99690c6d7760b9971e3d583190ddc07200a8ce6078865201784f655783769d2a7d28dd44f707889a21948ef213d46839d29ef913dc05e01c802a3398e02044a42a509a9523b9955655a8b02a9384f5078c65201c832685680e614b802a0448ce6078819601783763bc954654586820f084ee4d387ce54189de8c54683017802a04483c63b9956a31da5c61f3954e26a870e78743770178072380a15a33181121ce94e2544955e0c7877a3a08b8a3aa917241583760f084ee4d29746540437701c805e5578cc65448e8200a942206995523b68e162c0956224f870e13d41973808cc6044873a065952e0c79776608964a41c8b8a3a0971e3aa84ee)) (q (ReplayFast.packedGroup 6 0x7f9a00218da05207d80633d78e723758a62018407f03b855a5a0400b0018002039800a01f8bb22eba6ce99f9951002c0ee0018002007807235a8422039802a290800a13398da63b8c420798c6e98f995901fc0ee001800200780728568422039807e0708e5e11587161c380ce05a8c6ea6b8156266416b00a8c4210f84e691441575a08256156a04a80e88a669a40cf001801e01c832685685de108852e00a814209889b210e815501fc0ee000801e01c832610880e600a807e3ab8c960d29e667a19b7605a9e8d01fc07200a8ce6001801e85685de14b8cc67e787167faa396398807e2c2843e0d183560338bee31b8e922db86e637588e626887c5050c00631b8072007832600a826232540ef14b8002039801e0d29e69001c00601c802a33980ee0aa870e1b840ef001870e001a7961b5a4221f6400f039852e11b400714b80e600780720c9802a00380062ad8b122c28b0211ca83603380eb3258ab1033c0728568326007893a00080e61f4928a0af8152809400f14b80e60038e5e11b400f00780720c9802a0038c7605087cd003c7d20008422039852e06583767da81e27ec400701c802a3398e61000c0e614b800e11c80061c5800e001800203a801e01c8d6a044807e309870e10f8c566458c7e4418fa298d83a901fc326177802a03380ca914843a31095d22d3876d003c006115800600782f2020807e03a807235a842204480ee068864a06a800e3179bca70f9bee32784123e188926949b29003e09a815800e6f341ab03b80020078072856802a36e81aa6f3a0920668ce68e5a77a82341ab03b842208082066fb41a303a80ee007800201c83268568d6a10881a236e81aa0809c0a081c54e065420303a807235a9bc906ac0ee000801e01ca15a00a9be6831819a339a3969dea0bd068c1a28189be6834800f04e800e77f41a330981a20fda63671c9c0a24e889210441a3317a6d103bc00203a8c26108852e04480ee06a864a83d9c2e87a81a282141ab309a06685d9c0e83581a30688f9e98d407f01f80ee06a415301ca15a00a818e339a39503bc00200780720c9a15a14b802a0448c962548ce68e58e629de8b0a03b815106ac07e001800203a8c2600780720c9a15a35a852e00a8202286893a06a8fb24318ce68e587161c38c7e081a452315843d080c7c201c41632ec828d01fc01e0d28162001807214b807e086822236e84564a0819501fc07200a8ce600080ea8e5801e0018e620bda45294c8ab60d281620c98d6a14b811201f822a36e8a0a071820233c8c5664583ab67b864a67542031c3928901fc07200a8ce600080ea8e5801e0018e622ada15a9de81620c98d6a14b81120808dd625b870e1158c961f4928a430831a01f9c65058c0ea0728002309801e108806e98d8fae8f9816204e81120d280577af864a7b4400739980030008072007a15a07080ea309852e00181aa3ec90c601c85de35a852e31f8c5631682620ea99a62ea8d65001c002007807285681c203a8c2635a84220eb80563158c6e31f91024418fee3e8a6368bf9bfa0019c6d015c3ae000807207d80ea007852e00a8c4238582620158dd6018c01e01c832685685de039852e90aa45294c83460d5843e1c3aa5211f89b64568a0a32a4057098807200a8c423858dee07da15a070a30230985de14b8dba3598baa0eaa42a441a4523e8834a0d1835610fa636018a2fe9c8aa526778056088812d098c07200a8c423858dee07da15a2eba21690a8261003d03e00343af0fd8fb2431800200780ea309807200a8d6a31f8c563108c8a224a15a38583aa2eb818d0eac07200a8c4238581f6039852e90aa4520eb9fc210f4003039852e11b801e03980ea14b84720bc842201ca15a07080023098d6a1c383aa0eb400330991024418de63e883f698da2fe06a9bda6fe800231784250ebe30201ca15a35a852e00a8c7e3228c562248c4237b8e16a0d834a06d826228282222618dd50eacbb22eb87de99f99026f29965098e302743a53237b8caa06d420735a8c7e3228c5a317a08281d8dba227a07906ac3f698d9c1d03ac0ea01c8d6a108852e04481aa0988206192a1568789c8289e83aa8bb8dba8bea63e07984566c343ab03a81aa04482061929c8214ba1e2108a15600780728568d6a00a81ee066a63e8b8a2fa9de8c6e1398c41081c1aa00780720c9a15a108852e00aa23e70ea16e8428c3601b813a8bf8f9e3fb800e88e8dba081893a3399b09098c62e198a23d06ac01e01ca15a108852e04481c206a826218b9c3a88aa16e842820604e83f636e8f9e928a239098e18a8999c4684683f604e819a3e7a26a3fb8dba003a275081e22e70ea22a066a16d07dc02a33940b702d847d06ae30203a807200a81aa07d80ce032843a3108dea3978add07dc01e03a80720c9a15a108852e07d8156081802a1af8c75081c02a01241570d2a9f210f8bee31b9d0e0558dd507dc0ea08181f61af87d1081c0721779fe107dc0ea06aa302007802a07d834a) (ReplayFast.packedGroup 6 0x7e83a25aa80de5ae89ea0bc831a4398f624338e125b08b7e0a881866be89be892906620785a65ab88e62e5a15a25343a30bc831a4338e1200f833a53b82fa51196ba0a881fa16696b227181860e88a9a0a1896a5a38d1a56843a300f833a53b82f25ae96c204480663a782a207e859a5ac81862718e3a43b86ee2c2831a4358f7e43490824338e122df832a0be94462bd82d20b280d2092a6165ab88ea0a39752207a5a10e0c6ee24b433b00f96baa49803e0be94460a8831a4339a929e2969d0c6c03e5ae96c22df82fa51181fa438a4825aa89c616696b10bee42e0bcc03ea9f41fb00f96c20bc94ee07e811200a81e209896fa5ae80665ad96ae0be96c50bcc03e5ae81fa00a82f25ac8a0a065a9250bcc03e5b0831a0bc96ad0c6c03e044806607e8a162e5969e1d488f10bcc03e5ae96c204480663a881fa00a89aa0c696b604094460bc82a10c6c03e5ae96c60c681f90a3c9aa91541fb4e2803f07e803ea8b41fb65b803f00f96ee00f811235b96a100fcef207e96fa0ce8382044803e0ea81fe1b295820e882a21bb832a00a9396515969a0a38af60a183aea8aa48294a90ce43596ce3848f7e417859a9448e1e5b7824a2fb81869858cf220996d50ebd6fa5158e3a0ca8bae044802a2e4a396139803667d85028d78dce2d88cf6970a52a5b387b259886060e4a7590eac1123bc8c725a943a3044802a31d806607f875e1d096a50e0c70e0cecef207e803e21d96fa515803e4e5828e5a9969a1be87760e0a2620ce8dc286082a10e0d6fa515803e4e582a216b833a3468d4a3af96de47a90ee5b3433b5be94562bd803e4e5828e0ce9b0693396d65b9914a8a4433b00f93960a885ae5be94565a987761be81124399056202874207fa29100fc11200a81fa078803e07e81120989f35067c3ba8d6403f04480663198ef207e83ba06796a65b7874226a8a3e00f9ee10c6d6fa04480660becb820a8802a51196c238e82225ac89aa0bc94ee0ee969e1d48a3e33781f25aa42f343e969d0a8d6120fb960d098c32a57b41fb3bc94f607e82625b7428f0ce89de5b5426300a859a5b396a62bc82224e5819627e96d656b9619065e2162d88d4a372819626342238858b623528a0aa318dca065c08a06541fb04482225b58b9658681fa4e58a165a98c7223c41fb1e4819227185ae99594ce3d681fa5b996ce0348225088c222586423f2868dd5088c8ea26a879206480b60e095c62a6a91d00dce8e00d4207134a5f5080cbda1fd41ff560840507de60213041f317a881907bcaee2c941e30ee8ad1075ea5a00041c737ea501042cb9228440f70f0810a03d89160d941ab0f98df214041a33578571066c3de10d41973498d0905acb0e75d8549055c02a0caa9ee94c8d01054c8420be8afd03bc1ca539920663f40c32c68f1a2ff4013030801203b81d6680414b68599f22939a0d030c1f20304143456836904fddf2689801677a40ef03b938600440fb9bda94503bd38603e40e737aa429033c97232d40b76a490ce3e590968c88a8247640733209945018ceea54d40372eba3528d7400f2878f6d001cd629f0400300380b601c85de000806237c802a0c9800631d8e923108aa22c0a3028568422039852e2e4a9968f182be00d80420a889029049392071992a65f9936640995266f99a204f81d201a852102dc00221a806101fc70e635407799f9941018ce66003802a01c83260018c760af80028568d6a10880e614b81121c386165f789d611c80766d380b600280ce01889ee272926a5a0406301f8061033c52e039807235a8006003802a0c98c760af80021c397de0028112108861602da15a11c89d601d823e4ff8bee339846a1778d66a749682054854e82d407f07ba63e01f40b7773a14619d9f8d01fe2ce066a02d018dc6a0c69bb5003cbb2001800201c832600a832a007a31aa6e835231d800211a807285685de14b800e9c88b6e0528caa25d8dd5002c00a86c401f0aa823d003cdfa3a4400b7069fb26f2a071001c0e614b80027b78472001802a01c83261778ba20029df637ea7d21ac87ce08f861695a8df22fba9b62eba15a35a81122fea56e0d483a2a69a86a049800e1ff81fe34c400f01c8002002a9b61779df637e80062eba15a95b83520098df21ac89d6a28802a0c98ba29f48616039852e0449b7e003801e1b4821e27389aa3bc984d007e97e6e4819a7d3867675f400f14b800600a80720c985de2e880020029df637ea7d2856a9b60098df21ac89d6a288bae95b83520399b7e1858112003801ea5f9b92096819a75f401f1b4801e626400f00394a5007c9a6615400f52789a6525400b0009ede003400703980021f486b214b86c611b4003000807200283268a48142000c52e039800600280b601c802a001800231b80e636e85de359801e002832614b843e11f88fa0208e721aa90ee2ada49e3f395ea1f6400301c8112039800a108800225881f6001801e14b8061000c00a00180020078072039852e044807e)))) (q (q (q (ReplayFast.packedGroup 6 0x1298e8a2da8b5a2d08e3a3b78bae3978c4a2f98e1e3eaa48629a88428f0827e00b84c5007c04e09d800e8ef87ea10386ee3b78e3a8e5905e3988ab6007961610c870e1a8401f1888a2e25fa9ba10c852e16c80de5f4400f1038276a96804e8ef8e8a39e8e3a007800e8e5905e398836a2ad906e585a9aa1c793fe044877e14980ae8758d2e77b40af14982f2044401f013a3f291fa5be28984325dd982254b85763c587a2888400f1038e5e231827604484a68ef8e8a2da8b5a2d08e3a3b78bae00381c23128b362f98e1e3ea8c6a921827e1ae801e02b802e10c8a460df977656a952d02bce5e1888a2a02b85b661480e21198979007c27e0448b42a258ea628784c63fc98269d285ca093810e0e3862207383367328646747400f1038e5e2318276129804e8ef8e8a2da8b4238e8ede2eb801e39aa6f22f88be60d28c6a10f8ea600344c710c837e5dd952e1ab97d110fe9ae233812628a401f1038e5e09daa5a8ef8e8a39e8b5a2d08e3a3b78baea5185be0da843e188801e475870e04486a296f8a2605085c61dd846617da16110fc36a12983ba0469122639a59294c8c122a1401f0448a321c7843e00782aa1a88a268c5814110fc4c62b7440f09d8112013a3be3a28b6239e8e3a88486aa3998e728cba9463878ab631282f6231836a41b961628c871e7948d9271d891a8b6436b10c852e608980e3c581a509dc0660c481620599821058c73e0504083050873e130404f1038002019808214c81421cf84c21038002019808214c81421cf8746013414341e9b95020e3be3a2840e14c84a600080662da8b420208c4614a836a2cd898a3ea808a575853e1c38166289977e1e785f68588dae887408338e8ede8ef8e8a10385321298b6a2d0800202083660da85ee14580662d88b5a2eb808a14f816605886220f1948e0508e6a2c082762cd8c6a19941432629d0e914905e05083aa037843d17bc2ee1aa4163103a3e2020e3be2da8b4210380020da8366020819e0f081610c5d58a58741638ef8e8a1038532000806638e898a022853e05998225df953652381621bb98960b741632bd832209283161ea9651020cede103800218aa65a8ef8b6a2d0836a0d98e8a14c84a60198b5a38e8bae1888082661850e3358be631a8faa28b89222c2898a1608162289808a14f823705998225df98ae17d879e0619d19059c74e39b408b5de982a1d384c1020cede996a3be3a285321298b62022a33e020408b264808a2f9408314c84a68ef8b6a2d88e3a11c992602083c6a6e8cfa2ad8236059a85a6624533103a3be3a28ede00a85ed103ea5a01984128efaa5a3b78cb2103853117bcd4231043d30f4969e1d496c114fd6c23ba96b914cce3a12ea61e2c48ede8ef8cb22d08e6a14f8b6a2d8a7120da853294c85ee085aa75193c64e6ba88aa8b2464f2288cad15cc57251e464b38595e518ed7ce096947518bdd7a7c186327bc40a743087ce7cf9eda7b19ea67d080a669246077989e9a1929eb517ede867a29e627278c1a3668719175c11220b865e090a609071c46a07145d30179551173df5a6e69e8a6f29ead169df5627d9e810a8c9a225182a10b1c2c607a9a3e68d864a695459b6c49b461939b29083c20e5fa433772681ce6db42f30b482f23829e5a096943e0cd458b100921d15dcefe04445731b491565fc44fb1a684fa006456f2c08c6a2cb45675ff84fa25a455f17384b505cc9da05c455b6e09a3e0739ca50f2c54e0f2407305d87d601c45530b1811114bd4860179421148d46e521877a50e43bf9fa83bd13dc3520e644df04482be1f69e7903cc0f26879abe19d9a29133c7ca13344d38e183f9133c2aa1ba44c75a4a9b90bdcb96253408f023a39639882f609e44c300f84dd12ccb9274c44af2dd8ae605b948d12ac25a0c6420b0828f71127cb56a3aa302a3b42fb4f3805e0be44872c48716a4f446f0a195b1114e192190a16110fc43e6989a6e1909a5d10fc43e6af866e6ad443f18e864a6b941c70718b6d10dd3a64e684360c693ca479874e4ef8b024f38e3a46086220198e6aa4baa5a0008e16560843b67d8dcd10de42e4f3442747993bd108c11260391565214417044873a1bf825a19e441300f84071d583d10fdd7b63b997c1062cada06295c90fcd8165df845254d43ef67a8e1d0f9cd9235f8ab90f7d7725dfa4e65bf43d31d887490ebc45a39c43631d683610eac3aa5f6874e5d943ab1d6873e5e143a33568cf10d8c73e51c41f707d8cba32884c10bec2fa4d4433b0be94190c6d33e602932d011cb020b380450bec2fa3b993810beceae4f340a715380a694f42f34ef8a8a12b98110b4e8524f2a9ea60a413b04e8ba50b1db9e6dd864a6e042b30ac8111099c2662c480fd03bc0ee481934d0a8c9a202ba3361c741fb023835900fc1fa00f81125ae82fa5118af60ce94ee0ca82f238e831a4358f7e0e896aa03782a25ac8d4a88583f23b38b425a382860b482c61bb824a2f483620e59cc10a8c03e0be9446) (ReplayFast.packedGroup 6 0x1440731c58b120208f8204485068fc8e3aa658071014c002020a44200a811624584861c58b1203f824601483fa1288502386a3f21a540ff8fc8619020c7162c4808203f82726498e361218716047a946909411f390a99d03fc71609c83460d58b1206285062af8aca38e829603fa7ca2db40ff09c826e062812a1c58e66573835600a834a0998b12141829674da45e2f68e3a04780fe23f8a228228dca3b4418b1c5809b2c48083062a429013c17609a82f9003ced2002e42e8ef8e3a003808200a8c7639aaa5a0138ede002809a28f8dda92285362faa74a00c821211c913e11f41932ee90ce4348e1232381a615c921a95d963a064951d069d76e549947e43e9641048d8065fc982248697d9041c05e3bc837e0c7953e11d9551036c05e6fa852d026ea5a560a3be38e802a31d8e6aa968b622d68ede2eb9c320bd88563128f1a39998de39883fa14d8bea2ada65a9d280321428581002e3be38e800e020802a31d8e6aa96804e3b785e64178b0a3138c4a00288d6236a5a2370887e0fe8536996a74a026850a0f1400b0038082a96958238e800e8ef808200aa32e2c28bae2d684560348c763a2905e31386ee2d8aa5a2d08d8201385e639a81123b78d4a35a8dda0fe8bea26888c299686122b7aa4e09f800a03686a212f8bce51a94361e79459036c0da12f8ef22f3810651940db218852258ba76a5d2400ba96811200280da048815e06985ae4e793aa109940d069d67e9da966d057e3320c6412312f8ef22f3811b0c685ae51040db04486a210d84be2f3946a50d947e516818690540833b7800e013808202b958207d40af0f681fe31d40830198412003c00e00680ae0bc961e020977a60a80da146a5be28984c217da47e382a2261e89531036c00e020982a5de801a02b82f258782fe39984c21c391e6289408300380da10c8081036c00e03680830208065036c00e006a47e6658ef202b82f25878ae62dd804e8ef8b623b78112046825a0ee8622057816e93395b63c090d620781223df82f6329a57e03488d6036415f26889de1fa88c502bc4a6003801a013a3be3a28b6a2d88e7a2d68b423b78d1a38e8bae02b8e6a2c0a2122f9a48613086ee3ea815e05081623bc877a01998ae10ca47e00b82aa66586220b48a2606184f2202415f09f84c2006977a60a808a6008b7e05795320c887aa06081924f1838698382da0bf88ea43e88c62688949057c01a60a8b7e60084a691f802e0aa82fe18884fa2898186920879e2c190cd02be3be3a2800e006961e3878e02003801a013a3be2d88c4a13080ae0588ef201984320bda47e2319996267a9523c089de639941502bc00e1308c4a8ef8e020138b6239e8e3a5de982a02280660bd88c602b953290a801a2dd8a360bf9156069a952427890a91c40af60a801a91f82fe45591e6323a4da43498e6a718621003c04e8ef8b623b7800e3ba8ef602b815e38081c254da47e52382365878276312853e0bd88c6276a95109dd61e3ba8e021298e8a2f998ae270831656242370038ef63ba81c254d815e02b80665df84a68ef8e8a2d68b423b78cb238e8bae39a8b0200b8be614f8faa8ca862218288e20aa8a2617d879e08d838e49341c33b7a3be3a284a60038ef63ba977e2da8b5a2d08d1a38e8bae0c881c239a8b022f98faa62ba4861ea89c2064827e9778385070c00e587815e38080ae3bd8eea8ef81c25f6a32e1bb8276523a3ae0c5c24a9f942770038eea3bd961e07097da1c5a32d070c15e0038e3a279a42a3808ef63ba948ea54853d057c00e3bd8eea5dfa3be2da8e3a0bc961e399905e39886ee5f68b12279948e05795360c882820de87a21c39725057c9e62ad8b760e983b20ee817a933862243590e694a80de41d8f6222c8daea3540af0038ef63ba977e013a3be2d880ae07088c60bd881e1fa89a2057953609da74a09282f256d961d0bcce3a8e54277044834a579961e93395b6433825a6a4948e4d58595057c04e07088c68ef87ea2688b620bd881e02b81120038ef63baa47e046948e0d295e6057961d070c0ae044800e3bd8eea5df89da070834a579961e09d953691f948e12b825a5c993faa9497d909de4ce4339a922de93565c9851a52390fa3ea41c30038ef63ba977e02b811a54da3be3a289da2d09af62de811294d97261468275046ce3a0e98e6102bc0ae04681c20d2824a00388c62768e023bd8eea129804e3ea83162de977e8ef8e8a38e8ede39aa5fa2f9948e43e953600b8a2a3db411b00380ae23189da2de8e020448ef63ba977e129a3be3a28b4238e8ede9d2811a18882f254da47e523a952920961e4338e6a3848be63ea89ae62b42f31298d1a38e8faa56b87aa2b98182587980639a8be5046c11a0f0953609dd48e43e965102bc00e3bd8eea5df84a6013a3be3a28b6238e8ede2eb82f631287ea2cd8be63878faa31a98ae29a88428f08fba5f6802e09f8bbd007cc4a387400f38e800e3988b12007400f0138276003a3be1fa8b620bd840e)) (q (ReplayFast.packedGroup 6 0x38e8bae044a35e0f88b56068912a25ca9d21684083a96806e01d8ed238e811220b839a9d285d6090a996a5ba35e0d7a9f21e58b3e2e58bd239ca3e2a6a9f522644077a96886a0d283460d58ed22eb806e00a811201d8bde2fb8a4237b870233c83ee0f881a28f8897223186224ce807f27889de0064077a96886a0d283563b4806e000811201d8e1e312a32e8f89f4aa3e85e101dced238e8a6239c406f00181d6487406b04482461bd8265013c052521400701a800e0018052013877201a84820448a2601b801a0bf961e096807660a91e65de40772bd81121ce814217d9602a17872901bc06a1dc804e01480062898482044873a01da1ee0508eee3bd85f601b94b901dc06a1dc804e01480062898482044873a1a8961e3ba948e5df85f601bc72a40b8f7e07b4043289811210c86a20108eea03982de0fc404310ca5b9001c052013806a3b4804294c8005010c70ea96806a3b487ca10c8052013877210780021448112010883276a94523808da200685c20bf9812a309779010ea5a01a8ed22eb841e11a807601b8b420d4a35e35880420e6404700a834a011404f01a8ed2a96807e39d8b9228e806a144802a4da80820ca95a224981b200c802212881463ad95e22c08e6a00e8e722cd804e04b845621e8d29020e04e1f3407f2ec8bae1f64077053855d01bce7607189262db8e8a184406b0148e76a96841e01d8bae002807e3ae8d62010814e06ca53201aaa4e1c384f68d8406b01d807e39d8bae0028eba358814e06caa5a1448002376805294c813201080329968d6a107811210b912e11c806a01b80824da83526e09b4a19185f9020d8ea63b864663e406f044aa5a14480021078d6a39d8076002807e9968d6204c8bae3ae814e06c805294c8dda010842e00c912e11c806a02081b61f381d24ca82d60ee826901ad2be02a806e01a826e72d40ab6d682926ea406b01a806e09b994a7e99fbe7d8936a0f582323178c1a02a8b9631f849a4409fb62038ef909bc6468199bca85b406f76d82a6763406b01b806a763408301d807e39d8bae0028eba358814e06caa5a1448002376841e00c912e11c804210b87ce014a5329968d6a04481b61588082074826ea89826b09a849a6d3426f01481120d483ba4da93be0c6825a64b426b1fb8f4a55d85fa1c885cd06dea5a107811206d936a0d4830d06dd90a6488646644407fa9680021448dcd01dea5a00b807639d81b61f4832a2ecaa5a10780021449f9e1c3807e32f935e0f8835207041b701d832aa969682000851206d83760aa83b29968dcd06dc05201d81b6044824659a825a09a41b741b8ac206d426ba96841e00085126d99e427799d9e01b87223eba3e637387ee9969c9506dc32a2ec827501dc052a96824639d841e14481121f682be09b966a096827e0be83c609a807664f9d7a0d381b632f84dd09fc112014aa5a091826e59a825a0af87da39d841e0008512179a43a063827e216885e0088be909fd9b678e99ba0d182770d5a532249426fa96802d091d96a7c09ec9033cb762b9816d02cc27a1248092483404f00b80021398e3a39a800a016803a013405b00a8439013c02e38e8b020008a3a188804e4878472960a35e1f386029568392392404f1888b9200b8e3a39a8b0239884e62eb802a28e84461f3832a00d85020138be692183920e78e49013c622000802a8d78d2a2d8887a2208a2e2528012231a3721c783963db403b1f383ba00e402f0008a3a00a8ed21398b022e4802e39895e62b295820d18dda373a3521a78e92922914a06c84d2033402f3b495820008ed200a8e1a5a0a04e0dda9961f48b920448dce00b8e5a1a783460d0862d00bc0023b4802a139a04e1f496820dd802e373a9962c08a3a39c805a2d483420cc832a0cb8ade18380b25a4821a013405b2e48b023b4802a016834a78080bf2b18235016ce1a2e48052000802a044a60aa6180fe3ee8bb22d299aa64d83c6a4386461798ff2654402f0008ed21398b9228e8ace5608dce00ba50274c402f3b484e6000802a2b38ada2c08e72014a04e5608dce02c8dda2b596820dd87d22e48a3a0fe858a111805a02f891600ba3523448e92256405b69c80023768d6a00a805a224826e09182ba9d1a34223d8a2109bcb92285821a0d2a895099d76213b405b307856a32291063d1805a153856273b405b6f5805a73642470f1804d00bcb922c08052000802a00b85e6285a546a2540b35608b922c0800228e802a118915202c89168d48e9212c921d08dcc6a2f841c337382aa8daa5d635941a7130818b14f8ef60c4412b9d68bf20d6411f0d6a6660d940570159e65045c1122e787e21c3861503fcac615b40e7036948d038c30e15680e27989e867999b76317a605038c6466869d6a1359d65013c7d6013409b8b08435020db526e886466f340733829821014e4261c5809aa968082910802a045891604a87162c48f82121805214980e2313a3f20a58aca38e87d69bd8b2e9d4a972003405301c80e6) (ReplayFast.packedGroup 6 0x39c8aaaa96a8ea0d28c2e03e8dee2db89722398a562c090ee380805234689a235a811203c807a562810e1bf80da7018fbe091410f5f498225ff842221ca7ed01ec11218c825a097807a201947601391f251f407b01d800685c9c0e859807a83540f301d8dce37683520d0801600a80563998c4e1a78e722aaaa5aa3a834a30b80fa37b8b6e25c8bee8d48b020148d6a0448d66002820a01c825a09780e251094363bc9439038c34a01c807600180f20389c126fc85566cb40f301d8006845a1861559d29038c05201d800604480e28369ce6847a11a074813602a82126a240e301d805664e844a01e9aca863a27274b81e6221407b246a3ce30a8c9a336407301d80067779dca7869b5e7889c8e1558409005c05201d8dce3468ddaa96805604486ee005824600b966a0968aee01e80e23c6825601c895228589fa0bda6b623980de0b0a76a16c8f762ce980501cc0560fa81121cea74e4fe8071038c052091966a2bb811209686ee01583ea1ce8a0e75d89529d38e02637810d01ec016a96802e59a805209186ee01d8dda015805e61f80e201e8e0263780f22839d76043c46248340f3a96802e59a811201d8dda01e8e0a0968dce34689a20158f1a09595f203789520b089fa0bd8f763df88e638490d6933a72662a407b2bb811209680560fa873a1a2a74e40089521258a0e32980de09540171bb805201d8dce3468dda26883520d0834a01583ea00a81121ce8bae3508d3a352800a3ae82b61dc84460828016380846231381aaa3a8b6e239807aa098a0e0f19d76133920e21b80f20438116a54825a2bba74e5cc978e4799889045c73a04b911a3bc8119043c11229da4cea5490ce51e942a51f40f31ce86d24ef80e603ca34e29d94825fea892a71407b0d483422eb8076373800a3ae80160158c4ea3a8b6e2398d3a35081aa39784623808dda014820a111877200a834a0ad8ebe35286ee34689a235a873a043890628583c613383922b7886e01e93be03980f28d3981629d94825c693725f340f301583ea044873a411904a3848ffa257867e5ce85f65e5407b01483c613380563c6834a01d800604480f20458ef204b825a939a76a04f807a4e7412f01d81120c6815e51b946250e94a617d818673e41170448a76562a4cea54863a4338b3a51f40f3014811203c948ea548a7503cc00a1dc80520d280060448116046a95209680f250341170148076044873a04f911a09694b9043c076373800a3528dda28883ba4a940171c3801503fc1121b4831e2dd8192017859d005c076373800a3af8e622b88056350835200a834a0d08bae0ad905e3c6aa5a376805208284461bb8d1a2688d6a0fa8006044873a1f3846292283ba3259c3217c8906005867a04f9002437849603c831a4ef9602933939d03cc07a26099c501ec1e603f40170148d6a01d800604480aa01e80f28719ab2005a1e103cc0f203f99ed03cc1e60749a1501ecd6a00180f201e81e607499fe67e814a15380e501ecd6a00180fe67384e26778c9a3a5807a33440ff0769b1e6c89b360f29b3d03cc07603c9c26707801667440f301d800603c9a8604e9aa503cc1ce742801674440e759196763bc966d01dc056a968525015c006a9680024878056a968075038c3ba9ad40ab12a93bd01dd5823b4406f48697f9015ea5a00180020fe8056a969581015ea5a01b805639780020028e3a2eb802a119844e1c3a3e21f3832a02a8a3a3868e162e4803614080e202c80e60d2872e01d40e738e806e397832a2e48a3a00d802a3868e161408bae00280e202c862240880020148006044a5b63dc83923ee80e603f88c61c7824e043815a0738a05038ca3a1eca9ae0e48a6a96d40b328e800600a8a3228b8852988888234140ab01b800a1c387ce0ca8bae02a80b228c8a2e2e588ee127a8fa2db8c4a92f40b30ca806e00286223978e3a2eb80b2a6b91d62e5849e29f808102cc06e4088e5e01480060448c4a22e86ca2b7829e0e4839e02c80e24b040ab01b800a1c3935e1f38e5e00a80aa61488d641a887a31283a102ac32a01b800a1889022397805204480aa0d283523dc839203988c61c7a46209380f204340e738e8bae91187ea127a4868d740ab01d872ea89a46101dc946231871e3db405701b800a38e800604480760d28466113870e8f88e624179fea18587ce1888faa0b1a36a1548606015857e045802a28c86de2418ab230582067a34077000806e0028e3a014802a04495e6119844e1c3a3e26378e6241787ce1888aa60ca807602a861aa6d8bde2fb8dfa00988662ac81a2231871e04380e688685a5039c33603980f30739d5a2469d55039dbbe19d9c7d02ac11203c877e0ac81ea0778f7216640770ca8a3228baa262e586da3dc8b8d01bce66a96806e5608075020c1a28d74077a96806e8f8aa5a003806e020a21a0d480763b48052000802a04483c63d787caa6580aa8cb8eba2cd8c4a0a89f4a78740ab0038ed201480820f187caa65839201d8f5e0d48342))) (q (q (ReplayFast.packedGroup 6 0x8ae9018c002151405f0008359016c8f69fe4057000805620e9e29015c056767863e7f5405719aa571014c88a2b780ca31e404f000a2a5011c002a38a615010ce8a391403b36ea97628840375dda8565da402f08797c616e97e9005c00200f8406019400701980030058ed200580520028772001843200b952e60897763a0803a000804228985760b9a86201a4003a9680160028faa001843200b97766088e8254b8322014852e0a0801a1dc8002015802a922870ea9495d65f484c633c80d600d403b005aa5a001843200b97766088e8254b8322014852e0a0801a0028772000805600a81121bb86f6289a48aa9495d65f48cf23ea80d6131803718885aa2f987020da402f005aa5a0018432002877238e80522eb805600a873a013805a00b803666c8a263e39a9232390ce3ea803a1bba48a100aa525758cf2011957a2c78e82920854260a40471bb95d6005802a04485f218d86320aba522245961e2e48be2324403b0028772001802e005843201680520138036289832204494fa813961d00dc0520058432013802e01681121a386f617d804201aa4c23fd402f005843201885c1001c00a014805600583ea044873a1f28a260018036587803a013805a09686f617d802e19e403b2b9801601583ea044814266585f609690f61054037001801600287ca289832a38e80520448a3a2e4803a00d805e05099961bc85f6011900201a405f01481120138046400805a1bd85f601a405b00597a1013c01660b404712590de00586222e48e6a2c0832a014802a0448af6a71960247788c609280d20d7864a2bf807202c8501001c0160028faa1f28a260ca877238e8052015800600a81121ce801a0168b022e4803a974862216d805e013977615d86f601a8ff6402902638491761a9872a2a5857e15e856698880461eb406b01583ea044873a19f867a3808b31017c01601480560fa81121ce814270185f6202904a3fea40e8e5405b005801a28980560fa81121a8814287b8eee17d94ba105802f0968aee4008496580400300580560008c4612e40170758016a96807601580063768dce922802e01b805a0af87da0178e023999f9e1188446029405f044966a0148246096805e3fd90026a4908a21391569488b22902955d017c11259a8052091825a01583ea1ce86861a285f21bb806a9278295016cd1a268805201581120028e3a3528eba1f3870e7e7aa4ea948e026a68ab62b886e20f3805a05e8a9e8e8a38217f8b7201e80aa064805e041955502ac5d2603407b03f811201e837e14ba57642ea52501ec112a5480da064405b26880760868e4a01e93be562828900bea5a01d802e139805901bc32a015aa5a10080763738052005800600a80aa0028d3a3528eba038835e01b8b46340406f0ca8056a968016014840201d8dce02a8d3a352800a3ae80e20d78b72a89a9f20b3a48a37689a200a811205e806e10b8c9638080e61b480f203e8ef251e9712479976903ec1125e3949e479973103cc112528988a5cd899e5fc40e73528d1a0148d6a03c80e695d908e3848ffa43380fa04394b292098b903ec0560fa81121ce971a5dc94821bd80f9043c0560fa81121ce8ef25e9810e5d240f3014811203c81160468ef2529973e4799799046d47e5db91e65c5411701480560fa81121ce847695d908e3fe8c8e949811651d946a51690ee17d86ee19f411701583ea044873a3bc946e518810f70180fb17d867d03cc0560fa81121ce80f295d908e3fe8c8e949a58a519948e1bc867d03cc11260194aa62a899e5d0406f05e832a015aa5a0058052100807637380aa34e8d4a0028eba038835e2dcaa2675da48a0168ddea7c87723468dda2688d6a0fa81121ce822e45ea9a617c9a9a355a8263998ae21bb80f201b867a3fd9002384908a95d80e69d3a516382984d039cbca6268ef25fe406f34680fa039810e01b8bca48698b901bc1163bc806d045c0560fa81121ce97a652b989a4ba92e25d2825290c8b0642390923fd902a404867e1ca86a6381848a1238419043c11218e985a3bc985503ec11209680fa718863903ec0fa52a921a52e40fb20881123829f4d03cc1121b4984203c825a7cb40f301583ea044873a19ea50a3fd8e0a384a31e61e40e32ec835609e815695b85fea6940ab0ca8bb2a96805692286ca1008076373805200580aa0d5827a055a352964a5d61f48d661c395d502ac112014824659a825a5a08016015aa2675d895202a87d20dda73a78e40ab00580761c39f9e5758202070407b014807604480aa8e88e4901cc05601d81ca3dc8011005c0763738d1a37689a20d483420d2aa5a0158d6a00a811201480163998c4ea3a869e39c90ee2aa8ae230b8b0203e8a5637b8b6e239897201e966a002820a04380f201c81163bc94ae038966d045c34a014966a002820a01c811252c9676038c252038410f605980e5fe97ce2df882903cd66a04486f21bf80da3ef945d01ec0763738dda0d48342005802a0158e66313869e) (ReplayFast.packedGroup 6 0x14c75a001404f5d387465c0401f1d6873e5ea825a0d8400f003801b0018406069400f3b48e3a003877201f8006007801a6a08e6639886ee2c481320ca81a6058810a0fc948d006c01e3b4801a0238e65006c24a0078ed201f80521bb82ee41780e20168a6e161a50e006804e60a982252397da36aa4ce56d90d6229a3f5016ced2007905e0198e3a016406700798dd016e396024833e01f801e3b48e3a0038f1a2198e622f5850e2a980a688680821fa8b8e02140530078e65013c00e1dc807e161801a60a982252397da279958a93390d641d8f7e56e80de188813a011c15e5df401b01f80063a88e9a296909e42c8e1229980460f19a121f9958a00697d254b97fe6208fa9011ced2003807e04e87ca1888a8e289958a5f4846e521401f3b4807e007870a14380468d78b6a01c80e20428ed28d7807a0928b621298cf238eaa363808bae003977e013805a2c2a32e1ec887a0b880521b0a545016d536608982a092807e2e58e023b48bae00387725f6872e2798942562961e2c0827252383c66bb9a1297f82161bb82de1b38479013d82260a84a63b48cf2a8d8bae003807e04e83b60e486220278faa52387b256297da58784421db888262b40470018192011810a60840470118ed20038eba01f801e1438b963808e3a2eb8eea3bd805a54d804e04e832a0e4862204c89f2092a8ea56286da5878b02921405b0118ef63ba8ed2003807e007850e1dc84a600183725df805a62b8be61f38e160698586196a3f202b405b3bd8eea0dc8ed20038eba34687720608622016948e05a8fa9016c07e2e584a62c483c203d871603c8301011c006011819260a40470068ef2055401f01f8b963b48e3a2eb800e129801e8d780460198a3a2c0914a2148e1629a805a2f982f62d98be208da486a4f8d061b087cd011cb9604c80462d79d3201880b230b83ad019c01e8d78b9601982f623b87960fb40671cb8c4a38785da67a401f3a28a7e01e8a6a0074033051a1b9008c02a00c802294c806501fc8c6022807e18880be038815644e817102fc1a6001816202288c6055a77ea20408b038800e1dc88c6056810a608948e2de977e0228f8a54d408b069810a23198222de815a5238ed20228bae00384a61f2832a289816602fa93e05340bf0598ed200387ca289832a06988c604298222de815a523808a2eb84a602f80ca0eea7b20534167069810a5df8ed200387ca28985f605682de6088156022998a8d78b623a2861a05980be032820a0ee9981059e1f635ca1f9057d48e60895360c88591053e4824358f7e2bd816e580961e0928b2d042c1560578005038c19200140cb3b4808a6628e3a00180ca8d78e8a39caa4e4ff8a260698162055830605983ae5df814e17da22d032ced2022998a38e88c60328bd60698e72398aa4e1c58e1a3138a26062a366068850641a810a8f88622038801a05593420bf95f258740e30018162038418b032808a3b48e3a3988c4e6628061032ced2022998a06780620568ed2022998a231818a01780ca2e4a52e3db418b3b4800e3ae81a2022998a042a3e238e85062eb80060f1838a3588e7600881b219588d6062819305881a5062ced2022998a2318156161818a94381928b741a33b4808a66280a5067ced2022998a38e83ae02c86ca3b4808a0038eba2eb84a60678be61398ed2022998a38e83ae2319d76068a2de873810e055916606241a323181a286f891a70841a30438da2055419f32e83fe8d98b9216f419300387723648cca608977e52397da93390ce4359a9241d99b222d953603783ba188418b9618eea7e5408b23181a62c08b0a001816202281660ea85860469821038c58694380e1057c166062415b90b8ed1055c08a001411b1fe86724fe40bf0238e5e056961e1c58006057816200a81562e48e1a1398a3a046812a0478be602f98ad047ce3a2eb805233c40bf60a8b920478a3a38e800e1dc8faa05a832a02f8d0505acaf654d8282a2e415f1d68eea022415b1c5808e2dd8e021bb811e292800e1dc80061178a26a7c816202281660fc411f0bf8eea02bd996523408f0238e3a3988b128e5905e02b40e316180e23baa4e652140e3136982102bc00e069806a1ac8006058808aa6d861a038861616181660098bde2e5990ea5f9822523a8b219ba951023c45a38e805e023832e3988b128e5823a417800601c80ae28c871e0699ef61909f5502bc1360478b428d784620ef400300080ad04ac00204a411f000811d055c0020db414f00083e5052c00207d41470008451030c0020304143000816904fc002067413b000826104dc00207e40f700080f504cc002985412f0008815046c0029d6411700088f1044c0026d0410f0008c65042c00213f41070009add040c00204040ff000862503ec00207840f300089fd039c00204240e3000890d036c00207f40d70008d75032c00235340b300084c902ac00233d40a7000854901ec0029f940770008af901cc0029c4406f000862901ac0027bb4067)) (q (ReplayFast.packedGroup 5 0x2e5a5320448022007802e29d804aa54946a1d3948d007c01e1d6873e043979e1479631008c436008873e02640370008e3a398aa4e010812d00cc00238e8e62a93a42e002802a2eb8ede8d7aa363738dd61f38e8a3a3a61e7438502047801603e8b622d080aa04a8f720e487b200e402f08389de163400b00f95821018005000c00a000803e00180231d6a831002c0022c28b022ab803e008a4ca002402300b80022c28b0200f800a0008b0200f80221d58005002c0061d6873e00297a900bc02e0008b0200f80061d6873e5ea402f0008b0a2c48b0200f802e001875a1d580c20f181be03b810e5609ca100bc0022c2803e001800b0ea875a1cf811a5e4400300083d2001400300080320028b96045400b00a800200c81962c280a200240032c08b0a00a822203080020c985de00d8dba00b800900dc02a2aba35e34a8b4204f8199000cb0a28f8b02030807602980021dc8dce00a822200f8b022c48b0a2ad8d1a996a9be04880060ea804a1d3803601140330168e5e018804e370a35e3a28031018c32636ea291016c02a2c28b122ab8e3a00f8e66560804e0c9a15a9f48dba1778c762cd8d2a2d8803a1119ede3dc8069013cb0a3739c320528c2e0bd8e7602c40332c080da387400b0028b025608061002cb0a2c08a3e050802a0658b122b88ab638e803e001800a0ea804a1dc80461f283ba04fa9be044804e08a8b72035824a034a48a00c846257d8e02331805a2088bb65fc91e651e4047011874e5dd811a5da406300f8aae2b88b122c2800a019802a06580a201887ca05f81be0f19cad018cb0a00f8aae2b88b12002806600a81960018dd634681221d383de51a40230ca8b122a98bae2e5a15a045802224980b20188dc20258a7e8d740671dc80060ea875a1cf836200797aa5ed8b764fe979293280c25e793ae99589c6545816e1f29709016c00601686f2043a185016c04a29690aa42c90862998896521947e0a39479012d7721d39815010c02a1b285ea9718e3a90b804203e8049010c02a3878bee01083ba448805e07c8136223a5323414033185a42a399a3963989d5211884463c680ea75480c27fa861600f85ea4a281761f58032001966a0958802063864e0118e9a8b4404f8f880fe099800a01380fa1f3404f8f8800e099a5c60028e3a90b800609280fe01387ce0ee813a04f80f207c8b422dc80da943a35e34e99f6069861694c84b637f8cc2380817a296909e384853a1d3875a5bf404f0139719) (ReplayFast.packedGroup 4 0x88c401f2bc889200b8006003801e00c80de008802659a8036006895100dc11a00f40270038b022e480faa93803e000a2321f7826600a9602092a6ee8c3801aa258ff2009861e015401f2bc802e2e696820038f763df9a9242990d62ee801e9338b222c78b162df895259a8a3a2c0914aa938852000826660c828645887ba38a87a688c90b63ac8cce2ec80fa21b8d1a27e8c0e06b8d128c140332bc800200d966a2dda4ce4348c8e00e803209282c27fc8a5900ed66a93390d62248952063838222b40370038b02a93803e477826500cd6822dd803288c90fa21140330ca813100bc99613a402b1eda6ae595401b0068a16003401b006a3e200a80b22e58e76252402b006a15a00340030038002003800600f873e1d683f5008c02e008802a014938d00ac02a00bc0124f340170058ce900acef2008c0120ce401f2bc8b7a6aa4013000800d002c00e095800300c8d4a0008e3a39c8e62a93a42e002802a2eb803e00580da31d86ca67d87ce3858006007803600b8012008402f0e783962b780c606ea532017401301b80b21188dba004401f001800238e8e6200a803200580da67d8e16a938c761f38d422cd86ca3528d3a380a42e0028bae00fa9a274c84b6))))) (q (q (ReplayFast.packedGroup 3 0x34aa5209980162548b7a277801e1bda449009c01a0028cce009aa520994027008800e00f801a0028b0a00b802a59a8b9200982461bd828600c89520898a0e21080ba05440330088af6a7190d63df82ca0928105009d682061801a00280e6a0e802625480b692e402b00889c6003803e006800a033801f1a48245006c01e27389ea254801a008401f2bc889200b9682003801e091803200080e600981020088036099802a50b94ce254801633340372e487120a6a3aaa8f87be0ba4033007824659a8b125a0a42690aaa4e3808ada099958a092830a49580229e683b6009d87e) (ReplayFast.packedGroup 1 0x120028006003803e00098221d39775002c00e006800a00585eaa09823e2868ca20498429005c002008800e006800a2c2803e0098a5e)) (ReplayFast.packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z473:=zu 9 0 [11,1,25] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2452:=zu 47 0 [43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3021:=zl 58 0 [59,56,62,50,26] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  intro h16 h64 h70 h78 h84 h87 h90 h93 h96 h112 h116 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32975 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 25 4 (by decide)),(zp false [17,27,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u84 Z921 84),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u64 Z1640 64),(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [5,20,51] [] 0 0 (by decide)) u70 70) u116 116),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z176,(zb 51 0 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),Z176⟩,⟨Z1113,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1113,Z1113⟩,⟨Z1939,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),Z1939,Z1939⟩,⟨(R Z2781 u126 126),(zp false [6,23,29] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z386,(R (R (zp true [22,47] [16] 1 0 (by decide)) u87 87) u112 112),(zp false [24,29,30] [] 0 0 (by decide)),Z386⟩,⟨Z1261,(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),Z1261,Z1261⟩,⟨Z2081,(zp false [3,6,23] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2946,(zp false [9,24,29] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z612,(R (zp true [47,55] [32] 0 0 (by decide)) u112 112),Z612,Z612⟩,⟨(R Z1434 u20 20),(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [3,39,53] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3319,(R (zp false [15,27,29] [] 0 0 (by decide)) u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 5 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R u84 Z1016 84),(R (R (zp true [11,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1768,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1768,Z1768⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 57 1 (by decide)),(R (zp false [20,30,51] [] 0 0 (by decide)) u116 116),bk65.2.2.1.2.2.1⟩,⟨(R Z1145 u70 70),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z1991 u70 70),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2818,(R (zp false [6,29,51] [] 0 0 (by decide)) u116 116),Z2818,Z2818⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(zp false [24,53,54] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1314,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),Z1314,Z1314⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [9,30,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨(R u78 Z700 78),(zp true [7,11,62] [] 0 0 (by decide)),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1521,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1521,Z1521⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3372,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 37 1 (by decide)),(zp false [18,23,54] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1042,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1042,Z1042⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R Z2651 u20 20),(R (R (zp false [5,51,57] [] 0 0 (by decide)) u70 70) u116 116),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z309,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),(zp false [23,27,30] [] 0 0 (by decide)),Z309⟩,⟨Z1162,(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),Z1162,Z1162⟩,⟨Z2035,(zp false [20,33] [40] 1 0 (by decide)),Z2035,Z2035⟩,⟨Z2846,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z2846,Z2846⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(zp false [29,30,39] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Z1330,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u87 87) u112 112),Z1330,Z1330⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,18,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk45.2.2.2.1.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1576,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u93 93) u96 96),Z1576,Z1576⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [5,15,24] [] 0 0 (by decide)) u16 16) u70 70),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3437,(zp false [17,20,24] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 44 1 (by decide)),(R (zp false [18,39,51] [] 0 0 (by decide)) u116 116),bk65.2.1.1.2.1.2⟩,⟨Z1097,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z1097,Z1097⟩,⟨Z1870,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z1870,Z1870⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,17,30] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z351 u87 87),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R (zp false [23,33,51] [] 0 0 (by decide)) u116 116),(R Z351 u87 87)⟩,⟨Z1217,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z1217,Z1217⟩,⟨Z2057,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z2057,Z2057⟩,⟨Z2876,(R (zp false [9,18,51] [] 0 0 (by decide)) u116 116),Z2876,Z2876⟩⟩,⟨⟨(R Z586 u16 16),(zp true [35,62] [32] 0 1 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),(R Z586 u16 16)⟩,⟨Z1392,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u96 96) u126 126),Z1392,Z1392⟩,⟨bk107.1.2.2.1.1,(zp false [3,27,29] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3258 u128 128),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z814 78),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1592,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u93 93) u126 126),Z1592,Z1592⟩,⟨bk49.1.1.1.2.1,(R (R (zp false [5,17,51] [] 0 0 (by decide)) u70 70) u116 116),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3505,(zp false [17,23,53] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 26 2 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨Z936,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z936,Z936⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u113 Z2521 113),(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z180,(zb 51 4 (by decide)),(zp false [20,27,29] [] 0 0 (by decide)),Z180⟩,⟨Z1123,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1123,Z1123⟩,⟨Z1956,(zp false [6,17] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨(R Z2785 u126 126),(R (zp false [6,23,51] [] 0 0 (by decide)) u116 116),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z397,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),(zp false [24,29,54] [] 0 0 (by decide)),Z397⟩,⟨Z1278,(R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u90 90) u112 112),Z1278,Z1278⟩,⟨Z2088,(zp false [3,6,39] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨(R Z2972 u60 60),(zp false [9,24,57] [] 0 0 (by decide)),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z616,(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),Z616,Z616⟩,⟨(R u124 Z1449 124),(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 bk107.2.2.1.1.1 124),(R (zp false [5,6,9] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z3324,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 31 4 (by decide)),(zp false [17,54,57] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R u84 Z1021 84),(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1775,(zp true [35,38,62] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 8 (by decide)),(R (zp false [20,51,54] [] 0 0 (by decide)) u116 116),bk65.2.2.1.1.1⟩,⟨Z1150,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1150,Z1150⟩,⟨(R Z1995 u70 70),(zp false [17,30] [46] 0 1 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2830,(R (zp false [6,30,51] [] 0 0 (by decide)) u116 116),Z2830,Z2830⟩⟩,⟨⟨Z473,(R (R (zp true [28,31] [16] 1 0 (by decide)) u93 93) u96 96),(zp false [27,29,39] [] 0 0 (by decide)),Z473⟩,⟨Z1318,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u87 87) u96 96) u126 126),Z1318,Z1318⟩,⟨Z2176,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,⟨bk107.2.2.2.2.2.1,(zp false [9,39,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z713 78),(zp true [7,14,62] [] 0 0 (by decide)),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1528,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z1528,Z1528⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,9,18] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3380,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 38 2 (by decide)),(zp false [18,24,39] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1063,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z1063,Z1063⟩,⟨Z1837,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),Z1837,Z1837⟩,⟨Z2681,(zp false [6,9,29] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z320,(R (zp true [7,61] [16] 1 0 (by decide)) u126 126),(zp false [23,29,30] [] 0 0 (by decide)),Z320⟩,⟨Z1166,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z1166,Z1166⟩,⟨Z2044,(zp false [20,54] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨(R u64 Z2851 64),(zp false [9,17,24] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),(zp false [29,30,57] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1361,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z1361,Z1361⟩,⟨bk43.1.2.2.1.1,(zp false [3,20,30] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R (R Z3153 u93 93) u126 126),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z756,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z756,Z756⟩,⟨Z1580,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u93 93) u126 126),Z1580,Z1580⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3463,(zp false [17,20,33] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,(zb 47 1 (by decide)),(zp false [18,54,57] [] 0 0 (by decide)),Z141⟩,⟨Z1101,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1101,Z1101⟩,⟨Z1885,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u112 112) u126 126),Z1885,Z1885⟩,⟨Z2755,(zp false [6,18,27] [] 0 0 (by decide)),Z2755,Z2755⟩⟩,⟨⟨Z356,(R (zp true [21,31] [16] 0 0 (by decide)) u96 96),(zp false [23,39,54] [] 0 0 (by decide)),Z356⟩,⟨(R Z1224 u20 20),(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2061,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z2061,Z2061⟩,⟨(R Z2889 u116 116),(zp false [9,20,33] [] 0 0 (by decide)),(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [37,62] [32] 0 1 (by decide)),(zp false [30,33,57] [] 0 0 (by decide)),(R Z590 u16 16)⟩,⟨Z1404,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u112 112),Z1404,Z1404⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3266 64),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,35,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u49 Z2505 49),(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3521,(zp false [17,24,29] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 27 3 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R Z958 u20 20),(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1742,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u112 112) u126 126),Z1742,Z1742⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z185,(zb 53 2 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),Z185⟩,⟨Z1130,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1130,Z1130⟩,⟨Z1965,(zp false [6,24] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨Z2793,(zp false [6,24,54] [] 0 0 (by decide)),Z2793,Z2793⟩⟩,⟨⟨(R Z403 u70 70),(R (R (zp true [25,47] [16] 1 0 (by decide)) u90 90) u112 112),(zp false [24,30,53] [] 0 0 (by decide)),(R Z403 u70 70)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R Z2097 u112 112),(zp false [3,9,20] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2999,(zp false [9,27,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1471,(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),Z1471,Z1471⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3328,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 1 (by decide)),(zp false [18,20,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u84 Z1029 84),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1780,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1780,Z1780⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z268 u14 14),(zb 61 1 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨Z1154,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1154,Z1154⟩,⟨Z2018,(zp false [18,29] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨(R Z2838 u87 87),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [28,55] [16] 1 0 (by decide)) u93 93),(zp false [27,30,39] [] 0 0 (by decide)),(R Z484 u14 14)⟩,⟨Z1322,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u112 112),Z1322,Z1322⟩,⟨Z2197,(zp false [3,17,29] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u78 Z720 78),(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1537,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1537,Z1537⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3399,(zp false [17,18,23] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 41 1 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1078,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1078,Z1078⟩,⟨Z1850,(zp true [38,41,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.2.1.2.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z331,(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),(zp false [23,29,53] [] 0 0 (by decide)),Z331⟩,⟨Z1203,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1203,Z1203⟩,⟨Z2049,(zp false [23,30] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨(R u64 Z2855 64),(zp false [9,17,33] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),(zp false [29,33,54] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨Z1375,(R (R (R (zp true [25,28,47] [] 0 0 (by decide)) u90 90) u93 93) u112 112),Z1375,Z1375⟩,⟨(R u43 Z2225 43),(zp false [3,23,30] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3174 64),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z772,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z772,Z772⟩,⟨Z1584,(R (zp true [28,38,62] [] 0 0 (by decide)) u93 93),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3489,(zp false [17,20,57] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(m.conC 10 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),(R Z162 u20 20)⟩,⟨Z1105,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u87 87) u112 112),Z1105,Z1105⟩,⟨(R Z1889 u116 116),(zp false [3,39] [40] 1 0 (by decide)),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨Z2760,(zp false [6,18,54] [] 0 0 (by decide)),Z2760,Z2760⟩⟩,⟨⟨Z363,(zp true [21,37] [16] 1 0 (by decide)),(R (zp false [23,51,57] [] 0 0 (by decide)) u116 116),Z363⟩,⟨(R u84 Z1240 84),(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2065,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z2065,Z2065⟩,⟨bk49.2.2.2.1.2.1,(zp false [9,23,29] [] 0 0 (by decide)),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩⟩,⟨⟨Z597,(R (zp true [41,47] [16] 0 0 (by decide)) u112 112),(R (zp false [33,51,57] [] 0 0 (by decide)) u116 116),Z597⟩,⟨Z1410,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u90 90) u112 112),Z1410,Z1410⟩,⟨Z2242,(zp false [3,29,54] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u64 Z3273 64),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3547,(zp false [17,24,53] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 28 4 (by decide)),(zp false [17,30,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u84 Z970 84),(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1749,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),Z1749,Z1749⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z194,(m.conC 3 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u116 116),Z194⟩,⟨Z1139,(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),Z1139,Z1139⟩,⟨Z1981,(zp false [9,20] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨Z2808,(zp false [6,27,54] [] 0 0 (by decide)),Z2808,Z2808⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(zp false [24,39,53] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1310,(R (R (R (zp true [22,28,61] [] 0 0 (by decide)) u87 87) u93 93) u126 126),Z1310,Z1310⟩,⟨(R Z2101 u112 112),(zp false [3,9,57] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R Z3021 u60 60),(zp false [9,29,53] [] 0 0 (by decide)),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [7,11,35] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1489,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z1489,Z1489⟩,⟨(R u45 Z2312 45),(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3352,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 35 1 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R (zp true [11,28,61] [] 0 0 (by decide)) u93 93) u126 126),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z272 u14 14),(zb 61 5 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨Z1158,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1158,Z1158⟩,⟨Z2025,(zp false [20,27] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨(R u64 Z2842 64),(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R (zp false [27,51,53] [] 0 0 (by decide)) u116 116),(R u78 Z498 78)⟩,⟨Z1326,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Z1326,Z1326⟩,⟨Z2203,(zp false [3,18,20] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨Z724,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z724,Z724⟩,⟨Z1572,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u93 93) u96 96),Z1572,Z1572⟩,⟨Z2329,(R (R (zp false [5,9,51] [] 0 0 (by decide)) u70 70) u116 116),Z2329,Z2329⟩,⟨Z3418,(zp false [17,18,39] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 5 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨(R Z1093 u93 93),(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1862,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z1862,Z1862⟩,⟨bk113.2.2.2.1.1,(zp false [6,17,18] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z347 u87 87),(zp true [11,62] [32] 0 1 (by decide)),(R (zp false [23,30,51] [] 0 0 (by decide)) u116 116),(R Z347 u87 87)⟩,⟨Z1210,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z1210,Z1210⟩,⟨Z2053,(zp false [29,53] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨Z2859,(zp false [9,18,20] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z559,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(zp false [29,39,54] [] 0 0 (by decide)),Z559⟩,⟨Z1387,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u90 90) u96 96),Z1387,Z1387⟩,⟨bk107.2.1.1.1.1,(zp false [3,23,57] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3237,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z3237,Z3237⟩⟩,⟨⟨Z776,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z776,Z776⟩,⟨Z1588,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u112 112),Z1588,Z1588⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3496,(zp false [17,23,30] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 48 2 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),(R Z167 u20 20)⟩,⟨Z1109,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z1109,Z1109⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2772,(zp false [6,20,39] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z372,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(zp false [24,27,39] [] 0 0 (by decide)),Z372⟩,⟨Z1254,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z1254,Z1254⟩,⟨Z2069,(zp false [3,6,9] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [9,23,51] [] 0 0 (by decide)) u116 116),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z605,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(zp false [39,53,54] [] 0 0 (by decide)),Z605⟩,⟨Z1414,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u90 90) u112 112),Z1414,Z1414⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,30,51] [] 0 0 (by decide)) u116 116),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 Z3280 64),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z905 u20 20),(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u64 Z1632 64),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3557,(zp false [17,27,30] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 25 5 (by decide)),(zp false [17,27,57] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R u84 Z922 84),(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u64 Z1643 64),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R u84 Z177 84),(zb 51 1 (by decide)),(zp false [20,24,33] [] 0 0 (by decide)),(R u84 Z177 84)⟩,⟨Z1114,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1114,Z1114⟩,⟨Z1943,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),Z1943,Z1943⟩,⟨(R Z2782 u126 126),(zp false [6,23,30] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z387,(R (R (zp true [22,47] [32] 0 1 (by decide)) u87 87) u112 112),(zp false [24,29,39] [] 0 0 (by decide)),Z387⟩,⟨Z1266,(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),Z1266,Z1266⟩,⟨Z2082,(zp false [3,6,29] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2964,(zp false [9,24,30] [] 0 0 (by decide)),Z2964,Z2964⟩⟩,⟨⟨Z613,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),Z613,Z613⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨bk107.2.1.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3320,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 31 0 (by decide)),(zp false [17,39,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R u84 Z1017 84),(R (R (zp true [11,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1769,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1769,Z1769⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [5,27,51] [] 0 0 (by decide)) u70 70) u116 116),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 57 2 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨(R Z1146 u70 70),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1992 u70 70),(zp false [17,20] [40] 1 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2819,(zp false [6,29,53] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z455,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),(zp false [24,54,57] [] 0 0 (by decide)),Z455⟩,⟨Z1315,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u96 96),Z1315,Z1315⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.1.1,(zp false [9,30,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z703 78),(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1523,(zp true [26,38,62] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,6,57] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3373,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 37 3 (by decide)),(zp false [18,23,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1044,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1044,Z1044⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R (R Z2652 u20 20) u60 60),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z310,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),(zp false [23,27,33] [] 0 0 (by decide)),Z310⟩,⟨Z1163,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1163,Z1163⟩,⟨Z2038,(zp false [20,39] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨Z2847,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2847,Z2847⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R (zp false [29,30,51] [] 0 0 (by decide)) u116 116),bk43.1.1.1.1.2.2⟩,⟨Z1332,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u87 87) u126 126),Z1332,Z1332⟩,⟨bk43.2.1.1.1.1,(zp false [3,20,23] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u116 116),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z750,(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),Z750,Z750⟩,⟨Z1577,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u93 93) u126 126),Z1577,Z1577⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u70 70),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3439,(zp false [17,20,27] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 44 4 (by decide)),(zp false [18,39,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1098,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1098,Z1098⟩,⟨Z1874,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z1874,Z1874⟩,⟨Z2734,(zp false [6,17,33] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(zp false [23,33,57] [] 0 0 (by decide)),(R Z352 u87 87)⟩,⟨Z1221,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1221,Z1221⟩,⟨Z2058,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),Z2058,Z2058⟩,⟨Z2882,(zp false [9,20,24] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(zp false [30,33,39] [] 0 0 (by decide)),(R Z587 u16 16)⟩,⟨Z1397,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u90 90) u96 96),Z1397,Z1397⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,27,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3260 u128 128),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1594,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1594,Z1594⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3506,(zp false [17,23,54] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 26 4 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u116 116),bk1.1.1.2.2.2.1⟩,⟨Z953,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),Z953,Z953⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2522,(R (zp false [5,23,29] [] 0 0 (by decide)) u70 70),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z181 84),(zb 51 5 (by decide)),(zp false [20,27,33] [] 0 0 (by decide)),(R u84 Z181 84)⟩,⟨Z1125,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z1125,Z1125⟩,⟨Z1959,(zp false [6,20] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨(R Z2786 u126 126),(zp false [6,24,27] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z399,(R (R (zp true [25,31] [16] 1 0 (by decide)) u90 90) u96 96),(zp false [24,29,57] [] 0 0 (by decide)),Z399⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R (zp true [22,25,55] [] 0 0 (by decide)) u87 87) u90 90),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2091,(zp false [3,6,57] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨(R u124 Z2975 124),(zp false [9,27,30] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z617,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z617,Z617⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u70 70),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3325,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,(zb 31 5 (by decide)),(zp false [18,20,24] [] 0 0 (by decide)),Z35⟩,⟨(R u84 Z1023 84),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1776,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1776,Z1776⟩,⟨Z2575,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u116 116),Z2575,Z2575⟩⟩,⟨⟨(R Z244 u70 70),(m.conC 0 (by decide)),(R (zp false [20,51,57] [] 0 0 (by decide)) u116 116),(R Z244 u70 70)⟩,⟨Z1151,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1151,Z1151⟩,⟨Z1996,(zp false [17,53] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R Z2835 u87 87),(zp false [6,33,39] [] 0 0 (by decide)),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z474,(R (R (zp true [28,31] [32] 0 1 (by decide)) u93 93) u96 96),(R (zp false [27,29,51] [] 0 0 (by decide)) u116 116),Z474⟩,⟨Z1319,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u96 96),Z1319,Z1319⟩,⟨Z2177,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,⟨bk107.2.2.1.2.2.1,(zp false [9,39,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z716 78),(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1530,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1530,Z1530⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3382,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 3 (by decide)),(R (zp false [18,24,51] [] 0 0 (by decide)) u116 116),bk65.1.2.1.1.2.1⟩,⟨Z1064,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1064,Z1064⟩,⟨Z1841,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1841,Z1841⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,9,30] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z326,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),(zp false [23,29,33] [] 0 0 (by decide)),Z326⟩,⟨Z1167,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z1167,Z1167⟩,⟨Z2046,(zp false [20,57] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2852,(zp false [9,17,27] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),(zp false [29,33,39] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1362,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u90 90) u112 112),Z1362,Z1362⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u64 Z3169 64),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z758,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z758,Z758⟩,⟨Z1581,(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),Z1581,Z1581⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3464,(zp false [17,20,39] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z146,(zb 47 2 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),Z146⟩,⟨Z1102,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1102,Z1102⟩,⟨(R Z1886 u116 116),(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨Z2756,(zp false [6,18,29] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨Z357,(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),(zp false [23,39,57] [] 0 0 (by decide)),Z357⟩,⟨(R Z1226 u20 20),(zp true [21,35,37] [] 0 0 (by decide)),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2062,(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),Z2062,Z2062⟩,⟨(R (R Z2891 u116 116) u128 128),(R (zp false [9,20,51] [] 0 0 (by decide)) u116 116),(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(zp false [30,39,57] [] 0 0 (by decide)),(R Z591 u16 16)⟩,⟨Z1407,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1407,Z1407⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 Z3267 64),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,35,38] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R Z1621 u93 93) u96 96),(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3525,(zp false [17,24,30] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 28 0 (by decide)),(zp false [17,30,33] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R Z959 u20 20),(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1745,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u96 96) u112 112),Z1745,Z1745⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u116 116),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z186 84),(zb 53 4 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),(R u84 Z186 84)⟩,⟨Z1132,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1132,Z1132⟩,⟨Z1970,(zp false [6,29] [40] 1 0 (by decide)),Z1970,Z1970⟩,⟨Z2795,(zp false [6,27,29] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z404,(R (R (zp true [25,47] [32] 0 1 (by decide)) u90 90) u112 112),(zp false [24,30,57] [] 0 0 (by decide)),Z404⟩,⟨(R Z1306 u93 93),(R (R (zp true [22,26,61] [] 0 0 (by decide)) u87 87) u126 126),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2098,(zp false [3,9,23] [] 0 0 (by decide)),Z2098,Z2098⟩,⟨bk43.2.2.1.2.2.2,(zp false [9,27,57] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1477,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1477,Z1477⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3337,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 2 (by decide)),(zp false [18,23,24] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u84 Z1032 84),(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1781,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z1781,Z1781⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [5,30,33] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z269 u14 14),(m.conC 7 (by decide)),(zp false [23,24,33] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨Z1155,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1155,Z1155⟩,⟨Z2020,(zp false [18,30] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨(R Z2839 u87 87),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 Z486 78),(R (R (zp true [28,61] [16] 1 0 (by decide)) u93 93) u126 126),(R (zp false [27,33,51] [] 0 0 (by decide)) u116 116),(R u78 Z486 78)⟩,⟨Z1323,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u87 87) u126 126),Z1323,Z1323⟩,⟨Z2198,(zp false [3,17,39] [] 0 0 (by decide)),Z2198,Z2198⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(zp true [7,21,62] [] 0 0 (by decide)),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R Z1540 u14 14),(R (R (zp true [28,31,35] [] 0 0 (by decide)) u93 93) u96 96),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,9,30] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3412,(zp false [17,18,29] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 41 2 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R (R Z1089 u87 87) u93 93),(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1853,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1853,Z1853⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z333,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(zp false [23,29,54] [] 0 0 (by decide)),Z333⟩,⟨Z1204,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1204,Z1204⟩,⟨Z2050,(zp false [23,54] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨Z2856,(zp false [9,17,39] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [31,61] [32] 0 0 (by decide)) u96 96) u126 126),(zp false [29,33,57] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1381,(R (R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u93 93) u126 126),Z1381,Z1381⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3176,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z3176,Z3176⟩⟩,⟨⟨Z773,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z773,Z773⟩,⟨Z1585,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3491,(zp false [17,23,24] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 47 5 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),(R Z164 u20 20)⟩,⟨Z1106,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1106,Z1106⟩,⟨Z1890,(zp false [3,39] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨Z2763,(zp false [6,20,27] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z365,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),(zp false [23,53,54] [] 0 0 (by decide)),Z365⟩,⟨Z1243,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1243,Z1243⟩,⟨Z2066,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z2066,Z2066⟩,⟨bk49.2.2.2.1.1,(zp false [9,23,30] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z599,(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),(R (zp false [39,51,53] [] 0 0 (by decide)) u116 116),Z599⟩,⟨Z1411,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),Z1411,Z1411⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,29,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 Z3274 64),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u116 116),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,37,38] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1626,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1626,Z1626⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,18,57] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3550,(zp false [17,24,54] [] 0 0 (by decide)),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 29 0 (by decide)),(R (zp false [17,33,51] [] 0 0 (by decide)) u116 116),bk65.1.1.2.1.2.2⟩,⟨(R u84 Z971 84),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1754,(zp true [35,37,38] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 54 5 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨(R Z1142 u70 70),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1983,(zp false [9,30] [46] 0 1 (by decide)),Z1983,Z1983⟩,⟨Z2809,(zp false [6,29,30] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),(zp false [24,39,57] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1311,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u93 93),Z1311,Z1311⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [9,29,57] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1490,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1490,Z1490⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [5,6,33] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3353,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 35 2 (by decide)),(zp false [18,23,33] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R (R u84 Z1039 84) u116 116),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨bk107.1.1.2.1.2.2,(zp true [37,38,55] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [5,39,51] [] 0 0 (by decide)) u70 70) u116 116),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z273 u14 14),(zb 62 0 (by decide)),(zp false [23,24,54] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨Z1159,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z1159,Z1159⟩,⟨Z2026,(zp false [20,29] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z2843,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(R (zp false [27,51,54] [] 0 0 (by decide)) u116 116),(R u78 Z503 78)⟩,⟨Z1327,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u87 87) u126 126),Z1327,Z1327⟩,⟨Z2204,(zp false [3,18,23] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1573,(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u96 96) u112 112),Z1573,Z1573⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u70 70),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3432,(R (zp false [17,18,51] [] 0 0 (by decide)) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 42 0 (by decide)),(zp false [18,30,33] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R (R Z1094 u87 87) u93 93),(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1863,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z1863,Z1863⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,17,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z348,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(zp false [23,30,54] [] 0 0 (by decide)),Z348⟩,⟨Z1211,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),Z1211,Z1211⟩,⟨Z2054,(zp false [30,33] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨(R u64 Z2860 64),(zp false [9,18,23] [] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z565,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R (zp false [29,51,53] [] 0 0 (by decide)) u116 116),Z565⟩,⟨Z1388,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),Z1388,Z1388⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,24,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3250,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Z3250,Z3250⟩⟩,⟨⟨(R u78 Z804 78),(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1589,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112) u126 126),Z1589,Z1589⟩,⟨(R u64 Z2452 64),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3498,(zp false [17,23,33] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z172,(zb 48 3 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),Z172⟩,⟨Z1110,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1110,Z1110⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2773,(R (zp false [6,20,51] [] 0 0 (by decide)) u116 116),Z2773,Z2773⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),(zp false [24,27,53] [] 0 0 (by decide)),(R Z375 u16 16)⟩,⟨Z1255,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1255,Z1255⟩,⟨Z2076,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2076,Z2076⟩,⟨bk113.2.2.2.2.1.2,(zp false [9,23,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z607,(zp true [41,62] [32] 0 1 (by decide)),(R (zp false [51,53,54] [] 0 0 (by decide)) u116 116),Z607⟩,⟨Z1416,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),Z1416,Z1416⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,30,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u64 Z3284 64),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z906 u20 20),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u64 Z1634 64),(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3563,(zp false [17,27,33] [] 0 0 (by decide)),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 26 0 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u84 Z925 84),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1646 u16 16),(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z178,(zb 51 2 (by decide)),(R (zp false [20,24,51] [] 0 0 (by decide)) u116 116),Z178⟩,⟨Z1115,(zp true [14,26,62] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1946,(zp false [6,9] [40] 1 0 (by decide)),Z1946,Z1946⟩,⟨Z2783,(zp false [6,23,33] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨Z388,(R (R (zp true [22,61] [16] 1 0 (by decide)) u87 87) u126 126),(R (zp false [24,29,51] [] 0 0 (by decide)) u116 116),Z388⟩,⟨Z1275,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1275,Z1275⟩,⟨Z2085,(zp false [3,6,30] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨Z2965,(zp false [9,24,39] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z614,(R (R (zp true [47,61] [16] 1 0 (by decide)) u112 112) u126 126),Z614,Z614⟩,⟨(R u84 Z1447 84),(R (R (zp true [26,28,61] [] 0 0 (by decide)) u93 93) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [3,39,57] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z3321,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 31 1 (by decide)),(R (zp false [17,51,54] [] 0 0 (by decide)) u116 116),bk65.1.1.2.2.1.2⟩,⟨(R u84 Z1018 84),(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1772,(zp true [35,38,55] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 2 (by decide)),(R (zp false [20,33,51] [] 0 0 (by decide)) u116 116),bk65.2.2.2.1.1⟩,⟨(R Z1147 u70 70),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1993 u70 70),(zp false [17,23] [40] 1 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2821,(zp false [6,29,54] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z459,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(zp false [27,29,30] [] 0 0 (by decide)),Z459⟩,⟨Z1316,(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u96 96) u112 112),Z1316,Z1316⟩,⟨Z2155,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [9,33,51] [] 0 0 (by decide)) u116 116),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z709 78),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1524,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1524,Z1524⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u16 16) u70 70),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3375,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 0 (by decide)),(zp false [18,24,29] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1056,(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),Z1056,Z1056⟩,⟨bk107.1.2.1.1.1,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R (R Z2653 u20 20) u60 60),(zp false [6,9,23] [] 0 0 (by decide)),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z315,(R (zp true [7,47] [16] 1 0 (by decide)) u112 112),(R (zp false [23,27,51] [] 0 0 (by decide)) u116 116),Z315⟩,⟨Z1164,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1164,Z1164⟩,⟨Z2041,(R (zp false [20,51] [40] 1 0 (by decide)) u116 116),Z2041,Z2041⟩,⟨(R u64 Z2849 64),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(zp false [29,30,53] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1333,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u126 126),Z1333,Z1333⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,20,27] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z753,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z753,Z753⟩,⟨Z1578,(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),Z1578,Z1578⟩,⟨bk45.2.1.2.1.2.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u70 70),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3460,(zp false [17,20,29] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 4 (by decide)),(R (zp false [18,51,54] [] 0 0 (by decide)) u116 116),bk65.2.1.1.1.2.1⟩,⟨Z1099,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1099,Z1099⟩,⟨Z1876,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u126 126),Z1876,Z1876⟩,⟨Z2748,(zp false [6,17,39] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z353,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R (zp false [23,39,51] [] 0 0 (by decide)) u116 116),Z353⟩,⟨(R Z1222 u20 20),(R (zp true [21,31,55] [] 0 0 (by decide)) u96 96),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2059,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u70 70),Z2059,Z2059⟩,⟨(R (R Z2887 u116 116) u128 128),(zp false [9,20,27] [] 0 0 (by decide)),(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [37,61] [16] 1 0 (by decide)) u126 126),(R (zp false [30,33,51] [] 0 0 (by decide)) u116 116),(R Z588 u16 16)⟩,⟨Z1398,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u90 90) u112 112),Z1398,Z1398⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,27,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z3261 u128 128),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1617,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1617,Z1617⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3517,(zp false [17,23,57] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 27 0 (by decide)),(zp false [17,29,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z954,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),Z954,Z954⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u84 Z183 84),(zb 53 0 (by decide)),(R (zp false [20,27,51] [] 0 0 (by decide)) u116 116),(R u84 Z183 84)⟩,⟨Z1126,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1126,Z1126⟩,⟨Z1962,(zp false [6,23] [40] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2787,(zp false [6,24,30] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z400 u70 70),(R (R (zp true [25,31] [32] 0 1 (by decide)) u90 90) u96 96),(zp false [24,30,39] [] 0 0 (by decide)),(R Z400 u70 70)⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u87 87) u90 90) u126 126),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2094,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z2094,Z2094⟩,⟨(R u124 Z2986 124),(zp false [9,27,33] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z618,(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),Z618,Z618⟩,⟨Z1467,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1467,Z1467⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3326,(R (zp false [15,27,54] [] 0 0 (by decide)) u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 11 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R u84 Z1026 84),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1778,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z1778,Z1778⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z251,(m.conC 1 (by decide)),(zp false [23,24,27] [] 0 0 (by decide)),Z251⟩,⟨Z1152,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1152,Z1152⟩,⟨Z2006,(zp false [17,54] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2836 u87 87),(zp false [6,39,53] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z475,(R (R (zp true [28,47] [16] 1 0 (by decide)) u93 93) u112 112),(zp false [27,29,53] [] 0 0 (by decide)),Z475⟩,⟨Z1320,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u87 87) u112 112),Z1320,Z1320⟩,⟨Z2178,(zp false [3,17,20] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R u124 Z3082 124),(R (zp false [9,51,57] [] 0 0 (by decide)) u116 116),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(zp true [7,21,37] [] 0 0 (by decide)),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1532,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1532,Z1532⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3392,(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 38 4 (by decide)),(zp false [18,24,54] [] 0 0 (by decide)),(R Z87 u70 70)⟩,⟨Z1065,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1065,Z1065⟩,⟨Z1844,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1844,Z1844⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,9,39] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z328,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(zp false [23,29,39] [] 0 0 (by decide)),Z328⟩,⟨Z1168,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1168,Z1168⟩,⟨Z2047,(zp false [23,29] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨Z2853,(zp false [9,17,29] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),(R (zp false [29,33,51] [] 0 0 (by decide)) u116 116),bk107.1.1.1.1.2.2⟩,⟨Z1365,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z1365,Z1365⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u64 Z3171 64),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z764,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),Z764,Z764⟩,⟨Z1582,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u93 93) u112 112),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u70 70),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3465,(R (zp false [17,20,51] [] 0 0 (by decide)) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,(zb 47 3 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),Z152⟩,⟨Z1103,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1103,Z1103⟩,⟨(R Z1887 u116 116),(zp false [3,17] [40] 1 0 (by decide)),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2757,(zp false [6,18,30] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z359,(R (zp true [21,31] [32] 0 0 (by decide)) u96 96),(R (zp false [23,51,53] [] 0 0 (by decide)) u116 116),Z359⟩,⟨(R Z1227 u20 20),(zp true [21,35,41] [] 0 0 (by decide)),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2063,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z2063,Z2063⟩,⟨(R (R Z2892 u116 116) u128 128),(zp false [9,23,24] [] 0 0 (by decide)),(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨Z592,(R (zp true [38,61] [16] 1 0 (by decide)) u126 126),(R (zp false [33,39,51] [] 0 0 (by decide)) u116 116),Z592⟩,⟨Z1408,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u90 90) u112 112),Z1408,Z1408⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u116 116),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 Z3268 64),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,18,33] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3545,(zp false [17,24,33] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 28 1 (by decide)),(zp false [17,30,39] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R Z960 u20 20),(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1746,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),Z1746,Z1746⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R u84 Z187 84),(zb 53 5 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),(R u84 Z187 84)⟩,⟨Z1134,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1134,Z1134⟩,⟨Z1972,(zp false [6,30] [46] 0 1 (by decide)),Z1972,Z1972⟩,⟨Z2797,(zp false [6,27,33] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R Z405 u70 70),(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),(R (zp false [24,33,51] [] 0 0 (by decide)) u116 116),(R Z405 u70 70)⟩,⟨Z1308,(R (R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u93 93) u96 96),Z1308,Z1308⟩,⟨(R Z2099 u112 112),(zp false [3,9,24] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨bk43.2.2.2.2.2.1,(zp false [9,29,30] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1487,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1487,Z1487⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,6,24] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3339,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 33 4 (by decide)),(zp false [18,23,27] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R u84 Z1036 84),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1782,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),Z1782,Z1782⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [5,30,51] [] 0 0 (by decide)) u70 70) u116 116),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z270,(zb 61 2 (by decide)),(zp false [23,24,39] [] 0 0 (by decide)),Z270⟩,⟨Z1156,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1156,Z1156⟩,⟨Z2021,(zp false [20,23] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2840,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [28,61] [32] 0 1 (by decide)) u93 93) u126 126),(R (zp false [27,39,51] [] 0 0 (by decide)) u116 116),(R u78 Z492 78)⟩,⟨Z1324,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u87 87) u126 126),Z1324,Z1324⟩,⟨Z2201,(zp false [3,17,54] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R (R u124 Z3101 124) u128 128),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R (zp true [7,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R Z1545 u14 14),(R (R (zp true [28,31,37] [] 0 0 (by decide)) u93 93) u96 96),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3413,(zp false [17,18,30] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 41 3 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u116 116),bk1.2.1.1.2.1.2⟩,⟨(R (R Z1090 u87 87) u93 93),(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1856,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1856,Z1856⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z335,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),(zp false [23,29,57] [] 0 0 (by decide)),Z335⟩,⟨Z1205,(R (R (zp true [21,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1205,Z1205⟩,⟨Z2051,(zp false [24,30] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨(R u64 Z2857 64),(zp false [9,17,53] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),(R (zp false [29,39,51] [] 0 0 (by decide)) u116 116),bk107.1.1.1.2.2.1⟩,⟨Z1382,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u90 90) u96 96),Z1382,Z1382⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3183,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),Z3183,Z3183⟩⟩,⟨⟨Z774,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z774,Z774⟩,⟨Z1586,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u93 93) u126 126),Z1586,Z1586⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3493,(zp false [17,23,27] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 48 0 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),(R Z165 u20 20)⟩,⟨Z1107,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1107,Z1107⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2764,(zp false [6,20,29] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z366,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),(zp false [23,54,57] [] 0 0 (by decide)),Z366⟩,⟨(R u84 Z1246 84),(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2067,(R (zp false [3,5,54] [] 0 0 (by decide)) u70 70),Z2067,Z2067⟩,⟨bk113.2.2.2.1.2.2,(zp false [9,23,33] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z602,(R (zp true [41,47] [32] 0 0 (by decide)) u112 112),(R (zp false [39,51,54] [] 0 0 (by decide)) u116 116),Z602⟩,⟨Z1412,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u90 90) u112 112),Z1412,Z1412⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 Z3278 64),(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z883,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z883,Z883⟩,⟨Z1627,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u112 112),Z1627,Z1627⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3553,(zp false [17,24,57] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 29 2 (by decide)),(zp false [17,33,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u84 Z972 84),(R (R (zp true [11,22,47] [] 0 0 (by decide)) u87 87) u112 112),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1755,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1755,Z1755⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [5,24,51] [] 0 0 (by decide)) u70 70) u116 116),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 9 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1143,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1143,Z1143⟩,⟨Z1986,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1986,Z1986⟩,⟨Z2815,(zp false [6,29,33] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(R (zp false [24,51,54] [] 0 0 (by decide)) u116 116),bk65.2.2.2.2.1.2⟩,⟨Z1312,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u87 87) u96 96),Z1312,Z1312⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [9,30,33] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,11,55] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1519,(zp true [26,38,41] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3357,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 35 5 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R (R u84 Z1040 84) u116 116),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2626 u116 116),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z300,(m.conC 6 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),Z300⟩,⟨Z1160,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u87 87) u112 112),Z1160,Z1160⟩,⟨Z2028,(zp false [20,30] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨Z2844,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z2844,Z2844⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R (zp false [27,51,57] [] 0 0 (by decide)) u116 116),(R Z509 u90 90)⟩,⟨Z1328,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u87 87) u112 112),Z1328,Z1328⟩,⟨Z2206,(zp false [3,18,29] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z3105,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u87 87) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1574,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u93 93) u96 96),Z1574,Z1574⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u70 70),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3433,(zp false [17,18,54] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 42 4 (by decide)),(R (zp false [18,33,51] [] 0 0 (by decide)) u116 116),bk65.2.1.2.1.2.1⟩,⟨Z1095,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1095,Z1095⟩,⟨Z1864,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1864,Z1864⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,17,27] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(zp false [23,30,57] [] 0 0 (by decide)),(R Z349 u87 87)⟩,⟨Z1215,(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),Z1215,Z1215⟩,⟨Z2055,(zp false [30,33] [46] 0 1 (by decide)),Z2055,Z2055⟩,⟨Z2869,(zp false [9,18,33] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z567,(R (zp true [35,61] [16] 1 0 (by decide)) u126 126),(R (zp false [29,51,54] [] 0 0 (by decide)) u116 116),Z567⟩,⟨Z1389,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96) u112 112),Z1389,Z1389⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3252,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z3252,Z3252⟩⟩,⟨⟨(R u78 Z805 78),(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1590,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),Z1590,Z1590⟩,⟨(R Z2457 u16 16),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3500,(zp false [17,23,39] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(zb 48 4 (by decide)),(zp false [20,24,27] [] 0 0 (by decide)),(R u84 Z173 84)⟩,⟨Z1111,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1111,Z1111⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2776,(zp false [6,23,24] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [22,31] [16] 1 0 (by decide)) u87 87) u96 96),(zp false [24,27,54] [] 0 0 (by decide)),(R Z378 u16 16)⟩,⟨Z1257,(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),Z1257,Z1257⟩,⟨Z2078,(zp false [3,6,18] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨bk113.2.2.2.2.2.2,(zp false [9,23,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z608,(R (zp true [47,55] [16] 0 0 (by decide)) u112 112),(R (zp false [51,54,57] [] 0 0 (by decide)) u116 116),Z608⟩,⟨Z1419,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),Z1419,Z1419⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3317,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z3317,Z3317⟩⟩,⟨⟨(R Z907 u20 20),(zp true [7,38,55] [] 0 0 (by decide)),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1636,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1636,Z1636⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3564,(zp false [17,27,39] [] 0 0 (by decide)),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 26 1 (by decide)),(zp false [17,29,33] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R Z934 u90 90),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.1.1,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R u84 Z179 84),(zb 51 3 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),(R u84 Z179 84)⟩,⟨Z1122,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1122,Z1122⟩,⟨Z1955,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1955,Z1955⟩,⟨(R Z2784 u126 126),(zp false [6,23,39] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z389,(R (R (zp true [22,61] [32] 0 1 (by decide)) u87 87) u126 126),(zp false [24,29,53] [] 0 0 (by decide)),Z389⟩,⟨Z1276,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u90 90) u96 96),Z1276,Z1276⟩,⟨Z2087,(zp false [3,6,33] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2966,(zp false [9,24,53] [] 0 0 (by decide)),Z2966,Z2966⟩⟩,⟨⟨Z615,(R (R (zp true [47,61] [32] 0 1 (by decide)) u112 112) u126 126),Z615,Z615⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [3,51,57] [] 0 0 (by decide)) u116 116),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3322,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 31 2 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R u84 Z1020 84),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u90 90) u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1774,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),Z1774,Z1774⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 58 3 (by decide)),(R (zp false [20,39,51] [] 0 0 (by decide)) u116 116),bk65.2.1.2.2.2.2⟩,⟨Z1149,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1149,Z1149⟩,⟨(R Z1994 u70 70),(zp false [17,29] [46] 0 1 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2827,(zp false [6,30,39] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z463,(zp true [26,62] [32] 0 1 (by decide)),(zp false [27,29,33] [] 0 0 (by decide)),Z463⟩,⟨Z1317,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u87 87) u96 96),Z1317,Z1317⟩,⟨Z2175,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [9,39,51] [] 0 0 (by decide)) u116 116),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z710 78),(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1526,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1526,Z1526⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3378,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 38 1 (by decide)),(zp false [18,24,33] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1057,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1057,Z1057⟩,⟨Z1833,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z1833,Z1833⟩,⟨(R (R Z2654 u20 20) u60 60),(zp false [6,9,27] [] 0 0 (by decide)),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z318,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(zp false [23,27,53] [] 0 0 (by decide)),Z318⟩,⟨Z1165,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),Z1165,Z1165⟩,⟨Z2043,(zp false [20,53] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2850,(zp false [9,17,23] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [31,47] [16] 1 0 (by decide)) u96 96) u112 112),(zp false [29,30,54] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1360,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u96 96),Z1360,Z1360⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z755,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z755,Z755⟩,⟨Z1579,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u93 93) u112 112),Z1579,Z1579⟩,⟨bk109.2.1.2.2.1,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u70 70),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3462,(zp false [17,20,30] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 47 0 (by decide)),(R (zp false [18,51,57] [] 0 0 (by decide)) u116 116),bk65.2.1.1.1.2.2⟩,⟨Z1100,(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),Z1100,Z1100⟩,⟨(R Z1884 u116 116),(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨Z2754,(zp false [6,18,23] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z354,(zp true [14,62] [32] 0 1 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),Z354⟩,⟨(R Z1223 u20 20),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2060,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z2060,Z2060⟩,⟨(R (R Z2888 u116 116) u128 128),(zp false [9,20,30] [] 0 0 (by decide)),(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨Z589,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(zp false [30,33,54] [] 0 0 (by decide)),Z589⟩,⟨Z1403,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z1403,Z1403⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3262 u128 128),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [5,18,24] [] 0 0 (by decide)) u70 70),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3519,(zp false [17,24,27] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 27 1 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R Z957 u20 20),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1731,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u96 96) u112 112),Z1731,Z1731⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u84 Z184 84),(zb 53 1 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),(R u84 Z184 84)⟩,⟨Z1128,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1128,Z1128⟩,⟨Z1964,(zp false [6,23] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨Z2790,(zp false [6,24,39] [] 0 0 (by decide)),Z2790,Z2790⟩⟩,⟨⟨(R Z402 u70 70),(R (zp true [25,37] [32] 0 1 (by decide)) u90 90),(R (zp false [24,30,51] [] 0 0 (by decide)) u116 116),(R Z402 u70 70)⟩,⟨(R Z1304 u90 90),(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2096 u112 112),(zp false [3,9,17] [] 0 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [9,27,39] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1468,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1468,Z1468⟩,⟨bk45.2.1.1.1.1,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3327,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 33 0 (by decide)),(R (zp false [18,20,51] [] 0 0 (by decide)) u116 116),bk1.1.2.1.2.2.1⟩,⟨(R u84 Z1027 84),(zp true [11,26,41] [] 0 0 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1779,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z1779,Z1779⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z263,(zb 61 0 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),Z263⟩,⟨Z1153,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1153,Z1153⟩,⟨Z2017,(zp false [18,20] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2837 u87 87),(zp false [6,39,54] [] 0 0 (by decide)),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z479,(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),(zp false [27,29,54] [] 0 0 (by decide)),Z479⟩,⟨Z1321,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u87 87) u126 126),Z1321,Z1321⟩,⟨Z2195,(zp false [3,17,24] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨(R u124 Z3094 124),(zp false [9,53,57] [] 0 0 (by decide)),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1534,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),Z1534,Z1534⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3395,(zp false [17,18,20] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,(zb 41 0 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),Z88⟩,⟨Z1067,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z1067,Z1067⟩,⟨Z1849,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),Z1849,Z1849⟩,⟨bk49.2.2.1.2.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z330,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(R (zp false [23,29,51] [] 0 0 (by decide)) u116 116),Z330⟩,⟨Z1201,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1201,Z1201⟩,⟨Z2048,(zp false [23,29] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R u64 Z2854 64),(zp false [9,17,30] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [31,61] [16] 0 0 (by decide)) u96 96) u126 126),(zp false [29,33,53] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1367,(R (R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u93 93) u96 96),Z1367,Z1367⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,23,29] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u64 Z3173 64),(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z767,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z767,Z767⟩,⟨Z1583,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u93 93) u126 126),Z1583,Z1583⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [5,15,57] [] 0 0 (by decide)) u16 16) u70 70),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3488,(zp false [17,20,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,(zb 47 4 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),Z159⟩,⟨Z1104,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1104,Z1104⟩,⟨(R Z1888 u116 116),(zp false [3,20] [40] 1 0 (by decide)),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨Z2759,(zp false [6,18,39] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z360,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),(R (zp false [23,51,54] [] 0 0 (by decide)) u116 116),Z360⟩,⟨(R u84 Z1239 84),(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2064,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z2064,Z2064⟩,⟨Z2893,(zp false [9,23,27] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z593,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(zp false [33,39,53] [] 0 0 (by decide)),Z593⟩,⟨Z1409,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),Z1409,Z1409⟩,⟨(R u107 Z2241 107),(zp false [3,29,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3272 64),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,35,55] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [5,18,51] [] 0 0 (by decide)) u70 70) u116 116),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3546,(zp false [17,24,39] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 28 2 (by decide)),(zp false [17,30,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z962,(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),Z962,Z962⟩,⟨Z1748,(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),Z1748,Z1748⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z189,(zb 54 0 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),Z189⟩,⟨Z1136,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1136,Z1136⟩,⟨Z1975,(zp false [9,18] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨Z2807,(zp false [6,27,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z406,(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),(R (zp false [24,39,51] [] 0 0 (by decide)) u116 116),Z406⟩,⟨Z1309,(R (R (R (zp true [22,28,47] [] 0 0 (by decide)) u87 87) u93 93) u112 112),Z1309,Z1309⟩,⟨(R Z2100 u112 112),(zp false [3,9,39] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨bk43.2.2.1.2.2.1,(zp false [9,29,33] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1488,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z1488,Z1488⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3351,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 33 5 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R (R u84 Z1037 84) u116 116),(R (R (zp true [11,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1784,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1784,Z1784⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,33,54] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z271 u14 14),(zb 61 4 (by decide)),(R (zp false [23,24,51] [] 0 0 (by decide)) u116 116),(R Z271 u14 14)⟩,⟨Z1157,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1157,Z1157⟩,⟨Z2022,(zp false [20,24] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨Z2841,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(zp false [27,39,53] [] 0 0 (by decide)),(R u78 Z496 78)⟩,⟨Z1325,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u87 87) u112 112),Z1325,Z1325⟩,⟨Z2202,(zp false [3,17,57] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),(R (R (zp true [28,31,38] [] 0 0 (by decide)) u93 93) u96 96),(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126)⟩,⟨(R u109 Z2328 109),(R (zp false [5,9,39] [] 0 0 (by decide)) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3417,(zp false [17,18,33] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 4 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R Z1091 u87 87),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1859,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),Z1859,Z1859⟩,⟨bk113.2.2.1.1.1,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z341,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(zp false [23,30,39] [] 0 0 (by decide)),Z341⟩,⟨Z1209,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1209,Z1209⟩,⟨Z2052,(zp false [29,30] [46] 0 1 (by decide)),Z2052,Z2052⟩,⟨(R u64 Z2858 64),(zp false [9,17,57] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),(zp false [29,39,53] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1383,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96),Z1383,Z1383⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,23,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3211,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z3211,Z3211⟩⟩,⟨⟨Z775,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z775,Z775⟩,⟨Z1587,(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),Z1587,Z1587⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3495,(zp false [17,23,29] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 48 1 (by decide)),(R (zp false [20,23,51] [] 0 0 (by decide)) u116 116),(R Z166 u20 20)⟩,⟨Z1108,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1108,Z1108⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2770,(zp false [6,20,30] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z369,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),(zp false [24,27,30] [] 0 0 (by decide)),Z369⟩,⟨(R (R Z1251 u87 87) u96 96),(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z2068,(R (zp false [3,5,57] [] 0 0 (by decide)) u70 70),Z2068,Z2068⟩,⟨bk113.2.2.2.2.1.1,(zp false [9,23,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z603,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R (zp false [39,51,57] [] 0 0 (by decide)) u116 116),Z603⟩,⟨Z1413,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u112 112) u126 126),Z1413,Z1413⟩,⟨bk43.2.1.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 Z3279 64),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z904 u20 20),(zp true [7,37,55] [] 0 0 (by decide)),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1630,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),Z1630,Z1630⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3555,(zp false [17,27,29] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 30 1 (by decide)),(R (zp false [17,39,51] [] 0 0 (by decide)) u116 116),bk65.1.1.2.1.1⟩,⟨(R Z988 u87 87),(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1756,(zp true [35,37,55] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,24,54] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 57 0 (by decide)),(zp false [20,30,39] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R Z1144 u70 70),(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1990,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),Z1990,Z1990⟩,⟨Z2816,(zp false [6,29,39] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),(R (zp false [24,51,57] [] 0 0 (by decide)) u116 116),bk65.2.2.2.1.2.1⟩,⟨Z1313,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u96 96),Z1313,Z1313⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [9,30,39] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R u78 Z698 78),(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1520,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1520,Z1520⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [5,6,51] [] 0 0 (by decide)) u70 70) u116 116),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3359,(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 37 0 (by decide)),(R (zp false [18,23,51] [] 0 0 (by decide)) u116 116),bk1.1.2.1.1.2.1⟩,⟨(R (R u84 Z1041 84) u116 116),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R (R Z2650 u20 20) u60 60),(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z308,(zb 62 4 (by decide)),(zp false [23,27,29] [] 0 0 (by decide)),Z308⟩,⟨Z1161,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1161,Z1161⟩,⟨Z2032,(zp false [20,30] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨(R u64 Z2845 64),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z512,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),(zp false [29,30,33] [] 0 0 (by decide)),Z512⟩,⟨Z1329,(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u112 112) u126 126),Z1329,Z1329⟩,⟨bk43.1.2.2.2.2.1,(zp false [3,18,30] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1575,(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u93 93) u96 96) u126 126),Z1575,Z1575⟩,⟨bk45.2.2.1.1.2.2,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u70 70),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3434,(zp false [17,20,23] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 44 0 (by decide)),(zp false [18,33,57] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1096,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z1096,Z1096⟩,⟨Z1867,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z1867,Z1867⟩,⟨bk113.2.1.2.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),(zp false [23,33,39] [] 0 0 (by decide)),(R Z350 u87 87)⟩,⟨Z1216,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),Z1216,Z1216⟩,⟨Z2056,(R (zp false [30,51] [46] 0 1 (by decide)) u116 116),Z2056,Z2056⟩,⟨Z2870,(zp false [9,18,39] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨Z579,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(zp false [29,53,54] [] 0 0 (by decide)),Z579⟩,⟨Z1391,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u90 90) u96 96),Z1391,Z1391⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,24,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3255,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z3255,Z3255⟩⟩,⟨⟨Z808,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),Z808,Z808⟩,⟨Z1591,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u93 93) u126 126),Z1591,Z1591⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3501,(R (zp false [17,23,51] [] 0 0 (by decide)) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(zb 48 5 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),(R u84 Z175 84)⟩,⟨Z1112,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1112,Z1112⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2779,(zp false [6,23,27] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z384,(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),(zp false [24,27,57] [] 0 0 (by decide)),Z384⟩,⟨Z1258,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1258,Z1258⟩,⟨Z2079,(zp false [3,6,20] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z2942,(zp false [9,24,27] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z610,(R (zp true [47,55] [16] 1 0 (by decide)) u112 112),Z610,Z610⟩,⟨Z1425,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1425,Z1425⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,39,51] [] 0 0 (by decide)) u116 116),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3318,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z3318,Z3318⟩⟩,⟨⟨Z908,(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),Z908,Z908⟩,⟨(R u64 Z1638 64),(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3566,(zp false [17,27,53] [] 0 0 (by decide)),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
