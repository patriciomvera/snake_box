import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s31350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 57349) (lf 57349)) (node (lf 34637904994347) (lf 1080971125838446656) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262142083443753096) (lf 100059182383134) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 140752454795278) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110511187370117) (lf 3490125) (lf 110511187370117) (lf 110511187370117)) (node (lf 30239992635415) (lf 16912449566) (lf 30239992635415) (lf 30239992635415)) (node (lf 132506252353741) (lf 837761898123837480) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090831) (lf 950367285863284792) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 31337759285257) (lf 3539321) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 113262583201856) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 113258154016814) (lf 14564368537) (lf 14564368537)) (node (lf 68727597867093) (lf 8560081973902582349860) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 57727112241189) (lf 16107044931) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 954857689203769368) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 954868682575216704) (lf 7315726437) (lf 7315726437)) (node (lf 1135045111048913082) (lf 1153055660595642472) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 1204363) (lf 3195179) (lf 1204363) (lf 1204363)) (node (lf 61027123585063) (lf 1117004870861127756) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249124504285802504266) (lf 954863182198259742) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846266603) (lf 1004407181514620964) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3440987) (lf 13624270987) (lf 13624270987)) (node (lf 135802505322663) (lf 1409070) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 112161729380398) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 1004410481794383934) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551960982613777399822) (lf 1335363) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244535) (lf 116561923440716) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 7600923349557583544374) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549845) (lf 1153029268155433002) (lf 16980549845) (lf 16980549845))) (node (node (lf 57728185999369) (lf 1116999920173121560) (lf 57728185999369) (lf 57728185999369)) (node (lf 7822338331541218279556) (lf 9297978751853001097240) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 9298167931624653324364) (lf 15906676901) (lf 15906676901)) (lf 14093884496544902398014))) (node (node (node (lf 1613957) (lf 3522871) (lf 1613957) (lf 1613957)) (node (lf 131953275011240) (lf 131954482593904) (lf 131953275011240) (lf 131953275011240)) (node (lf 100949364644899552838074382) (lf 954873077803057182) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788191944845590604) (lf 1099000915765919782) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9597698182) (lf 3178857) (lf 9597698182) (lf 9597698182)) (node (lf 66524816023577) (lf 13422362670) (lf 66524816023577) (lf 66524816023577)) (node (lf 581655) (lf 1117015864433901664) (lf 581655) (lf 581655)) (node (lf 141303419363505) (lf 140753864745076) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1315073083908046852) (lf 12214255651) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 34638307647519) (lf 14228111444) (lf 34638307647519) (lf 34638307647519)) (node (lf 1040479) (lf 1135007170112225334) (lf 1040479) (lf 1040479)) (node (lf 1117028513516142774) (lf 1153051258925187122) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 101716705222793) (lf 136352529055774) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 9150503878454858579992) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1117024657439916144) (lf 15638257863) (lf 15638257863)) (lf 9482761497348356702400))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 133603213598867) (lf 136349643374616) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843434573) (lf 131949851967518) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167116) (lf 122607358148656) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1243039678253408260) (lf 3457393) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12416524441) (lf 131953610063926) (lf 12416524441) (lf 12416524441)) (node (lf 2023575) (lf 1135009369000722478) (lf 2023575) (lf 2023575)) (node (lf 9445818464106941382832) (lf 1153055654153191432) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 88859811084653856798556166) (lf 13691543628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702576) (lf 900803493189894168) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942183) (lf 9150593969139103825978) (lf 942183) (lf 942183)) (node (lf 9445854497302812360888) (lf 140753058463804) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 837764100167843978) (lf 123158389325870) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128106595147973) (lf 819747494782369822) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487591464) (lf 140751649439752) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3293449)))) (node (node (node (node (lf 155655) (lf 3178789) (lf 155655) (lf 155655)) (node (lf 26941189316623) (lf 107215269642304) (lf 26941189316623) (lf 26941189316623)) (node (lf 5167996939) (lf 112155286683678) (lf 5167996939) (lf 5167996939)) (node (lf 8855486620552901755048) (lf 14160461844) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 900812293645844612) (lf 3539279) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93696104730989123407855638) (lf 100066832859176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080978823360118984) (lf 9298023796645367906344) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1080995317913796814) (lf 140752455139384) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 101715094462601) (lf 3391869) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109995) (lf 136352327729216) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711885001) (lf 1135030259721961518) (lf 16711885001) (lf 16711885001)) (node (lf 13724936103172250566740) (lf 1153051257985663012) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 31338833174537) (lf 16644595832) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412161093) (lf 819738698689396760) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 7822347338732888768584) (lf 7852630117) (lf 7852630117)) (lf 68727329366077))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416622121) (lf 1080980471888609364) (lf 35737416622121) (lf 35737416622121)) (node (lf 13758980293) (lf 864793387331960862) (lf 13758980293) (lf 13758980293)) (node (lf 16040943819) (lf 1071979317867429924) (lf 16040943819) (lf 16040943819))) (node (node (lf 1417349) (lf 3375457) (lf 1417349) (lf 1417349)) (node (lf 9076626847213796245654) (lf 13423181896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 954865387127341114) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992432) (lf 1071979319612260414) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1843353) (lf 13087473688) (lf 1843353) (lf 1843353)) (node (lf 35738356211759) (lf 138552156323916) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056403) (lf 9150485880549023481910) (lf 2056403) (lf 2056403)) (node (lf 8523817079) (lf 7010591507102250238000) (lf 8523817079) (lf 8523817079))) (node (node (lf 128104447402149) (lf 11543273502) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 7822257240352062128152) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 1135019264740130892) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 141304224751857))) (node (node (node (lf 1543577607) (lf 3391803) (lf 1543577607) (lf 1543577607)) (node (lf 1466419) (lf 92369177608216) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 109959619084318) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873069) (lf 122606955495466) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13825597574) (lf 3342697) (lf 13825597574) (lf 13825597574)) (node (lf 12953526455) (lf 15033172014) (lf 12953526455) (lf 12953526455)) (node (lf 1827033) (lf 837769590141796398) (lf 1827033) (lf 1827033)) (node (lf 132507057856689) (lf 8560027915313891016712) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11611218085) (lf 12482723875) (lf 11611218085) (lf 11611218085)) (node (lf 106115691405495) (lf 15033417824) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 7822284280641524072506) (lf 1843297) (lf 1843297)) (node (lf 13872496543863466164312) (lf 8707718987882426777656) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6789194545579406164104) (lf 900812289282998307) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120453641) (lf 9150539907251877609496) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 122604673466376) (lf 15503777959) (lf 15503777959)) (lf 3227907))) (node (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (node (lf 16443138213) (lf 1409054) (lf 16443138213) (lf 16443138213)) (node (lf 53331750395977) (lf 900812289283047464) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 1062972119417978928) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080563219) (lf 3391859) (lf 2080563219) (lf 2080563219)) (node (lf 136901614182553) (lf 105565599039546) (lf 136901614182553) (lf 136901614182553)) (node (lf 5973385289) (lf 1080969471201902638) (lf 5973385289) (lf 5973385289)) (node (lf 8255332403) (lf 140747018305550) (lf 8255332403) (lf 8255332403))) (node (node (lf 127005875314855) (lf 13825065027) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197744825) (lf 1080947480969068568) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 1080966173606936634) (lf 1925349) (lf 1925349)) (node (lf 9445854496202495295672) (lf 1153029269497610302) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 97318390292645) (lf 864791188308672547) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 918826688060915742) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404841) (lf 1004396184921784334) (lf 132506789404841) (lf 132506789404841)) (lf 3178773)))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1138821) (lf 1138821)) (node (lf 61026184060943) (lf 954873085252239432) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893197963) (lf 131948911902750) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 129757338238996) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3473749) (lf 1138699) (lf 1138699)) (node (lf 101717107957927) (lf 112161460944936) (lf 101717107957927) (lf 101717107957927)) (node (lf 696403) (lf 8855337967672552390696) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 127558314950716) (lf 1974385) (lf 1974385))) (node (node (lf 119309428007049) (lf 3539325) (lf 119309428007049) (lf 119309428007049)) (node (lf 137451504287914) (lf 113263120072776) (lf 137451504287914) (lf 137451504287914)) (node (lf 761931) (lf 136347898544174) (lf 761931) (lf 761931)) (node (lf 16980549875) (lf 8560081975002093977638) (lf 16980549875) (lf 16980549875))) (node (node (lf 26940786647049) (lf 1032227) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115943859833552900) (lf 918817891967942680) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 9298113886230101524552) (lf 7852564517) (lf 7852564517)) (lf 139105067245805))) (node (node (node (lf 4630585349) (lf 3162419) (lf 4630585349) (lf 4630585349)) (node (lf 11216124835161333678120) (lf 116559172321364) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 15906480325) (lf 1080966172666970142) (lf 15906480325) (lf 15906480325)) (node (lf 9224444023324234301610) (lf 1004400584578973734) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 35737953558569) (lf 15033794656) (lf 35737953558569) (lf 35737953558569)) (node (lf 134154714497220) (lf 102266125140026) (lf 134154714497220) (lf 134154714497220)) (node (lf 132507192107241) (lf 140751649931332) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 319523) (lf 11275624488) (lf 319523) (lf 319523)) (node (lf 69823350956079) (lf 131955220676686) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510321741) (lf 927841587252805686) (lf 6510321741) (lf 6510321741)) (node (lf 8523800679) (lf 140749300006960) (lf 8523800679) (lf 8523800679))) (node (node (lf 101716168335497) (lf 100060054863902) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302181895) (lf 7527136356769936703512) (lf 5302181895) (lf 5302181895)) (node (lf 7047274567) (lf 9150593983432754987092) (lf 7047274567) (lf 7047274567)) (lf 141304224686273))) (node (node (node (lf 2617434119) (lf 3277117) (lf 2617434119) (lf 2617434119)) (node (lf 11289920815357025861650) (lf 102264782405656) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092566125297862) (lf 954876376337989662) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823949) (lf 1044957720505810986) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1812111379) (lf 3260781) (lf 1812111379) (lf 1812111379)) (node (lf 106115288719529) (lf 1032238) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728711) (lf 1080963973643681838) (lf 1728711) (lf 1728711)) (node (lf 141303419314385) (lf 8560081958509419560968) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11611185285) (lf 12885426211) (lf 11611185285) (lf 11611185285)) (node (lf 12886466742) (lf 138555109113976) (lf 12886466742) (lf 12886466742)) (node (lf 1585320401457315920) (lf 9298059835337991585850) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 13872496542763149099064) (lf 1153029269094957112) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8560118009301034123400) (lf 123158389948512) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57730333745221) (lf 9298167903037351002136) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 1004399483054063624) (lf 66527500738633) (lf 66527500738633)) (lf 3293443))) (node (node (node (lf 9740205152082650513412) (lf 3375433) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16376070322) (lf 12885426206) (lf 16376070322) (lf 16376070322)) (node (lf 114912858317001) (lf 6863008542915004121128) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574767) (lf 1004403883919212594) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268893319) (lf 3277173) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399019) (lf 116560715481146) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120967257) (lf 1135017065582231598) (lf 8120967257) (lf 8120967257)) (node (lf 16443662515) (lf 107756703416340) (lf 16443662515) (lf 16443662515))) (node (node (lf 1035927981128999074) (lf 14227767363) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12953526449) (lf 6862945483724127797272) (lf 12953526449) (lf 12953526449)) (node (lf 1990887) (lf 900825487046672448) (lf 1990887) (lf 1990887)) (node (lf 8523833459) (lf 1153049061109858372) (lf 8523833459) (lf 8523833459))) (node (node (lf 130303739125925) (lf 878307492936286266) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013001) (lf 100067101294622) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905372803301) (lf 122605076447246) (lf 136905372803301) (lf 136905372803301)) (lf 3375385)))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1138823) (lf 1138823)) (node (lf 34637770743823) (lf 1135017070347386952) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928820162629) (lf 837769590141796382) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 1004396186398179364) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171595) (lf 3424599) (lf 1171595) (lf 1171595)) (node (lf 101717107859607) (lf 131952670539816) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745107) (lf 8265096200508301541416) (lf 1745107) (lf 1745107)) (node (lf 62129856913489) (lf 17180549180) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3959676955) (lf 3441023) (lf 3959676955) (lf 3959676955)) (node (lf 1423205656265465914) (lf 136352864600136) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 679963) (lf 9297996782744185028662) (lf 679963) (lf 679963)) (node (lf 16980582645) (lf 1153029267886997542) (lf 16980582645) (lf 16980582645))) (node (node (lf 57727112224777) (lf 107212584501272) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111478853765) (lf 7527091320773662916632) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 9298239987019668127816) (lf 15638241477) (lf 15638241477)) (lf 139105000128748))) (node (node (node (lf 1122437) (lf 3326259) (lf 1122437) (lf 1122437)) (node (lf 132503030833321) (lf 1135030264486920288) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644900102929465414) (lf 900825483422728222) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930637) (lf 1004410480183771174) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43433863667727) (lf 3195235) (lf 43433863667727) (lf 43433863667727)) (node (lf 66524279136297) (lf 1409150) (lf 66524279136297) (lf 66524279136297)) (node (lf 974931) (lf 1080980470345105492) (lf 974931) (lf 974931)) (node (lf 141303419363561) (lf 140753059438696) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1368227) (lf 1597612) (lf 1368227) (lf 1368227)) (node (lf 69823216705591) (lf 123159530176596) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369933) (lf 1008906380545622070) (lf 8389369933) (lf 8389369933)) (node (lf 16712130791) (lf 1153052358302613552) (lf 16712130791) (lf 16712130791))) (node (node (lf 97318121808009) (lf 109964249595934) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512007) (lf 8265042148516679974936) (lf 13490512007) (lf 13490512007)) (node (lf 7986798631) (lf 9298240000213807661152) (lf 7986798631) (lf 7986798631)) (lf 1157563659344281792))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 16308953267) (lf 113259898847256) (lf 16308953267) (lf 16308953267)) (node (lf 8781650092016033906830) (lf 1135030259721961502) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057627309) (lf 140752455024682) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46730922074131) (lf 3244399) (lf 46730922074131) (lf 46730922074131)) (node (lf 136901614297241) (lf 112162400469046) (lf 136901614297241) (lf 136901614297241)) (node (lf 2023647) (lf 900822184887795758) (lf 2023647) (lf 2023647)) (node (lf 9445818464107210014928) (lf 7231979435594699227144) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 30239724216359) (lf 13422362659) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356260913) (lf 94568200781848) (lf 35738356260913) (lf 35738356260913)) (node (lf 1153045214564909264) (lf 9298086856935755857978) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141303956283577) (lf 140750239547452) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10994736874783047434250) (lf 109955994992675) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99135164195684672269221896) (lf 9298275989428408090648) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500509225) (lf 1004407179635572744) (lf 66527500509225) (lf 66527500509225)) (lf 3547567))) (node (node (node (lf 92919001325703) (lf 3375437) (lf 92919001325703) (lf 92919001325703)) (node (lf 34638441930803) (lf 14227767326) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178595529) (lf 819747499614322728) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826438094895) (lf 140752455090226) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 819738705199775878) (lf 3408249) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638576115755) (lf 138550948364346) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 1135019264605519918) (lf 8120901657) (lf 8120901657)) (node (lf 2007157) (lf 140753326931988) (lf 2007157) (lf 2007157))) (node (node (lf 1384489) (lf 15033172035) (lf 1384489) (lf 1384489)) (node (lf 1597507) (lf 7822176175558769311768) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 9298077853035035983936) (lf 1925283) (lf 1925283)) (node (lf 16980599019) (lf 1153051260938453072) (lf 16980599019) (lf 16980599019))) (node (node (lf 15906250925) (lf 954868685058244672) (lf 15906250925) (lf 15906250925)) (node (lf 7969930299079227113608) (lf 131952938975262) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899561) (lf 1044957718626762766) (lf 136904835899561) (lf 136904835899561)) (lf 3490073))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 90117) (lf 90117)) (node (lf 26941189349391) (lf 1116999922857476160) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663051) (lf 102258474074142) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 122606686879764) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 110512261243017) (lf 3539277) (lf 110512261243017) (lf 110512261243017)) (node (lf 34638307581975) (lf 1032222) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353737) (lf 7379562412976084877352) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058063) (lf 950373882933149752) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573011789929414664) (lf 3187075) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911276715) (lf 116561118134336) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 1008922871206674478) (lf 15101272265) (lf 15101272265)) (node (lf 68727329300565) (lf 882795691481989156) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 31339370061863) (lf 16107724912) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630403) (lf 1008900884732313624) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1008911878103760960) (lf 7852597349) (lf 7852597349)) (node (lf 2072701) (lf 1153055660864077932) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3244331) (lf 1335435) (lf 1335435)) (node (lf 61026049777679) (lf 112163273293900) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601153092) (lf 1080963973643681822) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726091) (lf 1004417077119418404) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3490139) (lf 13624500363) (lf 13624500363)) (node (lf 7010591510958326464662) (lf 12215222326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 116559775957038) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722499121) (lf 1004417078864248894) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10551960982613777367054) (lf 136352529055779) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244527) (lf 123158993305676) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827019) (lf 7822284278442500816950) (lf 1827019) (lf 1827019)) (node (lf 16443547861) (lf 1153049059365027882) (lf 16443547861) (lf 16443547861))) (node (node (lf 97318121824421) (lf 1135014318682636312) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412634141899923931268) (lf 819738703521300504) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1008918475173527628) (lf 16443547845) (lf 16443547845)) (lf 14093884496544365527102))) (node (node (node (lf 13221798021) (lf 3211577) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685164) (lf 1135043458626453624) (lf 131954281685164) (lf 131954281685164)) (node (lf 131405666967755) (lf 1080973869248479262) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314358860) (lf 140752454991910) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 113259295359110) (lf 3211625) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524279021593) (lf 13690830894) (lf 66524279021593) (lf 66524279021593)) (node (lf 974871) (lf 123156846067808) (lf 974871) (lf 974871)) (node (lf 132507191877809) (lf 140746615324680) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1315106069458231330) (lf 12215148598) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 69823216672815) (lf 131956428636256) (lf 69823216672815) (lf 69823216672815)) (node (lf 778271) (lf 7379562422871689527354) (lf 778271) (lf 778271)) (node (lf 2039929) (lf 855785088431390776) (lf 2039929) (lf 2039929))) (node (node (lf 128105521225897) (lf 138549404860446) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259987013) (lf 9298077831044803428376) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 1135039055949430896) (lf 15638257831) (lf 15638257831)) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3178821) (lf 11208417415) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 138548666662936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 1135043453861691422) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167084) (lf 1004407182319927344) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 136351656640566) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002143725928598) (lf 102263037575214) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445818463007429755056) (lf 7010510423617259749390) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 88859811120682653817520134) (lf 13690830915) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047669808) (lf 918817891967811608) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942187) (lf 9298167921729048674362) (lf 942187) (lf 942187)) (node (lf 9445854497302812229816) (lf 140753326932028) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1053936882281627786) (lf 131954482479150) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614601) (lf 837761893560287262) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205353373736) (lf 140752454746120) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3326217)))) (node (node (node (node (lf 155659) (lf 3195173) (lf 155659) (lf 155659)) (node (lf 61026184060967) (lf 918844288233209928) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893214411) (lf 113254932529182) (lf 13893214411) (lf 13893214411)) (node (lf 9150634525732254580904) (lf 122608297689108) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7379454317793297612932) (lf 3375445) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93696104703966975552176150) (lf 102265856147496) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1080987069898670284) (lf 864783495888109608) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 131957436268750) (lf 122608297689148) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 12416393353) (lf 3416479) (lf 12416393353) (lf 12416393353)) (node (lf 104466155454634) (lf 138551351017536) (lf 104466155454634) (lf 104466155454634)) (node (lf 14564270233) (lf 123153758814254) (lf 14564270233) (lf 14564270233)) (node (lf 139104933028083) (lf 1153052357497307172) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 57728185999399) (lf 16912769148) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412128261) (lf 837753097467314200) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 8265096218100487585864) (lf 7315693637) (lf 7315693637)) (lf 14020088513050675347548))) (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (node (lf 62126769446959) (lf 1117009266760155220) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906480331) (lf 900822184887795742) (lf 15906480331) (lf 15906480331)) (node (lf 16040943787) (lf 140752454975524) (lf 16040943787) (lf 16040943787))) (node (node (lf 1679493) (lf 3408225) (lf 1679493) (lf 1679493)) (node (lf 9076653869361651826838) (lf 13691617356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098997070630109380) (lf 1008908582655885370) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13577312605488510795824) (lf 1099000917376532542) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1843393) (lf 1335326) (lf 1843393) (lf 1843393)) (node (lf 35738356211743) (lf 13691240524) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 9298059833138968330294) (lf 2056395) (lf 2056395)) (node (lf 8121147447) (lf 8781478938181588418608) (lf 8121147447) (lf 8121147447))) (node (node (lf 101716705222823) (lf 13086605342) (lf 101716705222823) (lf 101716705222823)) (node (lf 5302198343) (lf 8264979098121896673304) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 8855392031758801862734) (lf 1892455) (lf 1892455)) (lf 141304224751841))) (node (node (node (lf 2617319431) (lf 3506491) (lf 2617319431) (lf 2617319431)) (node (lf 11289668611578869858322) (lf 11543969816) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 131405532717255) (lf 1080976068271767582) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127639757) (lf 1004407181917274154) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 113259295359110) (lf 3178861) (lf 113259295359110) (lf 113259295359110)) (node (lf 12416639145) (lf 16107044910) (lf 12416639145) (lf 12416639145)) (node (lf 1777863) (lf 864791188308672558) (lf 1777863) (lf 1777863)) (node (lf 141303419347153) (lf 6494001586253917896712) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 125905692598437) (lf 12483584058) (lf 125905692598437) (lf 125905692598437)) (node (lf 105565935583414) (lf 136355548954736) (lf 105565935583414) (lf 105565935583414)) (node (lf 12986944728738600517712) (lf 864793391492759610) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 13872496543863466164280) (lf 8781505964177399201848) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8560118009301034123428) (lf 1080971124227833896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259986953) (lf 954846692342661144) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 1004392885984198664) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619))) (node (node (node (lf 22541666164743) (lf 3293509) (lf 22541666164743) (lf 22541666164743)) (node (lf 16443187365) (lf 376862) (lf 16443187365) (lf 16443187365)) (node (lf 62127843418185) (lf 918826688060964904) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007367613317292) (lf 1071979318672736304) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2080563207) (lf 3178869) (lf 2080563207) (lf 2080563207)) (node (lf 9150449853405433495704) (lf 109963645616186) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 8120901717) (lf 1116998268757737518) (lf 8120901717) (lf 8120901717)) (node (lf 111830139851395719213236274) (lf 8781505941087655018510) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 127004935774343) (lf 13826023502) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953575601) (lf 1134990677302820888) (lf 12953575601) (lf 12953575601)) (node (lf 1990885) (lf 7822320312737077985344) (lf 1990885) (lf 1990885)) (node (lf 2056315) (lf 1153051259730493502) (lf 2056315) (lf 2056315))) (node (node (lf 11879686315) (lf 100066497904694) (lf 11879686315) (lf 11879686315)) (node (lf 128107668906181) (lf 1008898681950502942) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 1004399483456716814) (lf 136904835915977) (lf 136904835915977)) (lf 3227925)))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1204357) (lf 1204357)) (node (lf 34637770743847) (lf 1008916280780783688) (lf 34637770743847) (lf 34637770743847)) (node (lf 8634004080183119200394) (lf 136347495284766) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 17181597716) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885804043) (lf 3490133) (lf 2885804043) (lf 2885804043)) (node (lf 105015777091751) (lf 113260972589096) (lf 105015777091751) (lf 105015777091751)) (node (lf 680003) (lf 9298059825442386935848) (lf 680003) (lf 680003)) (node (lf 62129856946281) (lf 129757338239036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972878684850667656) (lf 3359103) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 68723839311931) (lf 116561655005256) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007709) (lf 138546921832494) (lf 1007709) (lf 1007709)) (node (lf 16443662549) (lf 1153018272770555942) (lf 16443662549) (lf 16443662549))) (node (node (lf 57727649128485) (lf 1335422) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747322053) (lf 1008889885857529880) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 954873080621727816) (lf 6778560549) (lf 6778560549)) (lf 1153060609606975724))) (node (node (node (lf 2483200005) (lf 3195187) (lf 2483200005) (lf 2483200005)) (node (lf 1369155862660497448) (lf 116561319805012) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1062963875027697860) (lf 1116994970222805022) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941613) (lf 1004403883113906214) (lf 1941613) (lf 1941613))) (node (node (lf 43432789794827) (lf 3514795) (lf 43432789794827) (lf 43432789794827)) (node (lf 35737953558553) (lf 16107536496) (lf 35737953558553) (lf 35737953558553)) (node (lf 729159) (lf 1008918478260535372) (lf 729159) (lf 729159)) (node (lf 141303419363565) (lf 1062972121565462608) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 352291) (lf 11274838056) (lf 352291) (lf 352291)) (node (lf 69823350956063) (lf 136353267253326) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389402717) (lf 9150539923744552026166) (lf 8389402717) (lf 8389402717)) (node (lf 8523800631) (lf 1153029268558086192) (lf 8523800631) (lf 8523800631))) (node (node (lf 128105521160359) (lf 107214597963806) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217785703672605851654) (lf 7822284261949826400280) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 1008922873220038740) (lf 7047274535) (lf 7047274535)) (lf 141303956250849))) (node (node (node (lf 4765048839) (lf 3326269) (lf 4765048839) (lf 4765048839)) (node (lf 92487031319406406267060242) (lf 105563317338136) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8191291231262545068174) (lf 1117005965339246622) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823917) (lf 1062972119015325738) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3422724115) (lf 3309933) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184567) (lf 102266795671606) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023635) (lf 1135007169977434158) (lf 2023635) (lf 2023635)) (node (lf 141303419314353) (lf 7231952413996934955016) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 15369347237) (lf 12886237248) (lf 15369347237) (lf 15369347237)) (node (lf 12819316918) (lf 16644030584) (lf 12819316918) (lf 12819316918)) (node (lf 15101272273) (lf 8265060181606887161914) (lf 15101272273) (lf 15101272273)) (node (lf 141303956300009) (lf 1153049060304551992) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8560118009301034107016) (lf 136350985904248) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259970569) (lf 1008889887871205400) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 1004400582565707784) (lf 66528037642313) (lf 66528037642313)) (lf 3318163))) (node (node (node (lf 79791760605869319544422404) (lf 3408201) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16376021156) (lf 13422362654) (lf 16376021156) (lf 16376021156)) (node (lf 123709085573325) (lf 7084369471799921393704) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856700463) (lf 1004407182454145074) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12282175639) (lf 3309941) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399003) (lf 123157785346106) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510288921) (lf 109959619084334) (lf 6510288921) (lf 6510288921)) (node (lf 16577880243) (lf 17180360724) (lf 16577880243) (lf 16577880243))) (node (node (lf 1035920284480454790) (lf 14228676692) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 17248559289) (lf 7084306412609045069848) (lf 17248559289) (lf 17248559289)) (node (lf 1892547) (lf 7822338327135587500096) (lf 1892547) (lf 1892547)) (node (lf 8523833451) (lf 1153055658179723332) (lf 8523833451) (lf 8523833451))) (node (node (lf 15906218155) (lf 900825489529700416) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035209) (lf 102266124582942) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 1004407180038225934) (lf 132506789388489) (lf 132506789388489)) (lf 3408153)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 61027123585067) (lf 109964250038344) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344827939109294114947140) (lf 864791188308672542) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 1004399484933111844) (lf 7449960491) (lf 7449960491))) (node (node (lf 1400971) (lf 3490135) (lf 1400971) (lf 1400971)) (node (lf 135802102669479) (lf 136350717116456) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728707) (lf 9298167911833444024360) (lf 1728707) (lf 1728707)) (node (lf 62129856913457) (lf 17181597756) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3959644179) (lf 3473791) (lf 3959644179) (lf 3959644179)) (node (lf 173731159187514) (lf 138551887888456) (lf 173731159187514) (lf 173731159187514)) (node (lf 1007691) (lf 837769594705231926) (lf 1007691) (lf 1007691)) (node (lf 16712114405) (lf 6789194546121779052586) (lf 16712114405) (lf 16712114405))) (node (node (lf 31339370061833) (lf 107212584632344) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377247941) (lf 8264961083723387158552) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 1135017065716875336) (lf 15638241445) (lf 15638241445)) (lf 140754468897004))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607917) (lf 123158389571680) (lf 132504104607917) (lf 132504104607917)) (node (lf 100948774286038799349235726) (lf 1008911876090232862) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792429645) (lf 1004417077253636134) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9961448981879698046982) (lf 3228003) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 66524279136281) (lf 12214255662) (lf 66524279136281) (lf 66524279136281)) (node (lf 679959) (lf 1135023665873649748) (lf 679959) (lf 679959)) (node (lf 132507192074449) (lf 1071986468652433516) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1400995) (lf 376867) (lf 1400995) (lf 1400995)) (node (lf 34638576082975) (lf 131955623329876) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826911) (lf 1080963974583681078) (lf 1826911) (lf 1826911)) (node (lf 16712130743) (lf 1153055656837546032) (lf 16712130743) (lf 16712130743))) (node (node (lf 128104984289445) (lf 116561319460894) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503843527) (lf 9298059816646293913624) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 1080987064327864416) (lf 6912794663) (lf 6912794663)) (lf 1157563659344150720))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (node (lf 12550824083) (lf 116558433779736) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 123153758814238) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 1004400585250062384) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46730922074117) (lf 3285391) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953526441) (lf 113261912113206) (lf 12953526441) (lf 12953526441)) (node (lf 1826967) (lf 1008908577555300398) (lf 1826967) (lf 1826967)) (node (lf 9445818464107210014896) (lf 1153025967338799112) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 56628540203047) (lf 13423108168) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356228145) (lf 83565970964504) (lf 35738356228145) (lf 35738356228145)) (node (lf 843877) (lf 927843786276061242) (lf 843877) (lf 843877)) (node (lf 141303956185273) (lf 936856480001851452) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10994736881380117200906) (lf 109964249595950) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754527527676485877768) (lf 1116976278928293912) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820840) (lf 1004417075240370184) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178761))) (node (node (node (lf 110511187370119) (lf 3391821) (lf 110511187370119) (lf 110511187370119)) (node (lf 34638441930791) (lf 15033171998) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353743) (lf 7084387486198430908456) (lf 132506252353743) (lf 132506252353743)) (node (lf 110621361578709332567834702) (lf 122607895019576) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (node (lf 94902964506261946789871642) (lf 12483280954) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101272277) (lf 1008919572671741998) (lf 15101272277) (lf 15101272277)) (node (lf 68727597867123) (lf 140753863868436) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 26940786663461) (lf 15033983072) (lf 26940786663461) (lf 26940786663461)) (node (lf 565315) (lf 8264898033328603856920) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 918839885556187200) (lf 1990851) (lf 1990851)) (node (lf 16980598971) (lf 1153055658985029712) (lf 16980598971) (lf 16980598971))) (node (node (lf 15906218149) (lf 954870336271843392) (lf 15906218149) (lf 15906218149)) (node (lf 8560226109437932765320) (lf 136350985551902) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 1062972117136277518) (lf 128108474212521) (lf 128108474212521)) (lf 3522841))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 155653) (lf 155653)) (node (lf 61026184060971) (lf 1135014321366990912) (lf 61026184060971) (lf 61026184060971)) (node (lf 5302231115) (lf 105557411610654) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063176) (lf 122606955347988) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 756688309476966532) (lf 3359055) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 93694038668630720082395158) (lf 11544100904) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8855446076609906966728) (lf 8855301938875533361192) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1080995317913796814) (lf 1044957721445335096) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10330573028832560988180) (lf 3219847) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001528610995) (lf 123158187999296) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711950553) (lf 116556688949294) (lf 16711950553) (lf 16711950553)) (node (lf 13724918087124272316500) (lf 140748494700580) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 26940786663433) (lf 16644333688) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663171) (lf 1116987275789402136) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 9150666030031676768320) (lf 7047258181) (lf 7047258181)) (lf 68727732084845))) (node (node (node (lf 1597579) (lf 3260715) (lf 1597579) (lf 1597579)) (node (lf 61027123585039) (lf 1008919579315667022) (lf 61027123585039) (lf 61027123585039)) (node (lf 12249124504285802504260) (lf 1135007169977434142) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15906726059) (lf 1044957720103157796) (lf 15906726059) (lf 15906726059))) (node (node (lf 1417355) (lf 3539291) (lf 1417355) (lf 1417355)) (node (lf 9076653869361651925158) (lf 12483657786) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 927841590339813430) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129454063665) (lf 1044957721847988286) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86441664369572064459407374) (lf 10939990040) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244511) (lf 131955086458956) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 8855301946572114755638) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513108) (lf 1153055656434892842) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 101716168335525) (lf 107212585287704) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670170696942895236) (lf 7379535382582227583000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 9150666036628746534988) (lf 16443547813) (lf 16443547813)) (lf 14093884494345342271550))) (node (node (node (lf 1105927) (lf 3277113) (lf 1105927) (lf 1105927)) (node (lf 131954281685160) (lf 138551552360572) (lf 131954281685160) (lf 131954281685160)) (node (lf 114912858300559) (lf 1117002666804314142) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091627) (lf 1004399485335765034) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113259295359110) (lf 3228009) (lf 113259295359110) (lf 113259295359110)) (node (lf 11511056563710617518104) (lf 13825065006) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 103367511432038938879508502) (lf 1117024660526923888) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419347177) (lf 6125057697579801018376) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10773348921001831055364) (lf 12214362166) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 69823216672799) (lf 136354475212896) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843423) (lf 7527136375461634375738) (lf 1843423) (lf 1843423)) (node (lf 66528440393833) (lf 140749836877880) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 128104984289417) (lf 138551552344094) (lf 128104984289417) (lf 128104984289417)) (node (lf 40136939708425) (lf 918817895323631640) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 1135043453995942008) (lf 16040911015) (lf 16040911015)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 12416606373) (lf 10201579544) (lf 12416606373) (lf 12416606373)) (node (lf 62127843434569) (lf 136347898544158) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855504637150434525356) (lf 950373882396278832) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080579607) (lf 3506545) (lf 2080579607) (lf 2080579607)) (node (lf 16711622809) (lf 138550679928886) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 900825483422728238) (lf 1777753) (lf 1777753)) (node (lf 7852679219) (lf 7010528438015769264142) (lf 7852679219) (lf 7852679219))) (node (node (lf 88859811120685952352403462) (lf 13691805772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691389105) (lf 954846689523646488) (lf 106115691389105) (lf 106115691389105)) (node (lf 106994141370981130044981282) (lf 1008908579568877626) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9187586568371679461560) (lf 140753461166140) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8633913990596238000266) (lf 136352529055790) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147913) (lf 864783491727163422) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803303) (lf 1004392886386851854) (lf 136905372803303) (lf 136905372803303)) (lf 3244303)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637904994319) (lf 927851487487967304) (lf 34637904994319) (lf 34637904994319)) (node (lf 15772262603) (lf 116553870065694) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579047833768) (lf 122608700391444) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 900812294652502150) (lf 3391829) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 93696104730989123407757334) (lf 105564391079976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080987069898670280) (lf 7822320299542938452008) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 131957436235982) (lf 116011630624828) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14563877001) (lf 3441021) (lf 14563877001) (lf 14563877001)) (node (lf 137451705688242) (lf 12885934144) (lf 137451705688242) (lf 137451705688242)) (node (lf 16711884953) (lf 1135039055815114798) (lf 16711884953) (lf 16711884953)) (node (lf 16712114419) (lf 1153055656032239652) (lf 16712114419) (lf 16712114419))) (node (node (lf 57727112241161) (lf 16912449603) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 864774695634190360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 8855392028460266979400) (lf 7315693605) (lf 7315693605)) (lf 14020088513050675216444))) (node (node (node (lf 1409359877) (lf 3244337) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446953) (lf 1117009268907638868) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027432133) (lf 954865381221548062) (lf 14027432133) (lf 14027432133)) (node (lf 16846250155) (lf 1004396186532397094) (lf 16846250155) (lf 16846250155))) (node (node (lf 1679533) (lf 3440993) (lf 1679533) (lf 1679533)) (node (lf 9076653868811560468630) (lf 13825835086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118761551708356) (lf 1080966176693944378) (lf 118761551708356) (lf 118761551708356)) (node (lf 13577312605488242360368) (lf 140751649882174) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 15033958552) (lf 548894) (lf 15033958552) (lf 15033958552)) (node (lf 69823350956087) (lf 116562057658446) (lf 69823350956087) (lf 69823350956087)) (node (lf 137453853360330) (lf 8265060179407863906358) (lf 137453853360330) (lf 137453853360330)) (node (lf 8523800691) (lf 1153022671488221232) (lf 8523800691) (lf 8523800691))) (node (node (lf 97318121824393) (lf 100059182293022) (lf 97318121824393) (lf 97318121824393)) (node (lf 4899528711) (lf 9297996766251510611992) (lf 4899528711) (lf 4899528711)) (node (lf 7449944167) (lf 9150539936938691559502) (lf 7449944167) (lf 7449944167)) (lf 141304224751809))) (node (node (node (lf 4764803079) (lf 3178813) (lf 4764803079) (lf 4764803079)) (node (lf 11289920815357227327522) (lf 10200924184) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 113813078204559) (lf 1117004865827602462) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127639725) (lf 1004410480452206634) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 3195245) (lf 1204243) (lf 1204243)) (node (lf 12416639129) (lf 16643981358) (lf 12416639129) (lf 12416639129)) (node (lf 2023641) (lf 927841584031383598) (lf 2023641) (lf 2023641)) (node (lf 141303419347121) (lf 8560036922513145774088) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11342749829) (lf 12482797626) (lf 11342749829) (lf 11342749829)) (node (lf 105565935583414) (lf 138554572243056) (lf 105565935583414) (lf 105565935583414)) (node (lf 1585320401457348696) (lf 7822320309438543102010) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 13872496543863466033208) (lf 1153025970560024632) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8560081976655523119240) (lf 1116999921246863400) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874309) (lf 8855446045267516456984) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1004393985495842824) (lf 1908841) (lf 1908841)) (lf 3260675))) (node (node (node (lf 40133852209157) (lf 3342661) (lf 40133852209157) (lf 40133852209157)) (node (lf 12349489316) (lf 12214255646) (lf 12349489316) (lf 12349489316)) (node (lf 62128917192781) (lf 1008898681950552104) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1099000916437008432) (lf 1957999) (lf 1957999))) (node (node (lf 3691241495) (lf 3195253) (lf 3691241495) (lf 3691241495)) (node (lf 1531963) (lf 112162668904506) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 105561572507694) (lf 5973385241) (lf 5973385241)) (node (lf 16577896691) (lf 1153029266276384782) (lf 16577896691) (lf 16577896691))) (node (node (lf 127005875298439) (lf 14227767331) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197744817) (lf 83571339673624) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876163) (lf 8855337980866691924032) (lf 1876163) (lf 1876163)) (node (lf 8523849851) (lf 8560226106682844512324) (lf 8523849851) (lf 8523849851))) (node (node (lf 130304007577771) (lf 107214598553654) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595131529) (lf 92367432777758) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 1004400582968360974) (lf 136904835915945) (lf 136904835915945)) (lf 3277077)))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (node (lf 25841409253391) (lf 1080973874818842696) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 138546786975774) (lf 1679437) (lf 1679437)) (node (lf 8255283307) (lf 17181696020) (lf 8255283307) (lf 8255283307))) (node (node (lf 2885902347) (lf 3539285) (lf 2885902347) (lf 2885902347)) (node (lf 105015777091735) (lf 116559507521576) (lf 105015777091735) (lf 105015777091735)) (node (lf 942163) (lf 900812292907139112) (lf 942163) (lf 942163)) (node (lf 62129856946257) (lf 130856849883196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080595987) (lf 3383707) (lf 2080595987) (lf 2080595987)) (node (lf 173727132655674) (lf 123158724870216) (lf 173727132655674) (lf 173727132655674)) (node (lf 761883) (lf 7084387493895012302902) (lf 761883) (lf 761883)) (node (lf 139104933028069) (lf 1071947978161750054) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31338833158153) (lf 1032259) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840344261) (lf 1116976278525034520) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 9298167929425630068808) (lf 15906709733) (lf 15906709733)) (lf 140754468946164))) (node (node (node (lf 4630683653) (lf 3227955) (lf 4630683653) (lf 4630683653)) (node (lf 1369155863667154984) (lf 1080987068958376032) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1695823) (lf 1135009369000722462) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 122606687060006) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 25840603750407) (lf 3539297) (lf 25840603750407) (lf 25840603750407)) (node (lf 66524816023607) (lf 16644407416) (lf 66524816023607) (lf 66524816023607)) (node (lf 974937) (lf 1117005968829251662) (lf 974937) (lf 974937)) (node (lf 132507192107217) (lf 1071979320820219984) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 417827) (lf 1409059) (lf 417827) (lf 417827)) (node (lf 34638576148527) (lf 138552290541646) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 8855446061760190873654) (lf 6241820749) (lf 6241820749)) (node (lf 7986798647) (lf 1153049059767681072) (lf 7986798647) (lf 7986798647))) (node (node (lf 128104447402121) (lf 107214866432030) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893181639) (lf 9150449835259330035736) (lf 13893181639) (lf 13893181639)) (node (lf 7449927751) (lf 9150666041026793046100) (lf 7449927751) (lf 7449927751)) (lf 141303956250817))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 12550856883) (lf 109961363914776) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125297806) (lf 1080987063388209182) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091597) (lf 1071979318270083114) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3422740499) (lf 3342701) (lf 3422740499) (lf 3422740499)) (node (lf 101717107875993) (lf 105565330604086) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728663) (lf 100064014286894) (lf 1728663) (lf 1728663)) (node (lf 132506789224625) (lf 1153022668803866632) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8412490009117514285188) (lf 12885450816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 16912466044) (lf 1581121) (lf 1581121)) (node (lf 17248821465) (lf 9298077849736501100602) (lf 17248821465) (lf 17248821465)) (node (lf 136905775456441) (lf 1153051259327840312) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10994520702000933650442) (lf 136352529481848) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729796874249) (lf 9298239960631389061144) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642281) (lf 1004403881100640264) (lf 66528037642281) (lf 66528037642281)) (lf 3326211))) (node (node (node (lf 9740205152083657170950) (lf 3424585) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16376070308) (lf 13690830878) (lf 16376070308) (lf 16376070308)) (node (lf 132505178595533) (lf 8264961092519480180776) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438324303) (lf 1044957721042681906) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12282159251) (lf 3252619) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 131953878499386) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901705) (lf 1008918473160097838) (lf 8120901705) (lf 8120901705)) (node (lf 16846315699) (lf 140750642249748) (lf 16846315699) (lf 16846315699))) (node (node (lf 8486322021408760414342) (lf 15033172003) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17248559281) (lf 7379454317788934766616) (lf 17248559281) (lf 17248559281)) (node (lf 1990891) (lf 8265060184905422045248) (lf 1990891) (lf 1990891)) (node (lf 8523833403) (lf 8781695128555888640080) (lf 8523833403) (lf 8523833403))) (node (node (lf 11879686309) (lf 900827140743299136) (lf 11879686309) (lf 11879686309)) (node (lf 128107668906121) (lf 116559775957022) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388457) (lf 1004410478573158414) (lf 132506789388457) (lf 132506789388457)) (lf 3424537)))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 61026049810447) (lf 927853686511222860) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249052440094493458500) (lf 900819985864507422) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7181262891) (lf 1004403882979688484) (lf 7181262891) (lf 7181262891))) (node (node (lf 1663115) (lf 3359067) (lf 1663115) (lf 1663115)) (node (lf 105015642841255) (lf 138549740404776) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990867) (lf 1008898683964227624) (lf 1990867) (lf 1990867)) (node (lf 62129856716849) (lf 17180647484) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10551960965571011592206) (lf 3506559) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 173731159212093) (lf 13422805064) (lf 173731159212093) (lf 173731159212093)) (node (lf 614427) (lf 7379562420672666271798) (lf 614427) (lf 614427)) (node (lf 16712114389) (lf 1153018273038991402) (lf 16712114389) (lf 16712114389))) (node (node (lf 57728186064937) (lf 900827138058944536) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747289221) (lf 8855256894083166552088) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 9150512914241415659596) (lf 16443613413) (lf 16443613413)) (lf 69826975227967))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607913) (lf 1117024662070427760) (lf 132504104607913) (lf 132504104607913)) (node (lf 100949364644900102929465358) (lf 1135012667535654942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314408036) (lf 1044957720237375526) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9961593105863866925062) (lf 3309923) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737953443865) (lf 12482723886) (lf 35737953443865) (lf 35737953443865)) (node (lf 778263) (lf 116559776301140) (lf 778263) (lf 778263)) (node (lf 132507192074417) (lf 140753327874156) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1466531) (lf 548910) (lf 1466531) (lf 1466531)) (node (lf 69823216705583) (lf 136353669906516) (lf 69823216705583) (lf 69823216705583)) (node (lf 794719) (lf 9298276005921082507318) (lf 794719) (lf 794719)) (node (lf 16577880247) (lf 140749434224690) (lf 16577880247) (lf 16577880247))) (node (node (lf 101716168319113) (lf 123158389325854) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893165191) (lf 900803496814116888) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 1117015861346893920) (lf 16040927463) (lf 16040927463)) (lf 1157563658807279808))) (node (node (node (lf 10134610055) (lf 3506497) (lf 10134610055) (lf 10134610055)) (node (lf 16308986035) (lf 123155503644696) (lf 16308986035) (lf 16308986035)) (node (lf 44535523156041) (lf 1117024657037197342) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590573) (lf 950360688256548912) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1243006692703223812) (lf 3342703) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953526425) (lf 116560447045686) (lf 12953526425) (lf 12953526425)) (node (lf 2023623) (lf 1080966172666970158) (lf 2023623) (lf 2023623)) (node (lf 8892402629997261095088) (lf 1153029265873731592) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88858040197222780681601030) (lf 13422362691) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738222010417) (lf 819738698689265688) (lf 35738222010417) (lf 35738222010417)) (node (lf 876645) (lf 8265096210403906191418) (lf 876645) (lf 876645)) (node (lf 136904835801273) (lf 140750642249788) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 102815948431499) (lf 112163272884270) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485861384) (lf 1134990677437808664) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807456308923179341512744) (lf 1044957718224109576) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211529))) (node (node (node (lf 110512261111943) (lf 3440973) (lf 110512261111943) (lf 110512261111943)) (node (lf 31339772698647) (lf 16107044894) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556937) (lf 7822257249148155150376) (lf 123709085556937) (lf 123709085556937)) (node (lf 110621361578709332567834670) (lf 950363987328352312) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13745439023113) (lf 3449251) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665770) (lf 109964048269376) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368585) (lf 1117005965339246638) (lf 14564368585) (lf 14564368585)) (node (lf 68727329415253) (lf 6494001601647080685604) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 31338833174565) (lf 16107044899) (lf 31338833174565) (lf 31338833174565)) (node (lf 581699) (lf 9150341748868272947224) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 7822347334334842257472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16846315707) (lf 1153051262549065832) (lf 16846315707) (lf 16846315707))) (node (node (lf 1062946280693907620) (lf 1008911880586788928) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262138234951729288) (lf 138550008840222) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 1071979316391034894) (lf 136905372803273) (lf 136905372803273)) (lf 3359007))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 90119) (lf 90119)) (node (lf 34637904994343) (lf 105564056043584) (lf 34637904994343) (lf 34637904994343)) (node (lf 7181279307) (lf 109955994992670) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052579048063144) (lf 122607358050324) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 900803497552822404) (lf 3457359) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93696104730989123407855654) (lf 11274666024) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008921229322191048) (lf 9150449844055423057960) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 131957436268774) (lf 1071979319209607224) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10330573028832560988168) (lf 3375485) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001528610987) (lf 131954281152576) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272217) (lf 1117015860944044078) (lf 15101272217) (lf 15101272217)) (node (lf 13724936101522781798484) (lf 1153049058962374692) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 57727649128487) (lf 16643981379) (lf 57727649128487) (lf 57727649128487)) (node (lf 1613893) (lf 94568201568280) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 9298077857433082495048) (lf 7047258149) (lf 7047258149)) (lf 68727732084797))) (node (node (node (lf 1597587) (lf 3326251) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 1008922877850550356) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 100064014286878) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846282987) (lf 1062972118612672548) (lf 16846282987) (lf 16846282987))) (node (node (lf 1679499) (lf 3318163) (lf 1679499) (lf 1679499)) (node (lf 9076653869361651925142) (lf 12886310976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 954863188104085558) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992464) (lf 1062972120357503038) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1581209) (lf 10201096216) (lf 1581209) (lf 1581209)) (node (lf 69823350956091) (lf 136353133035596) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 864791192469504054) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 1153019372953288752) (lf 2023543) (lf 2023543))) (node (node (lf 92919941079177) (lf 11543011358) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 7527109335172172431384) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 9298276018015710412876) (lf 15369543845) (lf 15369543845)) (lf 115457101795695841518534718))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1006706695) (lf 1006706695)) (node (lf 1080969475564863656) (lf 10200793112) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 114912858267791) (lf 1135017065582231582) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873101) (lf 1004403883382341674) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13825597578) (lf 3309929) (lf 13825597578) (lf 13825597578)) (node (lf 11511308769138242404392) (lf 14227767342) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1777875) (lf 131952939090032) (lf 1777875) (lf 1777875)) (node (lf 132507057856721) (lf 6493992579054663139336) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1315106069256880132) (lf 13087719478) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 69823216607263) (lf 138553498501216) (lf 69823216607263) (lf 69823216607263)) (node (lf 1827023) (lf 7600923351756606799930) (lf 1827023) (lf 1827023)) (node (lf 66528306077753) (lf 7674701319752812838968) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 128105521160329) (lf 13087260702) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874311) (lf 8265096191712208519192) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 1004380791356112904) (lf 16577781927) (lf 16577781927)) (lf 3195139))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443187379) (lf 11274616862) (lf 16443187379) (lf 16443187379)) (node (lf 62128917192783) (lf 837761893560336424) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368015970476) (lf 1044957720908464176) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3691192343) (lf 3359091) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184553) (lf 12214845494) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510288981) (lf 1008911876090232878) (lf 6510288981) (lf 6510288981)) (node (lf 7986896947) (lf 7010555459613533536270) (lf 7986896947) (lf 7986896947))) (node (node (lf 100616656707719) (lf 13825064995) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575609) (lf 1008889885857398808) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 9150666026733141884986) (lf 1892581) (lf 1892581)) (node (lf 9445854497302006923448) (lf 140753863868476) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1053944578863022218) (lf 13087260718) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107132035269) (lf 900812289282998302) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 1004393985898496014) (lf 132506789404873) (lf 132506789404873)) (lf 3293455)))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 1106053) (lf 1106053)) (node (lf 61027123601455) (lf 954873083104755784) (lf 61027123601455) (lf 61027123601455)) (node (lf 15772278987) (lf 123151745138718) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052578913616040) (lf 127558314950676) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 900812294652502148) (lf 3424597) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 105015777091763) (lf 109962437656616) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898653896) (lf 8265042157312772997160) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 131407344877774) (lf 116012436029500) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14564139161) (lf 3506557) (lf 14564139161) (lf 14564139161)) (node (lf 137451705688234) (lf 112163608428616) (lf 137451705688234) (lf 137451705688234)) (node (lf 761939) (lf 131949851967534) (lf 761939) (lf 761939)) (node (lf 139104664576213) (lf 6789194543922755797030) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31339370061861) (lf 16913031292) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115941660810297348) (lf 900803493190025240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 9150539933640156676168) (lf 7852564549) (lf 7852564549)) (lf 14020088513050138345532))) (node (node (node (lf 2483101701) (lf 3326257) (lf 2483101701) (lf 2483101701)) (node (lf 1369129474381430824) (lf 1135023667417153620) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15906513101) (lf 1008908577555300382) (lf 15906513101) (lf 15906513101)) (node (lf 15772246187) (lf 1004399485067329574) (lf 15772246187) (lf 15772246187))) (node (node (lf 112161729888388) (lf 3473761) (lf 112161729888388) (lf 112161729888388)) (node (lf 1515577) (lf 14228488276) (lf 1515577) (lf 1515577)) (node (lf 134154915848402) (lf 1116994973712973882) (lf 134154915848402) (lf 134154915848402)) (node (lf 13577312604388730732592) (lf 140752455188542) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 303139) (lf 1597470) (lf 303139) (lf 303139)) (node (lf 35738356146207) (lf 123159127523406) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510321749) (lf 918834387998048310) (lf 6510321749) (lf 6510321749)) (node (lf 7986896951) (lf 855780690384879664) (lf 7986896951) (lf 7986896951))) (node (node (lf 128104984289447) (lf 100066497314846) (lf 128104984289447) (lf 128104984289447)) (node (lf 6912860231) (lf 837753102030815256) (lf 6912860231) (lf 6912860231)) (node (lf 7986815079) (lf 1135020364251758670) (lf 7986815079) (lf 7986815079)) (lf 141304224686305))) (node (node (node (lf 2617368583) (lf 3244349) (lf 2617368583) (lf 2617368583)) (node (lf 11289920813158002606098) (lf 100065759117336) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405532717199) (lf 1135019264605519902) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091621) (lf 1004417077522071594) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1543675923) (lf 3244397) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 16912449582) (lf 16711622839) (lf 16711622839)) (node (lf 1777815) (lf 1008906378532012078) (lf 1777815) (lf 1777815)) (node (lf 132507057660081) (lf 1153012773199069192) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15369314469) (lf 13087752250) (lf 15369314469) (lf 15369314469)) (node (lf 12886466746) (lf 16107159664) (lf 12886466746) (lf 12886466746)) (node (lf 1585320401457348688) (lf 8265042167208377647162) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 13872496543862660726840) (lf 7674728341350577111096) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8560118005452542083208) (lf 107213659029544) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 9150593950447406153752) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243913) (lf 1004396184519131144) (lf 62129454243913) (lf 62129454243913)) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 3162439) (lf 40134926082057) (lf 40134926082057)) (node (lf 134152768077988) (lf 12482723870) (lf 134152768077988) (lf 134152768077988)) (node (lf 62128917192777) (lf 92367432826920) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574799) (lf 140752455073840) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10268893331) (lf 3228021) (lf 10268893331) (lf 10268893331)) (node (lf 34638710399027) (lf 113262180548666) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288969) (lf 954873077803057198) (lf 6510288969) (lf 6510288969)) (node (lf 16846332147) (lf 90163980304404) (lf 16846332147) (lf 16846332147))) (node (node (lf 819747502366670982) (lf 14228414548) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 17248559295) (lf 6715371531134182948888) (lf 17248559295) (lf 17248559295)) (node (lf 1925351) (lf 9298059838636526469184) (lf 1925351) (lf 1925351)) (node (lf 8389615675) (lf 1153035866970128452) (lf 8389615675) (lf 8389615675))) (node (node (lf 11611234469) (lf 864793393975787578) (lf 11611234469) (lf 11611234469)) (node (lf 128107668971721) (lf 11543101470) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608430249) (lf 1004403881503293454) (lf 128108608430249) (lf 128108608430249)) (lf 3293461)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 61026049810471) (lf 1117002671837872200) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710789) (lf 8456093726) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 1004393987374891044) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3359063) (lf 5033517067) (lf 5033517067)) (node (lf 135802505339063) (lf 123156577386536) (lf 135802505339063) (lf 135802505339063)) (node (lf 679955) (lf 927833890671411240) (lf 679955) (lf 679955)) (node (lf 62129856946225) (lf 134154579509308) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080595979) (lf 3408255) (lf 2080595979) (lf 2080595979)) (node (lf 1423205656265465914) (lf 131954818023496) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1007699) (lf 8855274924974350483510) (lf 1007699) (lf 1007699)) (node (lf 139104933028053) (lf 140748628918310) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 57728185999397) (lf 1597566) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377215173) (lf 6863008534118911098904) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 1008916276150272072) (lf 16443580645) (lf 16443580645)) (lf 140754468946156))) (node (node (node (lf 4630814725) (lf 3309875) (lf 4630814725) (lf 4630814725)) (node (lf 106114751766697) (lf 1117015865977405536) (lf 106114751766697) (lf 106114751766697)) (node (lf 61028331806735) (lf 102263037575198) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792478797) (lf 1004407181648838694) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43432789794823) (lf 3162467) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339772715033) (lf 16912842876) (lf 31339772715033) (lf 31339772715033)) (node (lf 729111) (lf 1008922876307046484) (lf 729111) (lf 729111)) (node (lf 132507192107185) (lf 1071984269629177960) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1351843) (lf 1409187) (lf 1351843) (lf 1351843)) (node (lf 34638576148511) (lf 13825458254) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369941) (lf 9150593966940080570422) (lf 8389369941) (lf 8389369941)) (node (lf 16712130803) (lf 1153051258790969392) (lf 16712130803) (lf 16712130803))) (node (node (lf 101716705222821) (lf 107215269134366) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503794375) (lf 7822320290746845429784) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 9298276022413756923988) (lf 7449927719) (lf 7449927719)) (lf 1157563659344281824))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 112160387203096) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125265038) (lf 1117015860944044062) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091565) (lf 1099000916034355242) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 115460667523219) (lf 3162479) (lf 115460667523219) (lf 115460667523219)) (node (lf 136901614297257) (lf 109963377180726) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827015) (lf 864793387331960878) (lf 1827015) (lf 1827015)) (node (lf 141303419117745) (lf 140746615652360) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1368103) (lf 13087801408) (lf 1368103) (lf 1368103)) (node (lf 35738356260921) (lf 756688302966554648) (lf 35738356260921) (lf 35738356260921)) (node (lf 17248821457) (lf 918836587021303866) (lf 17248821457) (lf 17248821457)) (node (lf 141303956283625) (lf 1153052358839484472) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10994736881380318601250) (lf 105564055535662) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 99135754527527676485877828) (lf 1080947481909264408) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 122604673794056) (lf 62129453998121) (lf 62129453998121)) (lf 3350935))) (node (node (node (lf 9740205152083657170948) (lf 3457353) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1499191) (lf 13825064990) (lf 1499191) (lf 1499191)) (node (lf 123709085573321) (lf 9150404808059149271080) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438324271) (lf 1071979318806954034) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12282159239) (lf 3375481) (lf 12282159239) (lf 12282159239)) (node (lf 67624059232299) (lf 136351925076026) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973286937) (lf 1117004865827602478) (lf 5973286937) (lf 5973286937)) (node (lf 9224480056519836713138) (lf 140753058463764) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1035927981061849222) (lf 15033720928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027620231119024) (lf 7527028270378879615000) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925315) (lf 8855355995265201438784) (lf 1925315) (lf 1925315)) (node (lf 16980599027) (lf 1153049061915164752) (lf 16980599027) (lf 16980599027))) (node (node (lf 130304007577765) (lf 918841539252813888) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769540) (lf 123156845821982) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899593) (lf 1004417075643023374) (lf 136904835899593) (lf 136904835899593)) (lf 3473689)))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 34637770711055) (lf 1080976073842098252) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124497688531386436) (lf 927841584031383582) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040960235) (lf 122606552842276) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3391835) (lf 11476787339) (lf 11476787339)) (node (lf 105015642742935) (lf 11275321384) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728659) (lf 109962706092078) (lf 1728659) (lf 1728659)) (node (lf 62129722695761) (lf 17181696060) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10551960982613777399830) (lf 3539327) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 113263388508236) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 7527136373262611120182) (lf 1007643) (lf 1007643)) (node (lf 16980549861) (lf 140748897353770) (lf 16980549861) (lf 16980549861))) (node (node (lf 57727649128457) (lf 1080971123154092056) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172896167502018) (lf 9150404799263056248856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 8855446073854818779212) (lf 15906676933) (lf 15906676933)) (lf 14093884496544902529118))) (node (node (node (lf 1351813) (lf 3506487) (lf 1351813) (lf 1351813)) (node (lf 105564995944616) (lf 1135039060579942512) (lf 105564995944616) (lf 105564995944616)) (node (lf 100949364644900102929432590) (lf 105561572507678) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148749317144652) (lf 1071979318001647654) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 81605370723245044522893318) (lf 3342691) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 66524816023593) (lf 12885426222) (lf 66524816023593) (lf 66524816023593)) (node (lf 974919) (lf 1080987067414872160) (lf 974919) (lf 974919)) (node (lf 141303419363537) (lf 140753462091886) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1351717) (lf 1597486) (lf 1351717) (lf 1351717)) (node (lf 69823216705567) (lf 138552693194836) (lf 69823216705567) (lf 69823216705567)) (node (lf 778319) (lf 1116992771602710582) (lf 778319) (lf 778319)) (node (lf 16577781943) (lf 1153049059901898802) (lf 16577781943) (lf 16577781943))) (node (node (lf 128104447385737) (lf 131954482479134) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486430125394151096454) (lf 8265060162915189489688) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 1135030259856408672) (lf 16577798375) (lf 16577798375)) (lf 1157561459784024256))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 133603213631667) (lf 131951596797976) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412365) (lf 1135039055815114782) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127393965) (lf 1004403883784994864) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1243039678052057092) (lf 3375473) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711688377) (lf 123157516910646) (lf 16711688377) (lf 16711688377)) (node (lf 1630359) (lf 1116994970222805038) (lf 1630359) (lf 1630359)) (node (lf 9445818464107209818288) (lf 1153035862943596552) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 88859811120685952419553314) (lf 13423370312) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702584) (lf 837753097467183128) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876647) (lf 8855446063959214129210) (lf 876647) (lf 876647)) (node (lf 9445854497302812360920) (lf 140751447654460) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 129205167038635) (lf 116561319460910) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 92362064068638) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751456828358694338600) (lf 1071979315988381704) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227913))) (node (node (node (lf 92919001325701) (lf 3457357) (lf 92919001325701) (lf 92919001325701)) (node (lf 65424767508519) (lf 16643981342) (lf 65424767508519) (lf 65424767508519)) (node (lf 132505178579145) (lf 8264979106917989695528) (lf 132505178579145) (lf 132505178579145)) (node (lf 110620845065368920025317422) (lf 1004407182856798264) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 31337759301653) (lf 3506553) (lf 31337759301653) (lf 31337759301653)) (node (lf 94905178124558541550665754) (lf 112163071557696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 1135020364117164078) (lf 16711885013) (lf 16711885013)) (node (lf 68727597867109) (lf 8560036937906308562980) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 22542605918217) (lf 16107462768) (lf 22542605918217) (lf 22542605918217)) (node (lf 614467) (lf 837764098891923480) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 927847084810944576) (lf 1876069) (lf 1876069)) (node (lf 16846250171) (lf 1153052362060709992) (lf 16846250171) (lf 16846250171))) (node (node (lf 26941189349415) (lf 1008913531800387648) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769480) (lf 11543756830) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803241) (lf 1099000914155307022) (lf 136905372803241) (lf 136905372803241)) (lf 3408159))))))
set_option maxRecDepth 524288 in
private def p31350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x436624e852ca1af170c30450d59f1200a23c9c5e50f261ddc3ca50d38e761d8a868c76d20fd433e24085588f2717c42be86450ef21e4a85fc76d217e3e2a852c85710ba245445987fd1162429408f50cd864e150445488b1122a22cc423891310ba0c043d1820506c1432e83e80e5116a047c403c861100d4326144883d91fa20f2863c8ad218b23f43fa50c38c723e0a860c7390e6e15f2832c35f0eea046442b891520c942fe7cf907ea0b7416c08f50bd921624243c750bb8ef61e5285cc85710ba245445987fd1162047c28a854ca16f245441d8288a0af415c48948ef91ea23ba84bd0970ff9423e2248688900b2014847836089570e4c25550b5893212ba859c0ed20e142c6299853d10ae22a448383610a9e1a8c3c750af893212aa856c8b3116142ae1678762a1533e94082408f81ca41c2046c08d001e023a853c2b306c540562de85952029429625b854ca1471c3438d857ca14308ac1b1509f84aa0c2a84ec76f06261e3284dc2550619426633887a2a12b150484a5097922a22a2832c54120c942562a688a9122a41963fe891320c941de2a090768fe713b424887f29fcb3f94136484190c22102849cf8d06be4246458908f91662172833c5090bfa1d9a446d067111942363b68f8d20fe422e4549089922a244a843c6550f2d421612a82cf054d420e2a08733065a1e82840c8a91f1941fe2a08733068a1e8283ec4f30a9941ee3d0891320f3245442b835ea0ef14cc82a9069121212d448588ab0a9941d61da83fea0e7242c48450718a860c9408c811ea0df22344858872911f23f4447506d8922139c254906b9f763e32834c5410eda41543d0890920cf242c48b47f389520414446890b0fe5419608f84c30f41418e3c6854d1f733ee4484506184aa0a9a38ac70b0e2a15f282fc8b31009417645888b311fd416e1af90598ffa415e48a8856a0ab1db43c64145806e0512829c4fd095941461c984aca09f0b0427c8106a09b026c7eb45c78b92171c271504b8c561a1a3b4c1390b921da2824c5790ade01640b9504791fe1fe645987f8a08b20c440450438b2a181a0a3c5950cc90016097824b000a051a46ac8d5101540ae13d85b72055207e2e1881ea0830a741a5503f8a12138a81ec4e1022540ee09e829d0b8606bc0b8503985da0c5281bc61b043a024c0ec48218b8606bc7ff4815809e0854097881502c2156c2af8143204e40ca40ac12f102a205c4818905101220840a1855d206540d6060805d09c5214646d8850a067024c10a81d8a0631b041b68244a05f1fb446d880ea05b14243018764a05704bc0be822102bd40a604f81e2a04f3f8c404486b914e21aa812c8191011408e0978146a04310ac2964429885214b21b2c3650489406e349901aa03f0ee4014501d86f6128c1c750198406024c80c4f878c363e1a80dc6130c79406609781d4a02f13f427150158d621822809c58d0c791da603281748ec31d842668768a02320b4462c8f51189207e02f81768f8b16f430f86b10d0d0c7640f87c5109a0c72807c8230f963f527f7cfef103d1f0e3e1800c8f8f1f1c006500d8b42198a805c8ef201323d446748ed91da241446150079ff219a21d3c38108620e9a479c37b0b1e128c1c84831920620c23fdc1070fb31f643fd47d38e0e037c3e988f2a00b20d447a8822a0070e041d348d180ca138a3e7c8d10f9e214418e48f190d2236c478500191aa23327ffc05f02e52356482882a8faf1f5c46a4819920620523e5c7cb103122fe2b287d7117d3ff630c81d69ff719847fcc6210c4614b27fbc815120620a27fac57d005205b42be80290e7e03dc1554ff3920a20827f0c1a3026e3fcc0aa85670ad23f827f9c00f002205cc2b781e29fe320c47f7c7c5109a0c527f6c62503c53fae069824a9fd33f8c42647ef8702010c2d383a28fa71f4c3f74fe7826e166c7f2c03f02a93f8e481881e9067205c48288329fc305cc00c81e29fbf13f42574fdd91ea219a7edc1370086169c0aa480d91ea20327ecc58d0066051a0f2c62f0146079245dc7cb117615927ebc62b03c519ae40f89031195199e33385690cd53f56099804f042a0582064c9150ff9031e063801901913f467ea8fd108d611745984fd59fa22c5c2308b109fa70afc15a82c116dd3dfe7bf87471ead3f4658f8b2508ca2c3a7e7c04b0b6605827e6c15104e93f2e051852c9f931bc42cb872490ef171430f868e8c1f238c43b460d8c1e159c3064fc78dae0912764c18702f63b227e2c54508e6102c2294fb18a8e3ec2316c62d03c53f0e1a88e209f83189c3424629862210063bf877d0af90fee20084cb07f5189e31486270a593efe207852d0c4e11627dec50b02253eee45585e3921622322f0c5e30ab617827dcc90b11553ede202841c897b130c25e87a09f6b151c1da840b08e2114a7d9c54508ee3ec61da84569f5f0ed42a2847708a53eb62a2847d0ab13eae3bd87989f53102c219468d8c56079a345c68d0ade1a2a7d3c54309f203941608123020e3e963fe89150fe13e8e2a181190eea04847d0c7a11f3f2014459891c9f3b078c316862f0a593e6e30c863c9f3316b430d867e9f2f192c32d857c9f2b193432e857c9f2713e415d874c9f230cac7c54f8f85c2044a7c6c53d09ce14bc2a64f8b81da047a7c4c09d0a593e1e099821b05e2075a7c2c12f0289) (ReplayFast.packedGroup 6 0x101421c506d87961d3a82dc255054540ce33883430f49406e33784389ffb1db484c4feb8b320e7a7ecc7ef04e91f1e01680d900e21f1c3ee4fcf876a0fda7dfc03d0959016e02d84e29f4703d40144f9d856e443a764c53f22d91e4e3d48792922b14f485c490b8a7a4292482c13b1f39240e08c905a91fb046489f48fb8e66444a47ac52f20d923a62a38fbe91cf0cfc7d141458b260512471c58120352376098903291b7061476448d7826a3faa466c18d1f9d23260998ffc917b04bc7ec48b38a023e3a090c54302410576098815c8aa314f42a84253826a094a127c135049d093609a824c84a304d4128424b826a092a0b0c13102c10596098816482bf04c40af41d9826607620eac13303a9076e09981da83af04cc0eb438d86f60e321c7c37b071d0e461bd8390828704bc0a1443b8a7e10ea254c4910951129624884a48a9f14f42a747a18a821e82092c543024904762a1811c8247150c09147a38a821e8a3cfc5410f3d1e9e2a087a6888314fc220443f8a7e10fa21cc53f087110f629f843c828304bc0a0489b9166226a3eac8b30fa91f2647a87c88fd723d43f547df91ea1f7a44fc905113d1f1e48287c690cb2414432480b920a202a45cc905119921fe471887e898b23f426248b791fa23ea451c90b114521be485886e90f7242c43d46eb922a1baa44cc9151131211e48a884690ab215446e48a790aa2322436c85510d91f9e45387e68fc3229c3f0484591b621123f6c8db0fd9159648185648767240c1d947c392061f0a452c90311ad1bae47386ea914723a43754565916e1592450c8bd0ac9227e45c85648a432294290489d9142148244dc8a30a41226644e852090df227c29044c5913213123eac89b09890ece43783b2801b1f5400647cd8f9a00323e4c7c9001945de394910b8eea046488541638262058a8bac0ed023f150c08f454b8a7a152a255c4fd09551e962a087a49f271cac7c94f918a863e428a1c50d2285414e24c905291e700d4479481f8272207a81bc133206d40a609d90289fff04e47ff504d82764132316c13b0c591a3609d868c873f0e041cf43a587020e9237bc49d0ded035e24f80d682ab04dc0aa4175827205d20bbc13902ed078609d81e08ab315142ac4173827205ca0b8c13902e105be09c816e8963126425844ad893212b2209c38508250e861c083a087470e041d144538a8e114a1dfc383077d079e09d81e683c704ec0f144558a8e1152228c54708a1115e2a3845688b3151c22c4263827a098a410c1391041079609d81e49fc307a47f04fad8a063eb28b9c5090bfa1d923c9c7190f261d82257c4ff093212ba8b8c25504e145be1db84e2a2db047428e843a895f1c7425747fb89e63e343fd88b4a2d71ea438c875f0f2a45848a85169a1d61d328b1c49922c5459e01c8084a2cb165c39285710c0d458e37c84aea2c3193c38f879aa2bf151c1da84e2a19f01a41c383f8a0130f942714867a012219a440c8b3110141f6449890e9163151486747f58a7a41f445888ad116623f447f87f5226f13e4161806f0bb244da2a6c53d0a99416e072905aa2bb102c2398432a2b723e43a451598a86039408f51578e321d8a8aad05706c5454e42b8360a2a31de43bb857c90eb23f443a46458c9e19128a7c4f7020d45360378aa8a26f44dc08346458c8a15f287dc5410eea43ea8a5c74f11ee244e48a854112261e8241ac8f51069452682e874ea1571cec38c90aaa28f1dd42a083390e661e8284ad095228b12dc25a8fa0a2871cec16c8766a2831c641728760a27f13c43ba833f212944f615c913b8e561d3a89cc5012255129e24884a6a1f3150c87c513789861d3a89ac2bf06c544ce1c48f70a2630eac1ed47fd8ffa245447b874ea23713fc88d512f856208b41b1512d826e09ba88ac38907ad44061998729057e150c07284f9222a44023e8c00d114e1f42865c543219544ae39090b49faf04ec7eb512981ca04127c5c543068a3e2a449c8b31125221648a8884a24f1dec38c8794a24b08b455951218a821ca48904fed82763fb2891c7af21c9444e1a19112a24319c435687a52112237a88dc499223512ae24c84aaa0a3126482848e191c6238288fc4cf09c21d8a3afc7390bca1d7a88ec22906620d8a88dc717095d446642b8362a22f1ea48435115922a215c47b87f106c61d3c0cf8106a2270564146511188f23ec2887c0e705160634083505b8ede1ca488549098a86416a152c2a51211416619280e506be4164838510da0e62162885c33f1f4315047d05109a1e21d3283dc54120f5441e26f84dd054d4416205852ca2071dec84d50df8a7a14cc3b690dea2031ff4489811f0a3e1e827f2cfe504e2169413642a5921623e2151c2a309c20a927d0cfa1023d43fe2488701095143f6189835ea1f71ca4193907aa1f3047c82c8362a1ef112406350f5a0ae0d82879c255059a09c2866c775219943c62f188f8a1df1ca483450638a7a13c429990629fbf12647ef484992162122876c4910712129241dc915107543ae84488f6912f245444b84c490c30cac43090b2a1d3147c83f50e78932140425750e58a8a120c2818558a0f31a6c3a748618ffa0c4c83c485f90c2217a871c91b110f238c44350e18e421e5285fc543068a42fa86fc7a12116153286ec4f50ba61d3a84cc541068e426286dc5490259)) (q (ReplayFast.packedGroup 6 0x26c92652718a2a144c7d0526f83be15f2420c841123d47de27587010a6e47da936cf9324b743ac8a350c98e66432448c52519fe620aa925c3b508f20ffa922c32b01da24541af5053a47e15321ccc39920a526a64d483f6a4871f5c31f523785a61cec6635235922622a28d6c5e50ec145b684b926aa2cf1954219505da29a2a12806c7010e993b6e28485fd07ed330e15b8f4c99830d1c338926722b132ae83987fe97ef0b4c869400d90da00325c3c6710f492e1603e8028970715944314b818c4a4032451caa70256228a5acd1e7087d228e9258aa716b2228a5bfc775067a1e825accedb16fe2d645c18bf7198633040728caa96b349145c08b59170e2e1429788fd24a13b6e9218ab0997b026c0f14bfd9f1a2fee87488a897f320ec3f84bf588ea11525bfcb7f15652fc602c916696ff0b7c49b89390f2526a601e9002934f0e1429648a3a46a492c5538bf917e2228c5c08b8316b22e1c2979253197a2dfa451cab10a7a3b6c5fa8bfd134e26a45fd8bff092214bc380919f0e521db47c6906321be22a445588ad2112178c83988b70f3e12a43c5874d0e92162c30982c301fe16b482e889717e60f0c17785dd114646b276dcaaf0a5e3b6c82ecaa7197b0d241648255061a09c465cc26d0efa32de2d2872485a30b4411e8376995b42b47c64ca9a2da329e82e8f8c97f3292c534924b246a2fe46538aa7246e32ec65b8cbd197214cc6569253195148de553924b246a2fe46538ab10a5e2acc6568edb9572494c5524cad8f6a0b4c1a48377047a2a140468aa915722a8403783471db5329e6538a6897f32a9c9258bf105a61cec6638cb9197e32b45fc4cc78f6a419a656c73b05a614bc91b8cc720ce32b2663c7b5195b331c9298caca46f1cec1698509069248dc3b3906706ee180c12052378f6a2aca5f8d235246e2fdc5fe8bf117fe1ccc92d90dea46f48d4653d237197632dc6538cbd0e660d1486f523795622adc91b8aa2a4d714bc2a55269a12e3e32925caa70256492a933cf9f0f49492e9258ab099571ca49248caaa4bb17b48a8524ba4ba2a9c921924b17022e1c2978b5924a64942925caa724964972932c7ad224d497692e8ab0a4c7173435652618192480a92ecaaf1f1a22a4844925ca4bf0cf48f0525d94d22adc55c8ffd1541496e1a18bee9957442c65552598c5e028c0f15061899e13341a49060a4af20fc41e905f24ab24647c5525382320cfc3ba9094a4a349245bf524f8e521d32926c56903c5492e92292428bf717bc2fd857ca48b2abc7c688a901924914924c3492205490e55792432101491e133830ca48b29a455c91f51549490e84480c914d22a8c7c58ab8a483167430f857ca47f41747c9523d9fc20c2a91dc76d0e521e2c3a486930f3d48e6301876683a322b486288a91076039c083806904e207441248157051547d608c91f4a46f423455c5235a46a2e042798cb6a46b13b42738b82a467408c918c86d102548be2ff8760a45b167c1d143bf877e138a8c0c0ed230143c625290f10e9148ae02a80c4a4531f5447f522781da43443999225898a246245dc8bb109d488e47f9221a15a153290fc3b508a1487628d8420a27f22dc43a913ea41301e40789208a437101444c521980820e8290bc3a10b5142961d590a4a42b14342ff82e90ecd465629784e708d20e248ca5199a33212a2909c05f02ed48462ec913c9f5311d47d4520f8996137c089520d8e66463a905c5f90af946de05591b6a41314341748112a40f169c8014fc984da3f2413a5205910e22ba901c337023245d2900c5cd0e9147fe337843f087a130428e811ca3fb187c33251fb80b2072a8fcc88712361e928fbd109095147d619f9158a3e701041d1507da0fa1e2a8f8c479237547be210851b0f151f3642887cc8b9705a439f85caa3db1dec8f15181823246028f5c055010d47a648c80e70989479e4438802a3cb454429651e38f2e1e54296859d0c4619928f0c6710f45477e32a908722c214ac21980410749476e442908923b5477639e82590ded476e21c91d98a361e7a8ebc51f0f4147567c480aea1d303248448f8ba1d23e2a8e9c4fb2255474627d8558a39f15f48e6c40f0d0211428e5c6810af9472630985810bba18fc45c88c2a38f1db48e2c7290f3d462683f90eb1f2541be1ee906f094903d607a9188a387027c7eb5047a36a411c7c951ab868a46ac83f51c1807202bc00c8086a37f1dd48dec7290f41113e313844f082544ee15d913aa3770ed422951b989fa44aa3afc75f22a21e528dbc0a7005146d607382bb020d46ce39490dea3630eac21d51af8bb646b644f88c29f4703dc7d151ab923a46a682f8122a34f14143d98558a34b14143d58558a3470104801859f0b461e628d0c6f90f31467e2978701233b3e347ddcfbb0949466e845854ca333178c455854ca32f12fc1ec5195894e178c8c9c8ab0a95226e44d891ca3231ca48c7c76d0f41463603483d8a31717343b2518984ae035a8c3c5a30745461687884a4a307102c22851818eea0cdc7d048d59f0a235411a517f8a5e1c042a58fbb09513f667ec84b091431f44450517d8796225a8bdc599074544fe89f8748a2271be47c950b9916e42e488983870df212c28bcc7c30fd145b63808f92a27f12fc1eb51138ba61d42887c77b061942e643a88b70ba60f5c25f874ea14b) (ReplayFast.packedGroup 6 0x18642c6814310123f8c0eb92f1043238fc4108dfca663151c99853358f960582998c6bd0d153fde2db81609c4f151c358868a9c4732247118e190a8e389c99a80c71fee379411b8ad10406386a7fbce190a8e031c6f28ad1043238847e18fe9a6660d3a713cc891c46389c70c8547024e387c0638fe91bca4ccc1a78e2105e2086455e4e278a8a389c0964fe98a4a3f0c1a8830f1831389e70f83551c32151c0638de501263fdc70d8e2704060bb418a8fe903a93fde1ba8e2a9c4f151c0638de51c36080c55e82f11c420dbc7154e23991207ac70d81f31c4e026c2a39331266e38a434b8e231c2e082c2db93391bca032c0228ff6a673013c9864e23a66e38a40f58e1b2632379410881f31c4e1a5c2a38ac5159610dc71186d11c554cc60f581f326624c646f2932f1c4a38a42d68e1b0422389c30985810d42151c2a28233159620b441586dd118a22e42ee863f07821054243532f8a8e4cba998c1f31c4e07ac70d8e250d42151c9988e171c4a4c3c70d532f8c564cba99bc5470c5616f434753358a8e2fb464b8c6f01724cc60638de4991307bc644532385920aaa736c09f0d1919662a3854515262a5c99184670cb22a62644c1fb03ea4cc47348e6119120524292933504d21e64736878915394cd673085250622396c17a8a8aa6630524998933514ce2a7c99b8a8926721ca44738a8b26671494999533982924cdc5448a9f14ce02b42a3852509b215142648a9b15224c8c16785312672121c24585fd0eca09a4929831115154ce62a380c71bed4cde54f8a670a8e03b41a281231006032444388a9015a2a4c54893230a6210142a584b308754cd60a48545152d49ae273926aa6670954188533199120524996532f8b8a1a3a996c203150d32266449320a64f09a41534c89a64e39240fd8149024e3224723835d151932267248e530a4a099413582cd0622395c3cc834d0f12392c1ac8c88a64f07ec729814902a2151c2a28e05015a04b41aa93231c9e122c243869107824c9c6e7802d265237a40238235265701c43ef882ca653151c06353278a8a151c24383c109161a44042931307e6011402c80551c9a39447168de90b1616cc10481610bba4c96453881ca647151c2a28a971526117c548532183de07d4722531f8a8e1a44345531d8b8a3ffa98cc54726314c6e2a38201041a39546fe9319813e4c5e02f80ca850f0a1c7428e5f0326387298ac50d0ecd0a1e1438e67032e386a143c18f033a3892142c28709860a12814c02f1f09189631281ed2051423e30f85c50d6a423a989c3e90fdd4c4630d8205046649440ec530f809e16cc986c2091fef08cc7fb8160a617156c2af863ea61301c443687e2a60f1eb48ab53038cf21e8a6d0c3ab08c610ea6cad3031b4211b42358d94a60b187c330530388da11bc6c3530189fe1c5c85752ff8d060eec22852fd881611d4328839b08654bee1f68599007a0e9297cc4ef08c6152a963c4ef258d497e2778550a3b713bc1d584630cf215448ed88a8a40b1dd492f5097896613042a59097023d44fe27a85d3227d10e6233866f25f21e7c25a84bf0a96481421c52f99236247444390ad087212cc2a552f789de11bc91a52f58136079a979c5f90ec93ede01e859907da0e8a77ec6250b4207c43324c8f8baa174c6474ecb8b3e168c3cd4ec788d23eda762cec70326061c0cf8ec49d8f3b1c0cc81811d953b1e77e8ec6a5e3084c0eb52ef8d62410a976c12711454bae0a7871f04dd4ba651b85d314254b9e217848a944b16840aa446588ca289450a846d141528962378469143d119651a8a1308ca28928b6c4e722d9452615c9148a5cb14c48a452e388e61562970c07900513bf60c68efca29313c42ea91490a99484e2e292128e8316fc3a052df94be11b452b52dd89e2153296dc43d25b314442a552d78a62152a96ac53108da152a969c48725a31b8c22486daa59f15cc2bb8688a59b0d0405c8122a4e303b439584f1068a49c4965cbfb0a9945e601691590246146408b8115008e131406f837d22f1458e45b9162a59304c409a828aa58f14cc2a552c58fda037a961c4f90209458e8b18f92a58322dc43e52bf8eda1d34875879ea57b104401452bb8e8216fc1ff505189fa414295cc4fd07fd4ade06b8028a56b010425652b381320312958c4f30a99464e2ee88a710253ede1c4852f1f6e21ec8c952af8eea48d2956c4cf09be0ff2934d26922e9329e6538f92a5571ec484352a98e66437a8ccc52f23314a9e3998288a54b48c41c652a3a0520c3a950c5dd00e24a7e3f088c6a53b1124245529b880a10f294cc6570f2d406e23584050756406a94bc4eb09ea2eda884c70122114a5631c876f0f1d442688484a4a527104c2964b5996b20492854c0e51f41350607690a922e9332639587291a8130669498cc9068e0cf460c4cc998020cfc6645293a5220ce41a28c02a5230d0419a8343186d4a262789288a51f195c0fe528d8a261532945d08b0a954a2627584f9178d17062e085bf09c536c629784a897932f242798db0a50f04cc0a252858caa195c0575235a46a152a941c0690b9a0732940c7290e562b9a93fc0e702093b0675e87891d81129e1c484a6a2d31db48b487a0a4fb1ca43958ba2a4f71ca43958d38a4f30c34316830aa4ef1dec3cb9273062149d6049820303a949ce0f98feca49b))) (q (q (ReplayFast.packedGroup 6 0x83471f8ea91c2208d43488df49c230d541ae835105263a1a6f6c09b0a8e4cbc6f68dcd0412031c6e34ded8d1a0bb431585470d1e16ac3458691265e383c6f68de7041a38dc1818e311c22235c7014e1184ee0d441aa83149bdb0bb410482071be60c0c6f68e1102c600241254e1184ee0d441aa82349c1f151c9154df78a8e3a546eb932f1c6a08249158df085ef151c2a282f704621a4498f8ddf1d7637d635086a31d6e3ad41f9848c9bb738f49a08df885ef151c1aa82f71bb63a4c74a8e8b0b1a18ac997868f06a2050c71a85ab04ee202440c815e9bb7151c1aa835d0afe0d445ef8c97908a1a2a5efc545105a3a1a17bc3550a8a0d6429d82f71bad20b6166812c8aff15146ec82f71cfd15760a081430066163470842f7821604b2015c0d51c460bdc015453b86b20d6c73d42f783e615742a382f704160844107853b018e37ec34b82348a770d549948df11bce37cc1ae8351052637ba17bc1f30aba0bdc119869d0d2e3aca17bc55d015a151c2a28845091500ae71180d50aba089c64481fd1bea00ac404881110323f8c43587e10afe20b42c9803705ee14ec64b83cf1bb610bc5ef4ddb8a8e393c30d903703b237dc04880071fee4c5c71d4c979bea0e3420a8bdf046601c434e80071c9e307e30d81d897bf151c2a28485108b1a44119453b80d2151c26b854509920fe41fe842f0d8e122a17bc82d006e164c319855d0a760f0470782f68a7737d45ef869d108a10bc29d4bdf9bea08ca29dc5470a7521166fa85470a8a1a4434e84850a77393c6ed861b206e07646fb809124550bde41683c1071e0e3424885351bea151c29d88450c3640dc0eb81d90122025c04a82330d3a108443c889905ee37c49158dd6908b373c72883f3183d20b6422861b1c9915fe01580410862167c1d183c117be383c2bf402b828200ac0a1457f9bea167c02084310746325c30d8809101e3f8c3f681d9000615fc4164bdf9bea0f047078c970c3600bc5ef90270281383e2c3869b0b5a464c0a14bdf878237d401781411022204c3f088a717be161c706c69b1c0b16b42ee4df58a8e081410582111c5a37a46e4c05f25652f7e5ef8c979ca20f9c60fce4f0d3a08ca5efc3c103b2001c03848458a8e3934102903703b237d404880071fee4c5c71c457f808210c41d383a309422114102857e908b373c1f68e508aff076400580de8057161c2c9857f005600bc0198e0d08620e8c416cdc907da383a2aec82d105220347f181410286000c019855d0b1a38440f98e05040a076212bc5450f6e0b7c3de40d581aa07ac12b46e7809e088c7fb42579c46035499d88091fc6095c2a386e71c9621147549037018e37ca422c5470dd31a2c3608eae8dcf0dac162cfe906a103567118c890a8e03540fe8e452662202440c8fe3058a39ac81b8deb0132032c02f80451c5e085c7fb42c58a8e21dc71788151cb1035612b8e23191207cc734858d028620244188e6301aa0b145ef8e6f06de30a45f2903906a10b161aa8351069e09dc17683031cb6235c70340d5858a39a42c68143101220c440c8e630a8e21141aa8351069e09dc17683031cb6093412585610dce1ba400480d5022a058c71793191bd63e8405c9039192d2116734858d0286203c4288e63108a2f7e176933c908b0c5473042c59cc60b1413b90a906a10b16734858d0286204c3eb880f108a026c73185470a8a307c6008c171816303c5ef903905960d3c97a868d1806397c1aa86111cd61dd416282c70cde13e4394863f0c7a14e422f9234983f398c60f8cd518de40e499ec34f21530dbc737503985960c0c1364c1f9cd216340a188091062398c60f8355069e0bb41818e5b049a092c37386e901aa04547d04c1f9cd216340a1880f10a221147318e61183e40e41a782c91cbe0b141638729062a1dd408c90a8983f398c81c835284af388c6448525063e095c176830f061a09540f58e6103e639a42c68143101e214460f933d19aa30041998314a67b4cf41a28ad0a67b398460b832d0629307e60f834306820ca45f68c3f05b6397c13d8e2f26324cbc6f582251cd5307e2a3933d17c2307c6138679066239ac60d9337265e0b6c0e5533d8a8e0d1c69880b91cb3031c6f542579cb207ac12b4f87866e338a12bce591c4639840f98e690b1a050c404880f1032211412b4c6786720cfc5f04257813604ec0f3868d0ade15d42bb8e6b1f0e38bc98c8deb044a319c12b801b02ce098c60c8e5b05de338a12bc31f09b2136c0bb827705960a9c72f825706ae0b1401480391ba204047034f878a8e16dc1108161008a013c0658dea9cb3388c64485471cb239840fe8e45266220247f18f871cd61a2c3598e6ea66305040198e069cb3388c2a393312676202440988191fc61f5c453933d1cb23e1c81b80c71be139662c68545267e394434985ad11c6176c3c187431cb21eec11d87b6a67f4cfc63381c3035e391c8158e2ca67f08841128e2d104237a2633cc6718de0cfc5ef533da67e3e1c0fc8e52a67705040a180330b1a07e47084c7b98f62f8c1998c80a663388c2a3933126764cf434586c11cb14d060278160a67b4cf410c85470d1608e4543533f83f23a4a99ec5470d161b040638e00a677151c72a8eb71d2a07e42c382f11d76050c30c88091fc6075c10c80c71bf94cc671193311caa3a540fc82f11d76) (ReplayFast.packedGroup 6 0x75470a8e5319be338c749ce57182e33541958cec9caf332c602832d1801332e19983451995338e5688ce3068a2aea671c54704761a2c6718ad09ca7151c601884504762af4568868b067e338e6058c110cde335e1ba8ebe9807335c67183331805335e1928327182d095e2a3823b157a2b44345833f181630443378e9505e239520eace150056149466b830f1d26095c7318e611c8a21dc1788093171a075429d8fee84af385466b8e930a4a0c3c01584d909b6095c43b8b8d050e0a9c1558dd704d22af41788e570f1207ec7294b8d8f06151416482cf0f762e3243bcc19182e3e1c66a42579c2a1e0c0158e8b10ee38dc0c1817b030e39fc7108ea504d63aac3c48eaf1d4e1b1412b48779c2a335c7258e8b1d261e0c01588771d5240dc4118827106a215475e8eab0f123abc7538ea304ae07ec1434ea38d221b143658ea51d4610dc7cc4ebd82f23af41438e2104ce064c0c88e0b1ce63acc06982f504ee092a75ec4d909b609ac13482a71c7521de745802b02f2151c26c84db1c4621dc2e28ea702e21e24755826b264d3a4e749820d0406392a749ce630432391266bc02b19ae07bc1434dd5833a067c6ea4e3b82f2398c73f81830336067473c4cd799ae1e0c2a28e3b06e61eea73cceb31c6d38ee16f82e519d715140964cd79c2a02c40158e39050e388c3428b8d1d2639ba5c6c2c9059a0b3c66f8b8d19ad337e292909a971b337c6028ced171a240c6754cdf86263a7a66bccd719c6300c66f9101171538563c1802b0a8a38ec1a882c520820b3c14987bb1c7238547218e6f02f638aa70fce1f1cc205ec71a4e159c760b141a890410f06151416787bb1c720d3c12a82ed04ee07b47158e791d7a385445e904511ad42a67218e2b03023ae2820ce3b06a20d3c12a82c5207307bc1364fe9853a3aca63dc5c318f53b062a386b90d1538ee1b78e3a850f0a1c7f490391cbe05f40ca8ec09fd30a1c0bc90411c3538ee01581791c760d9c7f48227050e40e4820ce1d0306066c70b8e4d1b9540e60bc817b031e06447198e4d1ba93fa61b38e3b20723fa41b58e1aa0730dac72f4fe9805605f40ca836b1d8305e41438e2f1c9a374275ac05902e53ace0b8816f0b8601646ee4e9382f238ac0bd81911c86378c748c05902dd38ee2928e391c760b24132831106a539de0c18e349c7700ac71d81f71c9f05e47378e89033606740c18de31d7239347214e3b9c7200ac29284d909b638ec134831106a60aa47448e4f06d639ba71cc02b03e207a471c8e431c7609ac7378e891c9f05e40cd819d1bc601640b985c31d71375e0bc8e611cf6066c0ce8dd71d22393602c85c302e538ee7608e9e9c733a7c73781831d8209ac7444e239c4607f499b932f1c21388e2a38e2710ee38467088e231c2e064c71e4e23830e05ec7124e119c36399c0c08e2e9bef149494c4df59c2e082c7144ded808e01c26edc733230114ee29d8e6106ae397a6e4c303069d1a166e486598cb2083c34246598cb2398a6e4cdfd1d5208347354c979832030c645cc1706563352126c8310499322627792ca98f705cc00f857c82db05b41544c378a5e494a5f2cc7b186e2f9419f8c8a986f0c941938bec97bf0d1419c8c28908b335c602833f19d920560258ff68eaf0cdc6a54685844a08846f593191c5d1966108820b1be64c6471b46118eca1eea2aec33b067a30fa17bc1ad046b0164117c5c502e50356405882b0465030e198832f064630da015c0d500560bdc711802f0282202440c880b105632247f180c303e608bc03482270a8e1574315932f0d161a3c99b86910b56073411a83550cb21844757835104ee390c0b1c04b02c5184631585470d1e16ac3458691266e026c346932f005e050440988a700d2135c26486bf07fe18442a38545152e2a7c5498a8f0e52476a308c1f309b2136c308835106060aa41678a9a8cb30cc41978bec8c233a9c752858d0bb5157606a802b05ee388c017814110122064405882b19123f8c06181f310261f5c40788510a4a3a5475d858d0aba08d434886a10d463adc75a8ebf0c221e6412b82748c233aec74a85470a8a1d5c3db8783062e0bb497a86110c82105424541d78a4a15140eb455d86aa0d641ae8ea917be0d42117c5250a8a08bc11983550d224c7c75f81d78f7a1efc38c8798818701a4113812f03fa20542ae884503ae389c0e680c30c3e389c2a3854504661a4434285ab1bb6233435292e71c75030e11986910cb2151c04c80c3008a187c2a286850b56058471d842f2539075e74a8e3f009605740b082770abe075c17682f11d520d341aa822e908b151c6e488451d2a37f480c822f05da0bd417883551cee410475448458a8e187c2e288450d0915762a38e551c4e394446688771c590bde01580d5044e388c64482f703fa157440ad3290a8e205443b8c971bd207fc6f34c978406082471648159caa080c6fe455d8aba395474a8ddf265237f440a8e3f0072151c2a28c971d6e161c0a1880910163f8c415901905da0bd41788e771d520a741a6835504621a4435292e71d69325e02c81b501120fcc32c8eb48abb151c713855d1ca2325c0638df8992f389c2a3881510ee38f22aec5870286202c4158547192d0bde0f9802b01aa388c2a3854501361574404880f10162064418885110560bdc6fb8ded1bbe3aec7078dfd0412)) (q (ReplayFast.packedGroup 6 0x15762ae82cd19d5157626c84db05560aa46e482c4850f00ac09f8227050e157416682c919d51576015813f044e157470f8e23050e07543e7817b1c7e15fc1a88e3706b220b22bfc13f005615743e7817b044e388c71f8e1f050e07541aa857f105b149471b820f10ee0bb4186831704ce213c7208e03101a164401990228f9f00ac09f855d044e387c711828703aa14946fa8e170f9e15fc710887702ca0c3413383730f291f3e1a88e011f8515fe1138367050d15760bc855d02e205bc2e180590afe389432cc19f1b9515fe0bc819303223aca2aec227050e05e4164829319be0db4710819303221f3a09fc13f0afe0b140f7813f0afe0b142ae8dc904d9092e1259045204515fe2bf855d027e00ac0bc84d909b6337c32c82ab06da39fc7108197032a1f3e7528e4d1bb115fe2ae813f005614941a8857f0cb21f3c1b681eb061d1f3e0bc8e7f1c4205f40cb81951cf119660fa857f8aba04fc0158e61050e07bc6fd455d827e00ac292855d1cc215fc1a88e631bf60db418682651c4639ac32c8e57191621122bfc13f0aba075401585250a8a0b3c2bf87bf0f761a4432b87991cd209ac7118e1b1c0e39ac2c688bd0c26204c3eb863c8aff04fc737855d83aa00ac2a385250aba1a2c35b86bd0d821e5c2bf8351058a0a4c0f490a88aff15144168547018e0abc0bc852504ae15fc1b687cf061a37e46f38265030237922bfcea51c6e06342bf47cf9ca605922aec547018e1f3c6fe855d1d520db47298cdf1d2515763e7855d11c61b4c75b802b06a20b1414981e91c7e060471448e39d7e1f3e29287cf03d60b14187836d1d5d1f3e2a3855d018e1a440ea86cd0da607ac29282c5061e0db47538e4b1d4a37cc2c08f9b0dd319ac81b455d805605e4122436d8186300c2ae884484af17140b841659a2630541a28cd2827f04fc1b883731cdd04fe09f8e6106ea3a7a09fd32906aa0754015817902ca04fc6f582871cbe095c73586e91cce06846e8805902de0db472281f11cd21f3c47146e9827e095c735802b050e4ca46f5816506aa07540bc85c302e24c841b6d037104a214418b82f105ea398c14e8e5a84af04fc72f93291bd605940ea802b02f2151c345932f0b8a39140b88173266601646e881a11cce3b046fb8377053a396c17a8d5919c202e461a413f82ca4ca42a3823b0d1604fc12b81f51c51095e9948165027e00ac0ea81eb06aa07d412b431d86ea1e5a12bce19063a0db209fc02b03aa07ac2a3823b0d160d540bc813f06da1ba45c68c0b032e06547288eb3043a4ccc12b8abd1d4a0bd47f48e749817391c18ec31d206d2e36015854704761a2c37481790b8605c40b9933300b22e340ca8e47043a095c55e8e7f05ea40ec7384b8d9b9e087412b8abd1bb20bd481d8dd28dd305e47438197032a3adc342ce4d1bbd0db60bc8def1bca065c0ca8df91c9a371a0b2d32903aa00ac2a3816504761a2c1b686e903d22e3434246e98056151c11d868b06da07543748b8d8a8e13642a284db09922b44565866f181633ec67f930719fa49c4666836b05551ba61aa8dfd1c7e395434281f71d76186446e882510a20c5c178836b1d510db61b686e91bfa38fc10a8e548dd31ba411182171bd11ba66f3821d1c590db60f486850dd2379c1128e3706da390a374c2231bde05f46f246859c7e3a1c0be8e2882cb4ca40158deb1cbe38bc0c58e6702ca088c10a8e6b266e39120b2ce5f005638bc0c58e6703aa151c0b28e6b0d163b046fb8ace82cb4ca46f58e2f009e397c015828706aa07542db8165206e07bc7224165904620943e5885102ca0c5c13b827b05da0d4c731436989b2136c99141d58d0a1ba40ea802b1be239846eb83691b9a3a2c7078e391719375e7308dd71cee39ea1b4c6e91cc207546f8802b02f20b2470783691c3e392602f816e9c1f00ac2928e8b1c7221dc186830f03ba099498c8e0f0eb138e610382011c6a4c6472446858dd2075401585250d0a37fc72c93291bce060c0bd8def1bca0b2413283691be60c34103887686d30994164852506d20d4c71c83109cb31ba40ea93291bd537fe2a38e5902f24ca46ff8df90b8605c40b982c900b237bc0cd8dc69bff05e40ce819f1bde371c1648e909bab37fc6ea8ddc9c2b37640cf8ea49c030d6410388449bff067c0cd8e849bf7398c2928e45061e0bc4601cdfb0187030c6014dfb908a30a41a38d4a9b9b1ba43c1802b09b2151426d8351069e0b146e481dd2632383c15482cf0f7638e466bc7591c5e37440bf8e1a8eb31d640bd81851b951d666e681911c2d1a1637481d50a8e031c3428351058a37240ea8547018e1e0c2a28e010f760b3c81c46859bd637cc1ac8759108a081c342932f1bcd2116676884519be395a3accdf30a4a37a4187820110891ba60ea8783005605e42a384d90a8a136c374823b018e37c40fc8dfb0f1237fc70087bb0da61d646fc8def0342065c0c58dc71bca379c02c81e904d205bc16282a68dd307540158179048a151c06383751c01075670a81d519ae1ba41ba8eae8dd31ba470a8cd71d16075429281eb061e2af41898abe8dd3385466b81d50a8e07ac725821d0dd23aa2671c6130c7d335e0ea8e150a8e338c1128e5304761a2c66b4e539ca60cc419e8347068630a466f8c1a9ca7394c61f80c30652337c6134e538a8e0cbc05c8d7e99c7) (q (ReplayFast.packedGroup 6 0x216c48087a520f20d8a6e3c76d06664252425c2ff1096212482f89171b8d233622b8455077a4af20a7c255029e23326f5c499202d12ee06485430ede41c408c84bb113137a6296844f8142113a6f3c3810959379618992949bc71c643cd4ddf89e613b45134ddd922e3766839878a9baf0cfc8c84dd58e023e026e9c38119bd37463c0852c8eb71c043ad4dcf8a8e33aa6e6c68708b1372e0dc8154934326842e9899c93cf19cc33789e69b934ba451a4cd39d8a334c46d8eff03223b326e3c1191ab30cfc689c7a119ff130c08f4cfda5ea07f267dc77b0f2d33ae1c2849b0ef614b250ec47519c1283622d8ccd19c2287422f84691419287650e8463141533861c0838522cd337e28084ac99af195c3cd4cd39d8a3b44780817f1e2133361c083831db532ee28690aa996306ec7f34c8b8a1a126c1c1873b01e6138a60cd16d023d302e1b4831097cb288c50d838914652f7e16092c2919b0a8c0b488bd88020c323e7c14904dd1d6e29b907d09510bf623c8fce85f70bf428f82fa8eb317b490546d189e245fa2aed08b228d14ee289851f21950e9e403891f0f450db627c925b22750b16020859f074d0a7657d833715cd0a1e01580cd154d075e1b4830e819b033436881d706aa0a7429d82870fa60db2143c2c5050e15dc066802b0a4a15740f1c1e3062115760eb829d0a7603341aa87d2858b075c14e853b06aa026c1624287819a1b440eb82870ab91b462928611827a04ec1884369813649ca14ec0cd03ae0d5426484db0a8a04b4089829d037209b412a813d050e00ac2928351061e026c0f185770ab90c5e09888cc850f136c12d80d683af075c170828683af075c14ec355005608fa0ebc1d705ca0a1e1aa8cea83af075c30887cf019a0d54368826704aa0bac08583550a4a0a742e183170f2a0a1a18bc5250a8a1eec18b8798853b0da414e46d18a4a2f7c1864611819a00ac292803f04ca0554926831083af00ac0eb8039007e335c54241d780561f3c30881d70f9e0b3c06683550a4a1d6c708826511791b361b190570f49193e48a83628aff026c93b41d780562a1406682ed06aa149429185450c9e1efc3dd87830afe384470f86c50da20c6c3cc885304ce1c843eb831103ae026c3ac92fb086602ba2bfc26504d615fa0ebc6911c22386c0eb86c51cd639a430990128c9f00ac54286119c8639bc0bd8185030e38ac6f1882d1d7103361aa834f019915fe01585250f3209cc32781548abb0d542a284db099204b4089803925c10db60158fe485e314c492940cd86aa03345f282f106da14ec2ae817906aa00ac26d84c91cfe33ac12381130da61b3401c86111d4a065c2bf8bf38b4a0552178cbe5019a05e41aa802b17e633ac0858dd91c160bc471081910332398c7528355048e1b4c75742f180561494264803f1fb609ac0aa90af1d423aac2d084a30f320bc465d4a25807e28925f9c35506d92f960158bf31d1503361aa8545019a1f3c170812c8f9f00ac54240cd86aa13642a284db099214ec09680fb022603341078be5035a0aaa066c53b0056136426d8a85035a07141558ea50372382c710827504da00cc37882630b0e03347c2902f01b914ee29d87ce980700fc0aa4bf397e62ffc1928cb097e70ccc1938bf297bf0a4c1a84b8d8b8605c2471c6e504a122f61a8830c90ef170c149817090a304648ac484589ea3b1a416c59b037e2092308c52509b2151426487990c21209601d815482cb06d40b247d384aa0d423e7ce631cfe0d74745455d8aba3aba342c7e1102119662b786648aff38841ab8e1c8abb3a241ab8e9e86d30da46ee81911c490da60c98658862f1b1482142f587e60222178ceab0f123a9a0ebce270d72075a14ece1b1ba206647334287850e15143dd8e6e850f38ac08581911bc509a65418259864a2bea107cc97041e2f7c3ab8c3e841f325c60d8d27040f0cfc68a41d5a04e408a0b2c5c300b205d209fc61903b100ae0158179027e09640b281d5040e05c40b782690b8601641788e14840f0a1c0ea826502ca096409f802b05e2149418682071c6e061c10581ff1d4a3aa499b8e4a840f081c9488c191c6a38c41778d1a83ab059412c813f044e00ac0bc81d51c76083c103820104d238cc71f8e2d033a4cdc71e4269841e095c98d41d584b20d441b7802b027e089c727416584b205941a8802b03aa04fc143829d0afd059601581d5027e0a1c12c829d044e149471d887702ca0c34187826903e21e6214ec29d0a4a1324132826b216a0bc418688771c6e3aac7058e73030a061c37280d31bb23a9497d8ea1006a128c2c787d2853b05e40b8816f0b8601646ea8265053a0bc61b38350853b149418688771c29096614381ef005604fc12c82c906d207542ae882d0d0a089c6eb8dff0f9e0d541438151117a21140cd8e470c36024c0ec882510a20c5c17882f51cfe0a7473848bd82f2016404248459b9e186c04981d9104a214418b82f105ea376414e8dd2905b0b2411381790b8a05cc02c8dd51d82393a3e7c1790422080c342932f0b8a391c0b9819b00b2373a342c1791d0e1f3c0cd868486d300ac09f825905920da42bfc2270afd1f3e75b819d1d0d15fe1b78e4e8abb049c12cc28702a604dc09f802b0aba33ac166825903de0b1212cc17909b2136c66f82a706da096473f819d03363a946ec904918f5) (ReplayFast.packedGroup 6 0x3e4c08382db0df206347438c9a9f870aec076872b082a2d241a290d10eda24648c4883d0df21c04144824904e62ce45b4cfdf16d13eee2ce87249f4b0d046854f119e222bca7c3c80124a93c466ed8b489e030aec39588b7107a3e4c1448eff8df23b6e124827098df2dfc53d8b7f18de2972768c7291cd53b362a383b51bd531be5bf8c6e99af335c2524c6f98de2b7a763cec715e531be6378ec781ca45dc5a44c6f882a3aac5794c5182ce00a219dc33b1a152dfe5bf81d718a231bc52384f11d8e4b5c2348a729d8f22b445b8f930df237fc2e682bb0e5613c47638a730bb2299a637cedb17ae22b445b8f931bfe22a406492030a6213c49658afb0df20aec07684f1115a4314083872b0a7a3a1c63784910e0213141e58d9a98df13c439582bb0b9a3b1c07688ad218a041c89488a910764b24064853d082a45e4766834109621fbc13982491f3a31ba628cb7f03ae3b4452380e7057613c42988eff1e0237fc7c985cd0df23f7c54087b10f3618cc162854d115622b443d90c50dd64b0c03483fb08b611e42128421094610146284f018a62488a77fc4f10a62414c37c87011fbe29e2768ced11db749c45324bafa4062eba768c4f10a622f5c96588ad116e3e4c37c8fdf0df222a406492031d9a1c0457d8e8716a93b1e11e8ec69d9b13c415d88ad218a44a4375872b01da22a441d92c9019214f48bc8341158d3b1e16d81d09d733ae40e94ec586762142608cc11120d3ace19f8eb29d830d1c5c54ebf84760dda75ec85115f53aee324857c9d7347ec0434ea79d4e2bea75bc26d061207f266bc6f919ad3a2e2348ad696ff2dfc7454eb38e5246f48c88e850eea2eb2754c33f237d3a8622f8b2c96ff14c4278854d1152422420a8eab1d422a0c537872916fe29aa750c53109e2153445490891d521ca49298ea114a13aa65328ea915f53aae1648ea586923a547524ea98a6213c42a688a901923a9e428833b15a13a9616483491d253a8e532925314a13a86742834715793a5612a903906153a4e12a830b04da026c01f80ae9d174a0429884f10a9a22a48448a6d149e2b9c7428e89868e2aea743c7b12175075e0eb8b069cf7110c2454d3b863e440a69ad1b91a2f0b141fd41d7824e075a687c3b51c61343602c8088882f41cc2f1853909d61c04252841700ed317e23483891f76152a0ebca7d03ae2d0a618c45508b20ed42474c11a11246420ebcc1103ae297c29c84f10a9a22a406487830e861edc6118af524a6343a5eacbd52169308e164834904aa0ddc151923d04d9105e20b878a9823075c29c84f10a9a22b486288a90192150c52f8ae112fa039465486eb0e560aec894917906822b2a5eac4fd1fb12e7602c817683af075c62f8b9d024e2f525cecdb917ae22a48448db91b861ca474283471a192da63f784b083af049c0eb48fd826e09b22bfc469162d075e2bf8c550a622da427c854d115222b484488b703ae30c463087291821075e0eb92491845075e3bd8f930df242ec3cc836f03ad15fe47e857f1739334620184528aff23f42bf8bcd1b7515fe68b877b01ca1ca46688d350576495c1a2828904920c44186836f0afd33463948bd724e222a48448e85068e334247ed24914be039473d853117ae22a406490891a761ca447e8e85068e337269dcd691a1f214419d8d0e98232dfc6084d179a2e357c69a8ddb1b75345e2988bd71152032468b8d69240634ea68bc8fd24e2345a742c53b0f412f5e29892b0979b2d3c9388ae0973b2f345eb9271173939ee6dd91771abd39e619f92ae9cef44a486392b09ceb18cc8d04e738a3e0482738c22b159d39be3808e2c9cd703948854e6986560c9468d4e678f323bf41374e6386264162366c22b0e5219c419886cc9cc319cc94d4e5fa21a0d8272dc00f0022030272cc50308ee41d272bd1e7087539561168a849c8f03248448e469ca70ccc484851f20f539460a480e70e5622dc41e8f9305121be412482729a83039c0828d410fe2147c844907e9c9f046419290f89c97144c90e49138e520ccc1b190f910ae147c4894b858a0611dc1da83f707fe00f45c24e47866639168de851f22b1390e19280e510a23e948274e4181924224090851f2379239627c82c10e9d1abe21286af11022392152c2a50f1538fe2358afc9c7b1cac3948d269c770e0c24d84e28043008424f9292936713ac4d94e3999be140471bd187216938d612d80d781de035a719c13d02720aa270cc3251c3138c61ff83f90b32400a3a8c0550072022203bc4910a6a21ba03ac075000201da3a5c74b096a1d42717c66f0f4a438c94d4e2d8a6a13ac2e98389136746143a8475b89d61d6a4d7c9af136600a24e1c9c3138a00a2714c327062638a2715c729066641a2714c7290a6a1c048344e278a720e248844e258df23882711c6f90e022d04710c4fb2169387e572919115cd387633784610d55386e29a84a69c330c841938c2698f704e463d4e17830e4c3a70ac72b2291384639492be9c1f14e494a4e0b89f2411a703c0ed2355332e1a38cca9c071ccc8194bc9a5122f22700c4e7233d37fe27c913a8dd713e48da4495892a1baa1d9c37d076537f63b6908297e306b45f84dfb8b7a4bba6fcc4f9252d37de04f81e0828b0b24830412f825e05126fac4fb095937ce3ba8327237937c63bd90e09bdf1fc486287d92112))))) (q (q (q (ReplayFast.packedGroup 6 0x41a820c4f9116e43143a78107207717340348e589ce339c45a64e639cc62be40729039a2ee2d52731ce631fc940ce42d83629bb30cbc115836321f2216428f8dd89cfb0b0427c8729066639f2817c0a51f45398e1608e6315f625247a55027816219b47d950178e0243b2809cd7123e235fa7f4c86f0ffd3f960728ae922ee2c327ecc2cb1ea13f3e3948b0c9f97195c7d54fc39f9624127ddc72b056a1d327bfc2c1116e431441e8dff1f262f7c8278289051a1b940698f7e9f4b004c0964f7f84a220cc18b4f7d91ee092485b4f778e021e327b5c35f1212216428f90bc9e930ccc7a44f57829209b27aac6f91f560da43e9c3110fa60c3a7a6c149154d1c8e39190b49ce71f4440d490186661ca447b89010192422442f87a5237a0d8c1088e729e970b0407284f90a861ca4199876d0f42360c48c891d11ee1fc482f874d209e041438091789e930cbc6854e458e5213e46c188f70e9a1be463787989b0703248448e4499cf360c1a38ce691371dd444d8df29cc3118405c8e609e8f118405c812523ce39827a0c2c11cc5004e09380129ba3171c0ba481f8af615dc1c28dd08c0b15b42b986048393072440f81d29b9b15cc1c18577070a373235fc4590d7e114a79bc0991d8d3cb67d28d389df706e400d4d4f8712353a763c0550181004e09580129cf729948908a4c97a70e2457540438086481a5e8c5d322652eae1d0839f0fde00f42cc81d296f70e240378edc913b131444e41ed8bb23aba0b8cecb073d004e0b8801306aa2dfc94481ed055e0b6c73d8bd116f62e6c2ea8bab17a63abe3948775067e452a73dc1ed00263b1c5a38b9b8ef60dcc1b3924721750c761de802883db29747968b491cf63bec1aa8b7f0d221054791877b17360dac1878eaf03da0c72757c77b06ea3abc75691e2973749245cd4f2d969239ec77d8f231e5a0dac1ba8f4c9e5b49246474e7b94ba3cb48098efb1d8e3cb40b8835516fe4a2473d4f35a4ae0d141444e7ba4f62d246478e7b06de42ec37c8e7d8e9a23dc064908923ae456273dc77b082a0c3c73e83691cf53cb677d92491d8d3ca61f9860c9e473b445794f0d829209d2743c099018105c60b886f91c4205c437c84151d0e3bec3cd837317a93bee0098b469d0f05c437c841518df12c47ef8fcf23e501f675c807d03a505c60958c6e82df05bc0b880630b8d39fe27d90b5230e37d26f8c0a303cd358e1dc8dea98df004c20a8c6f168e358c1b98df0991f0d1c1a28cce883f107c288842498df004c73f835516fe1a443a18c6f05b61c848dc8c8f0c1a0dcc7c04e7f802610546b18b469cf71a447a48e7f1e5214b435186971e8e39ec7a54ddd8ba63dda6b1c72117a931be5e88c6f1ac5340e87591bc8c47188c2cf852d0efe19821f3c3e722f5326627590fe8c47167c311866098a300dc2c9838f182321ac4088f848dff133c26682a91c663142009c12b00250a7614e833f068a2b4a2b5c05501090ae6394876d0f3d05063b68ddc805715a42ba8724803716940fa8c02802700ac74385390f060d5420a8b7f0c721bfc15c82af06e60b6c1b88f411f063cec333856b059207ec7b38efb1e1a09cc019801305da0c54427880d028206447e18a5c8027098c00d8013010a3b840c88b7b18ea1cac7f242b98dfe0d545bf863900563a1c29c8783082a3fa415c827518223e0c7aa87010e8e2f1c7be82c303763262608c1f70ccd0ae61bb827505723d047c142b98f061d0c33381f10b42052433093050ade410c79682b91d56304438087471efe340c79a82051e451bfe1aa8b7f0c7200ac9448e870f0610543a186f90dfe3d5c157837305b60dc48b28f371efa175434d8e1119393d5e3a1802b0f06105474386ff0df20d545bf86390a723fa47aa8fbb06d63dac7ab8eab17353d5e3a184150f061bfc37c8f569f770ddc6088eab202d2e760e58b9d03a53d063808b389e1307ac3ad4ef98b46010480146ff8ad63eea015c12b09423a1c1aa841516fe18e47f48fd900563be47b18f4105da0dc479b82c916d23c240198315109e20343f58141204603840c886ff1f87382c56f4f4186aa2dfc31c8fe9082a3a1c7ec802b1ec61d0c1b38f6b05b63d047ef8c8f0c1a3df27a0c2671f863d02015c7831f9e198431086230cce1264015852c96d309ac5b44fd99fd20d545bf86391d0e10545ea86f90e463f647ab8c23202d2e6e8138bd3068a2e6a813c2bb1a720d1c66750179eaa2974809c2bb15bd3d5e31c853918220cec7b54c11863e3d5c28f81190f1630446b24fd989321e0c333866100563fe27abcf57120e3f643c54f57819242248ac919117a53cb67968f570d363d4a6eecddd23213fbe0fc86669fd31d0c3c18e870f6d3f0e1778af285733f0c5cd82b916f53f9627c879f1fb31dbc5794fcf8b3a167c258456b8ad615d43304fc385760b0c63a4e8786aa1a440958b7e9b1713ac27a8d8a9b7f117c96b4d41868a350264dd24914c51e7e152874c8eb7026c05746378eda1ca429c80e509f2150c248870121fe47dc3ad888b0bc6223c161863b0c6e422444b88f9121a46443cf85b50e9241541a38315109e213446288a50bba0eac33f4c6f81ca45dc6df433b86760cfc1a38cda86770cec6b24b7f96fe29ec6378b7f03ae3c4452e8fc3057613e4076872b16920d1492b8f87051a22dc8628f011bfe) (ReplayFast.packedGroup 6 0x297c31c8a650a72389444a488d873224a449285030a7215143488a650e520ccc3b688e5111a246448f8a51116e20f442f8e210e461be4389890c926b222405986af0e8611dc8e887b9073224a449285030a7215143488a650e520ccc3b688e5122e246448f9073116e20f442f8e210e461be4389909d14a2243652580a507ba293c15a80ed1c0e0a341b18e170e9523961999190912b0ccc0a0488d8976241c712909c911314e435780b3111237e452d8a6514aa0e243808333232222342524889882a39fa357c0b314a50ee603488e486b3174c6ff40b38166335c20a835907722224357877b1eaa1054444889515a1239628183b508ee0fe244ac2c101ca0cbc115836310ae216c44288b7218a39843a5904f20762cda444c77b0582039439483331cfa391c72286f911ee1fc485d879911ca413c2ab85cd00d2345a357c359208e0ee61ac850301660b0466b80e509f21d0c1dc86910f72156422d88890e520ccc88089131cfa391c6f786f911ee21e45ef86af1c42239421286a10d36129c3d28919083e39442518adc91130b040728b550a7218e47118dd915a10ee61ac80b30772335a43ec14905d521ce1c1901e87730b0407283b90e52440473e86f91fbe109425386af029209cc1248f3515ca25047a546af956e24d47a544a784aa21ca212ca950e022a721dcc503058203942a28543082a2d544cb8993169e14e42418e23084a2d042538727250203d455c80a501523e8c01483b915a2138c718832f0a4e01a402a91f11f4e02e459b44259c46264c4cb85030582039427c85450a860e6471087230e262ae405283dd15ce4a0419591631f26382c400885b11ee047c091836310761464023828d112e06142dd930c87bb095407a8fa30052358c39f857d03be18a21acc88919ae0f743bd80b30582039427c841506b21ca419989131cfa391c6f78e450df223dc43c8bdf0f324374472863316261a94251841e86b3222466b83dd0ef602cc16082ed01ca105473f8b1d168211ac29a83891c5a1be485d87990aae18cc44792191eb610943578ae725020d6443e822b1efd1abe58e8b410ba611ac29a83890d5d222666b83dd0166039420a8e7f11121ca473e8e470df223dc3f888791f5642ec472904f0c661ebc59d8b170a6a0e241ea842491131dec55c8b4f0f3f1ebc94c43dd81660f743cf47d99efe3e1a3cfc0e509f2150c20a8e7f0f3e33245aa8e4711ee1fc4472904f167e2b9458d84911f0e0f2c262479f882a39fc16084f90f3e39f45a08b1d2502389a1eec0b319ae09541ee86f90f3e2d54880887315391e7e20a8e7f0e02388c4b68f4a87bb039473e8b55082a39fc16084f90a722d0458e8389136612942ec8895153e1f6490c82cb209e3d441ea85571e9d0eb61978ad0857321ec83991ee816702cc15d82c3055e243466b40b38f3e0ae466b84f907ba2c341d687290782039427c854312aa2544581849113e622dc8629041098a1d3c082810716020ec42ea87c708c202cc44449f392323e1c56a9103063e2e1c55f43ad8e521a4428187430f72156422d8b03075a2c2a47cc34119d91e7e66b879f05762b5416182af11f1243656a88f984aa09b47a68a8c8f3f0ae41ee879f22462c1a439c2cb04e11e7e2818b030a6a2c343cf8483160d1e7e39480e50a86129c3808b0a894f124427c90430e9a0ea491443dd9c421be427c8b0d0e521d3447b8e631b050eb629a86390e021d343cf88f910f6392a15cc41519ae39fc1d682b9121a2c0c71f8afd0a6a0aec27c85d30712129c08083dd20de21cc37c887b1f5618cc20f490d857238fc5818afd071238b437c8b0d1f561ca431990dd2582107a15cc7430d221ee420a921905720abc16182bb160614d44868d6f13ea27cc6b88c831a3a18e4380814104aa0c7c4f4c14f04d9243615786910e862f441c4860d1f923bd40a4882d02023b7215cc4f9160614d44868d6f1ae218e438082b8921b39bc585488f8ef6095460543ad99ae35b416182bb111e0eb2253c53509f2129c4458b0d15aa34ec6c1488f8ef60abc20a888f0f5e1e5c32b890d0202384c7f2490d882a1dec3d787970cae47046f08fe4911f3214692863784aa09b41888149029a1d6a1d6cafd19ae105473f8d6d055e0aec31b8b0301b2036c5868b0b0e520e2429a849105da039427c85430e021db4252888b1122178c4478d83112e21fc47c890d063e0df41d687490f1a0f1c5538315083a3a54427840913d21f2231bc2ed16062c2c31b8b0c9adb335c20a8e7f09f241845818fcf1ada35c43d7872921761be43a688f7116e360c7c3831f220634727e7c53507123f3c37c90bb0f5e2c1a7e7c4f9094a178c47c8fcf0e99418620a8e7f16162c0c57e84f91f9e389a7f2c5451f861f4a73fc4fb256a39fa731c347157d335e7318fe519ae41841608afb0d9a2af2830d06122462bd2830d1d30582039420a8afb0e520ccc8808d8311ee1fc4472904f15ea2bac54587af07a605c47a890611ed141e63948e52a0c30b2c1a64cd79fca0b040728e4f22ee335c829c22b15a1335e07291771cc6335c823d123169d335e7f280e520e21ffc2f191771cc613e48e98b4f16822c7455c87af0a6a0e2466b48898cde4a6c4448887100e246c822c11d0a3e47124d4c477076a140c4d48e58a08713e43a688f911fe178c3fc84a5219e)) (q (ReplayFast.packedGroup 6 0x3ea2820c57d0802436281dc8030192221c45492daa04f1c84637879a9cf3179c1fd4b8b89e21ca43d28e790ce22e2a7e4cba31cf22e5a6c3cfe71f9134ae6c38c931b3234ac2988e14a03f135407890d4a0370eec27150178b9a1a9a2eac5d5227935fe6bf91771a8d1d5e2cf9002840f081c3ab8d269aeb004c6ba500d8df23eea802c46f0aa135b647b8d6d11fd38de42a881c895b38dc256488988d222227f2d22110b93f3e394914a9f7f47747cb87989f4f0cbc1998cd49eb713c47ad4c85819220ec45b8c849f4b03b419581229eb7215c42e8d6da11242b46b64f55871622827a6c22906c539a61998e689e97061440a4ef5827a04ec1854ed3865e42825c7c22b171d1abe39486ae9d0b15240094e8181623f123e3c0470f8d33966b8834719c936ae39483471d09363619b8e769b13362423784631b5536266c684671b1139ee48c88b70e910ae629984f116fe18e4236854b057222aa73bc533219539be2998e769ccf35148bb8d7a9cbf13ac8064e2789ea389a72ac4f52421394659f8b1b07122ca26b6d28d237933265a3927115c923b619580ed21f123ae2b288ea90671c1c47685dc8df712ec2788ced116a217c45688b7115220ec064872b056a0cac07682891a763e44146874f06c6048c37d8115009e16cc0c3820904a220cc0b044bb9ada13c467688b510be22ac83988a9108e03242998119064a0c4c3b7909d097641c4180812106c20bfc3c786fb0c2e03a404982031992093a723ccab213939168928e55153138fe0ee83109c5f004c52b4e2d84aa09b41218149048938ae2c990229a0b0cbc6824e2380be0302402c805023d384e22e90a49c1729341158a5e9bf313c4199872901ca391c29d8d179152345c7d04def89e233b264cc53719310e4e1c98cde9bb313442964d6f8a6e42726b6c2b510c1358e189876f1cbe1e32692d09119d90a2639580ed051220fc856905f1a49350e28a8f909a773eec47b88ff019242b4692cf911a2f14542a64ced8a66153266bc8551025334619990de999340140ec4c858e560ad419580ed051a1d3c1b18e17024501de27882b52489004e03b81290025081e1a2820698173aa46a14901871222ca46dc2e11e1922ce27585350949226e0788d62912b1be487946ff8e7e45ba31bc1ef0eb512a6040807b25790ec62808e391f7e03aa0f6c59f073d03ae07982d5022501fe826830e802701dc00980eb07622d2489c8b39092214d403f850b03da2bcc25482b5057e2b7c1ee8a9689532ce4275849116921ca42a1874309521d343a786f90b9a3eac85d82c5111e1efc56f86cb01da3e1c1fb83a9098907b619987291be6226c4738ddb123e100c20280b115be217c59791f107ba2d0c54b822d226901fe07583b100ee44e459c85351692105458a838903da2bcc3bd921900fe0abc15a82bf15be18dc54b407f9c6a1dec89c8b3909d6124439480cd09521d343a790dd0df217645a18fab152e195c17086ff1d0201fc8ea46ff8e5225ec2a182e11d023b4c7c486ff15be03b47c384c5116e41b237fc2e101e60954089826d007e1bfa0f6c4eb1be6376c48b8adf0bc60b3425286f904ea2ac40a48a97057e07b2254c90115910f76079808305aa3ef21ccc633084103ae07583b107322d1c5a48b39168614e4380863911290ec60098b0481d7004c03b80fb0a8632145828399162a142c5a3897512f22d2459c85390e521db447284eb0e02245c48c891b123a22542f18417116e221c82f84a50952045408b8749070e00d420c80dd0b9a1fa417e87c3165e03ac1d880b71d910e6600980770e862c1420a8cdf0a0242d46e98c0b0732168c37c80cd0e262d1c5a489770a721ca419988e51c56246448f8313107a217c5798ab11c6a029401483dd01e201ec56f8fbd1ac622cc15a80ed051a2da43a08a9711b60d8a642c01300ee0f045828c0b168e13d429c8b490666464448b85e3202e2ce2641c5392139302e20a8bd18a024ad471c49f381e60b3408949b38e3e1c442be490d8df218cc7d5488989ea14d41c484a50e8e0f5a43fc47b23a11abe27590f080ef004c7d286af016601dc52c888914ca1ca4199887f14aa448c52f84611c5e224605c8a4c90ff0ccc3948a5910fe297c33791f9203521fe52c845d09ea10143d791d314b6124429a8389113629443bd90bb0df212943cb88910c6621fc20d489b8a86046444d4077911202cc4d98a5f00ee29443bd841514ca1ca419989f314b613ac5e88a55181623dc48682af056a0afc5278a4904aa4bac18889a91cce173437c8748921b0ed423b850314b613ac3a6874f0df217344868faa98171ca48448e41204e1e925e8ca650666174c2358a4d045639ea4f9d1d3111101de53281190a861ca43ba8df3122e246443a910b11ce12dc26080b123a6296c03b84031f5e29542e9846b222926ce44480b30f5e11ec53291d10ab2296c26384cb092214d44d98a510ef61e7c7f249b38e52150c08c88e7113602c466846af80261abc7d248898166222453149518a0611dc2ac49358c5e104a446c4010a59222644485390d5e02cc4468a5b0e0224d452f8639112a299249ac70109d6249428185390906299439488e5122e246452585e3116e12943a68749070e0ad42e68a4f07ee02a405280f510e524364d4859f07ed223644486af016624d452c8405111a) (ReplayFast.packedGroup 6 0x2e2629784a496ff152419987bf0f2e40841a88eac93d349c4477c0ad1571239e5738ad3186e2b72457c8a9190a22b2214c4990852337a448c3a9231a483a1ffc0831f790c2e034811283a315241aa812703a21a445bf830b14ae0c2c1ff872903a2049c45787b1210e1dec494892514a24184473889114b122be09383ff06161ca42788a6321be0d1c5264319a1be0d1c5c4430b83a2049c1ff830b01ca15241aa869116fe346c2a483550d222dfc75583188feb3a547494319a4e22b62185c3ff01ca45dc0e8830b0f621954843877b0ef21ddc05380ab06321fd44a7894b219e3e348b082c901ea22a47fa831f1b051fd61ff830b03a21ec4843877b01ca45dc383d27115a50c66390879a86170ffc185831887ef18041fb4319a4e21ca4278854919923a2486f430b824e07441ff831901ca1ca42a483550d222dfc2788543115e437c3fa8347158e0d2412a81450616379c09d8706915f263c4c583ff06321c1e1a482c90e0e191a429c40b17e90c66072872909e240e467690df11520d1c18c47f589e233b445688b71156178c45487010e921d3416190a487ff049c1ff8a648f6f12642a3840b08ea4bfc82146a78a8e4412323c2551d2a09b413880ab17e514462a3840b08ea4bfc7d486510c8e410223fc255061604ec186877d0e0e15b40128de70c5a1c943e743ff8a92049c1aa81d10d222dfc2788b2b1326265c1ff87b10caa421c830879b0a561dec59b86f90a22116c2318433163a0e1c8288b410a5e46721ffcad109e22d5467688ad218a22a4064899101ca150c1ff8ae725021a9a1ffc4f116aa33b44549089019207442a4812706aa1a445bf8b2b15a242dc45690c50a66265c4c980e50e860b241a48255028a441c3838a9f05861fd40838b1d00d211fc82880ad1b0e0ffa383c25513d11a9e15d8ca90dd60d048bc8e6e83a3049c0e88a5f03a22f342a481d109e21d0c353878319da1edc4549089169e240c6d58c2319b91a9e0e886a7169a03948bb924915e91a9e0e88b4e873740843cc4319819242a214ec4f1200a11bc85c88ac83a3049c3a18549053a074418c87830f6e308c5e54319853a049c0e88c9b17950ae69388bdc83a3049c1aa84f10a920e6c18c81d10a6633b445488ab115a422483988b710a61a9c91d8f93057234ba353c7430a921e0c3db86f918de3f7c2478b8b11dd07461cd854903a21a9c3908cc916a91a9e0e8831907360a743a1854917aa31bc7ef837305b63eac2478d950c1a377469541d1873607443538b9a83a31be41cd829d03a21a9e35392711f1a22a484488ae86330e6c27887430a920c643c18ced0f6e22b445b885320a22e2c38386f9096210c421688ee971711bc56b9271163923be7af87891ef1214e2788ced115a22dc455907311524224299885324763e4c57348538e021a9e56e927116810c661cd829d06aa1a9c82884c9063211bc58d4319a0a213c43a185490aa20c6445688b70e0f3e4c38344c98ef61c8489584c920fd1c1e9408ad70ba61d2218cc4a1082a0bb437c84b1086210b47d587b71ebe3de418c8589109e214c47787d70e0e158c32046a78736039414e86a708de119c5c586f9173649c456e8ad715b63e342388fb5115219b405880c9211241125cdcb41194e2b9a5c5c54903a249c46648ad715b61dec85d8fab1f6a0dbc32f864b254507462788b4103a23e32353c39b0d4e13c42a888ad116e3e4c454908915ce22be6d58aba8d4f0e6c14e86f909e2154445788e1115a431445480e50a92150c94081d124e2332456e8fab1736124435388970cda19bc1d48adb085e10ac22841d1a50222b445b8b5515ce42ec15d85d51bfe0dd40e88a9e87370a743a1854924921edc611429d824e13c414e839b25be154445480c9175e2e2c93e8b990a623f225c5c4f1053a049c1cd92df0aa222a48448ba9175a14cc5c54ba9853a3acc093829d073613c496f8551115242245d44ebd829207f2759c72120dd0e6e072829d1a3611b41cd4d1b95da45dc595439b89e242f42a8429d824e0a742998ea3053a13c485e8cec853b049c14e839b17952ebe9388bae979729949388a4e87370a741cd4ba9975214bc5c54ba997523aa45e54b8b89e21544454908914ca2e2c9298ec0975b2f747598bac8737049c5328a5114c6494c297839b14b512ae0648d8310a2346a14ec0e520723efc255829d0e423af484090ce9f7f039486590cf07371c841cd44ab81ca13c4940829d0a763af4454854d1f1a401428a90cf1f4212ac58e4ebd8192360c75e439b89620e6c85a84cf099a0b24138813d04ea3efc155836f21ab10c43cd4fbf87023efc8a880ad21a93efe1c087991f7e197c86ac1691fb540e681c8af8a19f2d048bb8af0a1973e3485ec8a90192422485490b79b563b1457d50a995a247d455e46a78c661a9c3a39129094610bc1628f4ea14b14cc278849121fe380444b80350b0a16c41e185dd071a426e43288c283a30b6c0e85091815a2a8a83fc499085212c2837c2c917a907462e681d0a0db054c7fa4471881611c490f50618caa102c23a8fa925fe421c76591508877200c064888711524b6421d50478a8e4bfc820451181ca2bec08c84f10a2202e45684511823a200c06488871152152c9358511168236848288b1ca0874bf4446439588ea102c97f8547076a47348208651072a))) (q (q (ReplayFast.packedGroup 6 0x3f2c55144bb85c2020c30084ba8dff13c4298854d115621ec7458add15ae0e2462f86fb921a107a32dc07715b117ce3908c6f1f550e966978df9173104761d281d106160a1c07484f10e8615245cd91390f0214c42a688a9211223f437d88af0922196c07a80f3059a17cc294876b0a561de43bb811d0782142c7de803900f600a404c86ff22a21c7c42282750b421e6c3df91f1106521162a18405113204645744833a026494c6a3411da2721e04298865b059a13c42a688a9211222bc37d88fd115a21d4455887b01921d0c2a48833243211a462f8389108a1be420f841d04ea18cc28e803f0f361efc08e84871112224435f4889807e02c404c8121015e0c7c836411d8e8615243df83890a6213c462f84690a9a22a484486fb11fa22b443a88ab0bc603247a788890e8e13047b6811d1afe1ae405888cc8be744e43c085310cb60b3407980f509e2153445490890df623f42f98fbd007201ec01480a5154d196e278854d1152032432d927124a634522f9c8af09e21d0c2f988328f0335146bd8c371ae51bee4f88ea9141117ce298854918be1be43ca87bf0f32195c55345e78be6179a32dcd4b2406349a1d2c30b17361dec07481d1074a174612a82cd0fa609b41e3c03f0c6d0e961858b9b227238d43bd861103a20a1c67580e909e238f42e8865b1f1a22ac45685e3116e1f4c1a8836901360c343cc82670df23be44808749074a173425d8081078d12ee28592ad02250ab626782ac87630b2c7ab430b81d207442a4812d061612ec567832f09e22ca4298854d116a217c4a48a9d1156178c170807715ca0f7458d83b1167e240437c8f0d156d12ee18584f119da12ec454908911ca2b4419786fb09e233b445a885f059a1e0457d4949857e3d323c0c25504da1e041b182bf0ee51e061148773953e052455c46fb89e233b4454908911ca1bec573430b961613c418588a921121dcc5868dd715d11dce3b982cd0fea0c7c8c88b0c8ee713c471e8b0d1996437a2f3c5e70af9196e69192711b0117466bd92711a3d0e9668e92711ae10c2e676854d0a6235e2144c50b22bd078e24d89a6823f03941608e4e81d714cc3c740e991de078c1858b9b17520a240e883a50e8615243df83330e5213c406682cd01d603a437c87950f3609c405682750ed614ac32d813d0f422474055842f215a417c0aa854d1f1a15441ee85151b120484058845312e60eec8a840e986661ca420a84f101d215347c685130f42246445b874d057e2cec54a900507ba2c4a074c3330e5213c445488ab115a032484485e3116e46f46f9874d0e92147c15f811f01d21e042e98af4874b2ea40f1830b17360a240e8865506661ca427880cd059a03ac2e886f90f3209d4056876b0a561e8448e80ab215a154422d84331fb6169c1ee83a48ba303d4199872909e217442a68f8d0aa21454289845b0f42338448c891d116e417c3a68121057e02c43b983c108c6477c596896f08161afc1de91b68ee72c4c1ee8a948ba30ccc39480fb082a13c445488ab115a032484485e3116e46f46f987a50e9a1d2428f87710ee60afc2d6811f01d21e042e88af111ea2e241bd803501ba1fa44a485648f0303ec3c088f5171200d42c28b8a8f0335341ee8c7c81d70b3407a877b21e609546758611015a029c055871f0fa609b4014890502aa131c07541e386160a245d48b9b03c61d0c0158b5509762bea015c2cd005643cc12a8cb88af332dc13641e389e21ca419990df08520ccc3a188a9211246f46f9876b15f200ae87982550056029c05681e288533e3459f430b85122e6c5d4830b2272439c37c839309e210a42bc878119da40146e147818726439c37c8cdf070e10a445687811b8612ec1ce8d688f0311bc89f439d859a03d466f839d0702140412a80a7015a09b47ed813713d115e61c990e70df22c74214c4f10e520ccc86f8429163640145a6442989e21ca419990df115222b484488b70f4a1d2421485d3169910a66cc867119e10c2e5cd913917362ea414484f113de0c2c6768b5486172eb4456887517522e6c1c990e719be0e0414489ef163a0e7427880a7085a0c2c5d78547085203d438987810af20c748e64baf9ab612ec6d74bad915a21d45d48b9b0726337c1c0828913de2c74278830b166e1edc09e8137140f0b34136430b99be0e1c28080f308c60eac1ec82cd061527be66f83870702439c2d186f90a0203cc27887290666437c4f78a070a9a154428a851308b6118c3d0898b166a247420592ff20be048405888530e26472a503c4f10e52437c45488ad0192422472088b710ea46f43d280b10e9a147c33682af023e214c08984c100d20f642318b3493df13c4394833321be0e4c58d449f898e127c4f4c0eb005123f65038ea913dd0aae1a782aa81d701e407548af9b023aa46a44833981635c203fc0ad00fd1ff609e88fc8a1f01ec7de43c780f600a218dc40b08a90a264f4909080ef0a2415a84f101da0cac48a836300ee1bec3958ed3045a0c6c2a685510a2a1a943fe8f9086371cac07688a9115a032441d88b72406048c146874f0636013c2d99335109d0a262788d3b056a0cac14486e501da24541b186fb0e56150c457854d1f1a154428a850f1f22200445b883d098a1d3c14683c70b0616c40c38832975307440568aa69737074486d4b8b871a0374434c7ed10d1) (ReplayFast.packedGroup 6 0xc745ac8ac68c972d3c5988b3b159613661998f8d0cf22f4a1cec39d0a1a1dec30882e50e3202b43cc82710eca09d4325825d0eb23f9a1cec77b0c22134c26c87390e6e14b46758f97081a0e7225bd11b0ef6445c5868b0716062c043378f8d1152398c5e643938ef615245a98b0913120e4c599854708721efc3cb888f16fd0e4e5a98b0906660e4c4548bcd0cf22b321c9cf8d167a0e4c5c5925f163110e6205877b0c2210e223ac5c5209510e632a84750f0214443cc84298b46411a1cec7150f310b4607682d0863b0ccc68240ab86660cbc680407f813e388a015c14f01d2049c03f88ef063a00ac1ce80ab095e10a21cec0ab073a0ccc2578439211a424221cc76d0a662b7459d8b2d0e66381c97b80b11f6a2c4a1cec4af15aa42345814395a1d22eba18ec5490f7a10d4015831d072a03cc39d82d922862c2c12a82a90d1639c41ce8f390cde2d321cec1af04890e565858b4d14122b9218ec5330eda269c55f8dc70a3a10e4565402b96a200ac444407f863a03a45a8814f0a1a0c7403f884501e60e5218ec14f00fe0c74079802b0a1a0e5639d82d9228648542f28255055205cc02c811280570e74015431d91de053c09380e911221edc2578395015a0ccc3b687c71f1a33b425b84b509de1e8448e905f024602c418e47c786661db445480c9211243a43d184bd0cda048c058885319491ede44887b713a63e346768a2d145636b427787c693a722a48748ae28f6f374c0568cb513a61eda448c889095e302a444c53315c6423496584ef167a0e4c58c407f829e049c2a487bb00fe2114055814e908b12bc2148b548ca30484091851f097910a632888a9085119468748ae4863b2cb420589f880ff053c09385490f7601fc055c50d01e60b6408980ad0e7643cc12a871b015609b415481a702a901fe0a781270a921eec03f876b0a561dfc25788451122222432880ed06562d047c688a90192048c0588e3505ca1ff405380ab166e1afc1c1831c8ca327b44f58d3108ea4bfc82382e52146194413a85a71f5122262998889211a4b2c70384ef016227e659691f1162522261998add09ce3e3466888a90986032484481230f4602c433688531111224658683958a662fd456a908d13f227ec1ca8bf2908b053c09385490f7612bc60588ee80ff053c09385490f7612bc1a8807f1122302c5a088451f19308e195832f19a9302e4d38ac7211a2aea03fc07f09552fd65fa8d7c908b211445448f9999623e46934bf5a11a34825f9cd23191235aa21dc8a908762214764425f84be1d625eec5ff0ecd2f4e4548bcd819242243d187a50a3e33fa5e5c33310ae217448a9089215a4a3425e4baf9152153a5d6c5eb0ecd2ea63b6878e934f0d1c4d34b9b8ef64aaa5cbcdc50c8e34f25c5c463167a414458c4b598ce202e42338b5912362474443905f23fd2d663d187a50a3e130c25f8b5894131ccc199866f08ce1e9448e90ad20be350c2a749ef85620d8a0a7c549029e27a61aa812c934f1db49818901123a12dc486d0ad19d92406981891d017246a247ec76d0f45196e3f890c5019222b432d48e7856e23ea459c5330a5e36da457c3470ce214ec3d1891d0e3f42b482f865ba56214548ac464789e603941a28733259614ec28a8fa0829f053c26480e90a9204b4924926516a6298407284f30c8e4b2c57146478a2a144c2978d33068a0b463998fa0829f0b442a4812d01d2196c1a48255061a1dac0a78a4d14be29945309099095e24746568a5a829f1524096834904aa0c343b580e909e61c7c257847f115242240a788af132d053e2a4812d06920b2412a830d0efe053c32348af9306426449f471f96962b345a88b5319da422c84c414f84aa0a8c0b48ef5029e428c137465b81d2196c257871e80db01b406d81028e3f02b4451447f99da10a2168c71f0a9204b41a482c9028a095418682a30efe1df4168847f0c8d0b4616487b50e762fdc16887670e3631ea38fc549025a03a432d87b505be12bc38f88a91f1a2cfc2e88a5a8e3f03248448845115e102c23a87810ee61c7c4a18f8b132522be59a8891966e222656d908d1659211684480c9108a03b47c592cd15a121165728ae715761db4419c34726051f1e1ca87b71b1d1e063bf868109551dce00f802507060304229471fa5fe411c85185f18be21d8237fc0e50245196e5308b5109772d4c25d8ae28ba313cc67644bb8a6613cc96544ab8a8e102c23a8dd923050ffe2788d6c87af14ec07284f10e52360c68b43a5822e1f1a0e8c2c1057e2dda08ec2e107fd03a60e8811d061603a41d280f5173644e407982cd0ffa0f5c7de807b010212ec29884ab132e00a40528ab88957494c4a78029014a2a921ebc2cd227213c425d85310a9a22a445680c910ea12ac5a08afb20e2130458e8c5f0df209d4234838907ae17643b944ab89e214c42a688ab0bc621ec454925315e212ac2348aea89570ccc84491bd0ed6146c5e984aa89772cac590852f24a62bb2255c8b31cea106a1d2c1d1023a0c2c07483a5227201dc47343a59cd213c403b83a50a621534454908909562e5c6f98ba283a304740e8830b01d22e6c3bd85d10be61dec8d184f10e86152432d85310a9a22a44558077211221ec37f84bb0f7e1e5c3198fa715ce2b848de846d1c9512ee27885310a9a22b445b84bb25022a2415f874d0df2)) (q (ReplayFast.packedGroup 6 0x2d04563833109522bc45048313152a19dc59e8a5b05b211fa54ac4f1236511fe32a8b39167e2d04563833120ee1be44b8896d0cee296c23f8b3b0a661cec28687650bfe17f454a8b13045213bc475cfe506c119de198876d0a6613cc6a3854d21be22a445587310e5a422483987a30f1e1e3433b858911d61c12254ca79167e12a456e8255155e2d0456383310caa11fc59d8b390a660d544d38b2d015a2c842a68cd111521c9c39485f3179a2cf4058866d222204b416780f30a1a09b408982a9029205446864b2189ca13c427984ef167a296c58990f30bfa0bf4925871b0102400a254cb3f155e2d0456383310caa11fc59d876d167214cc4b9896f0e6637f486f891d09ca13c427984ef215a2cf452d8b130a9e38d42fe80ad14f22c847038ea10162492c25491f091cb0c4c191835e8cab239459f865514f215245a08ddb15ba356c59080131ab22cf2472cb410caa29e419288e5167a1dbc0948a5b10a2201c48f8d83158d239632a8a791e8235ca32aca790a8625b45788655167e2d041998d87167a1ca447281291232247452d90c520be13e4072904f22f22f7a6c3caf10caa2cfc5a0876d14f20ccc5638d83123e217c6c38b3b02523b4c52d8aaf055e0acc15e8add152a052412a826c9b0f469c094847b14b62cb407289009b0742649818b3b165a360623d91a69aff01ac45046559682195459e8d798f56449a32ac655167635e45634d7d979a215a6bcc6cd058235ce0948a5a863711cc18d4d718e7642126b6c06502e533760da808894132b741908313167214cc66e8a5b1ada35cc5048361056a0ac459e8a951af22c4c277854d1ae222a26bcc2270c06020c0e98149155d35ce42b8d718192480c53c4cdd8a6613cc7f28cdc9adb2ce456e82af141221748568ced1bde13cc59e82e514b535ae115832306c1350e174902c88ff2cfc23f8add065a350a21ec43d115111fe59c8d3114f211fc1858b3c9a872ce42998add241a2474856854f08da34f655780ad164111fe39d83550d221ef459f897312de34f4578847f01e60b648a18bd30b2e09541548aaf0b8618a40ef90a288ff2cfc3b68b3914b613cc23f88a9211235ac3d14d3d96721db41898d3d21612fee59c8d4b167a356c5fd8b211ada2cec2368d430a9d35b64b9896f0f270b3c3c94d4b89e2466c6f94bcb97f62ce44b9896f1a96296c53c8d6d16760b343c980e91679242e42b8bcb1216422425a91d69adb356c590853108da153c4548bcd1ad719c45634d4b9672356c590853109e6153445490891ad62cec59c8a790a76352a6b5cb3914f237e459e8d698f52449a5fdcb391ab62c842988add0e6635a459d8bfb14b613cc07382b30a9a22a445a883b2112217c14687a506c6082c5634bfb95ba356c590853117f629e4750846900ee376c9658b13167a2bc427287a90bfa1dec3cb924b05fa02043ab4d6995ba2ce46ad8b2108da14c45fdc54f17f629e26adc0ad155d35662828d4d8f5642aa6a5d099158d16fe3ca87610ec616fc8a84d4982562ce26a3c729058241ea6a1c8a91a7b42249028ac68ca319440a788a88cab1ebc67d8655164215244b9896f14f2004c59e8d3b8a0a45aa699c333179a454a698c331158d34be26a84c71f1d34ae38d85950ec1349e80788dc9a47170c7ff47098b1e1c22478c419079e0e32384c4a3203a23c43844175899e0a640ba4d218c32076a3b4c3f5201105d63b4817500c6138a68fc5b702f64ce2008c0190022022268ec0190022021268dc69719c51a5634a8ce29a2f345c01980371de1345e77780351e051bce37686f304e5345614d81649a0b04441fa808c8ebb4b1440743ef8eba0fbc306424f8dca093a2c8c59100663e12342c0310d0a01c2680c81d104e33fe0b0800703b133761598a0899ab0acc93f4cc9817203b40914cb981720cbc09090971cad32de3998f34996b3b5c1e98f5c8047009400b80ae802b008c00a80ae995b168c8f94ca78a1214142474acb959608b455f4ca58d4a0f5458b46858d0a04ba0f3c1fd0f323eac3bc81e6993716042d983d50d3e1772644c585062e0e344328816990b070463ec10b010931ee63d908b1be531ee2788550887b2214844843c98df0ccc3b687a31f3e4562605c7011cf91d3627c82c10e9917c639c87370afa1c542f84bf58a0a15625f9c45108aa0ef40604bd38a1a1d8a5d7c04f041205825c5c059034e022a1dfc5c7077d2e26399828c96ff14fc298921a8f4f0cc45c3443f8652428221ec43f087a12fc8ec44c38246048426084c30a3a147c22090e30f4d2d661e9838c94570c0c3464a09864243f22bcc57904e127e6380906293d71ec475f40a7814e02b493c49d382320c9409045f3866617ca477c0f30e760b64719465182321dd48a285508be7422406486508967200c81d8887096610fa00ec01d00460302264c4c90be522462738db09113139c5c4484589e2362a3e3c4e91c3518be3178df08c9714cc6e344b78a82489a1cec5391bc90e4e27f87ad0e2e2fda18ec51520a9053e08c908901921dd46ac40ab81d22ad2015c02b01d2053c09383930156151c675839c815700ac074814f024e0e4c88d877b222e12dc325831d166e2cb40558ac51f1a19c45e9431d829e00ac3bd80e9024e0e4c88b911b096e192c18e8f8d015a22a455c87b7866619bc5e6431d9682) (q (ReplayFast.packedGroup 6 0x9c012801f0f52271c8a38cbb135d03364b581210a9e0334192896b0242153c328925308ce278429789d0819b046419285490702291498080cd1a99153e3a1876f0a6624bc1928119212a153c07680cd13d9153e29983130ede0c9408c90710ffe03244249073115242c417f83010f1e42747c6854f0dca18642c4845f0e0a402c31f412181f225ac4cc89a50a66048497c899d0a9d048608c83251152032409080b91335269607c8999064a283432889a4933b267422d8467199a267a506c96b08ce267c4f0c96b08c6116c5068ccd143127461c08a29260228fa4d5c3812602260c23f8a0d183103e64b580f9132e0c9c3b789d11356039408c89011cee27824d5c76f064e26f427989ab19d9274624d80f90f060bb42a2881e916314143d988b081f303e449749ab9152422498189aa81f325ac192808f0192201c454891f095e03e44e8866f14763e34519466f8eea19bc3d149d1811e032445484af01f2377c4e88f8d0aa228bc5068a2893a328e451a865513a1353651d8a3324d227b207cc9970a0a15140478807123e03ec3ba8ddb1fea03e46a6898e9feb1c9c39d89ed064e1e827e5c11924d135ae6b589de83c715140f14e3b8e7638ea7e4c3891db9338616087291cbd12062408ce09f8741cc6b740cd819a322a675c54519d536262788d888a0314048574e3b8a8a141471d4fbf86864aa27dec5290a4a138a7d4c32f18c93aee3298eba9f43215441345838b060f4c70d4f9783d221a27c7c7751f1d3e4685692dc9f1f46f484592dc8ebf1d7c1c09300896b33b425a918e8ebf13fc3af4f7f89e64aa2769cf1704ae3d92759c22b1d6534ee48d88871c25228e0958a6911462adc2a481291efe2acc89187af1a763e3c7694d3b926e24e469d4f8f9162120427d91de8fb31cac19580ed1bb61f627bfcf8f15462a9c395832b01da292c55c8ddb1f0e3ce47bf4f8f956a2a8c3d591271572376c5524d3d9a7a041a451c8a3157136563888d949147228c7bc4f8987123cca7bcc1291495228e5508ab711463de479c8ab30f5e29a40728e7d22ee1be485d8aa49ef32adc6ac8ab491472adc07d91d311452f7639d82d717b93d0639d85ff05ae1d9a79cc2c10d993cd60958aa69bff039c3958dff22fa1baa781cddd21013be6076925717113bc619690e9056644625eec5050f662f72777c14f22a53b4e4688aaa9d930c4c87d4ec184562a8275fc33115413ace87a87a29d5b409481448d180262ad20e5c139026e072a1dfc8d1077d3aae555846915513aa61f9848e9d4302645f94e95836a3932050d21f01423b1a2f2c7390bca1d9a749c7390e6e1b8c92086e091cf039c4734b5980622d6207cc01f004e03e471d4cc986823322745c06f229d3a2614982568ebf4c0438b8ecb0ebd39d623c921e8ae3165c39285710c15390e0348e429cdf431c66a40bb842a013c7ea80bb0fce206a734c61f0d6e19921f3c42d07cd395e229868e9c9716648f94e458d3e1d1c1ea81a10bc10406080802d00e53906271829b1ba138ce2d98e329c7b16cc0c68e338bba4c947ea47e3914a19fa0b1c819118e1f8c0b185df057601ca70dc0352039042602b81090109372e0d790d691c7034c47143a380820e8c7ef9002828f1b240a348698076372a01ec03d2459038643480e09be3199c33287791f113796251847e9bc7195c67d430b8f060c2a6eec3331799376671c83a09baf245c3ff8775097a41c26e3c5090e760b5c91c4dc5a46204ba6e1c333179a44626dbc7b1253136c6199814f0626454a6d7c7750f4510f633c843d24d5352e2978d4a9a4b0c4c69283609b5b13ac6d5c7010e5245a26ccc7290f4d36563bb91dc9b1f1c8425890d5204d362e91f92dc9b131c048cc4d879f2a378a6c1c50d05ca044a6bec72717a51c7638e90e69ae70d1c0904d5b8df222226a4c7190f361e54695925d0ec1244e07282c11225351e45b8e5e9a7b43148194d31823239da653cca708a50a8e09e813905452d662c28b5899ff16dc30d821719fd343640c8fe31faa157c46e44d789ae132c26f84d10b8207141f2860899a31ca43d24bfb8ce235f47694bf781d2004a5efc5950cc12f2e7b28f1f042e3c5a5a0c3131ad52cfe29b870121dd07960f2852c967b1c6459dc2e3245d2ce61158acc965b39145534b2194e2004c57f4b1381e2016a313c0f3069503be077901e8827189c221841296070c1c7e14add8c12181c39d903e958f42fc684417d9e8a3c140be8f16955f03bc1314a799ece1d1c7b04a5ba4660e32125c681243d076e32f8faa801714341749238800b001441181db0006002c1254005901a20d40024a09805e058c4b9d0251f0925be105867e92db13cc86f447f94f212a459e847f160603a46a448bd83ba00a2254c4a908fe2c0c4b9896f168225b41a48d7124ca03cc53c8b3f14b628244549089158e05161a482df20b61cec12a814517ee1d9c38d85c3117925b656e896d155e296a578c46d0a9d2abe5578b391682191c53c4ac78f6a2cec7fe8ac694132abc5048b38895312a459c8aaf88fe04ac5814a0997ae34f2254cb4115e229e4254925290971dd408c833f109525c638f891d240925b623f8127160519de3b691e08cab195c3d48de288ff2d04698867708fe19545e58bfb15e119de32a8b39095314c469e447f8caa2ce44b68971167e) (ReplayFast.packedGroup 6 0x22ce1b5834f06a222cc49a812d0ab213342678255124525961828922926b0dac1a8834f04aa0dac1a888b3126a257e07989479e6e044a49ac0f3099a248e154890d8132388a459c36b06a20d3c1478295052e22cc096810f05aa018411f490b813e0302030c0ad1cb6026478480c1062201847de48b38ab2140c45949018ef633ec312831091670dac1a888b305960912459c36b0252156426584c717ea0d3c1578351108a031c2a38227063e0b2c11f80ad120219b46f4876b121622cc5958b1d06c62fdc42d8b6d17da22dc8629136921723945a949018db21144312887691cb0d8c82b87a2916745546684845818e0dac42286d50d7a22cc72d88e50a560d3c478cf090fa5239642286d50d7a3a8406348b388163a8243bc52b0fa521161b5824503860d3c24f8350903f1cec1a8478d860e14b23b9cac904562d0a3afc3cd08cd1d76540874786662fea390c90d12391c2629984f12516471a37ec14917391a3e6e780848cef255c4c1822b127d0e3e1e9838e8ce7228c55986391555197e04c8449262d1946361929c8c6b0ccc48544e1806a1c220bac4e102e918b60188c888c0b0c943284467806e119a2ebc09f1d8d173e3d4875e8b1f162c47840f98a6203e223ec59308f914fe0f88b808497103c1254501838e341227ac58f1c35136601d8b8a836706cc43b4481870a1202259cdcd0109113e293844e896307d465844a983f62892051c0a31269127e1a48e2c8937039c780448d8936127a21cca1d087101f6007807c80db13b4036448581da32da240c773010911f601b839088cf164c952812e88cb01041628431257248b221ec58d1f0910ce1018093027d0fde22f8b3086f3163481441e3866219da0bbc61b0f45038e1a38900810b038c49780850026266a0acc77b0f3d038e49780e9010903363808e1081971cac0738896810b24bc065808512ad032e0958378810b265c19983791312032c71d80e3010a25ac4a78ceb131e1db4480893e8197251c49f896b01720cac1aa801f0ae605dc01280cb06f225ac2bb868f06a203347758ee313ce082c10b815903c629047738ee5139e08e4316437992f60de41fb43f98652429a1fbc96512d6117c4cb892f127e02e433c83470966130a1bcc989127e0e041fc898f260212a449783f712d602e421989571736265c1bc843c886724bc4b5838107f2263c98084a909b2265a1fcc92f12d624fc4d3899687ef02144a743d9817235ca066c67906863baa042c0cd125e03a4042897a81fb28cc3808a44810b04ac04280cd01fa255c49783810706004c4bd850312ca11f409483f91c8624a2042c085019a255c4b5837918f6265a1bcc467130502160668957010a0de41c08cdf08fe352c4cb43799252255c0668085125e37e44cb408586f203f4042897a86f304a44bd43218e021e32042c381002e0e0c00f850307ee120c042429d86423f2a066c0cd131103f614e80fd07021c8425840fd89ea12042198465090a255c1bc8845019a18144b5853f0702123450a8a351452287c1d5849124d614bc8ca838918be22a44568f6d0e8a1d1c43a85d9112e3d3c1ec89cb01fa0b844cf448d89ea12042198465090a255c1bc80cd0c0a25ac246867313b60e042e98f6d13ba0e244ef448d819a11942428605091a174c9678f74891b11945098a11141649ac454888512d6276c73089b88867120427a829d07020e1424684330cbe24e21bcc0cd12d628dc51e8a2d08ce49ac45480c91382274c05c89e4853b13d406684810c0a255c4b583790f820a74280881f146e248c50b88b3148628b423392c70ede0c4c4559073213a1e3c38186fd0c6a27543ae85d70b9e1a4c4e68565029220240a192cf1e15207e2bd856d09ea03344ab84810f820a743928605103e372451c8dd5144d207e2bd856d09ea25ac066895709021f0414e85010e4a18141c0881f143228bc2e98f711f02128c77b481f92d603344ab848109ea1f0414e850108ce211418985330a9622ac45a907310be42743808d6a8a03285451e8a35147e28a4231926b0e023f0c455429d819a25ac1c0829d142a28f451a8a3f08c614cc96388ab116a41cc42f909d0df214044cf82c111ca278a14ec0cd12d60e041c2829d146e285c5218467258e1dbc1898533115641cc1ce878f144218cc2468432853b0a7406686051ba626844d1875d86263d8214ec4a1019a18141c082c1053a1dbc18984b10df2207c3ae8f52903f418c6e4429d858228e414e8a188ebb207c1c08f7104ce09ac77b8f3f1e0e00d4069875d2045207e1c08f710b1e164c7c0826b1e0d13d62408983019a2624497895712be13d42e989ab05823abc4cb4481933a1514176849b134a120440f49ab825224a24d2c0cd131225942a48013125d2676066899d142e284c07489b8933b25ec4cd896b0a6210142318957019a26744e08119197227924cec4ef1b7e22a48448df317ee271a4cdc965133302b449c4085810a0fe24b8c4fb1bcd1e363c6907322b50fde1c083830a06120c1fb40f989ce317a066c997127e24bc07c897b019a24a419e811912e2039473b89ab131d033609380cd12ad1c160cd81891e2503e6066812b12ad033607c8929025203344bd454f89d21312090c537175103364b581210a9e0e0406689c5260226ec7c688a921121c144df89c70cdf0c9c3374705802e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x305a5bbc34d192e3d621dfc32d077d2cf63d48b3c96eb0cc45b9c6791a764c0a59cc73b059e1d92598c47b166505b60ef81dd0afa00a439f816c948b0c9c1998c3294870c0410287a294830ccc7774a3f82a209b251ec469222928ee1988333181d28c61988a308dfb08e437e4a398bfa0bf251bc2bd223928d62fe850905f928ce16b922e94630d541968ccb180128b651382a88e171dec39b825d0e1528a622d9262944f138c2e38d6c944b13447e24a219f1a22a450fd0891c062b3a2aec55d1f1918262cc86088b9303cc12a8e35055200a475a81dd0b923ef41884a1d9c7e3e8a50ccc270662300250bc67106623aca4f7c329045227ba50acb3916950d6e7ac835b1e89284e56682291535282e11c8a0a942308ac55d4a0d8c721aa2505c6530bea1b8a0acc78302b2228a4fec7e1106d27b64838ba88c63103c31849e78df2462a37ec5ff0df92796295830c86eb0dd4798836b1eb10dd61b7837493c70b6439d8bd293c328cc518802893bf0cf47c7437586ea3cba4eec59b0b4a1d924edc45901091d86749876093ab0d1c3388bcc9343144c7f243bfa1060acc8aa42a193422dd2051c0a30f190a7e14f82a1077d274e14d8299077d11f66e2847c93a337d421691d083333b5c78281991ec1273e01789cd809616cc95047118ef60c4237bc383070a1144042425b84b60c3229ac77b04ba1c4437986f6852f14d414b49cb8dbe16f437147778eee1c3c3ca49b987fe493a19dc9b90676303c19e8c5a938b1c648d649bf8b36168496845f18a1a179438a85f117a526e619d8c2e883f11ac1c4841e935f1704305468b8d160a3c4d449ab893624624d3ca99152218e454e49a598da2fac1a38c9c93472a642368a9093432ddc1c48b788a1f03c4287499f84ba1bda4cec8e3062e0a2a25ad089215a12d24afc95f1fa60af41588b9e9337431442d843f15a1263e28682e522ad031602a8449018925ae3498ce292cb1a4c8e440c5813e03124afc95f16e63f4c5be495f92be31cc15d8c8692bf0acc7e98c76928f251c1988333180d251e679832f189124d62c381991f0919662b386588e171c2c37b490d8b3606ec30446078b3606ec303490182fe1a12478c1a92639235e101843324a208ca469cbc92512139c2768bce916716cc69342f99eb23cf417c8f1e908b01bc3fd475782323632316cfb90f15189e1118f168a2330cc1918c1289a7484c78b44ab842a087478a448d85c64bca0afc20b02bd111e1088232860b061c18241a5834a3a2221cc1a71d69057e2db815e8853081460f440b807606f463e43fd90d6234c463930b0bb90bbe84d85dc84f309e41778ff111ad0d960858bf0860b16cc5d742d58b0e06042d985dc852b1aec94e424384163d2a0e7c3d30c5904360d68e4c810716dc3738e370cfd017e02f80c706d6043404184710d82073a041c0c7021a21141b58083025a043e79b8e588107031c08683b500be211472d854706d604a428582430dae3f1c087808307fa0a546f58fbd20061d5c2d18d430f321f0214ac81f0f7d090e2858935206225aa087c0f306a10436087805f018e0dac0868243069e1efc21c87ba8487031c205805f06d611cc0e786c11d4104361b5810d1162073a086c36b025a1434086834b0c4e0b644a3410d86d604b440f810d05b223bc079896506d604b4063840b00be396c2a38243091a40c2121c36b018e12ac0e7c0ad0485043e1b5835100be031c14a81cf0aae043c16a86c1116614ac75042d580be0dac3dc877b1165043e72d812923d6017c422836b0f66207c121824505ae0b5414f810e85ab2594459428f8ace15a434341cf80be0dac09681cf0f76143416c895e839f396c1b582950ef623c2087c149039d04361b5835080c32c8c53d8bf71689017e1b583511d0e0434063854708521114087836b108a0d3c23d8243048a14b426984d50aa6017c02a806103ea0a3c0e7410f821e0dac09682d50a220d92087c36b0852043409680f3018e11142a3852d098e251a086c0c7085211141b5810d047e091423d8479021e04b214ac36b069d04361b5810d036e068c14a84cd099e0aa4182834e852b0dac1a7810d036e04dc422842921ee031c22385cb08ee0dac200814b048611ec09680f3052911de00f802501810a564a3812c821b031c2148447108a043423b8295039e0a7c1508fbc88ef0434422842906d6154c09682d5121a073a086c4291cb60dac063805508ee0434063836b1cb610a402a847701e632144a34477825a11dc04348b386d6396c478429789d243b214ac295052e3ef23c0c5f3115114461b58351018e10a423d812d01e60d3c23c84450a8e043c11f82d50a22251a087c36b06a203cc1a780c70a8e08e43a8810f0226144626384cd12ca14b2087c36b06a203cc1a7828f052e043c030442986d622cc214812d17ea2c241b588b3069e0d442888a7106d610a4096855909ca133c26684c723a222cc5868b0b06d60d3c1a880c7063e02c48c8891d17ee417c09180e517662ec46d586a7055e2592214c31f06d62114459834f06a2450c5848129085230fc61d8a95187a144612a890088530dac1a7835121e604a4459836b018e21141a7835122862c2407489fd090235d420580ad04861e04214851092d7487c83a84111d8d24d6285808320e9123604c848d0a59248e587846d1629) (ReplayFast.packedGroup 6 0x1a0c34090a28313342c66790e9120e449c563831d1a11060e4f685fd0a12060c7748e5b018e15ac9254145844e3a6c74f8145025a072402f8ee9031203cc53d821f196e2d24582881f0a1a34cc90a8a270c4d087e53d8145025a07240c480f31d363a7c67a80131a0e086640f82d90a1a485412a8a2c828b089c11e812706e20dac1ba89ed1e8a3bd40a28219246e269410f83470695087e5b382c318ad086653d8347068234e20a2c93f18da05145c982b7199d06261a881c88017030c0c4800b1e621dcc582400b8312002c0e4cf59039228ec67341c9947630ea005c189048a04b453d8cb71686207c005848f066a3d7a0c4c34f024e06247988a7b196e086417383770692087c7748ac909a63c7c2eb81c903e23d8c67d8c7a843f3cc4564820909a6084478b8f1f08ea3d9210ccf3113da14240c18ee91cb615ac76b82191eb20ddc4d282d3030a392478b4219863e0d241b78e490e0a2a5a0c1cf3103063d641bb82d3043d060e74d8e9f063e0d241b7816f1e2e08240c18c6c8313049c1a78227046e0dc41ba8f450432396c2b58ed7134a06240d08f1710423d8210cc36b1dea0dc41138375069e08dc77484b3134a087c0a28219044a3c7c7b281e918f905166078cf500260514683421f89b2089410f8ed289b3303c6478d0a869f3a6c74f91ed156d0cf665a8f60866b2c8c2358922844711ac591420f82f2070c0e081b703563d8476b8f051e2e161c4e741779aca34e419a8d0a8187030c0bb8c49025243941078223067a0d3c2828bdd0e76023476b84d914822bac0378a8a9483416404782af057a1ffc3b18a9120e61be438c8c83153913665288a6514921364520434f9892083c111834f067914460728013058241e4595434f869e3d6462a8333065e004c688433da1ca04a419e8bdd18790cf60948a44844704a4872833d069e3d64288847b044514468d38511176a291a521cac100de2a1a111ca4704462f740468ed714e601bc5334223818e3ba45238a7514ee29fc5378a7314d60b041918f451eb20d7c14988571e2e22141118e1289ff29c455f80b91601136639d82cf1e8a419c0cd8183031e13621a5cda3002636f219dcd2d002634da0bbc0c3148632c409587430d220cec7ac8353246e0b4c7a2812706ea0dac1a58179146630bc2ff86f909fe3d845d58f5d164632ac08c858506f62ddc425814f0eea04d44458b9523ea39ac3ff88070e5a1cc4424891f235e05dc1804b9597720a5c5e34b779b660e246cb4a4382560cec53d8bcf0232049c1ba8bbf197221446de8d070ffe201c3ba8849123e290a4f6c08d1dae297458a806f152d0d2e0468ed703362a5a103cac301722c7a061c0c3172a31241a589ed16ee35641a682071eb12dde53889ed9ab22dda1a5c34b172a27b45228c291996338c57b905910960abc15e8ab504923d5c54d4b7d82322df2614c01316561ca466580e50582394a522cbb101ca2c240098e6693db0cf44f68c65148a321a4f6c9ed176b0b0454190fb14dd27b65af8b6d064e37cc82b89ec867b30fc614834f180a0cf47ac4bb19762004c5da4ccb9c5e29825e7cd53002635825dfcbcf177d2e560958cca97232e440098b9499c72d4c666c0131655332e1a58cbf867629ec5a18a5d16922bcc4288807123e48145644cb997ee368c6a98ed1177d134e0ff8203040a134a1a5c129024e3122107c20f069532de5a28cb397ee2c8a658c12b14f52ade3338ab71ec532ae6a78d5c873b0e74655808e92e7161c4b949ed86be29fc1608a4689133f442448f5e818727b464380c31961096619982589963321c64dca71161a322619f8ae8987b023476b8c3d14a5315662a8d7b064a355a643c34f1eb131de593838916313156199833f1a89136676b8f0509b23c5a4f6c12b190e18cc4f68af316922d1c53d8c77164527b66dd8d9f1abe31546dc8539029e27b2643cc7b1ec5321608c8fe898fb3d14782817d032a0bdc76b4c7b968e2c8c31c8b42956f31ec55b4bcf80262f3a63dccbf0c7232ca624c34f18910c86394876d064131de707814f120d31ce01c8eb898670d1c1ec867924cd2b1e5638cce86df0dbc1b38c3286df3d141b78f4285a30d141684c5f9ffa2afa624c33b1eb130f6546806f15f930ce1b98f58861f100418748fb923220f447d4c2f8f6a3d0260fd089240a2afa318c4790c623b325ffc23b0f6a0dda5f7cbef06622ffa60cca6b045629f251dcf491476316a269cf6509a63ba2600c72b056a1d3a5fdc60b0db92f4e30d804b0b6e085c0b08e370cf90d2e1a58f5897933ce45354bb3a0a62d3a5d4c331064e2af2565c229159510162028802861f49bc1874b9f868a3be2504ca15161125be2db896e938b05fc50444138a4e104a466c6f71199123638d848c92d71ea44e2495f8b0225aa26ac35512bd0e3e2c2838e82eb13540ba499f831a326a49ac02f1269163e3be899e8a4700c42c743e780820f9a125c4790495113e291844e973713e46ff4b8b814a37c25c0c3311f51136e1718d4881df136c07740b381f602ca065c4f9019502ee04980ba92cb0cfc6eb473f8b5a2592318c4dd0e7a473a202c8870809077e34081df0c6111762a3873f20351016202845c93b70e0c1c289da96fb0c94402416781ee059c1544b79866229aa50cc76d142e29aa22ec45d23610ca650c832d0652)) (q (ReplayFast.packedGroup 6 0x13bc10d8745246905be7828ed71d363a7c0bc819902fe065436a8f171e8a122c24785c307de05d41da816f09c501363498e0480933d747af85491dae16340978813114e0d2c24783c118a249ac45484e71d323a740d98f610d0a0124023804d1dd2225c32885af1eca1a4c2ee41b38d0a011c02581b286971a4436a86c31ec23d941e98e04841f3c1476b8e9b1d3e116c1a58f5d0082083c0bc819902fe065472583eb07c23c5c7a28e310b8605d46f5816f853605ba107c45b1dae00bc1bc881110261f84453834f0ace16642d18f611ece0f5434f899f1c8a01c478b8f45008a083c0b9434f80823b5c8f99003078213f40388045008e012c7748f17104241d4959434b9e0a163476b802f2466148a19ec20303fe3ba478b81a726390cee2d081f710d10cd635a929c83ab3ba40ea90368653194417b8ee91e2e06046868809025d0c760cf88c50fbe38340388ded1eca012c774908f1e2d0b9e7ff8ee885430f341c6425f8076015496881bf011108d60d38234849b0934236857e849b2c942378b0e83833d7c7b186e30832070210cc59f23e5072e1ea83cf1ec207067258f5c83673ba44108f1681873b5c782819902fe16546e58f1680170f040e281ad07d23d8478b8f5f0d3e0b52002c00b0252001406181c121ca023476b81b303963cc410c8a84839704ac11f41b3801604a400280c3038243940468ed705da06cc79882190396194c0f984a921ca04a40468ed71e620c7410cce9b1d3e06440c2819b033e3c1478b8f451ec22e342e1859b05320a6c3058505144d072e7b180c3001600140e081b31e621a440e581ef1e3e235c77480c721ca11ec96889bf17ea272c30541cb9ec63cc409490e5011a3b5c78281fd06f22044435812921ca023476b8e9b1d3e39fc90c8f5d0a460a847af847b018e028c7748f59041a290a0d9c1f90252439404681cb03d607d476b8f05033205fc0ca8f171e8a2e340d9909e839707ac0fa8f631e3e186409490e5011a3b5c1768f0506f202944048fe31a42024c774805f1c463d649788f16838307041208f3102562cb20e0c12905da3a6c74f81c11e62072c78f825f1ff2093410c808d09123b5c173877b0d1e42ec32e87110c221bc42be85ab065220242548f0503223c140978cad1eb90ca674d8e9f0a5a10d47f188a524ea3ba46f484451eca3d7c102861b0d3a19fa173ced71d363a7c7fc8bdf0c463d8465a819f151d0936094821f049a2544063932d1dd1093610f8e0b011a093476b425f83823cc40948f6319f6097c10c808d1dae269c0cf818503363d8478b8f450c1a0b3c5c6425f934e087e1aa8aca839707047988129043e3bf4782812b0396086461e41cb8252382c0e5808d1dae0644126ca990456290a10fc129043e08640958c3c843304ac10c421f99f63d8c0e08f310252382c0e5808d1dae269c1148a4283973a6c74f8951014630647ac8333176507060958244800b002c06181c10009072604c8ee88383072479a81c9043e3cc474d8e9f03962c0c0e041cb8392087c7988f1f1542134c5348aab17ba23420e4c21f05ce04ac12f81cb1dea11ec0e484810ab2282c26591cd049a411a12fcf3121ca1a440bc82ed0256072c23d825f23a2282c0f68f5d065207c47828593006e235212fc12b04bd0b9e10f8f3105ce07061ad82cb03810b9e0bc82ed05ce194c0f9832982920c7678f8f3121ca04a478280a5015247cc68b8f5d250e20244088fe30fc2406477480c723d6030423d8ed7008a3d7c1e7807085cf0d5412fcebd06060ec41a8421f847208f45538239043e3d64550832f17dd087e11c82ed1d363a7c02f8b031dd23c7c10f8f630d9e1adc7af85591eca132c21b821d08ae2b1210fc09302f22a84690821510463c5c40681af034606b47b08f051dae160481441899e2e184c0414005801604ac0c48f31001604a40028951018e3ba427f8e0b1832087c6e385111429087e4a880c71dd2070427f400583123cc433b80c3001604a474d8e9f0912087c002831d1dea29c417385050e760b5c3b187670b2e17b4200852d061a103c12f431d891219dc0948e9b1d3e0c742828bf50e760b5c3b187670b2e17b41948ee9003a111444643298b2e3a6c74f83290a5a1e343bf84011e3e1a1c09c84ab13ad0ca674f852b081e104420986110e2a3d945ef82111ec61a5c67440059e622ecc60c83331eb23cc40948e0b04ee19dc0bc82ed1d363a7c16582551cfe3d145d58f3d05823d7450485050e7612343b385ed1eae2c0c78f8629000a04dc782431d94e20b9e5048bb101662bfa112cce518710626061800b0256087c112827703121fd2126c25513c900162c9812f000a20242b1824c85a706e40dd833c844b09dc0c4849e843f07040e4421992a2072e06384ff1dd107261a88f5911f2306c6028343187d07061aa83511eb228c4611832883570f042434189838206dc0e181ab1dae3c147b08f170b0e16cc4e241838b76014c0b04145860a3c5a005c0c300163a6c74f8145025a072453d835101e6086465b4145828a29ec0c183491eb20ddc169834b068e072a0c1c14514f6049c0c48f5906ee087c1738182843f0cec1a081cb99ea004c6834189828a29ec0938f3106ce32dc0c185ff245e072c37c818909a63c7c10f8ee9018e175c968809f03a607c47f6421f842202e47b2897b165e) (ReplayFast.packedGroup 6 0x33e0458f6100723c2478f848f0d863d942d680cf0ea2022477480591a4e3c5a067c0391e123c7c0d682391e2e02bc69381c881171b547544049801a3d8c00285491e6201240458179019e3d7c0a28f61030e067478b8f4500b2102a0a2c6a31f6e20b47ae81ef0b16106478f86190c7e232c4678fe31fba10cc77487510782034e1c680351de5033e0bc80391d363a7c31b8f1f019e3d840c3819d1e2e3d1402c810901120f8c1f88e40819f18641f98075091e121c3a880590d221aec21a8ee91e2e3d942198fa112dd022e7b18f310a92022c7af86a3007218dc78f8619019e0f040698f610dc6160410689a3034e3c5a069cf5f1e623d8c7db81bf1eba268c20c86df067a31aa067c54901163d7c12686e3038206fc548408b9e6200e47b193131eba162c31b8f1f01160f041f9820f1ec23ba435084331c66208c78b88c50bba16ac21c408b807218dc78f8f311ec6123c243843504be3ba404584331ec21b6c41186830f9610e40a2408b8d2206fc41680750d7607bc02c8f6517960622024cf31001a3a6c74f8f05009205e40c7819302f63d147b08f1700b2059468a82990ed200e4166808a80eb00e417a40499ec63cc4782800d000a01241e080751ebe1a8c05f8f5d1f6e1b8c5598f631e0a3cc402483c11ebe02fc7ae8fb70dc63d8435181fd1e6e3ba470b82951e2e11d47d840bf8832119a03ac3c10b1a3a6474e845b07d20fcc7ae8f61006e04bc62886a1101e204c273926b0fda1f5c45388a9115a17742f088b70abe16bc2d8863d112e1b4472f80ff019e0372024cf631e623c140248f5f0d4601cc371824c80e716342e68fb71eba04bc20c881308ce11f43eb84ef0a5e190c548824d0bfe2c9c1908b2a80933d8c7988f05007215242478487086a01240ba8ee900e61d6c8e08f1f1bb2337c1018f5d1946327c1c48ca080e7152424784871ec600e47988f05086a012436d868108861a0c0ba8cfd00e63d746ec808d1d720b6c09640739dd23d847988f05025e202440c83051e2e3ad40d88e9b1d3e3adc29640498d223edc35d8f5d1eca04bc3098809114a25bc78b805919b900360028ed7009200fc03981f509623d8403a8179031a068400d8fdb02aa3c5c7a28f671eba159c7f0826506f600c47ff8f1f1e7a3bcc77481330126034c2c18047001901d676b85491ec601d41e084b11ec216040fa803f1e1202bc78f80991dd2011c0d98f170b6638f410a8fd50d22206c40e87e7114e177c05f869f1ebd02fe01f80af01221524245843501d202fa0d9c1f5007e02bc00c81a302aa159c0b9419b91663c5a03ac7ef1eba12c47b0858103ea00fc78480af1e3e026430c8ee9008e066c03a8f5e8337123c24386910d860d2c21a8f65118216b410e87e280e7012476b80051e6201cc0cf819b1ec23d142cd826b16d23bcc7b383a31bca3d7203ac7ef03963d7401893090a4501ce7988ed71ec615240398f610d4206cc7af86e300ea0fec02184fd20ea0a561fb8b2483673d8c7b085811e621a840d983c1041e3ba446b8f1f013607bc7eb8f651c1a4044223420f9ec63d842c08f310d4200fc04c80af03de3c7c30c820d1e2e197c7b286db1c1a16b4102848b118210d43f1420d83fe16cc2ee88a71a0106ce7988f63041e05d6969848e80e73cc401f8ed71ec601cc7af86a300ea05d41068ee882eb02647af803f015e07bc78f81750292268a0bacf310dbe18044788f1703fe2a1a03ac7ef03963d7420c8b0e80e73cc401f8ed70a920f9c7ae803100ea0f040398ee91bda1f6c7f18433036501ce2a48ed700ea0f041f38f5d0062162c1bd803f01320a540578f6503de3c7c0ba82050266184c34b804b048616dc5e988171036207440c88bf11723fcc3f088290e5a18f4464807304620c9c4b6407580ea083e774803f091e1a44106c8d7036718dc78f4075891e121c14a8691086a3d94309807502eb3c5c2e181a91ffd01d61218e3712dd012676b8f63000a1524782802f0b1a0124798819106f220244088813101620c43f087d7114e20ac0ba83c11bda3ba403a8f610d4238342ee85e105aa3d942b0930b1e2e4c74909865f03a609dc37182910526075c79e8f5900e208cc191800904a501d6017819106f220443f083c10b1a15240d98f5f0d4601d446a80fb13d106ce017819106f220443f083c11bda3ba404c8549052a3d94017819106f220443f083c11bda3ba440488190486388c78b41759dae3d8c782800500923cc40c883791026229c40887e110d61634017854902ea06cc7b086a1041a32d46f68e0d05aa3ba47b2865f1e2d08367b18f051e6206441bc880b105620247f18041041a3c7c0fe84331dd20264057420d81363cc47b18f610d423a6c74f848f090e1b6c96884430d1a3ba43c68f59041a08ca0d9c0051e0a3cc40c88f6306f22044435880b105605d42a481b31e3e123c34886bb1eca081411941b381363cc40c88379101620ac4048819000a152424786910d763d941218f17088e388c77441759e623d8c7af85231eba392c7b086e3194901267b18f050b1a3b5c2a48e9b041e3d7c0b783790092202440983e7008222943eb88a71ec23c2478f817507820f7c0268f650d8619442458ee91a1a3c5c2e288e90d0d05d630c8f5f0a92461c24784871ece1a4436184351f363d9429987850b5a01347cc85db0cf6))) (q (q (ReplayFast.packedGroup 6 0x3401c80af006a3d8404e80991e123c7c0108f5f00221adc126865923763f02008c5871ebe3ba47b28699086e186c10e8f9911b223140088179032e34740858f44802316b404185dd1e2e0f040d68010806b1b242ca8b8a804300540fc800d007202bc04c8ee9013a3c2478f85491d363a7c367808b009a00847f7848b1ec23b2c6188f5d05ee00dc78b85b312e63f5200ac00d002a07ec4168f610952069c78b85b302f2168479880390a923a6c74f8637015e3c7c0488099171607fc7748691060a013c40d881d0fce215401a8f5f017602f421a845f040d00d64168f610b424c4c01a8f5d1eca16147cc8e33086a06aa00ac00d002a3d7c01c803d015e026404e8eab1556117c2368aad23e22aca01ec00d002a3d7c7828f31007215240f980a51e3e01247b086a50326161c049861f007a0f040398f5d07020b142cf80bf1e2e04e42e280cf1fbe15f43878660817f064c0ff80be819f04e402c85c500523aec7ef86f11de6035c019812d06aa235205fc5870b660b5446088c31032202c0b080011f0901ce798807304063cdc774403d83261a9401c824d007a4a147ae83cd250e31440398813094208044538e510bc22cfc58e40939ec2161c79881931ebe3d94370824d0782383446088c31fc6202c21480031f0901260f98f1f00723a6c74f8fb71eba01247b286b1049a0f941fa80bf02f2063c6fd8f450eaa024a05fc24d07823edc7ae8467134611b40da807303fe3c5a024c0391d363a7c34e820500920f941fa807302f2063c0bd8f451e2e3454049c10909c501ce06a9286809300e4020817902f6022402c8f1680834a1c40488191fc633fc81b8f171dd206d43a840159e0a3cc401c86330a92116c00a8f61032601cc3ad80af1e3e024404c80411dd23d9410186b523fa123c3338ecb07820122039c549002a3d840c9845b0c6607cc78f80411eca1ad494e848f1dd20f041f48203012601267ae928718a2119c404852f24d63f8c45581d910f618742104041802a3d842c3819300820f041f48e0d1eba230c40592868083081400a8f610d36064c243803d086a3d747cc8cd7250d00563638ea8801b3a6c74f800d03f2005401f84a9096216840bc81a31ec239a47b280211ebe1a647b28f17007e18dc0578f1f1796026430d8ee9086e020a010c1f90d9e2e2c05740159e0a00847b08587033201247af8ed7005e00340fc8e9b1d3e008c00a807307f601042cf846523aa0edc31091510cd101ce1ea82270a92093410c89230d6e3d747b285ad0bba230c4328b59071e14c42738a8f047a0da45608afd1e3e086c475402180420032024cf05001a1524367816f1dae3fbc0108f61009216747658f671eba3bcc2c892310b0501260fc8e9b1d3e3fe4332402183f23a6c74f8ff9028d00362a48021001900d635a91fc804312a40bc85a1007e07ec7988ed71d363a7c31b80af1e3e02645c58ee9040600847af80351ec21b841ea861f0cd234d456040359e6200fc31b8f1f03f602bc04c8ee9040612a430081cb158100861018ed70d22168474d8e9f0d6a1b1c7b28f6100420f0401a8f5d008646e48034035806216146f6929f1c19008676b87ef090e3d7465a84350062161418e88d91f31003676b8f311e0a06440178e9b1d3e00347af80351ec21a941ea8587139a3c5c09c804907f60e0402082c50b3e11941db83b51ff215f43bb8669014a21cc7ef86ef004101267b08f311dae3d7c782802f0d4a06442c383d5139a3c5c54781d306d22b0478f84d304020a4c7ac40359e623c1401a83c10b2a3d7c0c88049134617bc03991fd260a02a405f8f5d0702400c3bb8f9512c211b44bf40bf9d363a7c233868508da011c4bf89831dd245446f440739ebe064402489a30c060f042ca85cd1d363a7c7b286f70d3a25fc14a8b2515662d2c90f853103e614ac2078f1f1ff617ec98887950eee001c5a786f908fe1a1435740498782064401786910d6218047b28a8503e63c7c10293110466001c99540359e623d7c782824d1c96072c3588f5d1eca164c0c890290d0a2aa4404800703e63f8c2148f1e801b3b5c7988f050a9200347b08035078224d42c38191005e204440987e1114e37b47068ee9066a3d9201acf050b0e3b5c7988191091e1ad47b282191eba32d470688c3101604ba006cf051e620f9c7ae85930a921b1c24783c108b606440178633205231442338809102214bc9358fe30fc222ac6f6887b1dd2108419a84091eca10a41b48f1e8017001400680390092002c0dc81f51df602bc7ed8f67002234747ae83c101f63bcc25184f5006a0382005c0391ec63a6c74f8f05001605e40398f61032e06047a28f1702122fc402c8111059a3742039c5491e0a01347af81790b1a3edc7ae8037083201cc1e08a5a80e73edc7ae841900723c2478f8619049a1d4434886bd1dd218fc3748f64809b05e401c8e9b1d3e022c7b0819703023d1478b810917e2016408880891ba20f8c14d84e280173d8c2c68549009a3d7c0398f610d3e033c1e0800b13461b6417b8f17028a0b52005c04d1ebe0f0405f8f5d0b1a002c0a2c8c31016050a067cf611ebe3d8c01c8f091e3e1864755824d04721b643a882f703363ba2039c1c51f6e268c7ae8691017e0f04039404d80723c2478f858d0c32022c7b080cf07820fa47ae8329025e3d9440988a70099) (ReplayFast.packedGroup 6 0x1420a8935102221ac5ac84311eb9000e7828015000e000400286c9000600bc0bc8240805f3d9454281c5035e3b5c78b8bcb102a205c218880b025e3d72001c001000e1b2400a8003021a0714542802f02f900ce4068e2a805f0dc412340039e0a3b5c00080070c4a3ba40238005085e10c40018f5f1eba3c5c1e78900802b001c0fc8000801b062c7a28265001a3bca003cf651ec6184c0008005082a001c7b085ad0d26257c46588cf1fc622947ee8015005e3b5c01980351e3e2f2c81b867f1dd210d402a92b2806b3e5c2d285a71ece3d744798ef2806700ec0dc8e9b1d3e3f8402c8f1f206e3ba47ff856b01123a44079850b0b8d00be00a8f65000a10544af88cf1fba2314465881900023a6c74f8b591eba00bc78b818d133e0c5c3738f5f17960884774842703d200d47ac402f8002068c0fa8fda802b3d94002841512be233c40688cb1fc620640008f05126a3b5c00a8f1f206e3ba40178f17030233fa017c1ad00aa4acc2388750802b001420a895f119e203478280151e2e060421e80331de5005678289351dae00040d69049002307ac65e4007800212c4003400d9e7a23cc3728b82800f3d8c7b28001000a001c76b81c51e0a163430984151d363a7c0068f1f00223c5c2db80151dd240dc693882702fa1f5c28086950c7e3d7c34883f300ea3ca40468755162500562c680550ea201d41e083ed1ebe3d7434a803710ce0e32008c821002a3ba47af90370cd61a52006ce9b1d3e07ac04d8904800f3c142c68f650002001c78f800d1e2e2f2c025817f0b6e3ab40b0400d805e163441081d4800f16340008e9b1d3e07ac0018f1702fe40a45428809038620647a286e720563ba47ac92590069000e04d800103d600140d78a8503c22e340ca8f4505260a440534001801a3d7c0248f610082001c0018011000a3cc43528415086212a47ae8179034e16141e68f1700e616cc78f85dd067a2304461881910ca0584000838c80833c1479880491ec2064c0068f5f0006001420a80408093001c3e28002800f00347af8f311eca1a740018011000a001c0268f6100923c7c30d843109523d740bc81a7079a16141068f16809300347b28007009a1b8400185a1002200ec09b8f5f1e621a7437b80051d363a7c0f8853f02aa136c0de8cc51e8a012453c879103ca10ac3c6404d800600440fd882c800f00347af80031e62001420a8f05000e3d840c98041886200f63af8f5c800f3c140068f5f1e623d9434e80071dd200f468f8f16800f3cc47b280030022001420a80071e2e05ec21883691eba3c7c23383c10081001e0038010801b01340014007836a348a001cf63000600343718f311ec21a840274003800a0044001800d1ec63d8420a842d00a2160479886a1082a08d478b81870b66001c78f807383de4132028cf5d1ec63d847988e991d3a3d940398f170416061c09885ad0c260dec2c086a10e7e257c1e883c31196233c3eb8819114a1594462882f02be058433e872f0ee2176c118832d00a248948de407380763d8c02c81a701120f042c0895f119e3f74069400d8022000c006882c800f18640ff92431a01000e00180070dc63d8c7988f5f0d46013a001cf631e62001c7af86a3000a3c142c68415007a3c5c0bd80731eca021c774808b1e3e18640ff863f1196233c7f1880d027e000c21e408b801a470a043c6a304124ce41199001261501ce0bd858d0d2a082c46588cf103220347fb80010879013e00280ad156500f674a8010800f3d8c7988f050b1a004400284151d323a7401c842d1eba00dc0038f610d42064c21e846708fa20244078813078220643f687d7114e257c98586430c7e3d942ed85370c32185430b8f1f1eee0314483890f1dd22264449830519323c5c06880dd00b203ec04340079e0a00dc7b18f310b1a3a6474e85cd002a3c5c0bd843d08ce11f4404881309d220647f187d71a363d940278f1f03fa07fc542813f0306071c003803d1e89013e22d80691d323a7404d80c51dd208240278baf030605742dc83db10e2225c14182811eb228ac79e401580b206d403a4011802200540398f3081073ed434440739dae01347af8005082a10c40fd84a91eba0f3c03983fb155101ce018817903523c5c02580710fb61f7440c886504860e347b2855b209a05840ff8f1e809b10bc00240358f1a37da008cf631e6200d47af86a3001a2acc36f86e3002a004479840359ec6005476b8f31000a10542168f5d0b16003401a8f610d42067c65a83fd16b100d67988f63006a3d94008cfe703523c5c82680111e3d0126798835b06ee2a9a01ec6190b162024408881310323f8c43587d702ba04fc46483910c8209fc13e8095012e14dc3b7889c806b10b47ae858b082a346c46588cf10323f8c7ee824316b23c5c7b085c303523f9c0f78f1f08660b9a00aced7000a00547988f050322008620a842f08623d7c7ae83cf08cd005600284151e623d8c782858d1dae00bc0c8843d10261f5c68d8f65002a3d7c351863f0c323c7c056904c802b001420a8f311ec63c142c68ed7005e064421e88130fae346c7b288091fc6003400a8ee90866413478f40159e62470c32f8f1f1e2e00460ff8aa0801b02b4002400b8f0606ec48686071fb60f043a187191eba3d9c2708ef2800b0014005800d002a004419d8f0480233a7c74d801503f2)) (q (ReplayFast.packedGroup 6 0x4aa20b2c16518ea32746ed8c7e82cb14cc0cb925302ca065419b8c78832f31c45b886471901065608c8def1cee22a49308b6e831f0b7c0c7419394a22bec7bf8ad2831f063c5a8818f150204ac0c8c0e9168d063e095818f032a04ac093819101d2064a0caca7f168a14cc9298b5283230abc164819083272d244818a5c832329b45238a8324da0ce41b68dad0df2176423f90b509fa29ca0c7c00102562bcc57b818d81d229ba0c1c12b168905ee1358cfc82b70d0c0bb410988a611541dd904a80030d9c08480010ef6491a084c00106e642ea066c4eb01990006095800080ab01545ed40df9dc23b742518ec280030b2400082db152e037c0008ac9168e2d240be8ade81bf0004004c12714b90006164800115ca00240008a81005613cc0bc86470a6236a2004c0010011034615c8bd880130b74531400185be000400440cb9bde03a44568d47184100265718def1152422457381891c3d000616d818305da0abc1b9800115360abc17682db03060dcc000817b16a5000607384f30a7a0d5439580e9195237bc45488ad107622dc8628f930e9e4b0c083802d015a000418a8787109e213441a87eb0212238c06f8f9d0516125c00480d117d2056c0658b9b16fe0eca0c5cca908fd062655d834714d905ee566817b14fd060e16e8a6101d2291a0c0c7290eda1c041528e5e82ff03b41a290c921a105f64738343108248320bdc0ed11f643420bccb5525962b920baca6d00262b620b9cccd150505be5cb8bd882db11dc259416597b61d5c69f416399761c644c7873704ea1ce488f813904e2360c131882d004e361a0afc6f90f12405c3b2414b88f2052a0aec9d5159d055601d827482971ed466385fd0ec1051e57092cb169d02ee1a480ba80d7227c450884300d60b1a0a2cb6d16ba3efc5ad414393be29aa09fc9d5157904be75d80d7025d04e609e912c82671d4c804412f829615f2088c27310fa09c2086c56902a6194c67e4109906a1f2c4ce4101829a09d2070c6f904e9013e5d4804e81af1dfc0ef40d5827605b2069c2e30df9033e3d485f0818b0d5c13c40c38b1e1d643b240818a16020204bc333012d02fe8cd9146814f1be405340bb81e635c2053c7b51675027648384b5121d025e42b86350192422428a85131a250256257847e81270adc42240918e1a4772045c4910a6e21ba043ca811d0a2d42040c2cd01e6020408940839fd607b43714075856e01bc4738bf9020d01ce7688d5480cb1cec07982d90551018e29b847e808301045ec405f8f461e943b687750e66346202dc7750601015e04b931080ab2db40098bc480a32c84584404f991229c2026c4910a9d012e72e8a2c809338945b24045a40a2b32020cbc300262daa01ec0e516f900e61cb8630806f150439991e91bf900d6875874c806738946164031963201bc530402f9996291a010ca87153219c454f401b814a4ada00ad21520ce001a008c05700b5003654c821f160d002e736862b0c5e395a003cc7303a50016044808d0a1a2c4a001ce971d1a128c70440018002000c00386b70c3e003419d81f70b423b5c331800b1ec200140bc818d02aa3c5c007822e800b0004003800d00220012005c5bd0015004619d8ed7082a10c425884a91eba3d840d181b705a616140188b591e2e3d14431886b10da012c2d98162801b000c00080070d6e001474d8e9f1e0a00340bc8c7d00223b5c17b8f1703023d842ca84d7202a37ec1fa875509c600e408440119e0a187c35b806902fe06640618f170b7a2084041400d800e000c0008005001a3b5c78284311eba164c01b81f90d6e09040e28f6118220052006cf05000e00840024007800600040028f63000e3d842c0841500223c7c0998619005e3c140fa803302f2006c7ed8f671eba0dec01a8ed705ee3c5c2d9800c806b05e47ed8f5d031a06845ac8f171e8a218c0d2826510623bcc79e82f911c500ce0178f0503ea00fc0088f1f0b0200cc76b82f703723c5c7ed8f5d047e090434886c31ebe0f347198ee9024e15aa019c02f1e0a07d420a80331e2e00f47af899f006a230c7a28865036e2d647ed8f5c807b004478f8415085a3d740e7821521ee3ba201ac04b133e0f5446387e102023bca019c0690b8a068c0b98fdb008a3d7465a8b5900624c22017c0111e3e186420a802f1dae0bdc78b818105ee3c5c2d980111e3e18642c08d271dd2015495984491ebe1a7c31f88cf101a050a017c581082a24d4408881310d61f5c5ac863f1eba1a7c2168f5e800f000c00080071e2e16f435e8f6309623c140088f1f0c3200bc0bc817f1dae3cdc77488dd104600cc01a8f5c806700dc019402f89623c140088f1f0b1a16f435e802f1dd234344048379025e3b5c7ae81c5006b0fb4304402f80223c7c2588f050d7a00d47a2802f1e6e3b5a017d02910122064017403583860dc4122402f8096017c7ac821304f60572008c62b0021001e00185bd00021af474d8e9f035e095c0b9806500c60a3c56e4003800200147b2800700060cec76b802f1ec200d478b818d0b5a3b5c20a842f08623d7c7ae8cb50d3216141778b58806b00040038003034612a2017c0010962000a00ac587082a10bc2188f5f1eba00dc15040039e0a001c00280031ec2005478b8181082a10bc218803d1ebd0056003802f1dae005400081ad150a065c1b28f44805f) (q (ReplayFast.packedGroup 6 0x10ec92f408b827649ba03ac0d50e2101b631c907d052d00561268b1504462d0a004cadf1e2229ea003c5290a4a17048a840018256022c003807500020e4c23f8655024e32fc7c688a9211200245378a6b14fa481454140099f1a22a4064852f01fe00547534001824e001c04580750f5a0004036835306ee08dc05d8009012902ee52e80bb15bd00267c688a921120024537818f14d900267c688a9019214bc273814701fe002475340bb82b6330c54b408b800e499403ac12b00ea2d1403a8a7f0116001c9248af7015a065a03ac127000e022c05d808b000e03a492480ad00ea14c453a40bba4922d2452e8f2314f5022e05d808b14d902ee095808b14fe000404580bb14f629ac54183430936246445691bd0a264b7205dc16f011702ec04581828177022c09580ca811703a4571812701d229843238b5280db00044f58de306a50056004925315e90026840814f027d001e09580091502001c0048a7a800f02b42998001000e022c004806d246e2ffc3da831f024e12bc00a8a4709e61534456887509e629d45418a7308fe299c86f8469071201bc8cb408b801229ec045806d001213cc53e8a6b1506038453787212409022e004816e80db00240628a7e802b001c11d873b000217fc0a48014801302ec0048b4680d702a48174009817603dc579811900122d243b680e501f6001c0628b450e7625e44ba854304ee00041aa8ac9015a2c8c29c808b04761ed491b8b15029e47d488587f11116201c25c87310e5a14842048407095e043423f839f00da0a5c3e383890df21c0c06c8f51146601ac04680de81172c8c29c833f02321db42a18b43240a18e47a3891712362474597907311c2417c707878b024a02c4257847f0116100c068845b08d646ec49140f7817603140708b448013002405dc0c501762d445aa80f715f2494c297809481ef001c0a28b5500020d240158bff16522d345eb815d11510386003800106920a8c07b40bb81760382068cc310cda057c2658ca6817714cc257847f000202ec95887fd01ee22a484480c9000e3a9c3b69253157a3ff41a38af50f461bfc11d87b5246e043410880ad15d60e7c7c480d081ef001c07a800106922ffc6b8909f02da03da05dc0ff000e050c07a8349017635c484f892901ef03dc05488bc828723bc49240ff824e3a8a070c533018a001c0008b5324a62bdc1a4802b0fe903465768ec5158503160628b47018a03a454040c5815a065429980e900ea02b400380011d4901d6541814314dd001e095800680c705cc5a94007800e2b940038adf000e0314000835500c603fc03a8ae104761ed45ff835309e60c7c86f872d05da14cc2a688a921121db43d180c914da2aec73b86ff0422045410e8f311e3a0c0c7938ff104a501d629984f30a9a22a4844876d00e9024e06d80d90f9101d653690991575018e573800781262d1c0688093018a018c000823b095e03ec5a4800714f611fc54b84ed00e9001e00087b504761bf42ff814902ee001a03acac912ee25ec07388e700ea20fc58a905f02960592031c09314f6031404980d1169202b425780630eda00045648b4316463ff40be8639122e2a5c839814901c21e2a0b2cac919922cba068c009012703440498a8081a30594049816f09e603420b7c127148d05960498a8281a3059495440a781c20a5a049c0c5095e11fc29784e702f2034407d80c5095e11fc84681a115a2024c3ab8192812712bc23f908d05da00ac595908d132626544c889970a5e00041aa92b10e3e14ec73b88a91156243c28e8115022e032443d85e30dfe332405a8b3702de2d3c11d814b163a024c14b80a7153d05be297846d0c721e3c20d831507161f32068c0d1028b049c53140d1818a12bc23f908d024e2992049c0e7012503160628b45024e03140b78a61097629fa062c0c515be031400080d1028a316c62c817b135646420a2c0c5168e0344062800116921db41a2819a81a30024062c145018a03440748a81000214cc0568bd50df2362a068c4f1024e03420a2c0e914d903fe0938a4e818b03145a280c5019729ec00980ad16450316062812715c605bc23f8b53211a29fa062c53d024e234c1aa814501d2062c6138c25184226c44d6872921be1db42998ced019612446c48e010e0227e445488ab058603fc0629089112e41cc0cf8495238e1e2c18a85b50b16184c45d418b83162a020a2c12711a649f40a28ba116ba0c645d14145824e234c068c0d101d20512068c0d116d505be0b78c62834b18e431692d48347150c642885083131004014830d04c20c3a0b2c16514d60d0c0c441a195ce2a0c1a08ad0833f13cc67688a92112471c39488ad116e22ac83985e30a661db42a0849113f21c044488e011cbe0bcc3c5874901fe105c26283c30e7d06765248a9f1536299c7688a8a833726ac8de41998df209c20bbc7390a122eb20adc17702b60ce466d417b82f60d0c1a28c0e82f73cb462d4165868a0622030c7290e0239ec8c8400182ca01846db87b10ef208ec000865702f61e6a030c2df05b604ac15780ad00c229ec5418a6714fe29f453a872925c901860958001015a0184164819901d2065a0cccafb0e0e2bda0cbcb5305e22c9a0caccb314f5063e8a38a8282cb0b7c16d8165031e2a720b2c18f00020b6c16e82c9025605945ab8be117c62fb45f584f318ce) (ReplayFast.packedGroup 6 0x4bc04941118222024a00dc01b0125035e06b8092839328fc04941c791b6024a06ac0d50125064e0c98092831f063c04941c59416024a0e1cf0d0125060e0c180928383079c04941bf8f3e024a0dec7cf012506ee7e68092828f051c04941b98c9a024a0dbc1fb012505460a88092815302a404941b583e2024a0d9c1eb0125029605280928293052404941b18c92024a0d7c239012506a6329809282a7054c04941a183ba024a0c2c06f1db1009e38b8e20801b06845a1800d004d016e09e813705ca09b2006c12903522d3c583897d1302297c257847f1af22d3453e804b001a2b82025c0e50eda13b415990e9173e0efc02d87f10309003652f897f160e14142a2873b04aa0b3c13680ab035e00341228a9918060af4035804a835f09540d6cf57012506a657a81a9035704a452f41a9960e2d3c0d48b4d095e11fc53e80578626416415e8056835329f46ed8d5915c1009e0d081a9160e2d3c5a58b43025229f452f80131cfa3b4459286f9004e2bd20d4c1a116862d345838b4f169604a452f8a7d034b302c065847e834304ac5a1419f9a561c640af8794830b0614083419b865a4a9a0cbc71911b502f612a826e8003000405e40c38002030a003c001000d022e000808a80d700040354075800201d20c4c001031104be000812e8073000401c401b8002006a06ac00101a9064e00085c8831f000450e40cf8002033a0c5c0012181060e0008eba82fb0004322417b8002136a0bcc001136503be00080ee82ef00043c941738002179a0b7c001208d05b60008b8482d300047d1416580021d620b0c00123c9057e000915082bb00048b5415b8002428a0a6c0010801052e0008628828f00047ca4145800215f2014c0010051050e2e382a8828314343b24131928e0892092c657012503f62788333137103de9478092815f07f404940858ef61842013c1db0125009627983f913420efa011c02d1f49007e000879b1a5614142df401789e6039419582b30cb6041a000c0c500020e0466f8971025900060b6800100460212000c001015e02141c280c512f602b400b8a05140627ec4fb870101f227d400f8e75127e1eec33680f6803f00040628017140a02bc50189fb0e0202b44fb857b0ada1c942bb86610f82430c5004017927e25ec0008131028604c4056897b002e13c467688a921120514511401782da25ec09884f1024a02141c281410dee39d422d854b115242240a2897b0002005c0138025003e278407e80f9143505161989190828305b4098897b018a0004057866d0f760c2c07b8701137503de056897b015e00042bd856d0e4a02141c08f7301ee3dec384847917c903de1c080af000215ec2b687251ee625ec09284191f060da407b8f25040205044cb4143802e009c012801f01d2270a098c0af13110496000852f0a6628ba07bc0af000203142bd856d0e4a049407b8f3a824b02bc3dd4001810a00040b6802388f61202000c0010d1e02bc01189c1136e26ec4da89c71a9626f2011c99700021a3c01189fb13e230dc4ff4023804625ec3478605129d008e22d8480800326640008022821b0cc48de40ad815a024a057c0af02da02146c0897a815f02bc062899712ae24bc27983330e3e14ec48e87a30cda1bdc4ed845b01621e042a840ff8caa024a057c0af125103de36786b70ded034e172871904e102be28680850a8e322c1c08017070a0e0c0128573003e0b940b680c10902266451c86bf08b202bc35d80d3262a022481e40c58002024a05ece35236d02ae38d89dd04e9024e0558ab8808f04c409a8284805b011c06c802d1076124407380930fa21f9441b80bd0412031414640bd9036011c41d80bd01fe225c14683af01ed03fe41b881b0e5e1cd4128828501ef06140b040c5850a1cbc12840ab81ee11fc06284af015629a207bc10d01ee03142978a6901d2494c1668ab501fe2a9438d8255024a09b207fc0f321e60b34657850d01fe360a092c2cd04aa03cc39d8d83055220940b48438821b0314273852f15464b2c5344109857a139c297854d116a217c454883b065a039c5c48363030a1fea07bc0c521b612841aa92ec81c3139c29781a4818b2ac479a80c5156a04345588ab914d2049407280e115422acc22d88a30eda2754338822b01c6237c55686ab08e619ca070ca6915622ae40928ab31d822ac455c8a69024a2acc49c893701ca141419988a30eda36c41df8aa515461cec07b82d701ea095424681671542078c071891d155a09b482f814d024600a405884110212038422940f795622ae4534812501ee2aca061c45508ae103c26e83bb2146030a09fcfb508e202c433683a70dfd049628281290f6622c487281251e822a140468a4b20ba0af41678ed4824b292c55180e511461db42a082b3210605fc16890e90e660efc48e81350a321fc473f847f09da041c3ea914d06fa016a062cab9021a0b0455888a3018a3afc6d6410d9ef22ac207fc275105a2ce207bca85057a03da02dc76d09da12441598b9f006e350485f8e0700a616ec06c80db022e39cc5d7403d862600f202bc76d066614dc248811912ca36c418981a318de212402b805a81ef1d1c55040e1877618a206fc2bd06c5030e17180c281a320cc7cf84c2818b031423f40cb9c4a39f2062c129025629a45258aa71c421be473e8ab881770eac23184ef01ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc23d812900e601048de891f10be252429592ff006a1df422a86b3015e04dc02ac12f00a901fe2a4803f00ba004c3b587b30f5e00640568a7700f604a4039c54900260104681807280f71ca42a4803f00261ecc3d780ad021a19e448c88b7025200bc160874d1c4a079a039c7290a92076c60a8ce10e9a3894606405d82521dac3d980ad0a92017423d803280bb1ecc2a480ad0ed600cc00c80350efa1dfc29592ff00e6115435980af026e0172039d2ff003a01760b780498306054c0574035803200d4020c31f213e28c201ac129044e1dac3d980ad0a9200d48de891f10be0d8c160802e806b1b5c3b581290d821ecc0568549006614ac5f9809908a900ce0178b3314fe020c5664019825200fc3d787b3015a2ea400c8af7006602b43d987af007e04a45d48019029e241c01a83131906063c42586f9055e3b6a01ac7af0f662d42019c0ad0f661ebc01f8129175229fc00cc54900261ca400c804116be14e41898e29009241a200cc54900260b0400c8ec9150100661608549002630d401a8dad0065003e0078019095a21cc03d889b13e64aea021c0c9179a1bfc33680b110ee115201ac729006a464201fc129015a00fc23f87af0f6601746268c4f16c60b046d6833100850176056803f08fe1ebc3d9854900ba030403f80cb00e60102065c33318162cfc1898ba681830ccc5948c0b1b5a0ad45cc407f866609545948dad055e06b40e8405d815a1ecc593403f8f6602b402e812900fe2f0462680e50f5e369c3b68043007e038c6ce407f815a29d409487b3015a1524065802e80bb02b473f40438a92076c67b8cf9034a302201fc00b015a140c872824b0182104401f82fd1cb23b1c88886c10d661a0c05781370b4e010c1d18713028900fe87280c10a4e0ed412580ad0da61b1435c80af22223a1c79b8137007e017403f40c1876a11ec22984510d72043a059c08b0906469c53f408b82522c646c0808b14e5027e15e8ed481171db452a8b1101ca038c560408381ca038a00dc0c51611002e005847b015a006c22781b306d21b7c2aa847b0a8a002c04f80ad0036149c226862f0182017422781b306d21b741e38d81206a1704379808b0e82165c12a827280ff11ec2818e3122be05cc3768e20803706cc00d854508f6002c04f80ad1b0204a41aa813b06d23cdc1e3807f17e618ac73681590f1a05bc2968309010647444a88559038a4b440ec85710221020e6c086b9039a334c02ac12903bd006e23d800b013e02b46c0812906aa131c26885290ab211440df8ec700fe1b0435c83c7039a334c0f0400b83660da400584cb08f615641dd83bd06aa04ec00d86b908aa10443178055015217d4466818901ea0d4202ac00b00360ed423d84cb0ab21ae40948d810776134426f83550a8a04ec0e98169015223340da8274803711ec1de84d109be1b74225862b0a8a14b497a813b01520c2400d400b801611ec7e2845308ae19b434180830ab21b0435986b9019a11ec8d38b2b0252152402a8a8306aa02ca066c47b082218bc8d380cd0a56149c1aa813b015207a40f5814903960d445ce89e504b60974133816d242e022a0f5c331025207ac0f781ed10ae422466887a30eda318a0f6c35503d907be1aa8ddd10ae07b688e81e083d704a42a282af09aa09540358a2d0e7a15e2066c129019a07a671087230e26022a066c5490199020e2aa8082819b03340ed41e596562a0c059c0b316a5020e28384fb0a0611ec8d384570cda3f1400583550a92079404181e903d60cc46688919116e00bc23f82c119c2079c0598b2883d7141c27d854900aa2cac160801303cd07a65c0847f164e2c641c492191ed107962a4850703b613ec066cacd06aa0b0406680b319f22cac605847e819b305c60a80cd1819076e5c88b5a810711ec7e291a70a0e1524017847b00163f1422b91a70cda06cc1aa835109f6140c2a4808303b6079453f81e788fe2a0c0668a8083cb11fc0f280131656033459441e588fe07945938b1914260e247ec41db858207941ae81db1eb9079679981db98ee11fa005c47b0f5e15640ed84cb0d06056400541b581ea0baa0b4c169036a2fea0f0ca8d03bf29245338a9b153e032c2128e7c83bb0eec2f485ca82d316840b441db88ae132c2ac41d9899a0ab20ebc77b0735072e12a81ca83ab095450341418e7605020e9c597135d073e1748140836f11fc57e838915fd06867958f1b042e3c3a0cdc7a91e81063e192906482c315bc206816082d3166c36e40d5a0d62222048c73b059e05a412a83070122063c06a419793ba1c6c137416984aa0a9c84f81a102d1051e48c883d033504f638c8faa824f363c25787be81a7049c06980fd8a920032069c0fd0f7e051c09e80d2828f065c07e87bf0a1a034c38c82e5012609d40a981cf028e1d940db86f5155e001a0a3c7370e72057c0a38798839f1c6417282750a1a03cc59c8007036f12a43cc419781fa1efc0b1c2e50e323eac0db827481fb04a40b18b43015a065c0e790bb19f6074c44780e915c2318415a84f10df203f49278c4b11fe14c47c841d3839e370467d8c5d1b1e223c6da8bfd15c1073e05681cf1b82359c6d2853124a631720e7c0e914f9065e6bb81d71b09058e893914105ca058a049c1970125072e1d880928117022c049406b80d6024a03ac075012506260c48092825f) (ReplayFast.packedGroup 6 0xe601c803b095e11fc7c688ab0bc60b6400e809d008206ec04081510df235bc57580a700b302b45764041807200ec0798d8305b21cec07a835511de022c155403b8a1a1cec0798d8311de09540ea8065034e00ec02c80408073007454a809d01e614cc3b6878314fe261492982cd15ee0754879802b04aa169437c8b270f1618e456681c9169600fc599803908fe1c9407c849d0dda0a2458c403981e600e471c408d811a2654496809906f6028c4c384af08fe14bc2738f8d2596494c4558945129a178c6ad90f2814724b4074808c813302644ca409f8a9227a204cc927127a027c4b4892d011a13cc29e849306fa0d1c45783d70e3e14ec4c3891d0f4619b4051809911523e34676847f22362632051c981011a0dec1bf80b12222214c4ae896308d214c45eb88ab10f6107204fc92d014a023449684f30a7a124c1be837f0176257404f88850132110204fc08d11522f5c7c6896320a211fa04cc0e50192225c3ce86fe811b24b44bc809f130e141404c895512420dec057898d0f56446c0948927014625a44a892e312ba05c46ac817b1af2325c1a68933011a0612051c97901322554094892701462604059894d011e201c48f866f132902ce4bc809f130e02bc6bc898c815f02644aa89950eda0ccc0578969007e24f2057c0a3130225e404c8955013e261c4ca8129124e02cc4a680ad12c602bc235895d0a0a12bc23f8033128a1cec1678255127a065c3a389a9057a180c49940b3813225e44aa8129124e2654199876d013e261c249837f034614dc04a40af814626544c0837b06fe258c29c8639083621e44ea893c814b02e449e40a392f202644aa80191329027e4bc80a312f202644aa8995003226042a0809f128a1cac249837d01ce13e426289190f4e24f204fc99512f2027c051c129124d027e04c8955125a1ca473e91010df239ac49984a712990266095897881170164043c0a50051019e26584cf00cd020e16c802680ff0cb41b1885710ba4224856928d210501ee2798e6f0ba1009e28687a9019e17942b48575004d01ce15e8e8a8073092c24c84fd1d9a117439e803902e60bf2037c53115e100d6076803480bb13bc51e40578ad2058202ad1d3024d007e3d5801e809b14dc0c0404b8362035a024c2e10201010e38c87a90f3625ac09c819e80830b340c9403389da00cc159817f06fa04d4025403f817219e406840378172101437f40318d060772013c17d02be1e5a00cc0310016006487280ad0a92009c01b8b2915022c6c00980e509ee2d446c08bdd166a2b941d58035806a146428b82d0806f006401890e5015a152401b8a73161e004c59e8b18806f006401b8d8f08fd00de01b8019001600c401390e5015a00fc020838918ee39f476886f921762bb2020c019001600c401380370922439405684a102e200fc02085491eba010c1608fd902e9010e57182cb1ea20d740d78f328083039427b801905663e1c01a88b7218a0eac08383c507960f246008b311edd00fe00c90e5015a12840b88037001600c401383550a9229d453f838905823d441658175065a0d447b44037967a00c201ac5410e6613147c34027a1ca04a42a080ad0a92298c0178a55148e3604282819b004e2964527847f07561ccc076804d1f0d00c60058129015a15240188a63005e249401f40318032002c018812921ca02340568a8114ea29cc533806f22c2363c1cf8fc908fd00c60188035003204a4872808d001602b42a48037153a2a444988013153600fe282815c806f0394199800b0032439405682bd220200dc37f808f22b2145428e851f007e0d8c472885910b610dc43d90c51d162c6c5878aeb073233ea01fc01921ca002c1999101006e023c37f82bd01ca1514113803f09ee01bc7458de11daa1fc43fb8ddd21d2183c33684371dbe44c42a985cd030e1b6c767812513a62b9201fcb19163635a45754037857a039440090c51d162c6407f8b1a8063006409490e5001602b423d8d8123a200dc046847f007e2a6c5a88c7702e200c476e403fa2022fdc5484037803211ec8e8812921ca023400580ad150229d4539847f14ce05c45bd4035806a2ccc53b9101152500d600c800b0a0a00d459a8a7715b635a46ed8aee806b42ac59a4033a17e146401b400b801636043b68129015a00cc5618a7514ae020c58f40338032002c6c080c721ca1d0c04585050eda04a405686910a8a00740198b7314ee29644b38969095e11fc90c80570712012c7768f691d622bbc56d829f01463c6410a8f2080672934535893d127612bc23f804b15763d041678a87011a290c04f401d86662de2005c76d0032439409480ad0a9200bc0058729034a0b045358a7514e60cc45b98e2714ee21fc23f400b803204a40568549005e1db487283550d222b340458b2714fe2614198803308f6002c8e8855908fe132c02b91cd15ee010c3e980a9111614ac3be83a1052e05bc22892ff0df201240d481530d7a16a200cc7b30032002c2a4803f006a004c00e876d015a04a40194035803a1db400c800b0f6600fc01a8c5301662dd46094035803a1db400c800b14ee01ec535401d8f661ebc043803e80330d5400c87d30f661ebc00c803f015a1dac295877d006a017403f847b25fe04a40208073237a247c42f8949013200740c18055015d026605687b30f5e00fc00c876b00ba)) (q (ReplayFast.packedGroup 6 0xc4012802718862b8404b8a3703963242013c0a1013a12bc4578c41183a3e3445a885f146e072c5f3401f813a12bc050801f02522c54041808b004e02960078d51186e3642013c47f013a016c157802701a602840948b15186e3c0c3388cd88107007c0948b15185602946208f8d010622a46219089240a301a052c4af0139020e050832702522c5404e805b09ce14bc69280bf188e020c60e401f818a028400f8c2b015e029462140af8eea2d8404e80a1077e30742578c41180e481450b891d062642b46238f8d1ab22c5200fcaeb014236c4199809d029e215c1b182af014e2c5458d87190272007a053c0c521b5029600c812c814700640d5409d814602740948a54814729cc0518b191da22baa051c0a30a9229cc58c8013015a2c3a051c0c5014200dc09640a1818a2bf203ec71905c6007a01bcb15006e028c2738f8d1152032484480a501423074199807c8143028401d8b18814711fc0568bd0806f00dc025c4c908fd00de051808501422c5429784e70096029c1728719027a1c2c13a81b90952168401b40a7988a4b2c694404b818a00ec44787bf19f500c60518b15095e029c01d80af0062003c5dd40318062311c04b81cb192628dc6784031859e09543b685d1116a217c0598c41141e33bc0288a3716223234025803102b606f2059c2cf04aa066406285d1116a217c4559073115242243b6853309e623d406a878b01b2036c1bd858b039604c486f84bd11fa1cc4396861301662f9c51b8c068167174445a885f1152192c2f98117016631a44e480b5114102ce15e8a370ff627646bf40af9b36364c5de81cb192a0af4062853309ce153445a885f039632540988f4d19e5029e58a80a3163a12bc23f8f8d115203248448ad7014b37f47c58c46814702846b48b1881431d0c04eca73163203a458a409b85c606b204ccdfd0566039c0a3409581da13cc159864e81170ccc04b836280fb2c7458d8b1525522b5a01bc1650316073a01ac12b025201f4094800b015a1524872803500322c745958a8300c6360459b8ad1065e00da03ec7b300f9021e062803481032a0c0078a8080c344e423f401181e20044089405385b2050201cc2e3038500d601a847f095e2c2404e8038806b00d458284e70a5e2c340298ad5259629c2029c035025a00d4582852f00a6026c57440538076027a01ac06100a600d4585405380c202046c08b070a0a014c0438ad480a7025423f80610102360458380ad15fe18e429c8b0d0eda29c409480530df21e2c0458906812b12bc03040819602025458680810252026201ac1290069021e094800b14e22c343b690bf068a381c28c80b1010e04fc7e28afd075213dc25b408794e22c3485f851d0a2a43a448388790fe204a400580e50eda2bfc31c878b0df242d4211847f09da0e1c25181b70772040a040cb0b0eda29c40288abe80c304a401c405380c22ba40298b0b0a6e2c3401c82cf001629c49298b0500e21ecc58391f5100e247c62f406180720b3c8b84053807200d601a809480a30d1c01f403996120144029803880a32c34585800b161229c40298b07010e1ee42a480511f5a2bf42e98e6309f201844e8847e80732c2404e8035007101c628290d280a7002c5388b0d0e8601f45828e6307ad00d6586809916121ca400584ed0a821244538812d01020394735807d15fe2ba4583803515aa440c18f8abf19822e1c28f8919123a038c262905f16020ea47408122806b1ca473584ed057635042428b9f21d200d406d805311ee1fc42ea8f9306b21bac03889fd11c5027e584809d8252021a04dcb0d160a494c538409981322ba404d8a71161a376c6ac8ad481370264574809b160e2c14297800b09da2c342a68c1f1151026e582852f01322ba400584ed12a62c3405f817715a902666bc812c8117275455f4087960a03a4538408194e22fdc584404f809e09a464d407d815a1524005805100320792032c00b057a0acc5444041801603940738a6c8053221c220400b8052298c5268a650eda0314529800f14ba002c52f8e0b0ce2078c48b891b20e623840568a570a72283431c85cd0d561e2c70e845b08d61be452c8a551c421a2c72c80a11f6100be062812c805329940628a530052293c52383511bb62944887812d0492121415a8d7914c100a601480ff00521cec0628a5314ca29341988a5f1c1619c45238bcd1b86237c02082af14ba14143d591a514521d9a014c0c514a629945268a610052297c6cc9089008202b4017402994ca298439480c514a629341988925003229742788f5b07fe25245248125035e02a4165814901ea03dc04d81c100521be4900807c808322a40078a630d220d547c6803980aa11fa007c09f007214cc02092530616003c57b806515a50106536832d25522a54273809514fd003e056835506660c2c3258115022e003c57184af08fe3e3478188a90be62b6457184af08fe3e3445688751156178c27390df0e621cb425f872705ca143404e85330082020456b80f913ce0172040c0b10cda25043b6808d22e6444437c8adb0f16129433a80b70c763d52007c30b015a38d41aa82870a664234965839508fe139422d84af21ce1c4c4c2800f00df02a404340418f0615243de804115c22d2c032d08d0129010604e85330eda18e4037846d0f1622a41ca86f921122b8c8c782e51af9) (ReplayFast.packedGroup 6 0x21c00e880506c2147c42b885920e61e3c31c80ad15b243a4595401d8042007400f40218006021c1958fa6803f13b407280250a6e150c0018087011a0d7c4848f6b10ae216c08b8697019243145e686ff020a041c573899100590076043800305662842002c003010e00941768e19011e00f482c8d310ffe201c1598adf20e6247c573803501fa00dc02f4003810e0094001808b000a0074176876f0626013c00f808f20b204643ff82af10923b6c17f401f800600d407e8087004a00741898a191505007600280870006022c01a80fd004a007c5418a6f0eda00745358c190ce2239425382bd14cd007e043804b00a2000c0458005006a03f4282873b010e007c4c98afb01ea0b3c59c81bb04aa129c5689053012e065c54f809100620af42e185bd0341007e02880030116039401a80fd010e001428282cf167206ec09c80710aae00fc42b87f111be02b402d80210032180c2f58031003e2a2a018c0f504aa02440a5402180a2000c282800516721734043808b006a03f40398031094e2a1c01089a704561aa2018c0311515016e16781530bf217dc05e807f151500fe07a80c91bba1edc4ea86ff0cda02c44668ac4800b01440018005009e009402d876d011612bc23f84ed0a6e1be401a80fd00d62af4537803f13aa2bbc44589070f1612943198639070e4574576406b80a2000c002804f004a12bc23f85370df2021c04580351ac601ac60c400580a2000c38d82cf01ea14142a2873b04aa02a43fe800480b702b402d406b9c8e023a02dc05100062a0c4c9808b0e360b3c07a8087006a03f428285450e760094595839d15f60954054800581220c440a5852900d6050a001c051005e021c01284af007611fc002800f00b6000c1898afa80b7021c0128051095e11fc7c688ab20e6003c01d86f91ade2bea002c02500a212bc23f802f0076021c53d8af30626000c37c8d6f120e053c5a4400381e6360c04e82d90a1a1cec02989e302aa4bec0e3800302660012028c01b00a2002c09480590036021c074808080a3021c00d80fb005e152401a80ad00c6003479c8a6b010e0694012404d88fe009e07d8277095e006c88980a2804b01d423f8025168e00d407e808315ca01345aa805b159e39c40134025809a2d540418ae500b6014400d802502120b8c54e407580a201d2041c05100360b3c012407f80e60062028c025055e2d5402d8051168e00d45a686cd159d014602680fb014d0136012805b001604a4028801b009a0b345724051801604a45a3802505b20ba4572807f15390096012801b16aa016c56780510a9200d4094800d1e72002a028ca81004a064400d4025959e2d540128af901062d34902891d215a417c257847f1f1a2d1c094800b23ea2a02012c083169a2d5402d8025153a2b3c33880a1057a1d72012c02515ca020c5a68b55095e11fc0288a21168d01465aa81290016287c02d82b310ae10fc567402581062d345aa898b00b61cec01d82550016059c5408acf1ce222bc4ea8671168e222c46f80250a0a2cd424680510b9a17b4356814b2096116c48580c280a32b3c5aa8a81004a2cd4282805b003a00ec00584af16721be40598051121602d451286a6816b11fc59489a9052e0062059c47f09da03945aa898b0ed614ac0a687a30776247482f91590246145405884a51f5e3f1472840a196aa016c00580a1025211fc5a38f031501020e5aa8035168e020c57280af0016028423f8a81186e00ec57c40af806a029203fc05b05622d54050847f09ce01fc1148ace81431c74005408396aa00d45a384af08fe14bc27392cb150101d6257801a80c303a400d4059815a0652026ca8100ee2d1a025c3330759011623f8129001600d400d8a7d01060b04541804d0c7202b453a40138026016200dcb5314fe011457b804b0252002c00d803501fa02845668ef10e8e2b8c15e81cb1535011600d804b0252002c01a80fd011e201c48f804480972d4c0258af7014a002c53f8b450036003c61b806116a1012e052800b168a006c71a804b01e60b340ea825516a607240a9800f16a2365403a404b815e29fc5a2801b15c62d4c00792cb16a2139c02540af968a14c40568b26814b03ec017409f818a027a027c0c5009d015606280548147031408840a1818a282204ec0c5050d025e062824481070314538405b818a2c2a028c0c50fa500c60a482cb04e900a606280f500de04b4166850e804b014428f80b900a20f64619851b100612fc014401980322c7200fc22d01bd006601280a100b6006458a84f3013a00c4257801f12b62bac23f8959011a1dd41938f8d0a5e22a445580bf108e42248398ad71b5e1e840bb87310e5a2c6c1898d6f01d616243098ac1117e433410288390236093c17d405b962e028400f822b158100de34b812108fd0096050802514e6016c0948037162a2bac30280ad0029016e00f802501422e3c52f4025813a028400c8b15095e00c45398025174a30dc5db402594e6028400c809d006212bc58a850d00b60574052401f9582007c04e80a1004a020c05180370062297a041c0250106022e094800a8107009400f80a1006e2c54338809d095e2edc7818b60804f380c82b83f8804b007c04e80a1004a2c5400c8d79162e009c58d876d077e2b5a013cb1b0ce20284198876d11ca0af40e58a8e804b0274050801f0a92))) (q (q (ReplayFast.packedGroup 5 0xacc8a383bf1232089c1168055218a20f4533847f171201f40a484ed02ae006c7e79283020d001600180050013356400d4005950604a40058549006a00345e480868007000c012800f14da001400d830b00390016001800f0012005c0118003001e2b7c0438a6d1f4e009400485d1115641cc29980150006003c536853b00562b6431c878b0df2001200bc003001e29b400480fb0082021c0128549006a003457380210eda12bc002847f0df214dc00b80c91bba1edc091866d15b602c47d9831b003201b456c4017804a14dc0078003120e1e2c31c80ad15b10056001800f14da0024043802515a6023c06488571152174456f8035001a2d0455d400f8012021c012800f0eda0cb46fe873301320efc48c896d049222dc00a8a7b006a009c0068045045a026c53340158012021c00780251bfa246445b8099049200cc026400f810e00241598025150621840108991000603ec020808d000a1be4007847f0a6e005c3f98b49006a02b40068b2b0c7200543c5851f20a623b200ac4ed0566241c487891101921fe4440885f1f4a45d4083841f225e0e92007c4af015a006c5fb8b2a800b002407d80051c4200ba004c003010e00940058009002a003c5738a8301da01dc195801b095e00ac23f8b2b09ce3e3493489151152147c08a811701923e9400f86f9038e2a7c4f78ad0803f12bc23f8991011a038406a88f501f22d3c1c3838b0032037451a87e9166e02dc3e140158006002c0948adf004a021c5a48dfd122e178c00f801b12ee29ec0048e35015a2c8c03784af08fe0b9409492090a1e2a5c00c82b1052e3bfc2424009801604a400180090016000c0438025001e2b9c5418afb00ee0a7400d871d08fd0046008850f091e00547328e8f06ba3a0a00fc12900b1001607d847f0006021c0128005062600c400f8ae7005a0abc0e18064805b021c00187471575007e23f8087004a00cc00f80ad1655007e043847f004a00140108313006200cc072801f007a023400b8b4901520acc29b84150c7200dc016403d856623b41168039153d00de595850508fe13b422d846108d62cdc00c8d0f00d2414c69e402d822e14744c882b309da03942a1808d13363354083842110f2220c064885f1f4a00b41b14031810e009404680310066005c5a48035169d00c60018023815e2b8200bc2b3065613b42a192691f1a025438f807b002e045c454883f0192011c011401f810e0acc27680fb0006009400d87010e563eec7be80a2803b02b40ba400588fe03ec0018087000a007400f82b315c200d4017401f8042000c043909306be003442b803515be43a45a4401d8042039401285370006) (ReplayFast.packedGroup 4 0x1e003801b000a003c53780e915e5003e0278009000e006c00291bf123a42b4007847f1f1a0162007c009009e001c00d91bf123e217c3948087001e002c0ce8e6b146e29aa007d1390005001e0048005000e12bc23f800f002229bc5fe8af28023376c2ae8a7a801f00240028a6d15a630dc56f4007801e1cec00280870006027416780430272004c079850d00a602ac00389f304ea02b401481bb0f32022419d801080270014017400f8e32000a004ca83000a2d24030800515f60294005800915ce021c5a48003223611fc7c688a9115a032443a90710982000c88d847f0a1a2d244c98719167200a405685cd003201745954009810e2d244c98003216601dc064801b11523e3423f85cf00a9001604380030a9200d4094800d0016001412c800913262bec04780c910ae003c573912f153e01f40568062801f04a400580870a9200d400680031ab2006c829811e801300142a4800f00120054009801a802b356400140098252002c072800322ee0022007c1290016001407280870a9200d40068003001e006c00a8ddb128601f40328a89045a393a00ac0870a9200d4006812900160014007801b00062b4c4a58ef1045a01f4545400f81ca3ce48bb87d915a50016094800b0a9200d4006808700062a0c027892b14de1dd40028a6d0082)) (q (ReplayFast.packedGroup 3 0x3bc536900d0091001e3a1809f000644e423f8f8d115a22dc07484f114ce0afc00386f9249e2a0a003c0e914ce000c89c847f0a5e001404290bb1f5643cc25482c514da09d429a8e15021629f43658e7902f900060748743005e027c0028003003244e4000847f14ce3e3415f85d9115a22dc72a874b112a29b2000c003000a1dec042809d22720b8423f8f8d115222ac442887b000e29d400080f100f234bc089852d0d4e075c02b840314ee05e46d0816b0162019a003c46901f20e2437d40058006001400d87190072001a002c00f031a00240438327237e2474856800f000a000c7c6847f227200ba007c00500b1) (q (ReplayFast.packedGroup 2 0x6c00180051af22d2453d8ac90002006c002802f13aa215c003803b15bd001e564802f0002006c00189ef01262a5a000c0ad00021d0c2a48035001a04a4005808700c6001c79c8c1917ee2b0a003c9131791000602c802f000203a42788743013e000c002877b010a44e423f8f8d115a22dc003811d07ba) (ReplayFast.packedGroup 1 0x10e001c2a4802f0002006c00181630009001e000801b000600146b4800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31350 : (runProg 6 (evenMask 217) (s31350,get4 s31350 0) p31350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h70 h72 h78 h79 h80 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1150,Z4576,Z1150,Z1150⟩,⟨Z1889,(R (R Z5223 u79 79) u87 87),Z1889,Z1889⟩,⟨Z2673,(R Z6168 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z182,Z3677,Z182,Z182⟩,⟨Z1374,(R (R (R Z4782 u8 8) u72 72) u79 79),Z1374,Z1374⟩,⟨Z2089,(R Z5372 u127 127),Z2089,Z2089⟩,⟨Z2816,Z6542,Z2816,Z2816⟩⟩,⟨⟨Z579,Z3864,Z579,Z579⟩,⟨Z1490,(R (R Z4861 u8 8) u72 72),Z1490,Z1490⟩,⟨(R u107 Z2272 107),(R (R Z5571 u87 87) u127 127),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2958,Z7429,Z2958,Z2958⟩⟩,⟨⟨Z993,(R (R Z4035 u8 8) u72 72),Z993,Z993⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4960 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),(R Z5778 u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3153 u127 127),(R Z7848 u64 64),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1166,Z4640,Z1166,Z1166⟩,⟨(R Z1967 u6 6),(R Z5252 u79 79),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2712 113),Z6320,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3737,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1404,(R (R (R (R Z4799 u8 8) u22 22) u72 72) u87 87),Z1404,Z1404⟩,⟨Z2155,(R (R Z5423 u22 22) u87 87),Z2155,Z2155⟩,⟨Z2853,Z6604,Z2853,Z2853⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z3895 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1573,(R (R Z4877 u8 8) u72 72),Z1573,Z1573⟩,⟨(R u45 Z2312 45),Z5665,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2991 90),(R Z7617 u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z1009,Z4112,Z1009,Z1009⟩,⟨Z1779,Z5000,Z1779,Z1779⟩,⟨(R u113 Z2555 113),Z5830,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3579,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z4720 u127 127),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2022,(R Z5279 u79 79),Z2022,Z2022⟩,⟨(R Z2759 u22 22),Z6396,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3793,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1432,(R (R (R Z4817 u8 8) u72 72) u87 87),Z1432,Z1432⟩,⟨(R u43 Z2223 43),(R Z5500 u22 22),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2875,(R Z6712 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z4001 u8 8) u72 72),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1589,(R (R (R Z4893 u8 8) u72 72) u127 127),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5707 u127 127),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3047 u127 127),(R Z7729 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z1032,(R Z4244 u79 79),Z1032,Z1032⟩,⟨Z1837,Z5033,Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z5870 u127 127),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1299,(R (R Z4748 u8 8) u72 72),Z1299,Z1299⟩,⟨Z2052,(R (R Z5309 u79 79) u127 127),Z2052,Z2052⟩,⟨Z2781,(R Z6460 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3829,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1453 90),(R (R Z4845 u8 8) u72 72),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2240 107),(R Z5540 u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2891,(R Z6883 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z959,(R (R Z4018 u8 8) u72 72),Z959,Z959⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z4928 u79 79),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),Z5744,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3100,(R (R Z7790 u64 64) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R Z1089 u87 87),(R Z4404 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1866,(R Z5196 u79 79),Z1866,Z1866⟩,⟨Z2653,(R Z6026 u64 64),Z2653,Z2653⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3488,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1154,(R Z4588 u127 127),Z1154,Z1154⟩,⟨(R u45 Z1899 45),(R (R Z5227 u79 79) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2677,(R (R Z6198 u74 74) u94 94),Z2677,Z2677⟩⟩,⟨⟨(R Z190 u72 72),Z3688,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1383,(R (R Z4787 u8 8) u72 72),Z1383,Z1383⟩,⟨(R Z2098 u72 72),Z5380,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2836 u87 87),(R Z6568 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z599,Z3874,Z599,Z599⟩,⟨Z1510,(R (R Z4865 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u107 Z2276 107),(R Z5579 u87 87),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2972 u26 26),(R Z7485 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z997,(R (R Z4040 u8 8) u72 72),Z997,Z997⟩,⟨Z1742,(R Z4967 u87 87),Z1742,Z1742⟩,⟨(R u49 Z2527 49),Z5796,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3176⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1206,Z4680,Z1206,Z1206⟩,⟨(R u70 Z1976 70),(R Z5258 u79 79),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2719 113),Z6340,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3758,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1410,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1410,Z1410⟩,⟨Z2178,(R Z5458 u22 22),Z2178,Z2178⟩,⟨(R Z2862 u64 64),Z6620,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z3976 u8 8) u72 72),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1577,(R (R Z4881 u8 8) u72 72),Z1577,Z1577⟩,⟨(R u109 Z2323 109),Z5677,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3005 43),Z7644,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z1019,(R (R Z4195 u22 22) u79 79),Z1019,Z1019⟩,⟨Z1784,Z5006,Z1784,Z1784⟩,⟨Z2574,(R Z5837 u127 127),Z2574,Z2574⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1254,(R (R Z4735 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2032,(R (R Z5284 u79 79) u127 127),Z2032,Z2032⟩,⟨Z2764,(R Z6416 u94 94),Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3800,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u90 Z1440 90),(R (R (R Z4821 u8 8) u72 72) u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2227 107),(R Z5521 u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2879,Z6788,Z2879,Z2879⟩⟩,⟨⟨(R u90 Z920 90),(R (R Z4005 u8 8) u72 72),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1599,(R (R (R Z4897 u8 8) u72 72) u127 127),Z1599,Z1599⟩,⟨Z2435,Z5711,Z2435,Z2435⟩,⟨(R Z3073 u64 64),Z7744,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1036,Z4277,Z1036,Z1036⟩,⟨Z1844,Z5044,Z1844,Z1844⟩,⟨(R u113 Z2617 113),(R Z5964 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3321⟩⟩,⟨⟨⟨Z141,Z3637,Z141,Z141⟩,⟨(R u90 Z1342 90),(R (R (R (R Z4769 u8 8) u22 22) u72 72) u79 79),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2060,(R Z5331 u87 87),Z2060,Z2060⟩,⟨Z2785,Z6480,Z2785,Z2785⟩⟩,⟨⟨(R u43 Z525 43),Z3835,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1459,(R (R Z4849 u8 8) u72 72),Z1459,Z1459⟩,⟨(R u43 Z2244 43),(R Z5547 u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u49 Z2911 49),(R (R Z7144 u64 64) u94 94),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z971,(R (R Z4023 u8 8) u72 72),Z971,Z971⟩,⟨Z1658,(R Z4933 u79 79),Z1658,Z1658⟩,⟨(R u113 Z2507 113),(R Z5749 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3104,(R Z7802 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z1122,Z4473,Z1122,Z1122⟩,⟨Z1876,(R Z5200 u79 79),Z1876,Z1876⟩,⟨Z2661,Z6120,Z2661,Z2661⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1158,Z4600,Z1158,Z1158⟩,⟨(R u109 Z1931 109),(R (R Z5231 u79 79) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,(R Z6220 u74 74),Z2681,Z2681⟩⟩,⟨⟨Z194,Z3712,Z194,Z194⟩,⟨Z1388,(R (R Z4791 u8 8) u72 72),Z1388,Z1388⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5386,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R Z6584 u94 94),Z2840,Z2840⟩⟩,⟨⟨Z611,Z3879,Z611,Z611⟩,⟨(R (R Z1517 u77 77) u94 94),(R (R Z4869 u8 8) u72 72),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u45 Z2299 45),(R (R Z5585 u87 87) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2979 90),Z7507,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z1001,(R (R (R Z4045 u8 8) u72 72) u127 127),Z1001,Z1001⟩,⟨Z1756,(R Z4971 u87 87),Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z5805,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3189⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1223 u22 22),(R Z4690 u127 127),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u70 Z1988 70),(R Z5264 u79 79),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2731,Z6360,Z2731,Z2731⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨Z1418,(R (R (R Z4808 u8 8) u22 22) u72 72),Z1418,Z1418⟩,⟨(R (R Z2206 u74 74) u110 110),(R (R Z5463 u22 22) u127 127),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2867,(R Z6650 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z3986 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1581,(R (R Z4885 u8 8) u72 72),Z1581,Z1581⟩,⟨(R u45 Z2331 45),(R Z5692 u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3016 43),(R (R Z7659 u64 64) u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z1023,(R Z4207 u79 79),Z1023,Z1023⟩,⟨(R u43 Z1802 43),Z5013,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2578 49),Z5854,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3602,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1279 u26 26),(R (R Z4740 u8 8) u72 72),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2043,(R Z5292 u79 79),Z2043,Z2043⟩,⟨Z2772,Z6432,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z411 1),Z3814,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1444,(R (R (R (R Z4825 u8 8) u72 72) u87 87) u127 127),Z1444,Z1444⟩,⟨(R u107 Z2232 107),(R Z5528 u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2883,Z6824,Z2883,Z2883⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z4009 u8 8) u72 72),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R Z4901 u8 8) u72 72),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5723,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3078 u64 64),(R Z7753 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1040,(R Z4352 u22 22),Z1040,Z1040⟩,⟨Z1851,Z5049,Z1851,Z1851⟩,⟨Z2642,Z5984,Z2642,Z2642⟩,Z3325⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3652,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R (R Z4774 u8 8) u72 72) u79 79),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨Z2076,Z5352,Z2076,Z2076⟩,⟨Z2796,Z6496,Z2796,Z2796⟩⟩,⟨⟨(R u107 Z547 107),Z3847,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1468,(R (R Z4853 u8 8) u72 72),Z1468,Z1468⟩,⟨(R u43 Z2248 43),(R Z5557 u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2928 113),(R (R Z7258 u74 74) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4027 u8 8) u72 72),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u80 Z1668 80),Z4941,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2512 113),(R Z5760 u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 Z3117 45),(R Z7826 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1128,Z4516,Z1128,Z1128⟩,⟨Z1881,(R (R Z5210 u22 22) u79 79),Z1881,Z1881⟩,⟨Z2665,(R Z6136 u94 94),Z2665,Z2665⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1162,Z4616,Z1162,Z1162⟩,⟨Z1955,(R Z5247 u79 79),Z1955,Z1955⟩,⟨(R u49 Z2688 49),Z6300,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3719,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1394,(R (R Z4795 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5403,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2846,(R (R Z6597 u64 64) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u45 Z634 45),Z3883,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z4873 u8 8) u72 72),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2308 45),Z5661,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2985 90),(R Z7551 u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z1005,(R Z4056 u79 79),Z1005,Z1005⟩,⟨Z1772,Z4994,Z1772,Z1772⟩,⟨(R u113 Z2551 113),Z5812,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3561,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1240,Z4704,Z1240,Z1240⟩,⟨Z2017,(R Z5268 u79 79),Z2017,Z2017⟩,⟨Z2748,Z6376,Z2748,Z2748⟩⟩,⟨⟨Z320,Z3767,Z320,Z320⟩,⟨Z1422,(R (R (R (R Z4812 u8 8) u22 22) u72 72) u127 127),Z1422,Z1422⟩,⟨(R u43 Z2217 43),(R Z5495 u22 22),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2871,(R Z6688 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1585,(R (R Z4889 u8 8) u72 72),Z1585,Z1585⟩,⟨(R u45 Z2337 45),(R Z5701 u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3033 107),(R Z7686 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1027,(R Z4220 u79 79),Z1027,Z1027⟩,⟨(R u107 Z1819 107),Z5024,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2590 49),Z5864,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1284 90),(R (R Z4744 u8 8) u72 72),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2048,(R Z5305 u79 79),Z2048,Z2048⟩,⟨Z2776,(R Z6448 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z463,Z3821,Z463,Z463⟩,⟨Z1449,(R (R Z4841 u8 8) u72 72),Z1449,Z1449⟩,⟨(R u107 Z2236 107),(R Z5533 u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2887,Z6856,Z2887,Z2887⟩⟩,⟨⟨Z941,(R (R Z4013 u8 8) u72 72),Z941,Z941⟩,⟨Z1627,(R (R Z4922 u22 22) u79 79),Z1627,Z1627⟩,⟨(R Z2482 u110 110),Z5736,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3091,(R (R Z7775 u64 64) u94 94),Z3091,Z3091⟩⟩,⟨⟨(R Z1065 u22 22),(R Z4385 u87 87),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1859,Z5054,Z1859,Z1859⟩,⟨Z2648,Z6000,Z2648,Z2648⟩,Z3339⟩⟩,⟨⟨⟨Z175,Z3671,Z175,Z175⟩,⟨Z1361,(R (R (R Z4778 u8 8) u72 72) u79 79),Z1361,Z1361⟩,⟨Z2081,(R Z5362 u127 127),Z2081,Z2081⟩,⟨Z2807,(R Z6532 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R Z559 u79 79),Z3859,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1477,(R (R Z4857 u8 8) u72 72),Z1477,Z1477⟩,⟨(R u43 Z2252 43),(R Z5564 u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2946,(R (R Z7289 u64 64) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z989,(R (R Z4031 u8 8) u72 72),Z989,Z989⟩,⟨Z1678,Z4946,Z1678,Z1678⟩,⟨(R u113 Z2517 113),Z5766,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 Z3139 109),(R Z7839 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u70 Z1137 70),Z4566,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1885,(R (R Z5218 u22 22) u79 79),Z1885,Z1885⟩,⟨Z2669,Z6152,Z2669,Z2669⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1151,Z4580,Z1151,Z1151⟩,⟨Z1890,(R (R Z5224 u79 79) u87 87),Z1890,Z1890⟩,⟨Z2674,(R Z6180 u74 74),Z2674,Z2674⟩⟩,⟨⟨Z187,Z3679,Z187,Z187⟩,⟨Z1377,(R (R (R (R Z4783 u8 8) u72 72) u79 79) u127 127),Z1377,Z1377⟩,⟨Z2092,Z5373,Z2092,Z2092⟩,⟨Z2819,Z6546,Z2819,Z2819⟩⟩,⟨⟨(R Z587 u16 16),Z3866,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1503,(R (R Z4862 u8 8) u72 72),Z1503,Z1503⟩,⟨(R u107 Z2273 107),(R Z5572 u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2963,(R Z7454 u94 94),Z2963,Z2963⟩⟩,⟨⟨Z994,(R (R Z4036 u8 8) u72 72),Z994,Z994⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4961 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R Z5782 u127 127),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3158,(R Z7851 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,(R Z4648 u127 127),Z1167,Z1167⟩,⟨(R Z1968 u6 6),(R Z5254 u79 79),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u113 Z2713 113),Z6328,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1407,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1407,Z1407⟩,⟨Z2175,(R (R Z5425 u22 22) u87 87),Z2175,Z2175⟩,⟨Z2856,Z6608,Z2856,Z2856⟩⟩,⟨⟨(R Z749 u16 16),Z3962,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1574,(R (R Z4878 u8 8) u72 72),Z1574,Z1574⟩,⟨(R u109 Z2319 109),Z5666,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u90 Z2992 90),(R Z7626 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z1016,Z4116,Z1016,Z1016⟩,⟨Z1780,(R Z5001 u127 127),Z1780,Z1780⟩,⟨(R u113 Z2556 113),(R Z5831 u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3582,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z4724,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2025,(R Z5281 u79 79),Z2025,Z2025⟩,⟨(R Z2760 u22 22),(R Z6400 u64 64),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3794,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1433,(R (R (R Z4818 u8 8) u72 72) u87 87),Z1433,Z1433⟩,⟨(R u43 Z2224 43),(R (R Z5502 u22 22) u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2876,(R (R Z6763 u64 64) u74 74),Z2876,Z2876⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z4002 u8 8) u72 72),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1590,(R (R Z4894 u8 8) u72 72),Z1590,Z1590⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5708,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3052,(R Z7733 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z1033,(R Z4246 u79 79),Z1033,Z1033⟩,⟨Z1840,Z5034,Z1840,Z1840⟩,⟨(R u113 Z2605 113),(R Z5871 u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1306,(R (R Z4749 u8 8) u72 72),Z1306,Z1306⟩,⟨Z2054,(R Z5310 u79 79),Z2054,Z2054⟩,⟨Z2782,Z6464,Z2782,Z2782⟩⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,⟨(R u90 Z1454 90),(R (R Z4846 u8 8) u72 72),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2241 107),(R (R Z5541 u87 87) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2892,Z7087,Z2892,Z2892⟩⟩,⟨⟨Z960,(R (R Z4019 u8 8) u72 72),Z960,Z960⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z4929 u79 79),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2499 49),Z5745,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3101,(R (R Z7793 u64 64) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z1091 u87 87),(R Z4408 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1870,(R Z5197 u79 79),Z1870,Z1870⟩,⟨Z2654,(R Z6028 u64 64),Z2654,Z2654⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1155,Z4592,Z1155,Z1155⟩,⟨(R u109 Z1918 109),(R (R Z5228 u79 79) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2678,(R Z6204 u74 74),Z2678,Z2678⟩⟩,⟨⟨Z191,Z3707,Z191,Z191⟩,⟨Z1384,(R (R Z4788 u8 8) u72 72),Z1384,Z1384⟩,⟨(R Z2099 u72 72),(R Z5381 u127 127),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z6572 u94 94),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u80 Z608 80),Z3875,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R (R Z1513 u77 77) u94 94),(R (R Z4866 u8 8) u72 72),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u107 Z2277 107),(R (R Z5580 u87 87) u127 127),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2973,(R Z7487 u64 64),Z2973,Z2973⟩⟩,⟨⟨Z998,(R (R Z4042 u8 8) u72 72),Z998,Z998⟩,⟨Z1749,(R Z4968 u87 87),Z1749,Z1749⟩,⟨(R u49 Z2528 49),Z5802,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z35,Z3546,Z35,Z35⟩,⟨Z1210,Z4682,Z1210,Z1210⟩,⟨(R u70 Z1979 70),(R Z5259 u79 79),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2720 113),(R Z6348 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3759,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1411,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1411,Z1411⟩,⟨(R Z2202 u110 110),(R Z5459 u22 22),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2864 u64 64),Z6624,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R (R Z3982 u8 8) u72 72) u79 79),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1578,(R (R (R Z4882 u8 8) u72 72) u127 127),Z1578,Z1578⟩,⟨(R u109 Z2325 109),Z5678,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3009 43),Z7649,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1020,(R (R Z4200 u79 79) u87 87),Z1020,Z1020⟩,⟨(R u43 Z1789 43),Z5007,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,Z5839,Z2575,Z2575⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1275 u26 26),(R (R (R Z4736 u8 8) u22 22) u72 72),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2034,(R Z5288 u79 79),Z2034,Z2034⟩,⟨Z2768,Z6420,Z2768,Z2768⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3810,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u90 Z1441 90),(R (R (R Z4822 u8 8) u72 72) u87 87),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2228 107),(R Z5522 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2880,Z6794,Z2880,Z2880⟩⟩,⟨⟨Z922,(R (R Z4006 u8 8) u72 72),Z922,Z922⟩,⟨(R (R Z1619 u79 79) u87 87),(R (R Z4898 u8 8) u72 72),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R Z2457 u16 16),(R Z5716 u127 127),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3074 u64 64),Z7745,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1037,Z4300,Z1037,Z1037⟩,⟨Z1847,(R Z5046 u127 127),Z1847,Z1847⟩,⟨Z2626,Z5972,Z2626,Z2626⟩,Z3322⟩⟩,⟨⟨⟨Z149,Z3639,Z149,Z149⟩,⟨(R u90 Z1348 90),(R (R (R (R Z4770 u8 8) u72 72) u79 79) u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2061,(R Z5332 u87 87),Z2061,Z2061⟩,⟨Z2786,Z6484,Z2786,Z2786⟩⟩,⟨⟨(R u43 Z530 43),Z3842,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1464,(R (R Z4850 u8 8) u72 72),Z1464,Z1464⟩,⟨(R u43 Z2245 43),(R Z5548 u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2916,Z7149,Z2916,Z2916⟩⟩,⟨⟨Z972,(R (R Z4024 u8 8) u72 72),Z972,Z972⟩,⟨(R u80 Z1659 80),(R Z4935 u79 79),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2508 113),Z5755,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3105,(R Z7814 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u70 Z1124 70),(R Z4510 u127 127),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1877,(R Z5203 u79 79),Z1877,Z1877⟩,⟨Z2662,Z6124,Z2662,Z2662⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1159,Z4604,Z1159,Z1159⟩,⟨Z1939,(R (R Z5232 u79 79) u87 87),Z1939,Z1939⟩,⟨(R u49 Z2682 49),(R (R Z6230 u64 64) u74 74),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3713,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1391,(R (R Z4792 u8 8) u72 72),Z1391,Z1391⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5388,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2841,(R Z6588 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z615 u74 74),Z3880,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1523,(R (R Z4870 u8 8) u72 72),Z1523,Z1523⟩,⟨(R u45 Z2300 45),(R (R Z5586 u87 87) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2982 90),(R Z7511 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z1002,(R (R (R Z4046 u8 8) u72 72) u127 127),Z1002,Z1002⟩,⟨Z1768,(R Z4974 u87 87),Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R Z5806 u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3205 u110 110)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3555,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z4692 u127 127),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z1990 u110 110),(R Z5265 u79 79),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2734,Z6364,Z2734,Z2734⟩⟩,⟨⟨Z315,Z3763,Z315,Z315⟩,⟨Z1419,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1419,Z1419⟩,⟨(R u43 Z2212 43),(R Z5483 u22 22),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2868,Z6660,Z2868,Z2868⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z3987 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1582,(R (R Z4886 u8 8) u72 72),Z1582,Z1582⟩,⟨(R u45 Z2332 45),Z5695,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u43 Z3018 43),(R Z7672 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1024,(R Z4208 u79 79),Z1024,Z1024⟩,⟨Z1807,Z5015,Z1807,Z1807⟩,⟨(R u49 Z2579 49),(R Z5856 u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3307⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3604,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1280,(R (R Z4741 u8 8) u72 72),Z1280,Z1280⟩,⟨Z2044,(R Z5295 u79 79),Z2044,Z2044⟩,⟨Z2773,Z6436,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z414 1),Z3816,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1446,(R (R Z4838 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u107 Z2233 107),(R Z5530 u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2884,Z6841,Z2884,Z2884⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z4010 u8 8) u72 72),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z4902 u8 8) u72 72) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R u80 Z2479 80),Z5727,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3083,(R Z7762 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z1041,(R Z4358 u22 22),Z1041,Z1041⟩,⟨Z1853,(R Z5050 u127 127),Z1853,Z1853⟩,⟨Z2645,Z5988,Z2645,Z2645⟩,Z3326⟩⟩,⟨⟨⟨Z165,Z3653,Z165,Z165⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R (R Z4775 u8 8) u72 72) u79 79),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨Z2077,Z5353,Z2077,Z2077⟩,⟨Z2797,Z6504,Z2797,Z2797⟩⟩,⟨⟨(R u107 Z548 107),Z3848,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1469,(R (R Z4854 u8 8) u72 72),Z1469,Z1469⟩,⟨(R u43 Z2249 43),(R (R Z5558 u87 87) u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2934 113),(R (R (R Z7264 u64 64) u74 74) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4028 u8 8) u72 72),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u80 Z1670 80),Z4942,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2513 113),Z5762,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 Z3119 45),(R Z7832 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u70 Z1131 70),Z4554,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1882,(R (R Z5211 u22 22) u79 79),Z1882,Z1882⟩,⟨Z2666,Z6140,Z2666,Z2666⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1163,(R Z4620 u127 127),Z1163,Z1163⟩,⟨Z1964,(R Z5248 u79 79),Z1964,Z1964⟩,⟨(R u49 Z2694 49),Z6304,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3722,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1395,(R (R Z4796 u8 8) u72 72),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5410,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2847,(R (R Z6598 u64 64) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u45 Z637 45),Z3884,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z4874 u8 8) u72 72),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2309 45),(R Z5662 u127 127),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2987 90),Z7568,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z1006,(R Z4068 u87 87),Z1006,Z1006⟩,⟨Z1774,Z4997,Z1774,Z1774⟩,⟨(R u113 Z2552 113),(R Z5816 u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1242,(R Z4708 u127 127),Z1242,Z1242⟩,⟨Z2018,(R Z5272 u79 79),Z2018,Z2018⟩,⟨Z2751,Z6380,Z2751,Z2751⟩⟩,⟨⟨(R Z321 u8 8),Z3769,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1423,(R (R (R Z4814 u8 8) u72 72) u87 87),Z1423,Z1423⟩,⟨(R u43 Z2218 43),(R Z5497 u22 22),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2872,Z6692,Z2872,Z2872⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z3993 u8 8) u72 72) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1586,(R (R Z4890 u8 8) u72 72),Z1586,Z1586⟩,⟨Z2382,(R Z5704 u127 127),Z2382,Z2382⟩,⟨(R u107 Z3035 107),(R Z7687 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1028,(R Z4232 u79 79),Z1028,Z1028⟩,⟨(R u107 Z1827 107),Z5027,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2591 49),(R Z5865 u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1286 90),(R (R Z4745 u8 8) u72 72),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2049,(R (R Z5306 u79 79) u127 127),Z2049,Z2049⟩,⟨Z2777,Z6452,Z2777,Z2777⟩⟩,⟨⟨Z474,Z3823,Z474,Z474⟩,⟨(R u90 Z1450 90),(R (R Z4842 u8 8) u72 72),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2237 107),(R Z5537 u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2888,(R Z6862 u64 64),Z2888,Z2888⟩⟩,⟨⟨Z954,(R (R Z4014 u8 8) u72 72),Z954,Z954⟩,⟨Z1630,(R (R Z4923 u79 79) u87 87),Z1630,Z1630⟩,⟨(R u49 Z2490 49),(R Z5737 u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3096,(R Z7776 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R Z1067 u22 22),(R Z4388 u87 87),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1862,(R Z5055 u127 127),Z1862,Z1862⟩,⟨Z2650,Z6008,Z2650,Z2650⟩,Z3351⟩⟩,⟨⟨⟨Z176,Z3672,Z176,Z176⟩,⟨Z1365,(R (R (R Z4779 u8 8) u72 72) u79 79),Z1365,Z1365⟩,⟨Z2083,Z5363,Z2083,Z2083⟩,⟨Z2808,(R Z6536 u94 94),Z2808,Z2808⟩⟩,⟨⟨Z565,Z3860,Z565,Z565⟩,⟨Z1487,(R (R (R Z4858 u8 8) u72 72) u127 127),Z1487,Z1487⟩,⟨(R u107 Z2269 107),(R Z5567 u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2947,(R (R Z7292 u64 64) u74 74),Z2947,Z2947⟩⟩,⟨⟨Z990,(R (R Z4032 u8 8) u72 72),Z990,Z990⟩,⟨(R u49 (R u1 Z1688 1) 49),Z4947,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R Z5767 u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 Z3141 109),(R Z7842 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u70 Z1140 70),Z4568,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1886,(R (R Z5219 u22 22) u79 79),Z1886,Z1886⟩,⟨Z2670,Z6156,Z2670,Z2670⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1152,Z4584,Z1152,Z1152⟩,⟨(R u45 Z1892 45),(R (R Z5225 u79 79) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2675,(R Z6184 u74 74),Z2675,Z2675⟩⟩,⟨⟨(R Z188 u72 72),Z3680,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1381,(R (R (R Z4784 u8 8) u22 22) u72 72),Z1381,Z1381⟩,⟨Z2096,Z5378,Z2096,Z2096⟩,⟨(R Z2834 u127 127),Z6552,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z588 u16 16),Z3868,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1505,(R (R Z4863 u8 8) u72 72),Z1505,Z1505⟩,⟨(R u107 Z2274 107),(R (R Z5576 u87 87) u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2970 u26 26),(R (R Z7460 u64 64) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z995,(R (R Z4038 u8 8) u72 72),Z995,Z995⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4963 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),Z5783,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3163⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3522,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1168,Z4656,Z1168,Z1168⟩,⟨(R Z1969 u6 6),(R Z5256 u79 79),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2714 113),Z6332,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3741,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1408,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1408,Z1408⟩,⟨Z2176,(R Z5447 u22 22),Z2176,Z2176⟩,⟨Z2859,Z6612,Z2859,Z2859⟩⟩,⟨⟨Z750,(R (R Z3974 u8 8) u72 72),Z750,Z750⟩,⟨Z1575,(R (R Z4879 u8 8) u72 72),Z1575,Z1575⟩,⟨(R u109 Z2320 109),Z5668,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2993,(R Z7632 u64 64),Z2993,Z2993⟩⟩,⟨⟨Z1017,(R Z4120 u127 127),Z1017,Z1017⟩,⟨Z1781,Z5003,Z1781,Z1781⟩,⟨(R u113 Z2557 113),Z5832,(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z88,Z3585,Z88,Z88⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z4732 u127 127),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2026,(R Z5282 u79 79),Z2026,Z2026⟩,⟨Z2762,Z6404,Z2762,Z2762⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3795,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1434 u26 26),(R (R (R Z4819 u8 8) u72 72) u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2225 43),(R Z5503 u22 22),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2877,Z6779,Z2877,Z2877⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4003 u8 8) u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1591,(R (R Z4895 u8 8) u72 72),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5709,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3054,(R (R Z7740 u64 64) u94 94),Z3054,Z3054⟩⟩,⟨⟨Z1034,(R Z4248 u79 79),Z1034,Z1034⟩,⟨Z1841,(R Z5035 u127 127),Z1841,Z1841⟩,⟨(R u113 Z2614 113),(R Z5872 u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1335 90),(R (R (R Z4750 u8 8) u72 72) u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2055,(R (R Z5311 u79 79) u127 127),Z2055,Z2055⟩,⟨Z2783,Z6470,Z2783,Z2783⟩⟩,⟨⟨(R u43 Z519 43),Z3831,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1455 90),(R (R Z4847 u8 8) u72 72),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨Z2242,(R Z5542 u87 87),Z2242,Z2242⟩,⟨(R u49 Z2902 49),Z7099,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z962,(R (R Z4020 u8 8) u72 72),Z962,Z962⟩,⟨Z1656,(R Z4931 u79 79),Z1656,Z1656⟩,⟨(R u49 Z2505 49),(R Z5746 u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3102,(R (R Z7795 u64 64) u94 94),Z3102,Z3102⟩⟩,⟨⟨Z1093,(R Z4412 u87 87),Z1093,Z1093⟩,⟨Z1873,(R Z5198 u79 79),Z1873,Z1873⟩,⟨Z2659,Z6112,Z2659,Z2659⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1156,Z4596,Z1156,Z1156⟩,⟨(R u109 Z1924 109),(R (R Z5229 u79 79) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2679,(R Z6208 u74 74),Z2679,Z2679⟩⟩,⟨⟨(R Z192 u72 72),Z3708,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1385,(R (R Z4789 u8 8) u72 72),Z1385,Z1385⟩,⟨(R Z2100 u72 72),Z5384,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6574 u94 94),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u80 Z609 80),Z3876,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R Z1515 u77 77) u94 94),(R (R (R Z4867 u8 8) u72 72) u127 127),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u107 Z2278 107),(R Z5582 u87 87),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2976 90),(R Z7488 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z999,(R (R Z4043 u8 8) u72 72),Z999,Z999⟩,⟨Z1754,(R Z4969 u87 87),Z1754,Z1754⟩,⟨(R u49 Z2529 49),Z5803,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1219,Z4684,Z1219,Z1219⟩,⟨(R u70 Z1982 70),(R Z5262 u79 79),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2725 113),Z6352,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3760,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1412,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1412,Z1412⟩,⟨(R (R Z2203 u74 74) u110 110),(R Z5460 u22 22),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R Z2865 u64 64),(R Z6626 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),(R (R (R Z3983 u8 8) u72 72) u79 79),(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨Z1579,(R (R Z4883 u8 8) u72 72),Z1579,Z1579⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z5682,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u43 Z3011 43),(R Z7651 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z1021,(R Z4205 u79 79),Z1021,Z1021⟩,⟨(R u43 Z1793 43),Z5010,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2576 49),Z5840,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3598,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1276 u26 26),(R (R (R Z4737 u8 8) u72 72) u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2035,(R Z5289 u79 79),Z2035,Z2035⟩,⟨Z2769,Z6424,Z2769,Z2769⟩⟩,⟨⟨Z406,Z3811,Z406,Z406⟩,⟨(R u90 Z1442 90),(R (R (R Z4823 u8 8) u72 72) u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2229 107),(R Z5525 u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2881,Z6801,Z2881,Z2881⟩⟩,⟨⟨(R u90 Z923 90),(R (R Z4007 u8 8) u72 72),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R Z1621 u79 79) u127 127),(R (R Z4899 u8 8) u72 72),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5719,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3075 u64 64),(R Z7747 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1038,Z4304,Z1038,Z1038⟩,⟨Z1849,Z5047,Z1849,Z1849⟩,⟨Z2628,Z5976,Z2628,Z2628⟩,Z3323⟩⟩,⟨⟨⟨Z156,Z3641,Z156,Z156⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R (R Z4772 u8 8) u72 72) u79 79),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨Z2063,(R Z5335 u87 87),Z2063,Z2063⟩,⟨Z2787,Z6488,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z531 43),Z3843,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1466,(R (R Z4851 u8 8) u72 72),Z1466,Z1466⟩,⟨(R u43 Z2246 43),(R (R Z5550 u87 87) u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2921 113),(R Z7157 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z982,(R (R Z4025 u8 8) u72 72),Z982,Z982⟩,⟨Z1660,(R (R Z4936 u79 79) u127 127),Z1660,Z1660⟩,⟨(R u113 Z2509 113),Z5757,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 Z3108 45),Z7818,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1125,(R Z4512 u127 127),Z1125,Z1125⟩,⟨Z1879,(R (R Z5207 u79 79) u127 127),Z1879,Z1879⟩,⟨Z2663,Z6128,Z2663,Z2663⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1160,Z4608,Z1160,Z1160⟩,⟨Z1943,(R (R Z5233 u79 79) u87 87),Z1943,Z1943⟩,⟨(R u49 Z2686 49),(R (R Z6232 u64 64) u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3715,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1392,(R (R Z4793 u8 8) u72 72),Z1392,Z1392⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5389 u127 127),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2843,(R Z6592 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u45 Z631 45),Z3881,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z4871 u8 8) u72 72),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2301 45),Z5653,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2983,(R Z7536 u94 94),Z2983,Z2983⟩⟩,⟨⟨Z1003,(R (R (R Z4047 u8 8) u72 72) u127 127),Z1003,Z1003⟩,⟨Z1769,(R Z4976 u87 87),Z1769,Z1769⟩,⟨(R u113 Z2549 113),Z5809,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4696,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z1996,(R Z5266 u79 79),Z1996,Z1996⟩,⟨Z2736,(R Z6368 u94 94),Z2736,Z2736⟩⟩,⟨⟨Z317,Z3764,Z317,Z317⟩,⟨Z1420,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1420,Z1420⟩,⟨(R u43 Z2213 43),(R Z5491 u22 22),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2869,Z6664,Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z3989 u8 8) u22 22) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1583,(R (R Z4887 u8 8) u72 72),Z1583,Z1583⟩,⟨(R u45 Z2334 45),Z5698,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u43 Z3019 43),(R Z7681 u64 64),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z1025,(R Z4212 u79 79),Z1025,Z1025⟩,⟨(R u107 Z1815 107),Z5018,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2587 49),Z5857,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1281 90),(R (R Z4742 u8 8) u72 72),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2046,(R Z5303 u79 79),Z2046,Z2046⟩,⟨Z2774,Z6440,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z420 1),Z3817,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1447,(R (R Z4839 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u107 Z2234 107),(R (R Z5531 u87 87) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2885,(R Z6847 u64 64),Z2885,Z2885⟩⟩,⟨⟨Z932,(R (R Z4011 u8 8) u72 72),Z932,Z932⟩,⟨Z1625,(R (R (R Z4903 u8 8) u72 72) u127 127),Z1625,Z1625⟩,⟨(R u80 Z2480 80),Z5730,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3087,(R Z7765 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R Z1063 u22 22),(R Z4360 u22 22),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1856,Z5052,Z1856,Z1856⟩,⟨Z2646,Z5992,Z2646,Z2646⟩,Z3327⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3654,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R (R Z4776 u8 8) u72 72) u79 79),(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨Z2078,Z5358,Z2078,Z2078⟩,⟨Z2801,Z6516,Z2801,Z2801⟩⟩,⟨⟨(R u107 Z554 107),Z3854,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1471,(R (R Z4855 u8 8) u72 72),Z1471,Z1471⟩,⟨(R u43 Z2250 43),(R Z5561 u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2937 113),(R (R Z7277 u64 64) u74 74),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z986,(R (R Z4029 u8 8) u72 72),Z986,Z986⟩,⟨(R u80 Z1671 80),Z4943,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2515 113),Z5763,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 Z3121 45),Z7834,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u70 Z1133 70),Z4556,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1883,(R (R Z5216 u22 22) u79 79),Z1883,Z1883⟩,⟨Z2667,Z6144,Z2667,Z2667⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1164,Z4624,Z1164,Z1164⟩,⟨(R Z1965 u6 6),(R Z5249 u79 79),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u49 Z2700 49),Z6312,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3733,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1397,(R (R Z4797 u8 8) u72 72),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5411 u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2850,(R (R Z6599 u64 64) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R Z746 u16 16),Z3885,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z4875 u8 8) u72 72) u127 127),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2310 45),Z5663,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2988 90),(R Z7577 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z1007,Z4088,Z1007,Z1007⟩,⟨Z1775,Z4998,Z1775,Z1775⟩,⟨(R u113 Z2553 113),Z5820,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3229⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1245,Z4712,Z1245,Z1245⟩,⟨Z2020,(R Z5275 u79 79),Z2020,Z2020⟩,⟨(R Z2756 u22 22),Z6384,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R Z323 u8 8),Z3773,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1430,(R (R (R Z4815 u8 8) u72 72) u87 87),Z1430,Z1430⟩,⟨(R u43 Z2221 43),(R (R Z5498 u22 22) u127 127),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2873,(R Z6700 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z3995 u8 8) u72 72) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1587,(R (R Z4891 u8 8) u72 72),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5705,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u107 Z3041 107),(R (R Z7704 u64 64) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1029,(R Z4236 u79 79),Z1029,Z1029⟩,⟨(R u107 Z1828 107),(R Z5028 u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),(R Z5867 u127 127),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1287 90),(R (R Z4746 u8 8) u72 72),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2050,(R Z5307 u79 79),Z2050,Z2050⟩,⟨Z2778,Z6454,Z2778,Z2778⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3825,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1451 90),(R (R Z4843 u8 8) u72 72),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2238 107),(R Z5538 u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2889,(R Z6868 u64 64),Z2889,Z2889⟩⟩,⟨⟨Z957,(R (R Z4015 u8 8) u72 72),Z957,Z957⟩,⟨Z1636,(R Z4925 u79 79),Z1636,Z1636⟩,⟨(R u49 Z2491 49),Z5738,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3098,(R (R Z7781 u64 64) u94 94),Z3098,Z3098⟩⟩,⟨⟨Z1076,(R Z4392 u87 87),Z1076,Z1076⟩,⟨Z1863,(R Z5056 u127 127),Z1863,Z1863⟩,⟨Z2651,Z6012,Z2651,Z2651⟩,Z3352⟩⟩,⟨⟨⟨Z177,Z3674,Z177,Z177⟩,⟨Z1368,(R (R (R Z4780 u8 8) u72 72) u79 79),Z1368,Z1368⟩,⟨Z2086,Z5367,Z2086,Z2086⟩,⟨Z2809,Z6538,Z2809,Z2809⟩⟩,⟨⟨Z567,Z3861,Z567,Z567⟩,⟨Z1488,(R (R Z4859 u8 8) u72 72),Z1488,Z1488⟩,⟨(R u107 Z2270 107),(R Z5569 u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2952,Z7399,Z2952,Z2952⟩⟩,⟨⟨Z991,(R (R Z4033 u8 8) u72 72),Z991,Z991⟩,⟨(R u49 (R u1 Z1694 1) 49),Z4949,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2521 113),Z5768,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 Z3150 109),(R Z7845 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z1143 u94 94),Z4570,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1887,(R (R Z5220 u22 22) u79 79),Z1887,Z1887⟩,⟨Z2671,Z6160,Z2671,Z2671⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1153,(R Z4586 u127 127),Z1153,Z1153⟩,⟨(R u45 Z1898 45),(R (R Z5226 u79 79) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2676,(R Z6188 u74 74),Z2676,Z2676⟩⟩,⟨⟨(R Z189 u72 72),Z3684,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1382,(R (R (R Z4785 u8 8) u72 72) u87 87),Z1382,Z1382⟩,⟨(R Z2097 u72 72),Z5379,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R (R Z2835 u87 87) u127 127),Z6560,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z590 u16 16),Z3873,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1507,(R (R Z4864 u8 8) u72 72),Z1507,Z1507⟩,⟨(R u107 Z2275 107),(R Z5578 u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2971 u26 26),(R Z7482 u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z996,(R (R Z4039 u8 8) u72 72),Z996,Z996⟩,⟨Z1731,(R (R Z4965 u22 22) u127 127),Z1731,Z1731⟩,⟨(R u49 Z2526 49),Z5794,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3165⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1201,Z4676,Z1201,Z1201⟩,⟨Z1970,(R (R Z5257 u79 79) u127 127),Z1970,Z1970⟩,⟨(R u113 Z2718 113),Z6336,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3756,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1409,(R (R (R Z4803 u8 8) u22 22) u72 72),Z1409,Z1409⟩,⟨Z2177,(R Z5448 u22 22),Z2177,Z2177⟩,⟨(R Z2861 u64 64),Z6616,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z3975 u8 8) u72 72),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1576,(R (R Z4880 u8 8) u72 72),Z1576,Z1576⟩,⟨(R u109 Z2322 109),(R Z5671 u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,(R Z7642 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z1018,(R (R Z4193 u22 22) u79 79),Z1018,Z1018⟩,⟨Z1782,Z5004,Z1782,Z1782⟩,⟨(R u113 Z2558 113),Z5835,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1253 u72 72),(R (R (R Z4734 u8 8) u72 72) u79 79),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2029,(R Z5283 u79 79),Z2029,Z2029⟩,⟨Z2763,Z6412,Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3799,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R Z1435 u26 26),(R (R (R Z4820 u8 8) u72 72) u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2226 107),(R (R Z5505 u22 22) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2878,Z6781,Z2878,Z2878⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z4004 u8 8) u72 72),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1592,(R (R Z4896 u8 8) u72 72),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5710,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3067,Z7742,Z3067,Z3067⟩⟩,⟨⟨Z1035,(R (R Z4252 u79 79) u127 127),Z1035,Z1035⟩,⟨Z1843,Z5042,Z1843,Z1843⟩,⟨(R u113 Z2616 113),Z5960,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3319⟩⟩,⟨⟨⟨Z139,Z3635,Z139,Z139⟩,⟨(R u90 Z1337 90),(R (R (R Z4768 u8 8) u72 72) u79 79),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2057,(R Z5329 u87 87),Z2057,Z2057⟩,⟨Z2784,Z6476,Z2784,Z2784⟩⟩,⟨⟨(R u43 Z522 43),Z3833,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1457,(R (R (R Z4848 u8 8) u72 72) u127 127),Z1457,Z1457⟩,⟨(R u43 Z2243 43),(R Z5546 u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u49 Z2908 49),Z7110,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z970,(R (R Z4021 u8 8) u72 72),Z970,Z970⟩,⟨(R u80 Z1657 80),(R Z4932 u79 79),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2506 113),Z5747,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3103,(R (R Z7796 u64 64) u94 94),Z3103,Z3103⟩⟩,⟨⟨(R Z1094 u87 87),(R (R Z4420 u87 87) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1875,(R Z5199 u79 79),Z1875,Z1875⟩,⟨Z2660,Z6116,Z2660,Z2660⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1157,Z4598,Z1157,Z1157⟩,⟨(R u109 Z1930 109),(R (R Z5230 u79 79) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2680,(R Z6216 u74 74),Z2680,Z2680⟩⟩,⟨⟨(R Z193 u72 72),Z3710,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1387,(R (R Z4790 u8 8) u72 72),Z1387,Z1387⟩,⟨(R Z2101 u72 72),Z5385,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6578 u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u80 Z610 80),Z3878,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R Z1516 u77 77) u94 94),(R (R Z4868 u8 8) u72 72),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u45 Z2298 45),(R (R Z5583 u87 87) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2978,Z7502,Z2978,Z2978⟩⟩,⟨⟨Z1000,(R (R Z4044 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1755,(R Z4970 u87 87),Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z5804,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3551,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1222 u8 8) u22 22),Z4688,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u70 Z1985 70),(R Z5263 u79 79),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2726 113),Z6356,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3761,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1413,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1413,Z1413⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z5461 u22 22),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R Z2866 u64 64),(R Z6628 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z3984 u8 8) u72 72) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1580,(R (R Z4884 u8 8) u72 72),Z1580,Z1580⟩,⟨(R u45 Z2330 45),(R Z5686 u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3015 43),(R Z7652 u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z1022,(R Z4206 u79 79),Z1022,Z1022⟩,⟨(R u43 Z1801 43),(R Z5011 u127 127),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2577 49),(R Z5852 u127 127),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3601,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1278 u26 26),(R (R Z4739 u8 8) u72 72),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2038,(R Z5290 u79 79),Z2038,Z2038⟩,⟨Z2771,Z6428,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z408 1),Z3813,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1443 90),(R (R (R Z4824 u8 8) u72 72) u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2230 107),(R Z5527 u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2882,(R Z6805 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u90 Z924 90),(R (R Z4008 u8 8) u72 72),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z4900 u8 8) u72 72) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5720,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3077 u64 64),Z7748,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1039,(R Z4312 u127 127),Z1039,Z1039⟩,⟨Z1850,Z5048,Z1850,Z1850⟩,⟨Z2634,Z5980,Z2634,Z2634⟩,Z3324⟩⟩,⟨⟨⟨Z161,Z3642,Z161,Z161⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (R Z4773 u8 8) u72 72) u79 79),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2066,(R (R Z5339 u87 87) u127 127),Z2066,Z2066⟩,⟨Z2795,(R Z6492 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z542 107),Z3845,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1467,(R (R Z4852 u8 8) u72 72),Z1467,Z1467⟩,⟨(R u43 Z2247 43),(R Z5553 u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2924 113),(R (R Z7193 u74 74) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4026 u8 8) u72 72),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u80 Z1661 80),Z4940,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2511 113),Z5759,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 Z3115 45),(R Z7822 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u70 Z1127 70),Z4514,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1880,(R (R (R Z5208 u22 22) u79 79) u87 87),Z1880,Z1880⟩,⟨Z2664,Z6132,Z2664,Z2664⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1161,Z4612,Z1161,Z1161⟩,⟨Z1949,(R (R (R Z5234 u79 79) u87 87) u127 127),Z1949,Z1949⟩,⟨(R u49 Z2687 49),Z6296,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3716,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1393,(R (R Z4794 u8 8) u72 72),Z1393,Z1393⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5402 u127 127),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2844,(R Z6594 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u45 Z633 45),Z3882,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z4872 u8 8) u72 72),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2307 45),Z5659,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2984,(R (R Z7538 u64 64) u94 94),Z2984,Z2984⟩⟩,⟨⟨Z1004,(R (R (R Z4048 u8 8) u72 72) u127 127),Z1004,Z1004⟩,⟨Z1771,Z4991,Z1771,Z1771⟩,⟨(R u113 Z2550 113),(R Z5810 u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3560,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1238,Z4700,Z1238,Z1238⟩,⟨Z2006,(R (R Z5267 u79 79) u127 127),Z2006,Z2006⟩,⟨Z2742,Z6372,Z2742,Z2742⟩⟩,⟨⟨Z318,Z3765,Z318,Z318⟩,⟨Z1421,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1421,Z1421⟩,⟨(R u43 Z2214 43),(R Z5494 u22 22),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2870,Z6680,Z2870,Z2870⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1584,(R (R (R Z4888 u8 8) u72 72) u127 127),Z1584,Z1584⟩,⟨(R u45 Z2335 45),Z5699,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3028 107),(R Z7684 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z1026,(R Z4216 u79 79),Z1026,Z1026⟩,⟨(R u107 Z1818 107),Z5023,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),Z5860,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1283 90),(R (R Z4743 u8 8) u72 72),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2047,(R Z5304 u79 79),Z2047,Z2047⟩,⟨Z2775,Z6444,Z2775,Z2775⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3818,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1448,(R (R Z4840 u8 8) u72 72),Z1448,Z1448⟩,⟨(R u107 Z2235 107),(R Z5532 u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2886,(R (R Z6855 u64 64) u94 94),Z2886,Z2886⟩⟩,⟨⟨Z936,(R (R Z4012 u8 8) u72 72),Z936,Z936⟩,⟨Z1626,(R Z4921 u79 79),Z1626,Z1626⟩,⟨(R u80 Z2481 80),(R Z5731 u127 127),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3089,(R Z7767 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R Z1064 u22 22),(R Z4382 u87 87),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1858,(R Z5053 u127 127),Z1858,Z1858⟩,⟨Z2647,(R Z5996 u94 94),Z2647,Z2647⟩,Z3328⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3656,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1360,(R (R (R Z4777 u8 8) u72 72) u79 79),Z1360,Z1360⟩,⟨Z2080,Z5360,Z2080,Z2080⟩,⟨Z2802,Z6524,Z2802,Z2802⟩⟩,⟨⟨(R u107 Z558 107),Z3858,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1475,(R (R Z4856 u8 8) u72 72),Z1475,Z1475⟩,⟨(R u43 Z2251 43),(R Z5563 u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2942,(R (R Z7286 u64 64) u74 74),Z2942,Z2942⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4030 u8 8) u72 72),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1673 u94 94),Z4944,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2516 113),Z5764,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 Z3137 109),(R Z7836 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1134,Z4560,Z1134,Z1134⟩,⟨Z1884,(R (R Z5217 u22 22) u79 79),Z1884,Z1884⟩,⟨Z2668,Z6148,Z2668,Z2668⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1165,Z4636,Z1165,Z1165⟩,⟨(R Z1966 u6 6),(R Z5251 u79 79),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2708 113),(R Z6316 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1403,(R (R (R Z4798 u8 8) u72 72) u127 127),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5422 u22 22) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2852,(R (R Z6600 u64 64) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R Z747 u16 16),Z3886,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1572,(R (R Z4876 u8 8) u72 72),Z1572,Z1572⟩,⟨(R u45 Z2311 45),Z5664,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2990 90),(R (R Z7604 u64 64) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z1008,Z4108,Z1008,Z1008⟩,⟨Z1778,Z4999,Z1778,Z1778⟩,⟨(R u113 Z2554 113),Z5828,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3578,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1248 u72 72) u87 87),Z4716,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2021,(R (R Z5276 u79 79) u127 127),Z2021,Z2021⟩,⟨(R Z2757 u22 22),Z6392,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z326,Z3774,Z326,Z326⟩,⟨Z1431,(R (R (R Z4816 u8 8) u72 72) u87 87),Z1431,Z1431⟩,⟨(R u43 Z2222 43),(R Z5499 u22 22),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2874,(R Z6708 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z883,(R (R (R Z3996 u8 8) u72 72) u87 87),Z883,Z883⟩,⟨Z1588,(R (R Z4892 u8 8) u72 72),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5706 u127 127),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u107 Z3045 107),(R Z7726 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1031,(R Z4240 u79 79),Z1031,Z1031⟩,⟨Z1833,Z5031,Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R Z5868 u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1293,(R (R Z4747 u8 8) u72 72),Z1293,Z1293⟩,⟨Z2051,(R Z5308 u79 79),Z2051,Z2051⟩,⟨Z2780,Z6456,Z2780,Z2780⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3826,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1452 90),(R (R Z4844 u8 8) u72 72),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2239 107),(R Z5539 u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2890,(R Z6873 u64 64),Z2890,Z2890⟩⟩,⟨⟨Z958,(R (R Z4016 u8 8) u72 72),Z958,Z958⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z4926 u79 79),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),Z5743,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3099,(R (R Z7786 u64 64) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z1077,(R Z4400 u87 87),Z1077,Z1077⟩,⟨Z1864,(R (R Z5194 u79 79) u87 87),Z1864,Z1864⟩,⟨Z2652,Z6020,Z2652,Z2652⟩,Z3353⟩⟩,⟨⟨⟨Z181,Z3675,Z181,Z181⟩,⟨Z1369,(R (R (R Z4781 u8 8) u72 72) u79 79),Z1369,Z1369⟩,⟨Z2087,Z5368,Z2087,Z2087⟩,⟨Z2810,Z6540,Z2810,Z2810⟩⟩,⟨⟨Z568,Z3863,Z568,Z568⟩,⟨Z1489,(R (R Z4860 u8 8) u72 72),Z1489,Z1489⟩,⟨(R u107 Z2271 107),(R Z5570 u87 87),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2957,Z7406,Z2957,Z2957⟩⟩,⟨⟨Z992,(R (R Z4034 u8 8) u72 72),Z992,Z992⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4955 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2522,(R Z5773 u127 127),Z2522,Z2522⟩,⟨(R u109 Z3151 109),(R Z7847 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1149,Z4572,Z1149,Z1149⟩,⟨Z1888,(R (R (R Z5221 u22 22) u79 79) u127 127),Z1888,Z1888⟩,⟨Z2672,Z6164,Z2672,Z2672⟩,Z3462⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31350 ok31350)
